#!/usr/bin/env python3
import hashlib, json, os, pathlib, re, sys, time, urllib.request, tarfile

root = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'scripts'))
from paper_inventory import parse_tex

STATIC_FIELDS = ['id', 'env', 'label', 'start_line', 'end_line', 'raw_sha256']
ALLOWED_STATUS = {'unmapped', 'in_progress', 'proved'}


def static_items_sha(items):
    proj = [{k: it[k] for k in STATIC_FIELDS} for it in items]
    return hashlib.sha256(json.dumps(proj, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')).hexdigest()


def live_items_sha(items):
    return hashlib.sha256(json.dumps(items, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')).hexdigest()


m = json.loads((root / 'paper-map.json').read_text(encoding='utf-8'))
summary = json.loads((root / 'inventory-summary.json').read_text(encoding='utf-8'))

# 1. Self-consistency and honesty invariants on committed map.
recomputed_live = live_items_sha(m['items'])
recomputed_static = static_items_sha(m['items'])
assert recomputed_live == m['stats']['items_sha256'], 'Live items_sha256 stale in paper-map stats'
assert recomputed_static == m['stats']['source_items_sha256'] == summary['stats']['source_items_sha256'], 'Static source_items_sha256 mismatch'
assert len(m['items']) == m['stats']['tracked_item_count'] == summary['stats']['tracked_item_count']
assert m['source']['tex_sha256'] == summary['source']['tex_sha256']
unmapped_n = sum(1 for x in m['items'] if x['status'] == 'unmapped')
inprog_n = sum(1 for x in m['items'] if x['status'] == 'in_progress')
proved_n = sum(1 for x in m['items'] if x['status'] == 'proved')
assert m['stats']['unmapped_count'] == unmapped_n
assert m['stats'].get('in_progress_count', 0) == inprog_n
assert m['stats'].get('proved_count', 0) == proved_n
assert len({x['id'] for x in m['items']}) == len(m['items']), 'Duplicate item ids'
for it in m['items']:
    st = it['status']
    assert st in ALLOWED_STATUS, f"Unknown status {st} in {it['id']}"
    if st == 'unmapped':
        assert not it['lean_declarations'], f"Unmapped item has Lean declarations: {it['id']}"
    if st == 'proved':
        assert it['lean_declarations'], f"Proved item lacks lean_declarations: {it['id']}"
        assert it.get('cloud_run_url'), f"Proved item lacks cloud_run_url: {it['id']}"
        assert it.get('axiom_footprint'), f"Proved item lacks axiom_footprint: {it['id']}"

# 2. Cloud CI downloads arXiv source into temporary storage and verifies exact source + immutable item structure.
cache = pathlib.Path('.ci-arxiv-source.tar')
urls = [
    'https://arxiv.org/e-print/2612.25799v1',
    'https://export.arxiv.org/e-print/2612.25799v1',
    'https://arxiv.org/e-print/2612.25799v1',
    'https://export.arxiv.org/e-print/2612.25799v1',
]
last_err = None
for attempt, url in enumerate(urls, 1):
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'birkar-lean-formalization/1.0'})
        with urllib.request.urlopen(req, timeout=90) as r:
            cache.write_bytes(r.read())
        last_err = None
        print('Downloaded arXiv source from', url)
        break
    except Exception as e:
        last_err = e
        print(f'Attempt {attempt} failed: {e}')
        time.sleep(5 * (2 ** (attempt - 1)))
assert cache.exists() and cache.stat().st_size > 0, f'Could not download arXiv source: {last_err}'
tex_bytes = None
with tarfile.open(cache, 'r:*') as tf:
    for member in tf.getmembers():
        if member.isfile() and member.name.endswith('canonical-marking-modular-compactification-12.tex'):
            tex_bytes = tf.extractfile(member).read()
            break
assert tex_bytes is not None, 'Expected paper TeX not found in arXiv source tarball'
assert hashlib.sha256(tex_bytes).hexdigest() == m['source']['tex_sha256'], 'Source TeX SHA-256 mismatch'
tex_text = tex_bytes.decode('utf-8')
s_fresh, items_fresh = parse_tex(tex_text)
assert static_items_sha(items_fresh) == recomputed_static == s_fresh.get('source_items_sha256', static_items_sha(items_fresh)), 'Fresh LaTeX static inventory differs from committed paper-map'
assert [x['id'] for x in items_fresh] == [x['id'] for x in m['items']], 'Item id sequence mismatch'
assert s_fresh['tracked_item_count'] == m['stats']['tracked_item_count']
cache.unlink(missing_ok=True)
print('INVENTORY_OK tracked=' + str(len(m['items'])) + f' unmapped={unmapped_n} in_progress={inprog_n} proved={proved_n} source_sha={recomputed_static[:16]}')

# 3. Lean manifest and forbidden proof construct check.
pm = json.loads((root / 'proof-manifest.json').read_text(encoding='utf-8'))
lean_inventory = {str(p.relative_to(root)).replace('\\', '/'): p for p in (root / 'Papers').rglob('*.lean')}
listed = set(pm['modules'])
present = set(lean_inventory)
missing_listed = sorted(listed - present)
assert not missing_listed, f'Listed modules missing from disk: {missing_listed}'
extra_modules = sorted(present - listed)
if extra_modules:
    extra_map = {rel: hashlib.sha256(lean_inventory[rel].read_bytes()).hexdigest() for rel in extra_modules}
    print('WORKER_EXTRA_MODULES_JSON ' + json.dumps(extra_map, sort_keys=True))
    assert os.environ.get('ALLOW_NEW_MODULES') == '1', (
        f'New modules not yet recorded in proof-manifest.json: {extra_modules} '
        '(only allowed on worker/* pull requests before paper-owner manifest sync)'
    )
pat = re.compile(r'\b(sorry|admit|axiom)\b')
for rel, p in lean_inventory.items():
    raw = p.read_text(encoding='utf-8')
    clean = re.sub(r'/\-.*?\-/', '', raw, flags=re.S)
    clean = '\n'.join(line.split('--')[0] for line in clean.splitlines())
    assert not pat.search(clean), f'Forbidden proof token in {rel}: {pat.search(clean).group(0)}'
    if rel in pm['modules']:
        assert hashlib.sha256(p.read_bytes()).hexdigest() == pm['modules'][rel], f'Source hash changed without manifest update: {rel}'

fy = (root / 'formalization.yaml').read_text(encoding='utf-8')
assert 'sorry_count: 0' in fy and 'sorry_in_definitions: 0' in fy
print('MANIFEST_AND_FORBIDDEN_TOKEN_CHECK_OK modules=', len(lean_inventory))

# 4. Check #print axioms audit log if path supplied.
if len(sys.argv) > 1:
    text = pathlib.Path(sys.argv[1]).read_text(encoding='utf-8')
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    checked = 0
    for line in text.splitlines():
        if 'depends on axioms:' in line:
            inside = line.split('[', 1)[1].split(']', 1)[0]
            toks = {t.strip() for t in inside.split(',') if t.strip()}
            assert toks <= allowed, f'Unexpected axioms in {line}'
            checked += 1
        elif 'sorryAx' in line:
            raise AssertionError('sorryAx found in axiom audit')
    assert checked >= 5, f'Expected at least 5 audited declarations, got {checked}'
    print('AXIOM_AUDIT_OK declarations=', checked)
