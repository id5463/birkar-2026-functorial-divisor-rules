#!/usr/bin/env python3
import hashlib, json, os, pathlib, re, sys, time, urllib.request, tarfile

root = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'scripts'))
from source_partition import (
    build_partition, compute_stats, validate_units_policy,
    immutable_projection, static_summary, canonical_hash,
)


def metric_md_lines(st):
    return [
        f"- Theorems proved (`theorem_env` only): `{st['theorems_proved']} / {st['theorems_total']}`",
        f"- Definitions formalized (definition units): `{st['definitions_formalized']} / {st['definition_units_total']}`",
        f"- Equations proved (equation units): `{st['equations_proved']} / {st['equation_units_total']}`",
        f"- Connective prose reviewed (reviewed, not theorems): `{st['prose_connective_reviewed']}`",
    ]


def metric_yaml_block(st):
    return '\n'.join([
        'paper_metrics:',
        f"  theorems_proved: {st['theorems_proved']}",
        f"  theorems_total: {st['theorems_total']}",
        f"  definitions_formalized: {st['definitions_formalized']}",
        f"  definition_units_total: {st['definition_units_total']}",
        f"  equations_proved: {st['equations_proved']}",
        f"  equation_units_total: {st['equation_units_total']}",
        f"  prose_connective_reviewed: {st['prose_connective_reviewed']}",
        f"  body_lines_partitioned: {st['body_line_count']}",
    ]) + '\n'


m = json.loads((root / 'paper-map.json').read_text(encoding='utf-8'))
summary = json.loads((root / 'inventory-summary.json').read_text(encoding='utf-8'))
assert m['schema_version'] == '2.0.0' and summary['schema_version'] == '2.0.0'

# 1. Committed map self-consistency & category honesty policy.
units = m['units']
validate_units_policy(units)
assert canonical_hash(immutable_projection(units)) == m['stats']['immutable_units_sha256'], 'immutable_units_sha256 mismatch'

# 2. Download arXiv source in cloud and verify exact TeX hash + fresh disjoint partition.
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
cache.unlink(missing_ok=True)

bounds, fresh_units = build_partition(tex_text)
assert len(fresh_units) == len(units), f'Unit count differs from fresh partition: {len(fresh_units)} vs {len(units)}'
assert immutable_projection(fresh_units) == immutable_projection(units), 'Committed immutable units differ from fresh arXiv partition'

# Explicit per-line disjointness and non-blank non-comment line coverage on committed units.
from source_partition import strip_tex_comment
tex_lines = tex_text.splitlines()
A, B = bounds['body_first_line'], bounds['body_last_line']
assert units[0]['start_line'] == A and units[-1]['end_line'] == B
covered = [0] * (B + 2)
for u in units:
    assert u['start_line'] <= u['end_line']
    for ln in range(u['start_line'], u['end_line'] + 1):
        covered[ln] += 1
noncomment_total = 0
for ln in range(A, B + 1):
    assert covered[ln] == 1, f'Body line {ln} covered {covered[ln]} times (expected exactly 1)'
    if strip_tex_comment(tex_lines[ln - 1]).strip():
        noncomment_total += 1
assert noncomment_total == m['stats']['noncomment_line_count']
assert m['stats']['theorems_total'] == 61
assert all(u['unit_type'] != 'theorem_env' or u['env'] not in ('abstract', 'CD', 'pmatrix', 'aligned', 'thebibliography', 'itemize', 'equation', 'proof') for u in units)

expected_stats = compute_stats(tex_text, bounds, units)
assert m['stats'] == expected_stats, 'paper-map stats do not equal recomputed stats from units'
expected_static = static_summary(bounds, compute_stats(tex_text, bounds, fresh_units))
assert summary['static_stats'] == expected_static, 'inventory-summary.json static_stats mismatch'
assert summary['source']['tex_sha256'] == m['source']['tex_sha256']

# Public progress reports must carry exact machine-derived metric lines/blocks (no drift).
for rel in ('README.md', 'docs/SourceMap.md', 'docs/NEXT.md'):
    doc = (root / rel).read_text(encoding='utf-8')
    for line in metric_md_lines(expected_stats):
        assert line in doc, f'Stale or missing metric line in {rel}: {line}'
fy = (root / 'formalization.yaml').read_text(encoding='utf-8')
assert 'sorry_count: 0' in fy and 'sorry_in_definitions: 0' in fy
assert metric_yaml_block(expected_stats) in fy, 'formalization.yaml paper_metrics block mismatch with paper-map stats'

st = expected_stats
print(
    'SOURCE_PARTITION_OK '
    f"body_lines={st['body_line_count']} noncomment={st['noncomment_line_count']} "
    f"units={st['unit_count']} type_counts={st['unit_type_counts']} "
    f"theorems_proved={st['theorems_proved']}/{st['theorems_total']} "
    f"definitions_formalized={st['definitions_formalized']}/{st['definition_units_total']} "
    f"equations_proved={st['equations_proved']}/{st['equation_units_total']} "
    f"prose_connective_reviewed={st['prose_connective_reviewed']}"
)

# 3. Lean manifest and forbidden proof construct check (worker PR new modules supported).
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
