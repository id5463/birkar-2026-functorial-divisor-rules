"""Deterministic disjoint full-source partition for Birkar arXiv:2612.25799v1 (schema v2).

Covers every line strictly between \\begin{document} and \\end{document} with pairwise
non-overlapping contiguous 1-based line intervals, so every non-empty non-comment line
belongs to exactly one unit and zero lines can hide outside units.
"""
import hashlib
import json
import re

THEOREM_ENVS = frozenset({
    'thm', 'prop', 'lem', 'cor', 'constr', 'exa', 'rem',
    'defn', 'conj', 'prob', 'claim', 'quest',
})
DISPLAY_MATH_ENVS = frozenset({
    'equation', 'equation*', 'align', 'align*', 'gather', 'gather*',
    'multline', 'multline*', 'displaymath', 'math',
})
FRONT_BIB_ENVS = frozenset({'abstract', 'thebibliography'})

TOKEN = re.compile(r'\\(begin|end)\{([^}]+)\}')
LABEL = re.compile(r'\\label\{([^}]+)\}')
SECTION = re.compile(r'\\(section|subsection|subsubsection)\*?\{([^}]*)\}')


def strip_tex_comment(s: str) -> str:
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == '\\':
            i += 2
            continue
        if c == '%':
            return s[:i]
        i += 1
    return s


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode('utf-8')).hexdigest()


def find_body_bounds(lines):
    clean = [strip_tex_comment(l) for l in lines]
    doc_begin_idx = None
    doc_end_idx = None
    for i, c in enumerate(clean):
        if doc_begin_idx is None and '\\begin{document}' in c:
            doc_begin_idx = i
        if '\\end{document}' in c:
            doc_end_idx = i
            break
    assert doc_begin_idx is not None and doc_end_idx is not None and doc_end_idx > doc_begin_idx
    return doc_begin_idx + 2, doc_end_idx  # 1-based inclusive [A, B]


def find_hard_blocks(lines, A, B):
    """Find formal theorem envs, front/bib blocks, and top-level display blocks (1-based inclusive)."""
    clean = [strip_tex_comment(l) for l in lines]
    stack = []
    closed = []  # (start_line, end_line, env)
    for ln in range(A, B + 1):
        c = clean[ln - 1]
        for m in TOKEN.finditer(c):
            kind, env = m.group(1), m.group(2).strip()
            if kind == 'begin':
                stack.append((env, ln))
            else:
                pos = None
                for j in range(len(stack) - 1, -1, -1):
                    if stack[j][0] == env:
                        pos = j
                        break
                if pos is not None:
                    oenv, s = stack.pop(pos)
                    closed.append((s, ln, oenv))

    # Identify outermost formal theorem environments and their interior lines
    formal = sorted([(s, e, env) for (s, e, env) in closed if env in THEOREM_ENVS])
    # Ensure formal theorem envs do not overlap each other
    non_overlap_formal = []
    last_e = -1
    for s, e, env in formal:
        if s <= last_e:
            raise AssertionError(f'Overlapping formal theorem envs at {s}-{e}')
        non_overlap_formal.append((s, e, env))
        last_e = e

    def inside_formal(ln):
        for s, e, _ in non_overlap_formal:
            if s <= ln <= e:
                return True
        return False

    hard = []
    for s, e, env in non_overlap_formal:
        hard.append({'s': s, 'e': e, 'unit_type': 'theorem_env', 'env': env})

    for s, e, env in sorted(closed):
        if env in FRONT_BIB_ENVS and not inside_formal(s) and not inside_formal(e):
            # Front/bib environments become hard prose_block units with fixed content_kind
            hard.append({'s': s, 'e': e, 'unit_type': 'prose_block', 'env': env})

    # Display math environments outside formal theorem envs and front/bib envs
    front_intervals = [(h['s'], h['e']) for h in hard]

    def inside_hard(ln):
        for s, e in front_intervals:
            if s <= ln <= e:
                return True
        return False

    disp_env_intervals = []
    for s, e, env in sorted(closed):
        if env in DISPLAY_MATH_ENVS and not inside_hard(s) and not inside_hard(e):
            disp_env_intervals.append((s, e, env))

    # Filter out nested display envs inside other display envs
    outer_disp = []
    disp_last_e = -1
    for s, e, env in sorted(disp_env_intervals):
        if s > disp_last_e:
            outer_disp.append((s, e, env))
            disp_last_e = e

    for s, e, env in outer_disp:
        hard.append({'s': s, 'e': e, 'unit_type': 'display_block', 'env': env})
        front_intervals.append((s, e))

    def inside_non_dollar_hard(ln):
        for s, e in front_intervals:
            if s <= ln <= e:
                return True
        return False

    # Precompute hard-block membership lookup for O(1) line checks
    in_hard = [False] * (B + 2)
    for hs, he in front_intervals:
        for k in range(hs, he + 1):
            in_hard[k] = True

    math_delim = re.compile(r'\$\$|\\\[|\\\]')
    mode = None  # None, ('dollar', start_ln), ('bracket', start_ln)
    for ln in range(A, B + 1):
        if in_hard[ln]:
            if mode is not None:
                raise AssertionError(f'Unclosed math delimiter before hard block at line {ln}')
            continue
        c = clean[ln - 1]
        for m in math_delim.finditer(c):
            tok = m.group(0)
            if tok == '$$':
                if mode is None:
                    mode = ('dollar', ln)
                elif mode[0] == 'dollar':
                    hard.append({'s': mode[1], 'e': ln, 'unit_type': 'display_block', 'env': 'dollar'})
                    front_intervals.append((mode[1], ln))
                    mode = None
                else:
                    raise AssertionError(f'$$ inside \\[ block at line {ln}')
            elif tok == '\\[':
                if mode is not None:
                    raise AssertionError(f'Nested \\[ at line {ln}, mode {mode}')
                mode = ('bracket', ln)
            elif tok == '\\]':
                if mode is None or mode[0] != 'bracket':
                    raise AssertionError(f'Stray \\] outside math at line {ln}')
                hard.append({'s': mode[1], 'e': ln, 'unit_type': 'display_block', 'env': 'bracket'})
                front_intervals.append((mode[1], ln))
                mode = None
    if mode is not None:
        raise AssertionError(f'Unclosed math block at end of document body: {mode}')

    hard.sort(key=lambda h: (h['s'], h['e']))
    for i in range(1, len(hard)):
        if hard[i]['s'] <= hard[i - 1]['e']:
            raise AssertionError(f"Overlapping hard blocks: {hard[i-1]} and {hard[i]}")
    return hard, clean


def find_section_context(lines, clean, ln):
    """Return current (section, subsection) heading strings active at line ln (short metadata only)."""
    sec = None
    sub = None
    for i in range(0, min(ln, len(lines))):
        m = SECTION.search(clean[i])
        if m:
            kind, title = m.group(1), m.group(2)
            if kind == 'section':
                sec = title
                sub = None
            elif kind == 'subsection':
                sub = title
    return sec, sub


DEFINITION_PROSE_CUES = [
    r'\\emph\{', r'\bWe define\b', r'\bwe define\b', r'\bWe call\b', r'\bwe call\b',
    r'\bconsists of\b', r'\bdenote by\b', r'\bWe denote\b', r'\bdenoted by\b',
    r'\bPut\b', r'\bput\b', r'\bFix\b', r'\bRecall that\b', r'\bBy definition\b',
    r'\brefers to\b', r'\bwhere\b.*:=',
]
DEF_CUE_RE = re.compile('|'.join(DEFINITION_PROSE_CUES))


def classify_content_kind(unit_type, env, body_text, raw_text):
    if unit_type == 'theorem_env':
        return 'theorem'
    if env == 'abstract':
        return 'frontmatter'
    if env == 'thebibliography':
        return 'bibliography'
    if unit_type == 'display_block':
        if ':=' in raw_text or '\\coloneqq' in raw_text or '\\mathrel{:=}' in raw_text or ':= ' in raw_text:
            return 'definition'
        # Also set-builder equalities like \Gamma' := or r_{d,m}:= are caught by :=; pure equations otherwise
        return 'equation'
    # prose_block: definition-carrying if explicit definition cues appear
    if DEF_CUE_RE.search(raw_text):
        return 'definition'
    return 'prose_unreviewed'


def build_partition(tex_text: str):
    lines = tex_text.splitlines()
    A, B = find_body_bounds(lines)
    hard, clean = find_hard_blocks(lines, A, B)
    # Precompute (section, subsection) context for each line in a single linear pass
    sec_arr = [None] * (len(lines) + 2)
    sub_arr = [None] * (len(lines) + 2)
    cur_s, cur_sub = None, None
    for idx, cline in enumerate(clean):
        msec = SECTION.search(cline)
        if msec:
            if msec.group(1) == 'section':
                cur_s, cur_sub = msec.group(2), None
            elif msec.group(1) == 'subsection':
                cur_sub = msec.group(2)
        sec_arr[idx + 1] = cur_s
        sub_arr[idx + 1] = cur_sub

    # Build content core spans covering all non-blank non-comment lines:
    # hard blocks keep their exact [s,e]; gaps between them are chunked into paragraph runs
    # (maximal runs of consecutive non-blank non-comment lines, merging a lone section heading
    # line with its immediately following paragraph run).
    content_cores = []  # (core_s, core_e, unit_type, env)
    for h in hard:
        content_cores.append((h['s'], h['e'], h['unit_type'], h['env']))

    hard_sorted = sorted(hard, key=lambda h: h['s'])
    cursor = A
    gaps = []
    for h in hard_sorted:
        if cursor < h['s']:
            gaps.append((cursor, h['s'] - 1))
        cursor = h['e'] + 1
    if cursor <= B:
        gaps.append((cursor, B))

    prose_cores = []
    for gs, ge in gaps:
        runs = []
        r_start = None
        for ln in range(gs, ge + 1):
            nonblank = (clean[ln - 1].strip() != '')
            if nonblank:
                if r_start is None:
                    r_start = ln
            else:
                if r_start is not None:
                    runs.append((r_start, ln - 1))
                    r_start = None
        if r_start is not None:
            runs.append((r_start, ge))
        # Merge a pure heading-only run with the next run so headings aren't isolated tiny units
        merged = []
        i = 0
        while i < len(runs):
            s, e = runs[i]
            txt = ' '.join(clean[ln - 1].strip() for ln in range(s, e + 1))
            only_headings = all(SECTION.search(clean[ln - 1]) and
                                clean[ln - 1].strip().startswith(('\\section', '\\subsection', '\\subsubsection'))
                                for ln in range(s, e + 1))
            if only_headings and i + 1 < len(runs) and runs[i + 1][0] - e <= 3:
                ns, ne = runs[i + 1]
                merged.append((s, ne))
                i += 2
            else:
                merged.append((s, e))
                i += 1
        for s, e in merged:
            prose_cores.append((s, e, 'prose_block', None))

    all_cores = sorted(content_cores + prose_cores, key=lambda x: (x[0], x[1]))
    # Verify cores are non-overlapping and their union covers every non-blank non-comment line
    last_core_e = A - 1
    for cs, ce, _, _ in all_cores:
        assert cs >= A and ce <= B and cs >= last_core_e + 1, f'Bad core {cs}-{ce} vs last {last_core_e}'
        last_core_e = ce
    cov = [0] * (B + 2)
    for cs, ce, _, _ in all_cores:
        for k in range(cs, ce + 1):
            cov[k] += 1
    for ln in range(A, B + 1):
        if clean[ln - 1].strip():
            assert cov[ln] == 1, f'Non-blank line {ln} core coverage = {cov[ln]}'

    # Convert cores to exact contiguous partition of [A, B]: trailing blank/comment lines attach to preceding unit
    raw_units = []
    # Cleaner: boundaries midway? Use exact rule: unit i spans [start_i, end_i] with start_0=A,
    # start_{i+1} = cs_{i+1} (first line of next core), end_i = start_{i+1} - 1 (so trailing blanks belong to unit i),
    # and last end = B. Then every core line [cs_i, ce_i] is inside [start_i, end_i] because cs_i >= start_i and ce_i < cs_{i+1}.
    for idx, (cs, ce, utype, env) in enumerate(all_cores):
        start = A if idx == 0 else cs
        end = (all_cores[idx + 1][0] - 1) if idx + 1 < len(all_cores) else B
        assert start <= cs <= ce <= end, f'Core not inside unit: {(start, cs, ce, end)}'
        raw_units.append({'s': start, 'e': end, 'core_s': cs, 'core_e': ce, 'unit_type': utype, 'env': env})

    # Verify strict contiguous non-overlapping coverage of [A, B]
    assert raw_units[0]['s'] == A and raw_units[-1]['e'] == B
    for i, u in enumerate(raw_units):
        if i > 0:
            assert u['s'] == raw_units[i - 1]['e'] + 1
        assert u['s'] <= u['e']
        # raw_sha256: sha256 over exact unit lines (may include trailing blank/comment lines)
        raw_text = '\n'.join(lines[u['s'] - 1:u['e']])
        core_text = '\n'.join(lines[u['core_s'] - 1:u['core_e']])
        u['raw_sha256'] = sha256_text(raw_text)
        u['core_sha256'] = sha256_text(core_text)
        lm = LABEL.search(core_text[:1200])
        label = lm.group(1) if lm else None
        sec, sub = sec_arr[u['core_s']], sub_arr[u['core_s']]
        # short section metadata only (heading titles, not body LaTeX)
        content_kind = classify_content_kind(u['unit_type'], u['env'], core_text, raw_text)
        unit_id = (f"{u['env']}:{u['core_s']}" if u['unit_type'] == 'theorem_env'
                   else f"{u['unit_type']}:{u['core_s']}")
        noncomment_count = sum(1 for ln in range(u['s'], u['e'] + 1) if clean[ln - 1].strip() != '')
        u['public'] = {
            'id': unit_id,
            'unit_type': u['unit_type'],
            'content_kind': content_kind,
            'env': u['env'] if u['unit_type'] != 'prose_block' else u['env'],
            'label': label,
            'start_line': u['s'],
            'end_line': u['e'],
            'core_start_line': u['core_s'],
            'core_end_line': u['core_e'],
            'line_count': u['e'] - u['s'] + 1,
            'noncomment_line_count': noncomment_count,
            'raw_sha256': u['raw_sha256'],
            'core_sha256': u['core_sha256'],
            'section': sec,
            'subsection': sub,
            'status': 'unmapped',
            'lean_declarations': [],
            'worker': None,
            'cloud_run_url': None,
            'axiom_footprint': None,
            'reviewer': None,
            'review_note': None,
        }

    units = [u['public'] for u in raw_units]
    return {
        'doc_begin_line': A - 1,
        'doc_end_line': B + 1,
        'body_first_line': A,
        'body_last_line': B,
        'body_line_count': B - A + 1,
    }, units


IMMUTABLE_UNIT_FIELDS = [
    'id', 'unit_type', 'content_kind', 'env', 'label',
    'start_line', 'end_line', 'core_start_line', 'core_end_line',
    'line_count', 'noncomment_line_count', 'raw_sha256', 'core_sha256',
    'section', 'subsection',
]


def canonical_hash(obj) -> str:
    return hashlib.sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')).hexdigest()


def immutable_projection(units):
    return [{k: u[k] for k in IMMUTABLE_UNIT_FIELDS} for u in units]


def compute_stats(lines_tex, bounds, units):
    lines = lines_tex.splitlines()
    clean = [strip_tex_comment(l) for l in lines]
    A, B = bounds['body_first_line'], bounds['body_last_line']
    # Machine proof of pairwise non-overlap and per-line coverage
    assert units[0]['start_line'] == A and units[-1]['end_line'] == B
    covered_by = [0] * (B + 2)
    for i, u in enumerate(units):
        if i > 0:
            assert u['start_line'] == units[i - 1]['end_line'] + 1, f'Overlap or gap at unit {i}'
        assert u['start_line'] <= u['end_line']
        for ln in range(u['start_line'], u['end_line'] + 1):
            covered_by[ln] += 1
    noncomment_lines = 0
    for ln in range(A, B + 1):
        assert covered_by[ln] == 1, f'Line {ln} covered {covered_by[ln]} times'
        if clean[ln - 1].strip():
            noncomment_lines += 1
            assert covered_by[ln] == 1

    type_counts = {}
    for u in units:
        type_counts[u['unit_type']] = type_counts.get(u['unit_type'], 0) + 1

    th = [u for u in units if u['unit_type'] == 'theorem_env']
    defs = [u for u in units if u['unit_type'] != 'theorem_env' and u['content_kind'] == 'definition']
    eqs = [u for u in units if u['unit_type'] != 'theorem_env' and u['content_kind'] == 'equation']
    prose_all = [u for u in units if u['unit_type'] == 'prose_block']

    for u in th:
        assert u['status'] in ('unmapped', 'in_progress', 'proved')
        assert u['env'] in THEOREM_ENVS

    stats = {
        'doc_begin_line': bounds['doc_begin_line'],
        'doc_end_line': bounds['doc_end_line'],
        'body_first_line': A,
        'body_last_line': B,
        'body_line_count': B - A + 1,
        'noncomment_line_count': noncomment_lines,
        'unit_count': len(units),
        'unit_type_counts': dict(sorted(type_counts.items())),
        'theorems_total': len(th),
        'theorems_unmapped': sum(1 for u in th if u['status'] == 'unmapped'),
        'theorems_in_progress': sum(1 for u in th if u['status'] == 'in_progress'),
        'theorems_proved': sum(1 for u in th if u['status'] == 'proved'),
        'definition_units_total': len(defs),
        'definitions_unmapped': sum(1 for u in defs if u['status'] == 'unmapped'),
        'definitions_in_progress': sum(1 for u in defs if u['status'] == 'in_progress'),
        'definitions_formalized': sum(1 for u in defs if u['status'] == 'formalized'),
        'equation_units_total': len(eqs),
        'equations_unmapped': sum(1 for u in eqs if u['status'] == 'unmapped'),
        'equations_in_progress': sum(1 for u in eqs if u['status'] == 'in_progress'),
        'equations_proved': sum(1 for u in eqs if u['status'] == 'proved'),
        'prose_block_total': len(prose_all),
        'prose_connective_reviewed': sum(1 for u in prose_all if u['status'] == 'reviewed_connective_prose'),
        'frontmatter_and_bibliography_units': sum(1 for u in units if u['content_kind'] in ('frontmatter', 'bibliography')),
        'immutable_units_sha256': canonical_hash(immutable_projection(units)),
        'live_units_sha256': canonical_hash(units),
    }
    return stats


ALLOWED_UNIT_STATUSES = frozenset({'unmapped', 'in_progress', 'proved', 'formalized', 'reviewed_connective_prose'})


def validate_units_policy(units):
    for u in units:
        st = u['status']
        ck = u['content_kind']
        ut = u['unit_type']
        assert st in ALLOWED_UNIT_STATUSES, f"Unknown status {st} in {u['id']}"
        if st == 'unmapped':
            assert not u['lean_declarations'], f"Unmapped unit has Lean declarations: {u['id']}"
        if ut == 'theorem_env':
            assert st in ('unmapped', 'in_progress', 'proved'), f"Theorem unit cannot have status {st}: {u['id']}"
            assert ck == 'theorem' and u['env'] in THEOREM_ENVS
        if st == 'proved':
            assert ut == 'theorem_env' or ck == 'equation', f"proved allowed only for theorem_env/equation: {u['id']}"
            assert u['lean_declarations'], f"proved without lean_declarations: {u['id']}"
            assert u.get('cloud_run_url'), f"proved without cloud_run_url: {u['id']}"
            assert u.get('axiom_footprint'), f"proved without axiom_footprint: {u['id']}"
            # Independent statement-faithfulness review by a non-writer before marking proved:
            assert u.get('reviewer') and u.get('review_note'), f"proved needs non-writer reviewer and review_note (statement-faithfulness review by non-writer): {u['id']}"
            if u.get('worker'):
                assert u['reviewer'] != u['worker'], f"proved reviewer must be independent of writer/worker: {u['id']}"
        if st == 'formalized':
            assert ck == 'definition', f"formalized allowed only for content_kind=definition: {u['id']}"
            assert u['lean_declarations'], f"formalized without lean_declarations: {u['id']}"
            assert u.get('cloud_run_url'), f"formalized without cloud_run_url: {u['id']}"
        if st == 'reviewed_connective_prose':
            assert ut == 'prose_block' and ck == 'prose_unreviewed', f"reviewed_connective_prose only for unreviewed prose_block: {u['id']}"
            assert u.get('reviewer') and u.get('review_note'), f"reviewed_connective_prose needs reviewer & review_note: {u['id']}"


STATIC_STAT_KEYS = [
    'doc_begin_line', 'doc_end_line', 'body_first_line', 'body_last_line', 'body_line_count',
    'noncomment_line_count', 'unit_count', 'unit_type_counts', 'theorems_total',
    'definition_units_total', 'equation_units_total', 'prose_block_total',
    'frontmatter_and_bibliography_units', 'immutable_units_sha256',
]


def static_summary(bounds, stats):
    return {k: stats[k] for k in STATIC_STAT_KEYS}
