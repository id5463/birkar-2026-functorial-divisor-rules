"""Parse all non-layout LaTeX environments into a deterministic paper inventory."""
import hashlib
import json
import re

LAYOUT = {
    'document', 'itemize', 'enumerate', 'description', 'center', 'tabular', 'array',
    'proof', 'equation', 'equation*', 'align', 'align*', 'gather', 'gather*',
    'math', 'displaymath', 'trivlist', 'quote', 'quotation', 'figure*',
}
TOKEN = re.compile(r'\\(begin|end)\{([^}]+)\}')
LABEL = re.compile(r'\\label\{([^}]+)\}')


def parse_tex(text):
    lines = text.splitlines()
    stack = []
    items = []
    env_counts = {}
    total_begin = 0
    seen_ids = set()
    for idx, line in enumerate(lines):
        for m in TOKEN.finditer(line):
            kind, env = m.group(1), m.group(2).strip()
            if kind == 'begin':
                total_begin += 1
                stack.append((env, idx))
            else:
                if not stack:
                    continue
                # Pop matching innermost environment; tolerate nesting mismatches transparently.
                pos = None
                for j in range(len(stack) - 1, -1, -1):
                    if stack[j][0] == env:
                        pos = j
                        break
                if pos is None:
                    continue
                open_env, start = stack.pop(pos)
                env_counts[open_env] = env_counts.get(open_env, 0) + 1
                if open_env in LAYOUT:
                    continue
                raw = '\n'.join(lines[start:idx + 1])
                head = raw[:350]
                lm = LABEL.search(head)
                label = lm.group(1) if lm else None
                base = f'{open_env}:{start + 1}'
                item_id = base
                suffix = 2
                while item_id in seen_ids:
                    item_id = f'{base}:{suffix}'
                    suffix += 1
                seen_ids.add(item_id)
                items.append({
                    'id': item_id,
                    'env': open_env,
                    'label': label,
                    'start_line': start + 1,
                    'end_line': idx + 1,
                    'raw_sha256': hashlib.sha256(raw.encode('utf-8')).hexdigest(),
                    'origin': 'birkar-paper',
                    'status': 'unmapped',
                    'lean_declarations': [],
                    'worker': None,
                    'cloud_run_url': None,
                    'axiom_footprint': None,
                })
    items.sort(key=lambda x: (x['start_line'], x['end_line']))
    summary = {
        'line_count': len(lines),
        'end_document_present': '\\end{document}' in text,
        'total_begin_tokens': total_begin,
        'environment_end_counts': dict(sorted(env_counts.items())),
        'tracked_item_count': len(items),
        'label_count_in_items': sum(1 for x in items if x['label']),
        'unmapped_count': sum(1 for x in items if x['status'] == 'unmapped'),
    }
    canonical = json.dumps(items, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')
    summary['items_sha256'] = hashlib.sha256(canonical).hexdigest()
    return summary, items
