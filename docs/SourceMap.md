# Source inventory and disjoint full-text partition (`paper-map.json` schema v2)

`paper-map.json` is generated deterministically from the LaTeX source of Caucher Birkar,
*Functorial divisor rules and moduli of polarised varieties* (`arXiv:2612.25799v1`,
`canonical-marking-modular-compactification-12.tex`, 7429 lines). Raw LaTeX/PDF files are never
committed; CI downloads the source tarball from arXiv into temporary storage, checks the TeX
SHA-256 (`86968f3406101cd1ce31e4add109f28aac5e1a88b1943267f26e0b25f9cba11f`), re-runs `scripts/source_partition.py`, and asserts
exact equality of all immutable unit fields.

## Why schema v1's "82 environments" was replaced

v1's parser captured 82 non-whitelist LaTeX environments, which mixed two different things:

- **61 actual formal theorem-like environments**: `thm` 13, `prop` 21, `lem` 8, `cor` 9,
  `constr` 1, `exa` 4, `rem` 5.
- **21 non-theorem containers/sub-environments**: `abstract` 1, `CD` 2, `pmatrix` 6, `aligned` 11,
  `thebibliography` 1. (The parser's `environment_end_counts` also counted all layout environments
  such as `proof`, `equation`, `itemize`, which was a third denominator.)

Worse, **0 `definition` environments exist in the paper**: Birkar writes nearly all definitions as
prose plus `$$...$$` displays. A pure `\begin{...}` inventory misses prose definitions even while
claiming "100% environment coverage".

## Schema v2: machine-verified disjoint source partition

`scripts/source_partition.py` takes the lines strictly between `\begin{document}` (line 109) and
`\end{document}` (line 7428) — body lines **110..7427**, **7318 lines** in total, of which
**6705** are non-blank non-comment lines — and partitions them into **1307** pairwise non-overlapping,
contiguous intervals covering every body line (`start_0 = 110`, `end_last = 7427`,
`start_{i+1} = end_i + 1`). CI asserts on every body line that it is covered exactly once, so no
definition hidden in prose or an unnumbered `$$...$$` display can fall outside the inventory.

Unit types:
- `theorem_env` (**61**): formal theorem environments only (`thm`, `prop`, `lem`, `cor`, `constr`,
  `exa`, `rem` etc. in `THEOREM_ENVS`). Nested formula environments (`equation`, `aligned`,
  `pmatrix`, `CD`) belong to their enclosing theorem block and are not counted separately. All 61
  `id` strings (`thm:205`, `lem:6725`, etc.) are identical to v1's formal environment ids.
- `display_block` (**446**): top-level `$$...$$` / `\[...\]` / `equation` etc. display blocks outside
  theorem environments. `aligned`/`pmatrix`/`CD` sub-environments inside them are part of that unit.
- `prose_block` (**800**): contiguous prose paragraphs (cut at blank lines, with section/subsection
  headings kept with their introductory paragraph), plus `abstract` and `thebibliography` kept as
  explicit `content_kind` `frontmatter` and `bibliography` units (2 units excluded from math
  denominators).

The 21 absorbed v1 non-theorem items are individually recorded in `paper-map.json` under
`migration_from_v1.absorbed_v1_nonformal_items` with their exact v2 container unit `id` (each is
contained verbatim inside a single v2 `display_block`, `theorem_env`, or front/bib `prose_block`).

## Four completely separate progress metrics

- Theorems proved (`theorem_env` only): `0 / 61`
- Definitions formalized (definition units): `0 / 134`
- Equations proved (equation units): `0 / 403`
- Connective prose reviewed (reviewed, not theorems): `0`


Definitions and boundaries of the four counters:
1. `theorems_proved / theorems_total` (0 / 61): counts only `unit_type == "theorem_env"` with
   `status == "proved"`. Requires `lean_declarations`, `cloud_run_url`, and `axiom_footprint` in
   `paper-map.json` (enforced by CI). Birkar's own theorems must be genuinely proved, never
   `megatheorem` or custom axioms. `in_progress` means partial results exist for that environment. Every `proved` unit must also carry `reviewer` and
   `review_note` from a **non-writer** statement-faithfulness review (`reviewer != worker`, enforced by CI)
   checking quantifier domain (no toy-model substitution for real geometric/volume domains), all
   hypotheses, symbol mappings to real Lean definitions, non-trivial non-empty instances, and the
   `#print axioms` footprint. Every `proved` unit must also carry `reviewer` and
   `review_note` from a **non-writer** statement-faithfulness review (`reviewer != worker`, enforced by CI)
   checking quantifier domain (no toy-model substitution for real geometric/volume domains), all
   hypotheses, symbol mappings to real Lean definitions, non-trivial non-empty instances, and the
   `#print axioms` footprint.
2. `definitions_formalized / definition_units_total` (0 / 134): `definition_units_total` is the
   number of non-theorem units with deterministic `content_kind == "definition"` (134 units from
   `source_partition.py`). A unit counts as `formalized` only when mapped (`status == "formalized"`)
   to real Lean `def`/`structure`/`abbrev` declarations (never `axiom`) plus instance/projection
   lemmas, with `lean_declarations` and `cloud_run_url` recorded.
3. `equations_proved / equation_units_total` (0 / 403): `content_kind == "equation"` units
   (deterministic initial classification) mapped to proved equality theorems (`status == "proved"`,
   same metadata requirements as theorems). Never added to theorem counts.
4. `prose_connective_reviewed` (0): `prose_block` units initially carry `content_kind` either
   `"definition"` or `"prose_unreviewed"`. Purely connective narrative prose can only be marked
   `status == "reviewed_connective_prose"` with `reviewer` and `review_note` after independent
   review, and is reported here — never as proved/formalized content.

Initial `content_kind` for `display_block`/`prose_block` is produced by explicit deterministic rules
in `scripts/source_partition.py` (`:=` / `\coloneqq` markers for display blocks; explicit definition
phrases such as `\emph{...}`, "consists of", "We define", "We call" for prose blocks) and is
immutable in CI, so denominators cannot be massaged retroactively.

`inventory-summary.json` stores only static source facts (checked against fresh arXiv regeneration);
`paper-map.json` `stats` stores live progress counters (recomputed from `units` and checked for
exact equality in CI). `README.md`, `formalization.yaml` (`paper_metrics`), `docs/NEXT.md`, and this
file all carry machine-checked metric lines so public reports cannot silently drift.
