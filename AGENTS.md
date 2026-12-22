# Paper-owner and worker rules

- Formalize the whole Birkar paper (`2612.25799v1`), not only Problem (6).
- Never call `pwsh` in environments where it fails with `0xC0000142`; use Python directly
  (`py_exec` when exposed by the parent runtime) and use `gh` / `gh api`. Never use `web_search`.
- **All Lean builds, tests, and axiom audits run on GitHub Actions only.** Never run local `lake`
  or `lean` builds. Local Python parsing, hashing, git and gh scripts are allowed.
- Keep `paper-map.json` as the machine-readable full environment inventory (82 non-layout
  environments from the LaTeX source) plus `prose_blocks` for prose-defined structures. `items_sha256`
  hashes the live items; `source_items_sha256` hashes the immutable source projection
  (`id, env, label, start_line, end_line, raw_sha256`) verified in CI against fresh arXiv LaTeX.
- Item statuses: `unmapped` (no Lean decls yet), `in_progress` (partial declarations exist, full
  paper environment statement not yet formalized/proved; `lean_declarations` lists what exists),
  `proved` (entire paper environment statement formalized and proved in Lean, with `lean_declarations`,
  `cloud_run_url`, and `axiom_footprint`). Never mark `proved` for partial coverage.
- Axiom policy (user-approved):
  - Birkar's own definitions/theorems must be proved, zero `sorry`/`admit`, never `megatheorem`, never custom `axiom`.
  - Only external literature theorems cited by Birkar (KSBA/GIT/Hironaka/Kollár etc.) may use PaperLib's
    official mechanism when needed: `public import PaperLib.Meta.Megatheorem` and the `megatheorem name ...`
    command (NOT direct `@[megatheorem]` attribute, which errors), with exact citation and theorem number.
  - Before any external megatheorem is introduced, CI enforces strict `propext, Classical.choice, Quot.sound`
    via pinned `axiom-audit v0.1.2` with `--root Papers.arxiv_2612_25799 --modules-from Papers`.
  - When the first external megatheorem is introduced, switch CI to PaperLib official ledger
    `lake exe axioms --root Papers` (or `--root Papers.arxiv_2612_25799`), record megatheorem public names in
    `formalization.yaml` `status.axioms`, and re-check `paper-map.json` `axiom_footprint`.
- Module template (Lean `v4.37.0` module system):
  line 1 `module`, then `public import ...`, then `@[expose] public section`, namespace under
  `Papers.arxiv_2612_25799`. `autoImplicit` is off; `warningAsError` is false.
- Keep `main` green. Workers use their own branches `worker/*` and open PRs to `main`; CI allows new
  `Papers/**/*.lean` modules not yet in `proof-manifest.json` only on `worker/*` PRs and prints
  `WORKER_EXTRA_MODULES_JSON`. Paper-owner syncs `proof-manifest.json` before merging into `main`
  (`main` push CI requires exact manifest match).
- Preserve upstream licenses (MITNC-1.0 for original repo contributions, Apache-2.0 for
  PaperLib/TauCeti/Mathlib, arXiv nonexclusive-distrib for paper text). Never commit raw `.tex`/`.pdf`.
