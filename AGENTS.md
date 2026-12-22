# Paper-owner rules

- Formalize the whole Birkar paper (`2612.25799v1`), not only Problem (6).
- Never call `pwsh` in environments where it fails with `0xC0000142`; use Python directly
  (`py_exec` when exposed by the parent runtime, or a working Python shell) and use `gh` / `gh api`.
- **All Lean builds, tests, and axiom audits run on GitHub Actions only.** Never run local `lake`
  or `lean` builds. Local Python parsing, hashing, git and gh scripts are allowed.
- Keep `paper-map.json` as the machine-readable full inventory. Never mark an item `proved`
  without a cloud CI run URL and named Lean declaration(s).
- Birkar's own definitions/theorems must be proved, never `megatheorem`. Only external literature
  cited by the paper may use transparent `@[megatheorem]` with exact citation and reviewed statement.
- Keep `main` green. Work in branches, open PRs, use `gh run view --log-failed`, merge after green.
- Update only `docs/NEXT.md` for handoff status (plus `paper-map.json` item states).
- Preserve upstream licenses and never commit raw LaTeX/PDF files.
