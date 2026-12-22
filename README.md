# Birkar `arXiv:2612.25799` full paper formalization

Full-goal Lean 4 formalization of Caucher Birkar, *Functorial divisor rules and moduli of
polarised varieties* (`arXiv:2612.25799v1`, submitted 2026-12-16), using PaperLib's
paper-package conventions and a transparent literature ledger.

## Fixed configuration

- Lean toolchain: `leanprover/lean4:v4.37.0`
- PaperLib dependency: `v4.37.0` ( Mathlib `v4.37.0`, TauCeti `v4.37.0` )
- Source paper license (arXiv): `http://arxiv.org/licenses/nonexclusive-distrib/1.0/`
- Original repository contributions: MIT + NO CLAUDE License (`MITNC-1.0`, SPDX `LicenseRef-MITNC-1.0`)

## Axiom policy (user-approved)

1. Every definition and theorem **belonging to Birkar's paper itself** must be genuinely
   defined or proved. They must never be marked `megatheorem` or replaced by a custom axiom.
   Merged code has zero `sorry`/`admit`.
2. Results **cited from external literature** may use PaperLib's official `megatheorem`
   mechanism, with exact bibliographic citation and original theorem number, independent
   statement review, and complete transitive axiom-ledger recording. They are discharged
   incrementally as proofs or verified upstream implementations become available.
3. `paper-map.json` (`schema_version` `2.0.0`) partitions every line of the paper body between
   `\begin{document}` and `\end{document}` into 1307 pairwise disjoint intervals covering all
   7318 body lines (6705 non-blank non-comment lines), verified line-by-line in CI against a fresh
   download of the arXiv source. Units are strictly classified as `theorem_env` (61 formal theorem
   environments), `display_block`, or `prose_block`, and progress metrics are reported separately
   for theorems, definitions, equations, and reviewed connective prose (never conflated).
   `proof-manifest.json` binds exact Lean source hashes.

## Current state

PaperLib build, strict three-axiom CI gate, and 100% line-disjoint source partition are established
on `main` (bootstrap merged). Schema v2 separates the 61 formal theorem environments from prose
definitions, display equations, narrative prose, frontmatter, and bibliography. No paper theorem
environment is claimed proved yet; `Basic.lean` proves 5 preliminary `Φ_c` and `v t^d` helper lemmas.
Metrics below are machine-verified in CI against `paper-map.json`:

- Theorems proved (`theorem_env` only): `0 / 61`
- Definitions formalized (definition units): `2 / 134`
- Equations proved (equation units): `3 / 403`
- Connective prose reviewed (reviewed, not theorems): `0`

Assignments and wave status live in `docs/NEXT.md`.

## Formalization notes

`BirkarProblem6` source/Problem (6) rules motivate this project, but `smmObj` proxies there
are not treated as Birkar's `S_{Ξ'}` definition. Original definitions and target membership
are built from the LaTeX source. `docs/SourceMap.md` is the source inventory view; the
single current handoff file is `docs/NEXT.md`.

## License and upstream attribution

See `LICENSE` and `NOTICE`. Third-party libraries and the paper text retain their own licenses;
no raw paper manuscript is committed.
