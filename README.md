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
3. `paper-map.json` tracks every non-layout LaTeX environment until `\end{document}`.
   Being indexed (100%) is reported separately from being formalized in Lean (count of
   status `proved`). `proof-manifest.json` binds exact Lean source hashes.

## Current state

Initial bootstrap establishes the PaperLib build, CI axiom/manifest gate, and full source
environment inventory. It does not claim that the paper's theorems have already been
formalized. Current proved counts and next assignments live in `docs/NEXT.md`.

## Formalization notes

`BirkarProblem6` source/Problem (6) rules motivate this project, but `smmObj` proxies there
are not treated as Birkar's `S_{Ξ'}` definition. Original definitions and target membership
are built from the LaTeX source. `docs/SourceMap.md` is the source inventory view; the
single current handoff file is `docs/NEXT.md`.

## License and upstream attribution

See `LICENSE` and `NOTICE`. Third-party libraries and the paper text retain their own licenses;
no raw paper manuscript is committed.
