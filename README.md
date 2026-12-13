# The Littlewood property for genus-zero quadratic Laurent series in odd characteristic

**Joesph Daniel Burke III** · Independent researcher · Research release v1.0.0

This repository contains a research preprint and its Lean 4 verification development. It proves the ordinary multiplicative Littlewood property for genus-zero quadratic Laurent irrationals over algebraic extensions of finite fields in odd characteristic, and gives explicit counterexamples over nonalgebraic constant fields. The proof is presented in the framework of **General Fiber Calculus (GFC)**: exact arithmetic transport through Cartier sections and shared projective columns, recovery of Laurent witnesses, and Frobenius amplification.

## Read and reproduce

- [Manuscript (PDF)](manuscript.pdf) and [LaTeX source](manuscript.tex).
- [Formalization crosswalk](FORMALIZATION.md): all 18 labeled manuscript assertions and their principal Lean counterparts.
- [Lean verification status](lean/STATUS.md), [axiom audit](lean/AXIOMS.log), and [classical dependency](lean/CLASSICAL_DEPENDENCIES.md).
- [Numerical verification](verification/README.md): exact-arithmetic scripts, saved reference outputs and independent queue replay.
- [Citation metadata](CITATION.cff) and [Zenodo metadata](.zenodo.json).

## Verification scope

The verified development checkpoint `fa2f953ca57920540154ae5f879e892b93375ae2` and the final documentation checkpoint `767704c145e98dc39bfd091c73fb6e08a71360ff` both passed CI. The latter [run 49121465773](https://github.com/Ghostintheshell-iuseArchbtw/Littlewood-quadratic/actions/runs/49121465773) reports 7,419 successful build jobs and 459 distinct audited public theorems, with only `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom audit. No new Lean proof source changes were made during release preparation.

The genus-zero theorem uses an explicit classical tame quadratic Riemann–Hurwitz formula as a hypothesis; the development does not formalize geometric genus itself. The generic search is executable with computable tables, but the abstract finite-field instantiation is noncomputable. The certified bound counts outgoing transition tests, not wall-clock runtime. The real and mixed Littlewood conjectures and a classification of arbitrary higher-genus pairs are outside this work.

## Build Lean

Install Elan and use the committed toolchain and manifest. Do not run `lake update` for a pinned reproduction. From the repository root:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The workflow runs on pushes to `main` and on manual dispatch. It checks the audit against the expected names and standard axioms. To capture fresh logs without modifying the archived evidence, use the instructions in [lean/STATUS.md](lean/STATUS.md).

## Rebuild the manuscript

Use TeX Live with `elsarticle`, AMS packages, `booktabs`, and `hyperref`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -interaction=nonstopmode -halt-on-error manuscript.tex
```

## Cite and archive

Please cite the version-specific DOI assigned by Zenodo to the GitHub release once published. The release metadata intentionally contains no invented DOI or ORCID. See [CITATION.cff](CITATION.cff) for author and title metadata. This is a research preprint, not a claim of journal acceptance or peer review. See [LICENSE](LICENSE) for release licensing.

Verify archive integrity with `sha256sum -c SHA256SUMS` before building. The manifest covers all distributed files except itself.
