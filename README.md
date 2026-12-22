# Ribbon groups and Poincare duality

**Ivanov N.V** · [Authorship and AI assistance](AUTHORS.md)

![Status: research note](https://img.shields.io/badge/status-research--note-orange)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-4b32c3)
![Mathlib](https://img.shields.io/badge/Mathlib-pinned-4b32c3)

Research note and Lean formalization of an algebraic route related to the
Friedl-Teichner conjecture on ribbon groups.

> **Status.** This repository contains a substantial, machine-checked
> algebraic core and a written candidate argument. It does **not** yet contain
> a complete Lean formalization of the original topological statement, and it
> has not received independent external mathematical review. The formalization
> is still in progress.

## What is here

The project studies the claim from Friedl and Teichner, *New topologically
slice knots*, p. 2137, that for a zero surgery \(M_K\) and an epimorphism onto
a ribbon group \(G\),

\[
\operatorname{Hom}_{\mathbb Z[G]}(H_i(M_K;\mathbb Z[G]),\mathbb Z[G])=0,
\qquad i=1,2.
\]

The checked part includes:

- conservative integer matrices for locally indicable groups
- vanishing of duals of finitely generated modules with zero coinvariants
- an abstract two-degree duality criterion
- explicit involution \(g\mapsto g^{-1}\) on the group ring
- a newer route through finitely presented group epimorphisms, kernels and
  crossed homomorphisms

The topological identifications required to apply these algebraic results to
every knot and ribbon-group epimorphism remain separate obligations. They are
listed in [Lean/README.md](Lean/README.md) and in the active research case
[lab/cases/ribbon-hom/STATUS.md](lab/cases/ribbon-hom/STATUS.md).

## Verification

The latest local replay covered 21 Ribbon modules and 159 declarations. The
axiom audit accepted only the standard Lean axioms propext, Classical.choice
and Quot.sound. This verifies the stated Lean declarations and their
transitive dependencies. It does not verify that the formal statements
already express every intended topological statement.

    Set-Location Lean
    ./check.ps1

The project pins Lean 4.36.0 and a Mathlib revision in
[Lean/lean-toolchain](Lean/lean-toolchain) and
[Lean/lake-manifest.json](Lean/lake-manifest.json). A clean checkout needs
Elan or an equivalent Lean installation. The local tmp directory is not part
of the repository.

## Paper

- [English research note](paper/ribbon-groups-and-poincare-duality-en.pdf)
- [Russian research note](paper/ribbon-groups-and-poincare-duality-ru.pdf)
- [Russian proof outline](Lean/Proof-RU.md)
- [Formalization boundary and verification notes](Lean/README.md)
- [Literature and priority audit](output/priority-audit.md)
- [Literature review](output/review-literature.md)

The notes are a draft for review. They do not claim priority, peer review or a
complete solution of Friedl-Teichner Conjecture 1.8.

## Research laboratory

The lab directory contains the Codex research workflow. It separates
single-theorem research, discovery of other problems and process diagnostics.
Open the project in Codex and use:

- **Начинай работу** to continue the active research case
- **Ищи задачи** to search for other candidates without changing the active case
- **Оракул** to inspect loops, duplicated work and stalled routes

The workflow keeps failed attempts and formalization gaps explicit. It is not a
claim that any model output is independently reviewed mathematics.

## Sources

- [Friedl-Teichner, New topologically slice knots](https://math.berkeley.edu/~teichner/Papers/topslice.pdf)
- [Bartholdi, Ionin, Kuzminskiy, Mikhailov, On the Whitehead asphericity conjecture](https://arxiv.org/abs/2612.22493)
- [Conway, Homotopy-ribbon discs with a fixed group](https://arxiv.org/abs/2201.04465)
- [Hillman, Complements of connected hypersurfaces in S4](https://arxiv.org/abs/1502.04385)

## Search terms

ribbon groups, Poincare duality, Friedl Teichner, topologically slice knots,
homotopy ribbon discs, Whitehead asphericity conjecture, locally indicable
groups, group rings, integral group ring, module duality, Ext1, twisted
homology, covering space homology, Lean 4, Mathlib, formal verification,
machine-checked mathematics, AI theorem proving, automated theorem proving,
research mathematics, Codex.

## Citation

See [CITATION.cff](CITATION.cff). Please cite the specific version or commit
when referring to the formalization.
