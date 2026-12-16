# The Big-Line–Big-Clique Conjecture is True

[![arXiv](https://img.shields.io/badge/arXiv-2612.20478-b31b1b.svg)](https://arxiv.org/abs/2612.20478)
[![Build](https://github.com/n33levo/big-line-big-clique-lean/actions/workflows/build.yml/badge.svg)](https://github.com/n33levo/big-line-big-clique-lean/actions/workflows/build.yml)

A Lean 4 formalization of the proof by **Neel Sarkar**, using projective rigidity to establish the big-line–big-clique conjecture of Kára, Pór and Wood.

> For every ℓ, k ≥ 2, every sufficiently large finite set of points in the real plane contains ℓ collinear points or k pairwise visible points.

Two points are visible when their open segment contains no other point of the original set. The library also proves the strengthened theorem allowing deletion of visibility edges with bounded maximum degree.

**[Read the paper on arXiv](https://arxiv.org/abs/2612.20478)** · [PDF](https://arxiv.org/pdf/2612.20478) · [HTML](https://arxiv.org/html/2612.20478v1) · [LaTeX source](paper/BLBC_projective_rigidity.tex)

## Proof idea

The proof is by induction on clique size. A finite-field argument turns arbitrarily large counterexamples into configurations admitting infinitesimal motions that preserve collinearities and are not projective. After normalization, the limiting law cannot be supported on any projective field. Tracking projection orders through a local limit gives an affine law for the transverse velocity along almost every line. Classifying the resulting field forces it to be projective, giving a contradiction.

```mermaid
flowchart LR
    A["Counterexamples give<br/>nonprojective motions"] --> B["Normalized<br/>limiting law"]
    B --> C["Lemma 8.3<br/>Excludes projective fields"]
    B --> D["Proposition 12.1 and Section 14<br/>Give a projective field"]
    C --> E["Contradiction"]
    D --> E
```

The two conclusions concern the same limiting law. The formal proof combines them in [`final_contradiction`](Lean/Proof/Final.lean#L135-L149).

## Formal statement and verification

The threshold is uniform in the point set. Visibility is tested against every point of the original set, including points outside the proposed clique.

The [exact conjecture](Lean/BLBC/Statement.lean#L18-L22) is

```lean
def BigLineBigCliqueConjecture : Prop :=
  ∀ ℓ k : ℕ, 2 ≤ ℓ → 2 ≤ k → ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
    (∃ S ⊆ P, S.card = ℓ ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
    (∃ S ⊆ P, S.card = k ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ P, r ∉ openSegment ℝ p q)
```

[`BLBC.conjecture_verified`](Lean/BLBC.lean#L8) proves this proposition. [`BLBC.main_theorem`](Lean/BLBC.lean#L6) proves the bounded-deletion version.

At [revision `7c4be59`](https://github.com/n33levo/big-line-big-clique-lean/tree/7c4be59125f6717327d2c1a3decd6c7ce3e39a84), [CI passed the build and fresh kernel replay](https://github.com/n33levo/big-line-big-clique-lean/actions/runs/49205817698). The [build-time axiom check](Lean/BLBC.lean#L23-L36) rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

Install [Lean and Elan](https://lean-lang.org/install/), then check out the verified revision. Lean and Mathlib are pinned to `v4.36.0`.

```sh
git clone https://github.com/n33levo/big-line-big-clique-lean.git
cd big-line-big-clique-lean
git checkout --detach 7c4be59125f6717327d2c1a3decd6c7ce3e39a84
lake exe cache get
lake build
lake env leanchecker --fresh --verbose BLBC
```

Print the exact axiom dependencies in the same checkout

```sh
cat > /tmp/blbc-axioms.lean <<'LEAN'
import BLBC
#print axioms BLBC.main_theorem
#print axioms BLBC.conjecture_verified
LEAN
lake env lean /tmp/blbc-axioms.lean
```

## Navigate the library

| Entry point | Contents |
| --- | --- |
| [`Lean/BLBC.lean`](Lean/BLBC.lean) | Exported theorems and axiom checks |
| [`Lean/BLBC/Statement.lean`](Lean/BLBC/Statement.lean) | Conjecture, strengthened theorem and equivalence to the Green 70 statement |
| [`Lean/Proof/Final.lean`](Lean/Proof/Final.lean) | Final contradiction and deduction of the conjecture |
| [`Lean/Proof/Slopes.lean`](Lean/Proof/Slopes.lean#L80) | Recovery of a velocity field |
| [`Lean/Proof/Field.lean`](Lean/Proof/Field.lean#L328) | Classification of the projective field |

Import the results with `import BLBC`. The library also exports `BLBC.green_70`, `BLBC.finite_threshold`, and `BLBC.theorem_1_1_on_finite_graphs`.

The manuscript source is in `paper/`. To compile it locally with a TeX installation and `latexmk`, run

```sh
cd paper
latexmk -pdf BLBC_projective_rigidity.tex
```

## Cite

Neel Sarkar. *The Big-Line-Big-Clique Conjecture is True*. arXiv:2612.20478 [math.CO], 2026.

```bibtex
@misc{sarkar2026biglinebigclique,
  title         = {The {Big-Line-Big-Clique} Conjecture is True},
  author        = {Neel Sarkar},
  year          = {2026},
  eprint        = {2612.20478},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  url           = {https://arxiv.org/abs/2612.20478}
}
```

[Citation metadata](CITATION.cff) is also available through GitHub's **Cite this repository** button.

## Feedback

Mathematical comments and independent checks of the formal statement are welcome through [GitHub issues](https://github.com/n33levo/big-line-big-clique-lean/issues). Please include the revision, relevant theorem or paper section, and a reproducible example where applicable.
