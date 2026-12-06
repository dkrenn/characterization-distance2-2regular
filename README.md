# A characterization of graphs with regular distance-2 graphs: Lean formalization and errata

This repository contains a complete formalization in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4) of

> Elisabeth Gaar and Daniel Krenn,
> **A characterization of graphs with regular distance-2 graphs**,
> *Discrete Applied Mathematics* **324** (2023), 181–218.
>
> * published version: <https://doi.org/10.1016/j.dam.2022.09.020>
> * arXiv: [arXiv:2005.14121v6](https://arxiv.org/abs/2005.14121v6) (Dec 2022), equivalent to
>   the published version
> * corrected version: [arXiv:2005.14121v7](https://arxiv.org/abs/2005.14121v7), which fixes the
>   errors and gaps found by this formalization (see
>   [below](#errors-and-gaps-found-in-the-paper))

All definitions, propositions, theorems and corollaries of the paper, including the counting
tables of Section 3, are formalized. All proofs are checked by the
[Lean kernel](https://github.com/leanprover/lean4). There is no
`sorry` and no `native_decide`. The only axioms used are `propext`, `Classical.choice` and
`Quot.sound`. Exhaustive case analyses are done with `decide`, which is also checked by the
kernel.

<!-- TODO: after registration, add a sentence linking to the Palomar entry, e.g.
     "The formalization is registered in the [Palomar registry](https://palomar-registry.org/)
     as [...](<URL of the entry>)." -->

---

## Contents

* [The mathematics in one paragraph](#the-mathematics-in-one-paragraph)
* [Overview of the formalization](#overview-of-the-formalization)
* [Errors and gaps found in the paper](#errors-and-gaps-found-in-the-paper)
* [Remarks on the formalization](#remarks-on-the-formalization)
* [Building and checking](#building-and-checking)
* [How this formalization was made](#how-this-formalization-was-made)
* [Citing](#citing)

## The mathematics in one paragraph

Two vertices of a graph are *metamours* if their distance is 2. A graph is
*k-metamour-regular* if every vertex has exactly k metamours, i.e. if its distance-2 graph
(*metamour graph*) is k-regular. The paper gives a generic construction: the join of
complements of k-regular graphs. By Corollary 3.21, a connected graph whose metamour graph has
at least three connected components is the join of the complements of these components; if the
graph is k-metamour-regular, these components are k-regular, so the graph is obtained by the
generic construction. The paper then characterizes the connected
k-metamour-regular graphs for k ∈ {0, 1, 2}. In particular, a connected graph with n vertices is
2-metamour-regular if and only if n ≥ 5 and it is a join of complements of cycles, a cycle
C_n, or one of 17 exceptional graphs with n ≤ 8 (Theorem 3.13). The paper also counts the
unlabeled such graphs.

## Overview of the formalization

```
lean/
├── Challenge.lean          statements of the main results (imports only Mathlib)
├── Solution.lean           the same statements, proved from the library
├── comparator.json         declarations compared by `lake comparator`
├── formalization.yaml      metadata (Palomar / formalization.yaml standard)
├── MetamourGraphs.lean     root of the library
├── MetamourGraphs/         the library (33 files, ≈ 12 500 lines)
└── scripts/                source check and comparator script
```

**Challenge / Solution.** `Challenge.lean` is the part a reader has to audit. It imports only
Mathlib, defines metamours, metamour graphs, metamour-regularity, joins, the 17 exceptional
graphs and the counting functions, and states 22 results with `sorry`. `Solution.lean` repeats
these definitions and statements word for word and proves every statement by the corresponding
library theorem. [`lake comparator`](https://github.com/leanprover/comparator) checks that the
two files make the same statements and that the proofs use only the permitted axioms. It replays
the proofs with the [Lean kernel](https://github.com/leanprover/lean4) and the independent
checkers [NanoDa](https://github.com/ammkrn/nanoda_lib) and
[con-ron](https://github.com/leanprover/con-ron).

**Correspondence with the paper.** Library names are in the namespace `SimpleGraph`. The
`Challenge.lean` names are in the namespace `MetamourGraphs`.

| Paper | Lean (library) | Challenge | File |
|---|---|---|---|
| Def. 2.2, Remark 2.3, Obs. 2.8, 2.9, Prop. 2.6, 2.10, Def. 2.11, Prop. 2.12, 2.13 | `SetAdj`, `SetCompletelyAdj`, `obs28`, `obs29`, `prop26'`, `prop210`, `join`, `IsJoinOf`, `prop212`, `prop213` | defs | `Foundations` |
| Def. 2.4, 2.7, Obs. 2.5 | `IsMetamour`, `metamourGraph`, `metamourDegree`, `IsMetamourRegular`, `metamourGraph_le_compl` | defs | `Basic` |
| Thm. 3.1, Cor. 3.2 | `isMetamourRegular_zero_iff_eq_top`, `…_iso_completeGraph`, `isMetamourRegular_zero_iff_compl_eq_metamourGraph_eq_bot` | `theorem_3_1` | `Basic` |
| Cor. 3.3 (and `m'₌₀(n) = p(n)`) | `corollary33`, `numZeroMetamourRegular_eq` | `corollary_3_3` | `Corollaries` |
| Prop. 3.4, 7.1–7.3, Thm. 3.5, Cor. 3.6 | `prop34a/b`, `prop71`–`prop73`, `theorem35`, `corollary36` | `theorem_3_5` | `OneRegular` |
| Cor. 3.7 (with table) | `corollary37`, `corollary37_table` | `corollary_3_7` | `Unlabeled` |
| Cor. 3.8 | `corollary38` | – | `Corollary38` |
| Thm. 3.9, Cor. 3.10, 3.11 (with table) | `theorem39`, `corollary310`, `corollary311`, `corollary311_table` | `theorem_3_9`, `corollary_3_11` | `MaxOne`, `Corollaries` |
| Obs. 3.12, Thm. 3.13 | `obs312`, `theorem313` | `theorem_3_13` | `TwoRegular`, `Theorem313` |
| Remark 3.14, Cor. 3.15–3.17 | `remark314_1`–`_4`, `corollary315`–`corollary317` | `corollary_3_15` | `Corollaries`, `Theorem313` |
| Cor. 3.18 (with table) | `corollary318`, `corollary318_table` | `corollary_3_18`, `corollary_3_18_table` | `Corollary318` |
| Tables `m'₌₁`, `m'≤₁`, `m'₌₂` (Euler transform) | `numAll_eq_euler`, `table_m'_eq_one`, `table_m'_le_one`, `table_m'_eq_two` | – | `EulerCount`, `EulerGraphs`, `EulerTables` |
| Prop. 3.19, Cor. 3.21 | `prop319`, `prop319_regular`, `corollary321` | `proposition_3_19`, `corollary_3_21` | `Foundations` |
| Thm. 3.20 (as in arXiv v7) | `theorem320`, `theorem320b_full`, `theorem320c_i` … `theorem320c_vi` | `theorem_3_20`, `theorem_3_20_b`, `theorem_3_20_c_i` … `_vi` | `Theorem320`, `Theorem320Full` |
| Counterexamples to the published Thm. 3.20(c), (c)(v) | `theorem320c_counterexample`, `theorem320cv_counterexample` | same names with `_3_20_` | `OneRegular`, `Theorem320Full` |
| Lemma 6.1 | `adj_of_forall_not_isMetamour` | – | `Basic` |
| Exceptional graphs (Fig. 3.3–3.5) | `H6a` … `H44c`, `IsExceptional` | defs | `Exceptional` |
| Prop. 9.6 | `prop96` | – | `Prop96Local`, `Prop96Decide`, `Prop96Small`, `Prop96` |
| Prop. 9.7 | `prop97` | – | `Prop97Sides`, `Prop97F`, `Prop97Finite`, `Prop97` |
| Lemmas 9.1–9.5 | `lemma91` … `lemma95` (from Prop. 9.6); `lemma91_direct` … `lemma95_direct` (following the paper) | – | `Lemmas9`, `Lemmas9Direct`, `Lemma92Direct`, `Lemma91Direct` |

The module docstrings of the files list further auxiliary results.

## Errors and gaps found in the paper

All items below are addressed in the corrected version
[arXiv:2005.14121v7](https://arxiv.org/abs/2005.14121v7). The formalization proves the
statements in the form of v7; the counterexamples to the published statements are formalized
as well.

### False statement

1. **Theorem 3.20: the condition that separates cases (b) and (c).** The published version
   splits by whether some `G[V(Mᵢ)]` is connected. Correct is the split into **(b)** `M` not
   connected and `M = Ḡ`, and **(c)** `M` not connected and `M ≠ Ḡ`. The published condition of
   (b) is a special case of the new one, and in case (c) it follows that no `G[V(Mᵢ)]` is
   connected. The conclusions of (b) and (c) are unchanged (apart from item 2).

   *Counterexample to the published version:* the octahedron `K₂,₂,₂` is connected and
   1-metamour-regular, its metamour graph has three components, and no `G[V(Mᵢ)]` is connected
   (`theorem320c_counterexample`).

   *Proof:* only a small local correction is needed. With the new condition, Claim B and
   Proposition 2.12 show that `G′` is not connected for every split, as Claim D requires.

   *Consequences:* Proposition 9.7 needs exactly the corrected (c) and remains unchanged. No
   other result is affected.

### Imprecise statements

2. **Theorem 3.20(c)(v)** is stated for any two different components `Gᵢ`, `Gⱼ` of `G_M`. Only
   the condition “with `V(Gᵢ) ∪ V(Gⱼ)` contained in `V(M₁)` or `V(M₂)`” needed to be added,
   i.e., both components lie on the same side. This is what the proof (Claim C) shows, and it
   is all the paper uses (in the proof of Proposition 9.7). The condition is needed: in `H₄,₄ᵃ`
   (case (c)), the vertices `0` and `2` lie in different components of `M` (hence of `G_M`) and
   have the common neighbour `1`, but they are adjacent and so not metamours
   (`theorem320cv_counterexample`).
3. **Theorem 3.9 and Corollary 3.10** are stated for graphs “with maximum metamour-degree 1”
   and complements “with maximum degree 1”, but the list of Theorem 3.9 contains `K₁`, `K₂` and
   `K_n = K_n − ∅` (maximum metamour-degree 0). Intended, and proved, is “at most 1”
   (`theorem39`, `corollary310`).
4. **Corollary 3.8** holds for `n = 0` only if the graph without vertices is counted (the
   partition `2 = 2` with its part marked), which the paper excludes by convention; so the
   statement needs `n ≥ 1`.
5. **Figure 3.4.** Two of the metamour edges drawn for `H₇ᵃ` are wrong (they join vertices
   at distance 3). All other figures of 2-metamour-regular graphs were checked by computer.

### Minor gaps in proofs (the statements are correct)

6. **Lemma 9.1, Claim A (case `r = 4`).** The 5-cycle `(u, v₁, v₂, v₄, v₃)` used in the proof
   needs the edge `v₂v₄`. This edge exists, since otherwise `u, v₂, v₄` would form a triangle
   in the metamour graph.
7. **Lemma 9.1, Claim D.** The argument “there needs to be a path from `v₃′` to `w`” is
   incomplete. It is replaced by a local argument: if no further vertex is adjacent to `v₂`,
   then the second metamour `w′` of `v₁` is adjacent to `w` only, so `w′` has only one
   metamour, a contradiction.
8. **Lemma 9.1, Claim H (case “exactly one of the edges `v₂v₄`, `v₃v₅`”).** That no further
   vertex is adjacent to `v₂` is justified “by symmetry”, but this case is not symmetric; the
   direct argument is that such a vertex would be a third metamour of `v₁`. Moreover, that `w`
   and `v₄′` are not adjacent was not justified; otherwise `v₄` would be a third metamour of `w`.
9. **Lemma 9.2, Claim L.** The remark that the pair `{v₂, v₇}` is not yet fixed does not fit the
   rest of the proof, because this pair is already settled by Claim K (they are metamours).

(Items 6–9 are in `MetamourGraphs/Lemma91Direct.lean` and `MetamourGraphs/Lemma92Direct.lean`.
There the lemmas are proved claim by claim as in the paper.)

## Remarks on the formalization

### Modelling

* **Graphs.** Graphs are Mathlib's `SimpleGraph V` on a vertex type `V`. Finiteness is
  `[Fintype V]` or `[Finite V]`. The paper's convention that every graph has at least one vertex
  is part of Mathlib's `SimpleGraph.Connected`, which includes `Nonempty V`.
* **Unlabeled graphs** with `n` vertices and property `P` are isomorphism classes of graphs on
  `Fin n` (`UnlabeledGraphs n P`). The counting functions are their cardinalities (`Nat.card`).
  The counting tables are proved by reducing to partition counts, which are computed in the
  kernel.
* **Equality means isomorphism.** “`G` is the graph `H`” (Convention 2.1) is formalized as
  `Nonempty (G ≃g H)`. Exceptions are the cases where the paper really means equality on the
  same vertex set, such as `Ḡ = M`, `G = ⊤` and `G = K_n − µ`.
* **Metamours and degrees.** `IsMetamour G v w` is `G.dist v w = 2`. Mathlib's `dist` is `0`
  for unreachable pairs, so this does not interfere. The equivalent form “distinct,
  non-adjacent, with a common neighbour” is `isMetamour_iff`. The metamour-degree is the
  `Set.ncard` of the set of metamours.
* **Joins.** `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)` is formalized as a property of `G`
  (`IsJoinOf G π H`). It says that vertices in different fibres of `π` are adjacent, and
  vertices in the same fibre are adjacent iff they are adjacent in `H`. A binary join `G₁ ∇ G₂`
  on `V₁ ⊕ V₂` (`SimpleGraph.join`) is also available. Statement (a) of Theorem 3.13,
  `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`, is formalized as “`Ḡ` is 2-regular” (`IsComplTwoRegular`), one of
  the equivalent statements of Proposition 2.13. That its components are cycles is
  `IsComplTwoRegular.exists_cycle`.
* **`K_n − µ`** is `(⊤ : SimpleGraph V).deleteEdges μ.edgeSet` for a matching
  `μ : (⊤ : SimpleGraph V).Subgraph`. Its uniqueness up to isomorphism goes through cocktail
  party graphs.
* **Exceptional graphs.** The 17 graphs are given by edge lists on `Fin 6`, `Fin 7`, `Fin 8`, with
  vertices numbered in breadth-first order. This numbering differs from the figures. The graphs
  were matched to the figures by number of edges and degree sequence. These distinguish all of
  them except `H₆ᵇ` and `H₃,₃ᶜ`, and of these two only `H₃,₃ᶜ` is bipartite. In addition, the
  isomorphism with the TikZ figures (graphs and drawn metamour edges) was checked by computer
  outside of Lean. For each graph,
  `decide` verifies that it is connected and 2-metamour-regular and that its complement is not
  its metamour graph.

### Proofs

* **Theorem 3.20** is proved without the hypothesis “maximum metamour-degree `k`” wherever that
  hypothesis is not needed: only (c)(i), (ii) and (vi) use it. In the formalization, (i) and
  (vi) assume `metamourDegree v ≤ k` for all `v`, and (ii) assumes `k`-metamour-regularity.
  Likewise, Corollary 3.21 needs no such hypothesis (it is dropped in v7). The corrected
  trichotomy of Theorem 3.20 is `theorem320` (`theorem_3_20` in `Challenge.lean`). The
  auxiliary lemma `theorem320_exactlyOne` only states that the case *conditions* of the
  published version partition all connected graphs; the error concerns the conclusion of the
  published case (c).
* **Proposition 9.6** is proved by a different and shorter argument than the paper's. After
  labelling the vertices along the metamour cycle, it does a case analysis at a vertex of
  maximum degree, valid for all `n`, and an exhaustive kernel check for `n ≤ 8`.
  Lemmas 9.1–9.5 are proved twice: once as consequences of Proposition 9.6 (`Lemmas9`) and
  once directly following the paper claim by claim, without Proposition 9.6 (`*Direct` files).
* **Kernel checking.** All finite verifications use `decide` (partly `decide +kernel`), so
  their proofs are checked by the kernel. `native_decide` is not used. The heaviest checks are
  the small cases of Propositions 9.6 and 9.7 and the counting tables.

### Technical

* **Module system.** All files use Lean's module system (`module`, `public import`,
  `@[expose] public section`), as Palomar requires.

### Not formalized

The figures as drawings, the OEIS identifications, and the motivation from polyamory.

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.36.0`)
and Mathlib (`v4.36.0`) are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

```bash
cd lean
lake exe cache get        # download the compiled Mathlib
lake build                # library, Challenge and Solution (a few minutes)
python3 scripts/check_sources.py          # module headers and size limits
./scripts/verify-comparator.sh            # lake comparator (needs bubblewrap)
```

`lake build` reports `sorry` warnings for `Challenge.lean` only; these are intended. The
comparator should end with `Your solution is okay!`.

## How this formalization was made

The Lean code was written by an AI agent (Claude, Anthropic) directed by Daniel Krenn, one of
the authors of the paper. He decided how the statements are formulated and how the errors found
are treated. The statements in `Challenge.lean` were checked against the paper. The proofs are
machine-checked; see above.

## Citing

```bibtex
@article{Gaar-Krenn:2023:char-dist2-2regular,
  author  = {Gaar, Elisabeth and Krenn, Daniel},
  title   = {A characterization of graphs with regular distance-2 graphs},
  journal = {Discrete Applied Mathematics},
  volume  = {324},
  pages   = {181--218},
  year    = {2023},
  doi     = {10.1016/j.dam.2022.09.020},
  eprint  = {2005.14121},
  archivePrefix = {arXiv},
}
```

## Licence

The Lean code in this repository is licensed under the Apache License 2.0 (see
[`LICENSE`](LICENSE)). The paper itself is not part of this repository and keeps its own
licence.
