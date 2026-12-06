module

public import MetamourGraphs.Basic
public import MetamourGraphs.Theorem320
public import MetamourGraphs.OneRegular
public import MetamourGraphs.Unlabeled
public import MetamourGraphs.Components
public import MetamourGraphs.Corollary38
public import MetamourGraphs.MaxOne
public import MetamourGraphs.TwoRegular
public import MetamourGraphs.Exceptional
public import MetamourGraphs.Prop96Local
public import MetamourGraphs.Prop96Decide
public import MetamourGraphs.Prop96Small
public import MetamourGraphs.Prop96
public import MetamourGraphs.Prop97
public import MetamourGraphs.CycleIso
public import MetamourGraphs.Decide
public import MetamourGraphs.Prop97Sides
public import MetamourGraphs.Prop97F
public import MetamourGraphs.Prop97Finite
public import MetamourGraphs.Theorem313
public import MetamourGraphs.Foundations
public import MetamourGraphs.Theorem320Full
public import MetamourGraphs.CompSizes
public import MetamourGraphs.Counting
public import MetamourGraphs.Corollary318
public import MetamourGraphs.Corollaries
public import MetamourGraphs.Lemmas9
public import MetamourGraphs.Lemmas9Direct
public import MetamourGraphs.Lemma92Direct
public import MetamourGraphs.Lemma91Direct
public import MetamourGraphs.EulerCount
public import MetamourGraphs.EulerGraphs
public import MetamourGraphs.EulerTables

/-!
# Graphs with regular distance-2 graphs (metamour graphs)

Formalisation of E. Gaar, D. Krenn, *A characterization of graphs with regular distance-2 graphs*,
Discrete Applied Mathematics 324 (2023), 181–218, arXiv:2005.14121.

* `MetamourGraphs.Basic`: Definitions 2.4, 2.7, Observation 2.5, Lemma 6.1, Theorem 3.1, Corollary 3.2.
* `MetamourGraphs.Theorem320`: the parts of Theorem 3.20 used for Theorem 3.5, in **corrected** form
  (Claims A, B, D, F; Proposition 2.12 (c ⇒ a)).
* `MetamourGraphs.OneRegular`: Propositions 3.4, 7.1–7.3, Theorem 3.5, Corollary 3.6, and a formal
  counterexample to Theorem 3.20(c) as stated in the paper (the octahedron `K₂,₂,₂`).
* `MetamourGraphs.Unlabeled`: unlabeled graphs, uniqueness of `K_n − µ`, Corollary 3.7 (with table).
* `MetamourGraphs.Components`: decomposition into connected components (for Corollary 3.8).
* `MetamourGraphs.Corollary38`: Corollary 3.8.
* `MetamourGraphs.MaxOne`: Theorem 3.9.
* `MetamourGraphs.TwoRegular`: Proposition 2.6, Observation 3.12, cycles, statement (a) of Theorem 3.13.
* `MetamourGraphs.Exceptional`: the 17 exceptional graphs of Theorem 3.13(c), verified by `decide`.
* `MetamourGraphs.CycleIso`: connected `2`-regular graphs are cycles; connectivity of `M(C_n)`.
* `MetamourGraphs.Decide`: helpers for kernel-checked exhaustive enumeration (`decide +kernel`).
* `MetamourGraphs.Prop96Local`, `MetamourGraphs.Prop96Decide`, `MetamourGraphs.Prop96Small`, `MetamourGraphs.Prop96`:
  Proposition 9.6 (connected metamour graph). The proof replaces Lemmas 9.1–9.5 by a case
  analysis at a vertex of maximum degree (valid for all `n`) plus an exhaustive check for `n ≤ 8`.
* `MetamourGraphs.Prop97Sides`, `MetamourGraphs.Prop97F`, `MetamourGraphs.Prop97Finite`, `MetamourGraphs.Prop97`:
  Proposition 9.7 (disconnected metamour graph), with **corrected** hypothesis.
* `MetamourGraphs.Theorem313`: Theorem 3.13 and Corollaries 3.15, 3.16, 3.17 (from Props. 9.6/9.7).
* `MetamourGraphs.Foundations`: Definition 2.2, Remark 2.3, Observations 2.8, 2.9, Proposition 2.6 (in
  the formulation of the paper), Proposition 2.10, Definition 2.11 (joins), Propositions 2.12,
  2.13, Proposition 3.19, Corollary 3.21.
* `MetamourGraphs.Theorem320Full`: Theorem 3.20 completely (exclusivity of the cases, (b), and
  (c)(i)–(vi) in the corrected case (c′)); statement (c)(v) holds only for components on the same
  side, with a formal counterexample (`H₄,₄ᵃ`) for the general statement.
* `MetamourGraphs.CompSizes`, `MetamourGraphs.Counting`: component sizes, partitions, counting tools.
* `MetamourGraphs.Corollary318`: Corollary 3.18 (`m₌₂(n) = p₃(n) + 1` for `n ≥ 9`, table `n ≤ 20`).
* `MetamourGraphs.Corollaries`: Corollaries 3.3, 3.10, 3.11 (with table), Remark 3.14, and
  `m'₌₀(n) = p(n)`.
* `MetamourGraphs.Lemmas9`: Lemmas 9.1–9.5 (derived from Proposition 9.6).
* `MetamourGraphs.Lemmas9Direct`, `MetamourGraphs.Lemma92Direct`, `MetamourGraphs.Lemma91Direct`: direct proofs of
  Lemmas 9.1–9.5 following the claims of the paper, without Proposition 9.6
  (`lemma91_direct`, …, `lemma95_direct`).
* `MetamourGraphs.EulerCount`, `MetamourGraphs.EulerGraphs`, `MetamourGraphs.EulerTables`: the Euler transform for
  not necessarily connected graphs, and the tables `m'₌₁(2n)`, `m'≤₁(n)`, `m'₌₂(n)` of Section 3.
-/
