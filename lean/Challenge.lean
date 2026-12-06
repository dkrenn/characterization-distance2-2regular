module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

public section

/-!
# Challenge: graphs with regular distance-2 graphs

This file is the statement surface to be audited. It imports only (a few modules of) Mathlib.

It states the main results of

  E. Gaar, D. Krenn, *A characterization of graphs with regular distance-2 graphs*,
  Discrete Applied Mathematics 324 (2023), 181–218, doi:10.1016/j.dam.2022.09.020,
  arXiv:2005.14121.

Graphs are Mathlib's `SimpleGraph V`; the paper's graphs are finite and non-empty (the latter is
part of Mathlib's `SimpleGraph.Connected`). "`G` is the graph `H`" in the paper means
"`G` is isomorphic to `H`" (Convention 2.1), i.e. `Nonempty (G ≃g H)`.

Two statements of the paper are false as stated; they are replaced by corrected versions, and the
failures are stated as formal counterexamples:

* Theorem 3.20(c): the octahedron `K₂,₂,₂` (`theorem_3_20_c_counterexample`);
  the corrected trichotomy distinguishes `Gᶜ = M` and `Gᶜ ≠ M` instead
  (`theorem_3_20`, `theorem_3_20_b`, `theorem_3_20_c_i`, …, `theorem_3_20_c_vi`);
* Theorem 3.20(c)(v) for components of `G_M` on different sides
  (`theorem_3_20_c_v_counterexample`); it holds for components on the same side
  (`theorem_3_20_c_v`).
-/

namespace MetamourGraphs

variable {V : Type*}

/-! ## Definitions (Section 2 of the paper) -/

/-- **Definition 2.4.** `v` is a *metamour* of `w` if the distance of `v` and `w` in `G` is `2`
(equivalently: `v ≠ w`, `v` and `w` are not adjacent, and they have a common neighbour). -/
def IsMetamour (G : SimpleGraph V) (v w : V) : Prop :=
  G.dist v w = 2

theorem isMetamour_symm (G : SimpleGraph V) : Std.Symm (IsMetamour G) :=
  ⟨fun _ _ h => G.dist_comm.trans h⟩

theorem isMetamour_irrefl (G : SimpleGraph V) : Std.Irrefl (IsMetamour G) :=
  ⟨fun _ h => Nat.succ_ne_zero 1 (G.dist_self.symm.trans h).symm⟩

/-- **Definition 2.4.** The *metamour graph* (distance-`2` graph) of `G`. -/
def metamourGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj v w := IsMetamour G v w
  symm := isMetamour_symm G
  loopless := isMetamour_irrefl G

/-- **Definition 2.7.** The *metamour-degree* of `v`: the number of metamours of `v`. -/
noncomputable def metamourDegree (G : SimpleGraph V) (v : V) : ℕ :=
  {w | IsMetamour G v w}.ncard

/-- **Definition 2.7.** `G` is *`k`-metamour-regular* if every vertex has exactly `k` metamours. -/
def IsMetamourRegular (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v, metamourDegree G v = k

/-- **Definition 2.2.** Some vertex of `W₁` is adjacent to some vertex of `W₂`. -/
def SetAdj (G : SimpleGraph V) (W₁ W₂ : Set V) : Prop :=
  ∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, G.Adj v₁ v₂

/-- **Definition 2.2.** Every vertex of `W₁` is adjacent to every vertex of `W₂`. -/
def SetCompletelyAdj (G : SimpleGraph V) (W₁ W₂ : Set V) : Prop :=
  ∀ v₁ ∈ W₁, ∀ v₂ ∈ W₂, G.Adj v₁ v₂

/-- **Definition 2.11 (joins).** `G` is the join of the graphs `H[π⁻¹(i)]`: vertices in different
fibres of `π` are adjacent, vertices in the same fibre are adjacent iff they are adjacent in `H`.
With `π` the connected components of `M` and `H = M̄` this is `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`. -/
def IsJoinOf {ι : Type*} (G : SimpleGraph V) (π : V → ι) (H : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v ↔ π u ≠ π v ∨ (π u = π v ∧ H.Adj u v)

/-- `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}` (statement (a) of Theorem 3.13), formalised as: the complement of
`G` is `2`-regular (a disjoint union of cycles); cf. Proposition 2.13. -/
def IsComplTwoRegular (G : SimpleGraph V) : Prop :=
  ∀ v, (Gᶜ.neighborSet v).ncard = 2

theorem splitGraph_symm (G : SimpleGraph V) :
    Std.Symm fun u v => G.Adj u v ∧ (metamourGraph G).Reachable u v :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem splitGraph_irrefl (G : SimpleGraph V) :
    Std.Irrefl fun u v => G.Adj u v ∧ (metamourGraph G).Reachable u v :=
  ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- `G_M = G[V(M₁)] ∪ ⋯ ∪ G[V(Mₜ)]` (Theorem 3.20(c)): `G` without the edges between different
connected components of its metamour graph `M`. -/
def splitGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (metamourGraph G).Reachable u v
  symm := splitGraph_symm G
  loopless := splitGraph_irrefl G

/-! ## The exceptional graphs of Theorem 3.13(c) (Figures 3.3–3.5) -/

theorem ofEdges_symm (n : ℕ) (l : List (ℕ × ℕ)) :
    Std.Symm fun a b : Fin n => ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l) ∧ a ≠ b :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem ofEdges_irrefl (n : ℕ) (l : List (ℕ × ℕ)) :
    Std.Irrefl fun a b : Fin n => ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l) ∧ a ≠ b :=
  ⟨fun _ h => h.2 rfl⟩

/-- The graph on `Fin n` with the given (undirected) edge list. -/
def ofEdges (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l) ∧ a ≠ b
  symm := ofEdges_symm n l
  loopless := ofEdges_irrefl n l

abbrev H6a : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5)]
abbrev H6b : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (4, 5)]
abbrev H6c : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (4, 5)]
abbrev H33a : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)]
abbrev H33b : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 5), (3, 4)]
abbrev H33c : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 4)]
abbrev H33d : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4)]
abbrev H33e : SimpleGraph (Fin 6) := ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
abbrev H7a : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 5), (4, 5), (4, 6)]
abbrev H7b : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 5), (2, 6), (3, 5), (5, 6)]
abbrev H43a : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6),
    (5, 6)]
abbrev H43b : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (5, 6)]
abbrev H43c : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (4, 6), (5, 6)]
abbrev H43d : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (4, 6)]
abbrev H44a : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4),
    (3, 6), (3, 7), (4, 6), (4, 7), (6, 7)]
abbrev H44b : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (2, 6), (3, 5),
    (3, 6), (5, 6), (5, 7), (6, 7)]
abbrev H44c : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (4, 5), (4, 6), (5, 6),
    (6, 7)]

/-- `G` is isomorphic to one of the graphs in the list `L`. -/
def IsOneOf {n : ℕ} (G : SimpleGraph V) (L : List (SimpleGraph (Fin n))) : Prop :=
  ∃ H ∈ L, Nonempty (G ≃g H)

/-- `G` is one of the `17` exceptional graphs of Theorem 3.13(c): `H₆ᵃ, H₆ᵇ, H₆ᶜ, H₃,₃ᵃ, …, H₃,₃ᵉ`
(order `6`), `H₇ᵃ, H₇ᵇ, H₄,₃ᵃ, …, H₄,₃ᵈ` (order `7`), `H₄,₄ᵃ, H₄,₄ᵇ, H₄,₄ᶜ` (order `8`). -/
def IsExceptional (G : SimpleGraph V) : Prop :=
  IsOneOf G [H6a, H6b, H6c, H33a, H33b, H33c, H33d, H33e] ∨
    IsOneOf G [H7a, H7b, H43a, H43b, H43c, H43d] ∨ IsOneOf G [H44a, H44b, H44c]

/-! ## Counting unlabeled graphs -/

theorem iso_equivalence (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    Equivalence fun G H : {G : SimpleGraph (Fin n) // P G} => Nonempty (G.1 ≃g H.1) :=
  ⟨fun _ => ⟨RelIso.refl _⟩, fun h => h.map RelIso.symm,
    fun h₁ h₂ => h₁.elim fun e => h₂.elim fun f => ⟨e.trans f⟩⟩

/-- Isomorphism of graphs on `Fin n` having a property `P`. -/
def isoSetoid (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : Setoid {G : SimpleGraph (Fin n) // P G} where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := iso_equivalence n P

/-- Unlabeled graphs with `n` vertices and property `P` (isomorphism classes). -/
def UnlabeledGraphs (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : Type :=
  Quotient (isoSetoid n P)

/-- `m₌₀(n)`: unlabeled connected `0`-metamour-regular graphs with `n` vertices. -/
noncomputable def numConnectedZeroMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ IsMetamourRegular G 0)

/-- `m₌₁(n)`: unlabeled connected `1`-metamour-regular graphs with `n` vertices. -/
noncomputable def numConnectedOneMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ IsMetamourRegular G 1)

/-- `m≤₁(n)`: unlabeled connected graphs with `n` vertices and maximum metamour-degree `≤ 1`. -/
noncomputable def numConnectedMaxOne (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ ∀ v, metamourDegree G v ≤ 1)

/-- `m₌₂(n)`: unlabeled connected `2`-metamour-regular graphs with `n` vertices. -/
noncomputable def numConnectedTwoMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ IsMetamourRegular G 2)

/-- `p₃(n)`: the number of integer partitions of `n` with all parts at least `3`. -/
noncomputable def p3 (n : ℕ) : ℕ :=
  Nat.card {P : n.Partition // ∀ i ∈ P.parts, 3 ≤ i}

/-! ## Main results -/

/-- **Theorem 3.1** (`k = 0`). A connected graph is `0`-metamour-regular iff it is complete. -/
theorem theorem_3_1 [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    IsMetamourRegular G 0 ↔ G = ⊤ := by
  sorry

/-- **Theorem 3.5** (`k = 1`). A connected graph with `n` vertices is `1`-metamour-regular iff
`n ≥ 4` is even and `G = P₄` or `G = K_n − µ` for a perfect matching `µ` of `K_n`. -/
theorem theorem_3_5 [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    IsMetamourRegular G 1 ↔ 4 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
      (Nonempty (G ≃g SimpleGraph.pathGraph 4) ∨
        ∃ μ : (⊤ : SimpleGraph V).Subgraph, μ.IsPerfectMatching ∧
          G = (⊤ : SimpleGraph V).deleteEdges μ.edgeSet) := by
  sorry

/-- **Theorem 3.9** (every vertex has at most one metamour). For connected `G` with `n` vertices:
`G = K₁`, `G = K₂`, `G = P₄`, or `n ≥ 3` and `G = K_n − µ` for a matching `µ` of `K_n`. -/
theorem theorem_3_9 [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    (∀ v, metamourDegree G v ≤ 1) ↔
      ((Fintype.card V ≤ 2 ∧ G = ⊤) ∨ Nonempty (G ≃g SimpleGraph.pathGraph 4)) ∨
      (3 ≤ Fintype.card V ∧ ∃ μ : (⊤ : SimpleGraph V).Subgraph, μ.IsMatching ∧
        G = (⊤ : SimpleGraph V).deleteEdges μ.edgeSet) := by
  sorry

/-- **Theorem 3.13** (`k = 2`). A connected graph with `n` vertices is `2`-metamour-regular iff
`n ≥ 5` and `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`, or `G = C_n`, or `G` is one of the `17` exceptional
graphs. -/
theorem theorem_3_13 [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    IsMetamourRegular G 2 ↔ 5 ≤ Fintype.card V ∧
      (IsComplTwoRegular G ∨ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) ∨ IsExceptional G) := by
  sorry

/-- **Corollary 3.15.** For `n ≥ 9`: `2`-metamour-regular iff `G = C_n` or
`G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`. -/
theorem corollary_3_15 [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (h9 : 9 ≤ Fintype.card V) :
    IsMetamourRegular G 2 ↔ Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) ∨ IsComplTwoRegular G := by
  sorry

/-- **Proposition 3.19.** If `M` has at least two connected components and
`G = M̄₁ ∇ ⋯ ∇ M̄ₜ`, then `M` is the metamour graph of `G`. -/
theorem proposition_3_19 {G : SimpleGraph V} (M : SimpleGraph V)
    (ht : ∃ c₁ c₂ : M.ConnectedComponent, c₁ ≠ c₂) (hG : IsJoinOf G M.connectedComponentMk Mᶜ) :
    metamourGraph G = M := by
  sorry

/-- **Theorem 3.20 (corrected trichotomy).** Let `G` be connected with metamour graph `M`. Then
(a) `M` is connected, or (b′) `M` is not connected and `Gᶜ = M`, or (c′) `M` is not connected,
`Gᶜ ≠ M`, and `M` has exactly two connected components. (The cases are mutually exclusive.) -/
theorem theorem_3_20 {G : SimpleGraph V} (hG : G.Connected) :
    (metamourGraph G).Connected ∨
    (¬ (metamourGraph G).Connected ∧ Gᶜ = metamourGraph G) ∨
    (¬ (metamourGraph G).Connected ∧ Gᶜ ≠ metamourGraph G ∧
      ∃ c₁ c₂ : (metamourGraph G).ConnectedComponent, c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂) := by
  sorry

/-- **Theorem 3.20(b).** If `M` is not connected and some `G[V(Mᵢ)]` is connected, then
`Gᶜ = M`, `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`, and `t ≥ 2`. -/
theorem theorem_3_20_b {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (c : (metamourGraph G).ConnectedComponent)
    (hc : (G.induce c.supp).Connected) :
    Gᶜ = metamourGraph G ∧
      IsJoinOf G (metamourGraph G).connectedComponentMk (metamourGraph G)ᶜ ∧
      ∃ c₁ c₂ : (metamourGraph G).ConnectedComponent, c₁ ≠ c₂ := by
  sorry

/-- **Theorem 3.20(c)(i)** (case (c′)). Every connected component of `G_M` has at most `k`
vertices if every vertex has at most `k` metamours. -/
theorem theorem_3_20_c_i [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (hc : Gᶜ ≠ metamourGraph G) {k : ℕ}
    (hk : ∀ v, metamourDegree G v ≤ k) (C : (splitGraph G).ConnectedComponent) :
    C.supp.ncard ≤ k := by
  sorry

/-- **Theorem 3.20(c)(ii)** (case (c′)). If `G` is `k`-metamour-regular, every connected component
of `G_M` is regular. -/
theorem theorem_3_20_c_ii [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (hc : Gᶜ ≠ metamourGraph G) {k : ℕ}
    (hk : IsMetamourRegular G k) (C : (splitGraph G).ConnectedComponent) :
    ∃ r, ∀ v ∈ C.supp, ((splitGraph G).neighborSet v).ncard = r := by
  sorry

/-- **Theorem 3.20(c)(iii)** (case (c′)). Every connected component `Gᵢ` of `G_M` satisfies
`Ḡᵢ = M[V(Gᵢ)]`. -/
theorem theorem_3_20_c_iii {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (hc : Gᶜ ≠ metamourGraph G)
    (C : (splitGraph G).ConnectedComponent) {v w : V} (hv : v ∈ C.supp) (hw : w ∈ C.supp)
    (hvw : v ≠ w) : ¬ G.Adj v w ↔ IsMetamour G v w := by
  sorry

/-- **Theorem 3.20(c)(iv)** (case (c′)). Adjacent components of `G_M` are completely adjacent. -/
theorem theorem_3_20_c_iv {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (hc : Gᶜ ≠ metamourGraph G)
    {C₁ C₂ : (splitGraph G).ConnectedComponent} (hne : C₁ ≠ C₂)
    (hadj : SetAdj G C₁.supp C₂.supp) : SetCompletelyAdj G C₁.supp C₂.supp := by
  sorry

/-- **Theorem 3.20(c)(v), corrected** (case (c′)). If vertices of two different components of
`G_M` **on the same side** (in the same component of `M`) have a common neighbour, then every
vertex of the one is a metamour of every vertex of the other. -/
theorem theorem_3_20_c_v {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (hc : Gᶜ ≠ metamourGraph G)
    {C₁ C₂ : (splitGraph G).ConnectedComponent} (hne : C₁ ≠ C₂) {v w u : V}
    (hv : v ∈ C₁.supp) (hw : w ∈ C₂.supp) (hvw : (metamourGraph G).Reachable v w)
    (hvu : G.Adj v u) (huw : G.Adj u w) :
    ∀ v' ∈ C₁.supp, ∀ w' ∈ C₂.supp, IsMetamour G v' w' := by
  sorry

/-- **Theorem 3.20(c)(vi)** (case (c′)). If every vertex has at most `k` metamours and a component
`C` of `G_M` is adjacent to a component `Cⱼ` with `k − d` vertices, then `C` is adjacent to at
most `d + 2` components (including `Cⱼ`). -/
theorem theorem_3_20_c_vi [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (hM : ¬ (metamourGraph G).Connected) (hc : Gᶜ ≠ metamourGraph G) {k : ℕ}
    (hk : ∀ v, metamourDegree G v ≤ k) {C Cj : (splitGraph G).ConnectedComponent}
    (hCj : Cj ≠ C) (hadj : SetAdj G C.supp Cj.supp) :
    {C' | C' ≠ C ∧ SetAdj G C.supp C'.supp}.ncard + Cj.supp.ncard ≤ k + 2 := by
  sorry

/-- **Theorem 3.20(c) as stated in the paper is false.** There is a connected `1`-metamour-regular
graph (the octahedron `K₂,₂,₂`) whose metamour graph is not connected, no `G[V(Mᵢ)]` is connected,
but `M` does not have exactly two connected components. -/
theorem theorem_3_20_c_counterexample :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.Connected ∧ IsMetamourRegular G 1 ∧
      ¬ (metamourGraph G).Connected ∧
      (∀ c, ¬ (G.induce {v | (metamourGraph G).connectedComponentMk v = c}).Connected) ∧
      ¬ ∃ c₁ c₂ : (metamourGraph G).ConnectedComponent, c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂ := by
  sorry

/-- **Theorem 3.20(c)(v) as stated in the paper is false** for components on different sides:
in `H₄,₄ᵃ` (case (c′)), the vertices `0` and `2` lie in different components of `G_M` and have the
common neighbour `1`, but they are not metamours. -/
theorem theorem_3_20_c_v_counterexample :
    H44a.Connected ∧ IsMetamourRegular H44a 2 ∧ ¬ (metamourGraph H44a).Connected ∧
      H44aᶜ ≠ metamourGraph H44a ∧
      (splitGraph H44a).connectedComponentMk 0 ≠ (splitGraph H44a).connectedComponentMk 2 ∧
      H44a.Adj 0 1 ∧ H44a.Adj 1 2 ∧ ¬ IsMetamour H44a 0 2 := by
  sorry

/-- **Corollary 3.21.** If the metamour graph of a connected graph `G` has at least three
connected components, then `Gᶜ = M` and `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`. -/
theorem corollary_3_21 {G : SimpleGraph V} (hG : G.Connected)
    {c₁ c₂ c₃ : (metamourGraph G).ConnectedComponent} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃)
    (h₂₃ : c₂ ≠ c₃) :
    Gᶜ = metamourGraph G ∧ IsJoinOf G (metamourGraph G).connectedComponentMk (metamourGraph G)ᶜ := by
  sorry

/-! ## Counting -/

/-- **Corollary 3.3.** `m₌₀(n) = 1` for `n ≥ 1`. -/
theorem corollary_3_3 {n : ℕ} (hn : 1 ≤ n) : numConnectedZeroMetamourRegular n = 1 := by
  sorry

/-- **Corollary 3.7.** `m₌₁(4) = 2`, `m₌₁(n) = 1` for even `n ≥ 6`, and `m₌₁(n) = 0` otherwise. -/
theorem corollary_3_7 (n : ℕ) :
    numConnectedOneMetamourRegular n = if n = 4 then 2 else if Even n ∧ 6 ≤ n then 1 else 0 := by
  sorry

/-- **Corollary 3.11.** `m≤₁(n) = ⌊n/2⌋ + 1` for `n ≥ 5`. -/
theorem corollary_3_11 {n : ℕ} (h5 : 5 ≤ n) : numConnectedMaxOne n = n / 2 + 1 := by
  sorry

/-- **Corollary 3.18.** `m₌₂(n) = p₃(n) + 1` for `n ≥ 9`. -/
theorem corollary_3_18 {n : ℕ} (h9 : 9 ≤ n) : numConnectedTwoMetamourRegular n = p3 n + 1 := by
  sorry

/-- **Corollary 3.18**, the table: `m₌₂(n)` for `n = 1, …, 20`. -/
theorem corollary_3_18_table :
    (List.range' 1 20).map numConnectedTwoMetamourRegular =
      [0, 0, 0, 0, 1, 11, 9, 7, 5, 6, 7, 10, 11, 14, 18, 22, 26, 34, 40, 50] := by
  sorry

end MetamourGraphs
