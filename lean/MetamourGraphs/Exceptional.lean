module

public import MetamourGraphs.TwoRegular

/-!
# The exceptional 2-metamour-regular graphs of Theorem 3.13(c)

The 17 graphs `H₆ᵃ, H₆ᵇ, H₆ᶜ, H₃,₃ᵃ, …, H₃,₃ᵉ` (order 6, Figure 3.3), `H₇ᵃ, H₇ᵇ, H₄,₃ᵃ, …, H₄,₃ᵈ`
(order 7, Figure 3.4) and `H₄,₄ᵃ, H₄,₄ᵇ, H₄,₄ᶜ` (order 8, Figure 3.5), given by edge lists.

The vertex numbering differs from the drawings in the paper (vertices are numbered in
breadth-first order). The graphs were identified with the drawings by their number of edges and
degree sequences, which distinguish all of them except `H₆ᵇ` and `H₃,₃ᶜ` (both with degree
sequence `3,3,3,2,2,1`); of these two, `H₃,₃ᶜ` is bipartite and `H₆ᵇ` contains a triangle. For each graph we verify (by `decide`, i.e. by
evaluation in the kernel) that it is connected, `2`-metamour-regular, and that its complement is
not its metamour graph (diameter `≥ 3`).
-/

@[expose] public section

namespace SimpleGraph


/-- The graph `H₆ᵃ` of Figure 3.3. -/
abbrev H6a : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5)]

/-- The graph `H₆ᵇ` of Figure 3.3. -/
abbrev H6b : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (4, 5)]

/-- The graph `H₆ᶜ` of Figure 3.3. -/
abbrev H6c : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (4, 5)]

/-- The graph `H₃,₃ᵃ` of Figure 3.3. -/
abbrev H33a : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)]

/-- The graph `H₃,₃ᵇ` of Figure 3.3. -/
abbrev H33b : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 5), (3, 4)]

/-- The graph `H₃,₃ᶜ` of Figure 3.3. -/
abbrev H33c : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 4)]

/-- The graph `H₃,₃ᵈ` of Figure 3.3. -/
abbrev H33d : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4)]

/-- The graph `H₃,₃ᵉ` of Figure 3.3. -/
abbrev H33e : SimpleGraph (Fin 6) :=
  ofEdges 6 [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]

/-- The graph `H₇ᵃ` of Figure 3.4. -/
abbrev H7a : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 5), (4, 5), (4, 6)]

/-- The graph `H₇ᵇ` of Figure 3.4. -/
abbrev H7b : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 5), (2, 6), (3, 5), (5, 6)]

/-- The graph `H₄,₃ᵃ` of Figure 3.4. -/
abbrev H43a : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6), (5, 6)]

/-- The graph `H₄,₃ᵇ` of Figure 3.4. -/
abbrev H43b : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (5, 6)]

/-- The graph `H₄,₃ᶜ` of Figure 3.4. -/
abbrev H43c : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (4, 6), (5, 6)]

/-- The graph `H₄,₃ᵈ` of Figure 3.4. -/
abbrev H43d : SimpleGraph (Fin 7) :=
  ofEdges 7 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (4, 6)]

/-- The graph `H₄,₄ᵃ` of Figure 3.5. -/
abbrev H44a : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 6), (3, 7), (4, 6), (4, 7), (6, 7)]

/-- The graph `H₄,₄ᵇ` of Figure 3.5. -/
abbrev H44b : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (2, 6), (3, 5), (3, 6), (5, 6), (5, 7), (6, 7)]

/-- The graph `H₄,₄ᶜ` of Figure 3.5. -/
abbrev H44c : SimpleGraph (Fin 8) :=
  ofEdges 8 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (4, 5), (4, 6), (5, 6), (6, 7)]

theorem H6a_props : H6a.Connected ∧ H6a.IsMetamourRegular 2 ∧
    H6aᶜ ≠ H6a.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H6a.Adj v w ∧
      ¬ ∃ u, H6a.Adj v u ∧ H6a.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H6b_props : H6b.Connected ∧ H6b.IsMetamourRegular 2 ∧
    H6bᶜ ≠ H6b.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H6b.Adj v w ∧
      ¬ ∃ u, H6b.Adj v u ∧ H6b.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H6c_props : H6c.Connected ∧ H6c.IsMetamourRegular 2 ∧
    H6cᶜ ≠ H6c.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H6c.Adj v w ∧
      ¬ ∃ u, H6c.Adj v u ∧ H6c.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H33a_props : H33a.Connected ∧ H33a.IsMetamourRegular 2 ∧
    H33aᶜ ≠ H33a.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H33a.Adj v w ∧
      ¬ ∃ u, H33a.Adj v u ∧ H33a.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H33b_props : H33b.Connected ∧ H33b.IsMetamourRegular 2 ∧
    H33bᶜ ≠ H33b.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H33b.Adj v w ∧
      ¬ ∃ u, H33b.Adj v u ∧ H33b.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H33c_props : H33c.Connected ∧ H33c.IsMetamourRegular 2 ∧
    H33cᶜ ≠ H33c.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H33c.Adj v w ∧
      ¬ ∃ u, H33c.Adj v u ∧ H33c.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H33d_props : H33d.Connected ∧ H33d.IsMetamourRegular 2 ∧
    H33dᶜ ≠ H33d.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H33d.Adj v w ∧
      ¬ ∃ u, H33d.Adj v u ∧ H33d.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H33e_props : H33e.Connected ∧ H33e.IsMetamourRegular 2 ∧
    H33eᶜ ≠ H33e.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 6, v ≠ w ∧ ¬ H33e.Adj v w ∧
      ¬ ∃ u, H33e.Adj v u ∧ H33e.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H7a_props : H7a.Connected ∧ H7a.IsMetamourRegular 2 ∧
    H7aᶜ ≠ H7a.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 7, v ≠ w ∧ ¬ H7a.Adj v w ∧
      ¬ ∃ u, H7a.Adj v u ∧ H7a.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H7b_props : H7b.Connected ∧ H7b.IsMetamourRegular 2 ∧
    H7bᶜ ≠ H7b.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 7, v ≠ w ∧ ¬ H7b.Adj v w ∧
      ¬ ∃ u, H7b.Adj v u ∧ H7b.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H43a_props : H43a.Connected ∧ H43a.IsMetamourRegular 2 ∧
    H43aᶜ ≠ H43a.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 7, v ≠ w ∧ ¬ H43a.Adj v w ∧
      ¬ ∃ u, H43a.Adj v u ∧ H43a.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H43b_props : H43b.Connected ∧ H43b.IsMetamourRegular 2 ∧
    H43bᶜ ≠ H43b.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 7, v ≠ w ∧ ¬ H43b.Adj v w ∧
      ¬ ∃ u, H43b.Adj v u ∧ H43b.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H43c_props : H43c.Connected ∧ H43c.IsMetamourRegular 2 ∧
    H43cᶜ ≠ H43c.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 7, v ≠ w ∧ ¬ H43c.Adj v w ∧
      ¬ ∃ u, H43c.Adj v u ∧ H43c.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H43d_props : H43d.Connected ∧ H43d.IsMetamourRegular 2 ∧
    H43dᶜ ≠ H43d.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 7, v ≠ w ∧ ¬ H43d.Adj v w ∧
      ¬ ∃ u, H43d.Adj v u ∧ H43d.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H44a_props : H44a.Connected ∧ H44a.IsMetamourRegular 2 ∧
    H44aᶜ ≠ H44a.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 8, v ≠ w ∧ ¬ H44a.Adj v w ∧
      ¬ ∃ u, H44a.Adj v u ∧ H44a.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H44b_props : H44b.Connected ∧ H44b.IsMetamourRegular 2 ∧
    H44bᶜ ≠ H44b.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 8, v ≠ w ∧ ¬ H44b.Adj v w ∧
      ¬ ∃ u, H44b.Adj v u ∧ H44b.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

theorem H44c_props : H44c.Connected ∧ H44c.IsMetamourRegular 2 ∧
    H44cᶜ ≠ H44c.metamourGraph := by
  refine ⟨connected_of_forall_exists_adj_lt (by decide), isMetamourRegular_iff_card.mpr (by decide), ?_⟩
  obtain ⟨v, w, h₁, h₂, h₃⟩ : ∃ v w : Fin 8, v ≠ w ∧ ¬ H44c.Adj v w ∧
      ¬ ∃ u, H44c.Adj v u ∧ H44c.Adj u w := by decide
  exact compl_ne_metamourGraph_of h₁ h₂ h₃

/-- The exceptional graphs of order 6. -/
def exceptional6 : List (SimpleGraph (Fin 6)) := [H6a, H6b, H6c, H33a, H33b, H33c, H33d, H33e]

/-- The exceptional graphs of order 7. -/
def exceptional7 : List (SimpleGraph (Fin 7)) := [H7a, H7b, H43a, H43b, H43c, H43d]

/-- The exceptional graphs of order 8. -/
def exceptional8 : List (SimpleGraph (Fin 8)) := [H44a, H44b, H44c]

theorem exceptional6_props : ∀ H ∈ exceptional6,
    H.Connected ∧ H.IsMetamourRegular 2 ∧ Hᶜ ≠ H.metamourGraph := by
  intro H hH
  simp only [exceptional6, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H6a_props
  · exact H6b_props
  · exact H6c_props
  · exact H33a_props
  · exact H33b_props
  · exact H33c_props
  · exact H33d_props
  · exact H33e_props

theorem exceptional7_props : ∀ H ∈ exceptional7,
    H.Connected ∧ H.IsMetamourRegular 2 ∧ Hᶜ ≠ H.metamourGraph := by
  intro H hH
  simp only [exceptional7, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
  · exact H7a_props
  · exact H7b_props
  · exact H43a_props
  · exact H43b_props
  · exact H43c_props
  · exact H43d_props

theorem exceptional8_props : ∀ H ∈ exceptional8,
    H.Connected ∧ H.IsMetamourRegular 2 ∧ Hᶜ ≠ H.metamourGraph := by
  intro H hH
  simp only [exceptional8, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl
  · exact H44a_props
  · exact H44b_props
  · exact H44c_props

variable {V : Type*}

/-- `G` is isomorphic to one of the graphs in the list `L`. -/
def IsOneOf {n : ℕ} (G : SimpleGraph V) (L : List (SimpleGraph (Fin n))) : Prop :=
  ∃ H ∈ L, Nonempty (G ≃g H)

/-- `G` is one of the 17 exceptional graphs of Theorem 3.13(c). -/
def IsExceptional (G : SimpleGraph V) : Prop :=
  G.IsOneOf exceptional6 ∨ G.IsOneOf exceptional7 ∨ G.IsOneOf exceptional8

theorem IsOneOf.mono {n : ℕ} {G : SimpleGraph V} {L L' : List (SimpleGraph (Fin n))}
    (hL : ∀ H ∈ L, H ∈ L') (h : G.IsOneOf L) : G.IsOneOf L' := by
  obtain ⟨H, hH, e⟩ := h
  exact ⟨H, hL H hH, e⟩

/-- Properties shared by all exceptional graphs. -/
theorem IsExceptional.props [Fintype V] {G : SimpleGraph V} (h : G.IsExceptional) :
    G.Connected ∧ G.IsMetamourRegular 2 ∧ Gᶜ ≠ G.metamourGraph ∧
      6 ≤ Fintype.card V ∧ Fintype.card V ≤ 8 := by
  have key : ∀ {n : ℕ} (L : List (SimpleGraph (Fin n))),
      (∀ H ∈ L, H.Connected ∧ H.IsMetamourRegular 2 ∧ Hᶜ ≠ H.metamourGraph) →
      G.IsOneOf L → G.Connected ∧ G.IsMetamourRegular 2 ∧ Gᶜ ≠ G.metamourGraph ∧
        Fintype.card V = n := by
    rintro n L hL ⟨H, hH, ⟨e⟩⟩
    obtain ⟨h₁, h₂, h₃⟩ := hL H hH
    refine ⟨e.connected_iff.mpr h₁, e.isMetamourRegular_iff.mp h₂,
      fun h => h₃ (e.compl_eq_metamourGraph_iff.mpr h), ?_⟩
    simpa using Fintype.card_congr e.toEquiv
  rcases h with h | h | h
  · obtain ⟨a, b, c, d⟩ := key _ exceptional6_props h; exact ⟨a, b, c, by omega, by omega⟩
  · obtain ⟨a, b, c, d⟩ := key _ exceptional7_props h; exact ⟨a, b, c, by omega, by omega⟩
  · obtain ⟨a, b, c, d⟩ := key _ exceptional8_props h; exact ⟨a, b, c, by omega, by omega⟩

end SimpleGraph
