module

public import MetamourGraphs.OneRegular

/-!
# Graphs with maximum metamour-degree 1: Theorem 3.9

The paper states Theorem 3.9 for graphs with "maximum metamour-degree 1", but includes `K₁`, `K₂`
and `K_n = K_n − ∅` (maximum metamour-degree `0`); the proof and Corollary 3.10 speak of graphs in
which every vertex has *at most one* metamour. We formalise this latter (intended) version.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Three pairwise distinct vertices force at least three vertices. -/
theorem three_le_card_of_ne [Fintype V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ Fintype.card V := by
  classical
  have := Finset.card_le_univ ({a, b, c} : Finset V)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this
  exact this

/-- In a graph with at most two vertices there are no metamours. -/
theorem not_isMetamour_of_card_le_two [Fintype V] (h : Fintype.card V ≤ 2) (v w : V) :
    ¬ G.IsMetamour v w := by
  intro hm
  obtain ⟨hne, -, u, hvu, huw⟩ := isMetamour_iff.mp hm
  have := three_le_card_of_ne hne (G.ne_of_adj hvu) (G.ne_of_adj huw).symm
  omega

/-- **Theorem 3.9.** Let `G` be a connected graph with `n` vertices. Then every vertex of `G` has
at most one metamour if and only if either
* (a) `G ∈ {K₁, K₂, P₄}`, or
* (b) `n ≥ 3` and `G = K_n − µ` for some matching `µ` of `K_n`. -/
theorem theorem39 [Fintype V] (hG : G.Connected) :
    (∀ v, G.metamourDegree v ≤ 1) ↔
      ((Fintype.card V ≤ 2 ∧ G = ⊤) ∨ Nonempty (G ≃g pathGraph 4)) ∨
      (3 ≤ Fintype.card V ∧ ∃ μ : (⊤ : SimpleGraph V).Subgraph, μ.IsMatching ∧
        G = (⊤ : SimpleGraph V).deleteEdges μ.edgeSet) := by
  constructor
  swap
  · -- In `K₁` and `K₂` there are no metamours; `P₄` and `K_n − µ` are covered by
    -- Propositions 7.1 and 7.2.
    rintro ((⟨h2, -⟩ | he) | ⟨h3, μ, hμ, rfl⟩) v
    · have : G.metamourDegree v = 0 :=
        metamourDegree_eq_zero_iff.mpr (not_isMetamour_of_card_le_two h2 v)
      omega
    · obtain ⟨e⟩ := he
      rw [← e.metamourDegree_eq v, prop71]
    · exact prop72 μ h3 hμ v
  intro h
  by_cases h0 : ∃ v, ∀ w, ¬ G.IsMetamour v w
  · -- A vertex `v` without metamour is adjacent to all other vertices (Lemma 6.1); so two
    -- non-metamours always have the common neighbour `v` and are adjacent, i.e. `G = K_n − µ`
    -- with `µ` the matching of metamours (Proposition 3.4).
    obtain ⟨v, hv⟩ := h0
    have hadj : ∀ w, w ≠ v → G.Adj v w := fun w hw => adj_of_forall_not_isMetamour hG hv hw
    have hGμ : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ¬ G.IsMetamour x y := by
      intro x y
      constructor
      · intro hxy
        exact ⟨G.ne_of_adj hxy, fun hm => hm.not_adj hxy⟩
      · rintro ⟨hxy, hm⟩
        by_cases hx : x = v
        · subst hx; exact hadj y (Ne.symm hxy)
        by_cases hy : y = v
        · subst hy; exact (hadj x hxy).symm
        by_contra hn
        exact hm (isMetamour_iff.mpr ⟨hxy, hn, v, (hadj x hx).symm, hadj y hy⟩)
    by_cases h3 : 3 ≤ Fintype.card V
    · refine Or.inr ⟨h3, G.metamourSubgraph, prop34a h, ?_⟩
      ext x y
      rw [deleteEdges_top_adj, hGμ]
      rfl
    · refine Or.inl (Or.inl ⟨by omega, ?_⟩)
      ext x y
      rw [hGμ, top_adj]
      exact ⟨fun h' => h'.1, fun hxy => ⟨hxy, not_isMetamour_of_card_le_two (by omega) x y⟩⟩
  · -- Otherwise every vertex has exactly one metamour, and Theorem 3.5 applies.
    push Not at h0
    have h1 : G.IsMetamourRegular 1 := by
      intro v
      have hne : G.metamourDegree v ≠ 0 := by
        rw [Ne, metamourDegree_eq_zero_iff]
        push Not
        exact h0 v
      have := h v
      omega
    obtain ⟨h4, -, hP | ⟨μ, hμ, hGμ⟩⟩ := (theorem35 hG).mp h1
    · exact Or.inl (Or.inr hP)
    · exact Or.inr ⟨by omega, μ, hμ.1, hGμ⟩

end SimpleGraph
