module

public import MetamourGraphs.OneRegular

/-!
# Unlabeled 1-metamour-regular graphs: Corollary 3.7

* Uniqueness of `K_n − µ` up to isomorphism: every `K_n − µ` with a perfect matching `µ` is a
  cocktail party graph (`SimpleGraph.nonempty_iso_cocktailParty`), and cocktail party graphs of the
  same size are isomorphic (`SimpleGraph.cocktailParty.congr`).
* Classification of connected `1`-metamour-regular graphs up to isomorphism
  (`SimpleGraph.nonempty_iso_of_connected_isMetamourRegular_one`).
* Unlabeled graphs: `SimpleGraph.UnlabeledGraphs n P` is the type of isomorphism classes of graphs
  on `n` vertices with property `P`.
* Corollary 3.7: `SimpleGraph.corollary37`, together with the table of the paper
  (`SimpleGraph.corollary37_table`).
-/

@[expose] public section

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-! ### Cocktail party graphs -/

/-- Cocktail party graphs on equinumerous index types are isomorphic. -/
def cocktailParty.congr {R R' : Type*} (e : R ≃ R') : cocktailParty R ≃g cocktailParty R' where
  toEquiv := e.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp [e.injective.ne_iff]

/-- `K_n − µ` with a perfect matching `µ` is a cocktail party graph `K_{2,…,2}`. The index type is
the set of pairs of `µ`. -/
theorem nonempty_iso_cocktailParty [Finite V] (μ : (⊤ : SimpleGraph V).Subgraph)
    (hμ : μ.IsPerfectMatching) :
    ∃ (R : Type u) (_ : Finite R), Nat.card V = 2 * Nat.card R ∧
      Nonempty ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet ≃g cocktailParty R) := by
  classical
  have hu := Subgraph.isPerfectMatching_iff.mp hμ
  let s : Setoid V :=
    { r := fun v w => v = w ∨ μ.Adj v w
      iseqv := ⟨fun _ => Or.inl rfl,
        fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
        fun h₁ h₂ => by
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · exact Or.inl rfl
          · exact Or.inr h₂
          · exact Or.inr h₁
          · exact Or.inl ((hu _).unique h₁.symm h₂)⟩ }
  let R := Quotient s
  have hmk : ∀ v w, Quotient.mk s v = Quotient.mk s w ↔ v = w ∨ μ.Adj v w :=
    fun v w => Quotient.eq (r := s)
  let f : V → R × Bool := fun v => (Quotient.mk s v, decide (v = (Quotient.mk s v).out))
  have hout : ∀ v, (Quotient.mk s v).out = v ∨ μ.Adj (Quotient.mk s v).out v := fun v =>
    (hmk _ _).mp (Quotient.out_eq _)
  have hne : ∀ {v w}, μ.Adj v w → v ≠ w := fun h => (top_adj _ _).mp (μ.adj_sub h)
  have hinj : Function.Injective f := by
    intro v w hvw
    simp only [f, Prod.mk.injEq] at hvw
    obtain ⟨h₁, h₂⟩ := hvw
    rcases (hmk v w).mp h₁ with h | h
    · exact h
    exfalso
    rw [h₁] at h₂
    rcases hout w with ho | ho
    · -- `out = w`, so `v = out = w`
      have : v = (Quotient.mk s w).out := by simpa [ho] using h₂
      exact hne h (this.trans ho)
    · have hw : w ≠ (Quotient.mk s w).out := (hne ho).symm
      have hv : v ≠ (Quotient.mk s w).out := by simpa [hw] using h₂
      have hvo : μ.Adj (Quotient.mk s w).out v := by
        rcases (hmk _ _).mp ((Quotient.out_eq _).trans h₁.symm) with h' | h'
        · exact absurd h'.symm hv
        · exact h'
      exact hne h ((hu _).unique hvo ho)
  have hsurj : Function.Surjective f := by
    rintro ⟨r, b⟩
    induction r using Quotient.inductionOn with
    | h o =>
      let o' := (Quotient.mk s o).out
      obtain ⟨p, hp, -⟩ := hu o'
      have hmo : Quotient.mk s o' = Quotient.mk s o := Quotient.out_eq _
      have hmp : Quotient.mk s p = Quotient.mk s o := ((hmk p o').mpr (Or.inr hp.symm)).trans hmo
      cases b
      · refine ⟨p, ?_⟩
        simp only [f, hmp, Prod.mk.injEq, true_and, decide_eq_false_iff_not]
        exact (hne hp).symm
      · refine ⟨o', ?_⟩
        simp only [f, hmo, Prod.mk.injEq, true_and, decide_eq_true_eq]
        rfl
  let e : V ≃ R × Bool := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨R, inferInstance, ?_, ⟨⟨e, ?_⟩⟩⟩
  · rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm]
  · intro v w
    change (cocktailParty R).Adj (f v) (f w) ↔ _
    rw [cocktailParty_adj, deleteEdges_top_adj]
    simp only [f, ne_eq, hmk, not_or]

/-- In `K_n − µ` with `n ≥ 3`, distinct non-adjacent vertices are metamours. -/
theorem deleteEdges_top_forall_isMetamour [Fintype V] (h3 : 3 ≤ Fintype.card V)
    (μ : (⊤ : SimpleGraph V).Subgraph) (hμ : μ.IsMatching) {v w : V} (hne : v ≠ w)
    (hnadj : ¬ ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet).Adj v w) :
    ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet).IsMetamour v w := by
  rw [isMetamour_deleteEdges_top_iff μ h3 hμ]
  rw [deleteEdges_top_adj] at hnadj
  by_contra h
  exact hnadj ⟨hne, h⟩

/-- In `P₄`, the end vertices `0` and `3` are distinct, non-adjacent, and not metamours. -/
theorem not_iso_pathGraph_four_of_forall_isMetamour
    (h : ∀ v w, v ≠ w → ¬ G.Adj v w → G.IsMetamour v w) : IsEmpty (G ≃g pathGraph 4) := by
  refine ⟨fun e => ?_⟩
  have h03 := h (e.symm 0) (e.symm 3) (by simp) (by rw [e.symm.map_adj_iff, pathGraph_adj]; decide)
  have : (pathGraph 4).IsMetamour 0 3 := by
    have := e.isMetamour_iff.mpr h03
    simpa using this
  rw [isMetamour_iff] at this
  simp only [pathGraph_adj] at this
  revert this
  decide

/-- **Classification of connected `1`-metamour-regular graphs up to isomorphism**
(a consequence of Theorem 3.5). Two connected `1`-metamour-regular graphs with the same number
of vertices are isomorphic if either both or none of them is `P₄`. -/
theorem nonempty_iso_of_connected_isMetamourRegular_one {W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (hG₁ : G.IsMetamourRegular 1)
    (hH₁ : H.IsMetamourRegular 1) (hcard : Nat.card V = Nat.card W)
    (hP : Nonempty (G ≃g pathGraph 4) ↔ Nonempty (H ≃g pathGraph 4)) : Nonempty (G ≃g H) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  by_cases hp : Nonempty (G ≃g pathGraph 4)
  · obtain ⟨e⟩ := hp
    obtain ⟨e'⟩ := hP.mp ⟨e⟩
    exact ⟨e.trans e'.symm⟩
  have hp' : ¬ Nonempty (H ≃g pathGraph 4) := fun h => hp (hP.mpr h)
  obtain ⟨-, -, hG' | ⟨μ, hμ, hGμ⟩⟩ := (theorem35 hG).mp hG₁
  · exact absurd hG' hp
  obtain ⟨-, -, hH' | ⟨μ', hμ', hHμ'⟩⟩ := (theorem35 hH).mp hH₁
  · exact absurd hH' hp'
  obtain ⟨R, _, hR, ⟨eR⟩⟩ := nonempty_iso_cocktailParty μ hμ
  obtain ⟨R', _, hR', ⟨eR'⟩⟩ := nonempty_iso_cocktailParty μ' hμ'
  have hRR' : Nat.card R = Nat.card R' := by omega
  have := Fintype.ofFinite R
  have := Fintype.ofFinite R'
  have eRR' : R ≃ R' := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hRR')
  subst hGμ hHμ'
  exact ⟨eR.trans ((cocktailParty.congr eRR').trans eR'.symm)⟩

/-- A cocktail party graph with at least two couples is not `P₄`. -/
theorem cocktailParty_not_iso_pathGraph_four {R : Type*} (hR : ∀ i : R, ∃ j, j ≠ i) :
    IsEmpty (cocktailParty R ≃g pathGraph 4) := by
  apply not_iso_pathGraph_four_of_forall_isMetamour
  intro v w hne hnadj
  rw [cocktailParty_isMetamour_iff hR]
  simp only [cocktailParty_adj, not_not] at hnadj
  exact ⟨hnadj, hne⟩

/-- `∀ i : Fin m, ∃ j ≠ i` for `m ≥ 2`. -/
theorem fin_exists_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  by_cases hi : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun h => by simp [← h] at hi⟩
  · exact ⟨⟨0, by omega⟩, fun h => hi (by simp [← h])⟩

/-- The cocktail party graph `K_{2,…,2}` with `m` couples, as a graph on `Fin (m + m)`. -/
noncomputable def cocktailFin (m : ℕ) : SimpleGraph (Fin (m + m)) :=
  (cocktailParty (Fin m)).map
    (Fintype.equivOfCardEq (by simp [Fintype.card_prod, mul_two])).toEmbedding

noncomputable def cocktailFinIso (m : ℕ) : cocktailParty (Fin m) ≃g cocktailFin m :=
  Iso.map _ _

theorem cocktailFin_connected {m : ℕ} (hm : 2 ≤ m) : (cocktailFin m).Connected :=
  (cocktailFinIso m).connected_iff.mp
    (@cocktailParty_connected _ ⟨⟨0, by omega⟩⟩ (fin_exists_ne hm))

theorem cocktailFin_isMetamourRegular_one {m : ℕ} (hm : 2 ≤ m) :
    (cocktailFin m).IsMetamourRegular 1 :=
  (cocktailFinIso m).isMetamourRegular_iff.mpr
    (cocktailParty_isMetamourRegular_one (fin_exists_ne hm))

theorem cocktailFin_not_iso_pathGraph_four {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (cocktailFin m ≃g pathGraph 4) :=
  ⟨fun e => (cocktailParty_not_iso_pathGraph_four (fin_exists_ne hm)).false
    ((cocktailFinIso m).trans e)⟩

/-! ### Unlabeled graphs -/

/-- Isomorphism of graphs on `Fin n` having a property `P`, as a setoid. -/
def isoSetoid (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : Setoid {G : SimpleGraph (Fin n) // P G} where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨RelIso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The *unlabeled* graphs with `n` vertices having property `P`: isomorphism classes of graphs on
`Fin n` with property `P`. -/
def UnlabeledGraphs (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : Type :=
  Quotient (isoSetoid n P)

/-- The class of a graph. -/
def UnlabeledGraphs.mk {n : ℕ} {P : SimpleGraph (Fin n) → Prop} (G : SimpleGraph (Fin n))
    (h : P G) : UnlabeledGraphs n P :=
  Quotient.mk (isoSetoid n P) ⟨G, h⟩

theorem UnlabeledGraphs.mk_eq_mk {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    {G H : SimpleGraph (Fin n)} {hG : P G} {hH : P H} :
    UnlabeledGraphs.mk G hG = UnlabeledGraphs.mk H hH ↔ Nonempty (G ≃g H) :=
  Quotient.eq (r := isoSetoid n P)

theorem UnlabeledGraphs.ind {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    {Q : UnlabeledGraphs n P → Prop} (h : ∀ G hG, Q (UnlabeledGraphs.mk G hG))
    (x : UnlabeledGraphs n P) : Q x :=
  Quotient.inductionOn x fun ⟨G, hG⟩ => h G hG

/-- `m₌₁(n)`: the number of unlabeled connected `1`-metamour-regular graphs with `n` vertices. -/
noncomputable def numConnectedOneMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ G.IsMetamourRegular 1)

/-- **Corollary 3.7.** The number `m₌₁(n)` of unlabeled connected `1`-metamour-regular graphs
with `n` vertices is `2` for `n = 4`, `1` for even `n ≥ 6`, and `0` otherwise. -/
theorem corollary37 (n : ℕ) :
    numConnectedOneMetamourRegular n =
      if n = 4 then 2 else if Even n ∧ 6 ≤ n then 1 else 0 := by
  unfold numConnectedOneMetamourRegular
  -- Every such graph has `n ≥ 4` even, by Theorem 3.5.
  have hn : ∀ G : SimpleGraph (Fin n), G.Connected → G.IsMetamourRegular 1 → 4 ≤ n ∧ Even n := by
    intro G hG h1
    have := ((theorem35 hG).mp h1)
    simpa using And.intro this.1 this.2.1
  split_ifs with h4 h6
  · -- `n = 4`: the classes of `P₄` and `C₄ = K₄ − µ`.
    subst h4
    rw [Nat.card_eq_two_iff]
    refine ⟨UnlabeledGraphs.mk (pathGraph 4) ⟨connected_pathGraph_add_one 3, prop71⟩,
      UnlabeledGraphs.mk (cocktailFin 2)
        ⟨cocktailFin_connected le_rfl, cocktailFin_isMetamourRegular_one le_rfl⟩, ?_, ?_⟩
    · rw [Ne, UnlabeledGraphs.mk_eq_mk]
      rintro ⟨e⟩
      exact (cocktailFin_not_iso_pathGraph_four le_rfl).false e.symm
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      induction x using UnlabeledGraphs.ind with
      | h G hG =>
        by_cases hp : Nonempty (G ≃g pathGraph 4)
        · exact Or.inl (UnlabeledGraphs.mk_eq_mk.mpr hp)
        · refine Or.inr (UnlabeledGraphs.mk_eq_mk.mpr ?_)
          refine nonempty_iso_of_connected_isMetamourRegular_one hG.1
            (cocktailFin_connected le_rfl) hG.2 (cocktailFin_isMetamourRegular_one le_rfl)
            (by simp) ?_
          exact ⟨fun h => absurd h hp,
            fun ⟨e⟩ => ((cocktailFin_not_iso_pathGraph_four le_rfl).false e).elim⟩
  · -- `n ≥ 6` even: exactly one class, that of `K_n − µ`.
    obtain ⟨heven, h6⟩ := h6
    obtain ⟨m, rfl⟩ := heven
    have hm : 2 ≤ m := by omega
    rw [Nat.card_eq_one_iff_unique]
    have hnP : ∀ H : SimpleGraph (Fin (m + m)), ¬ Nonempty (H ≃g pathGraph 4) := by
      rintro H ⟨e⟩
      have := Fintype.card_congr e.toEquiv
      simp at this
      omega
    refine ⟨⟨fun x y => ?_⟩, ⟨UnlabeledGraphs.mk (cocktailFin m)
      ⟨cocktailFin_connected hm, cocktailFin_isMetamourRegular_one hm⟩⟩⟩
    induction x using UnlabeledGraphs.ind with
    | h G hG =>
      induction y using UnlabeledGraphs.ind with
      | h H hH =>
        exact UnlabeledGraphs.mk_eq_mk.mpr
          (nonempty_iso_of_connected_isMetamourRegular_one hG.1 hH.1 hG.2 hH.2 rfl
            ⟨fun h => absurd h (hnP G), fun h => absurd h (hnP H)⟩)
  · -- Otherwise there is no such graph.
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun x => ?_⟩
    induction x using UnlabeledGraphs.ind with
    | h G hG =>
      obtain ⟨h4', he⟩ := hn G hG.1 hG.2
      apply h6
      refine ⟨he, ?_⟩
      obtain ⟨r, hr⟩ := he
      omega

/-- The table of Corollary 3.7. -/
theorem corollary37_table :
    (List.range' 1 10).map numConnectedOneMetamourRegular = [0, 0, 0, 2, 0, 1, 0, 1, 0, 1] := by
  simp [List.range', corollary37]
  decide

end SimpleGraph
