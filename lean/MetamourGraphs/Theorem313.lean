module

public import MetamourGraphs.Prop96
public import MetamourGraphs.Prop97
public import Mathlib.Tactic.TFAE

/-!
# Theorem 3.13 and Corollaries 3.15, 3.16, 3.17

* Theorem 3.13: `SimpleGraph.theorem313`.
* Corollary 3.15: `SimpleGraph.corollary315`.
* Corollary 3.16: `SimpleGraph.corollary316`.
* Corollary 3.17: `SimpleGraph.corollary317`.

The proof of Theorem 3.13 follows the paper: by the (corrected) Theorem 3.20 either `Gᶜ = M`,
which gives (a), or `M` is connected (Proposition 9.6) or `M` is disconnected with `Gᶜ ≠ M`
(Proposition 9.7).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Theorem 3.13.** Let `G` be a connected graph with `n` vertices. Then `G` is
`2`-metamour-regular if and only if `n ≥ 5` and one of
* (a) `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}` with `n = n₁ + ⋯ + nₜ`, `t ≥ 1`, `nᵢ ≥ 3` (formalised as: the
  complement of `G` is `2`-regular, see `IsComplTwoRegular.exists_cycle`),
* (b) `G = C_n`, or
* (c) `G` is one of the 17 exceptional graphs of Figures 3.3, 3.4 and 3.5
holds. -/
theorem theorem313 [Fintype V] (hG : G.Connected) :
    G.IsMetamourRegular 2 ↔ 5 ≤ Fintype.card V ∧
      (G.IsComplTwoRegular ∨ Nonempty (G ≃g cycleGraph (Fintype.card V)) ∨ G.IsExceptional) := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro h₂
    -- Generic case (Theorem 3.20(a) with `Gᶜ = M`, or (b′)).
    by_cases hc : Gᶜ = G.metamourGraph
    · exact ⟨five_le_card_of_compl_eq h₂ hc, Or.inl (isComplTwoRegular_of_compl_eq h₂ hc)⟩
    by_cases hM : G.metamourGraph.Connected
    · -- Theorem 3.20(a): Proposition 9.6.
      obtain ⟨h5, h | h | h | h⟩ := prop96 hG h₂ hM
      · exact ⟨h5, Or.inr (Or.inl h.2)⟩
      · exact absurd h hc
      · refine ⟨h5, Or.inr (Or.inr (Or.inl (h.mono ?_)))⟩
        intro H hH; simp only [exceptional6, List.mem_cons, List.not_mem_nil] at hH ⊢; tauto
      · refine ⟨h5, Or.inr (Or.inr (Or.inr (Or.inl (h.mono ?_))))⟩
        intro H hH; simp only [exceptional7, List.mem_cons, List.not_mem_nil] at hH ⊢; tauto
    · -- Theorem 3.20(c′): Proposition 9.7.
      obtain ⟨h6, h | h | h | h⟩ := prop97 hG h₂ hM hc
      · exact ⟨by omega, Or.inr (Or.inl h.2)⟩
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (h.mono ?_))))⟩
        intro H hH; simp only [exceptional8, List.mem_cons, List.not_mem_nil] at hH ⊢; tauto
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl (h.mono ?_))))⟩
        intro H hH; simp only [exceptional7, List.mem_cons, List.not_mem_nil] at hH ⊢; tauto
      · refine ⟨by omega, Or.inr (Or.inr (Or.inl (h.mono ?_)))⟩
        intro H hH; simp only [exceptional6, List.mem_cons, List.not_mem_nil] at hH ⊢; tauto
  · -- The graphs in (a), (b), (c) are `2`-metamour-regular: Proposition 3.19 (here
    -- `IsComplTwoRegular.isMetamourRegular_two`), cycles, and the exceptional graphs.
    rintro ⟨h5, h | he | h⟩
    · exact h.isMetamourRegular_two h5
    · obtain ⟨e⟩ := he
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 5 := ⟨_, (Nat.sub_add_cancel h5).symm⟩
      rw [hm] at e
      exact e.isMetamourRegular_iff.mp cycleGraph_isMetamourRegular_two
    · exact h.props.2.1

/-! ### Corollary 3.15 -/

/-- **Corollary 3.15.** Let `G` be a connected graph with `n ≥ 9` vertices. Then `G` is
`2`-metamour-regular if and only if `G` is either `C_n` or `C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`. -/
theorem corollary315 [Fintype V] (hG : G.Connected) (h9 : 9 ≤ Fintype.card V) :
    G.IsMetamourRegular 2 ↔
      Nonempty (G ≃g cycleGraph (Fintype.card V)) ∨ G.IsComplTwoRegular := by
  rw [theorem313 hG]
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact Or.inr h
    · exact Or.inl h
    · have := h.props.2.2.2.2
      omega
  · rintro (h | h)
    · exact ⟨by omega, Or.inr (Or.inl h)⟩
    · exact ⟨by omega, Or.inl h⟩

/-! ### Corollary 3.16 -/

theorem ncard_neighborSet_add_compl [Fintype V] (v : V) :
    (G.neighborSet v).ncard + (Gᶜ.neighborSet v).ncard + 1 = Fintype.card V := by
  have hU : G.neighborSet v ∪ Gᶜ.neighborSet v = {v}ᶜ := by
    ext w
    simp only [Set.mem_union, mem_neighborSet, compl_adj, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact (G.ne_of_adj h).symm
      · exact h.1.symm
    · intro h
      by_cases hvw : G.Adj v w
      · exact Or.inl hvw
      · exact Or.inr ⟨Ne.symm h, hvw⟩
  have hD : Disjoint (G.neighborSet v) (Gᶜ.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w h h'
    exact ((compl_adj G v w).mp h').2 h
  rw [← Set.ncard_union_eq hD, hU]
  have := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at this
  omega

section
open scoped Fin.CommRing

/-- Cycles are `2`-regular. -/
theorem cycleGraph_ncard_neighborSet {n : ℕ} (v : Fin (n + 3)) :
    ((cycleGraph (n + 3)).neighborSet v).ncard = 2 := by
  have hN := cycleGraph_neighborSet (n := n + 1) (v := v)
  rw [hN, Set.ncard_pair]
  intro h
  have : (2 : Fin (n + 3)) = 0 := by linear_combination -h
  exact fin_ofNat_ne_zero 2 (by decide) (by omega) this

end

/-- A set closed under adjacency containing a vertex of a connected graph contains all
vertices. -/
theorem mem_of_closed (hG : G.Connected) {T : Set V} (hT : ∀ x y, G.Adj x y → x ∈ T → y ∈ T)
    {v : V} (hv : v ∈ T) (w : V) : w ∈ T :=
  Reachable.propagate (S := (· ∈ T)) hT (hG.preconnected v w) hv

/-- A connected `2`-regular graph with `n ≥ 5` vertices is `2`-metamour-regular. -/
theorem isMetamourRegular_two_of_regular_two [Fintype V] (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) (h : ∀ v, (G.neighborSet v).ncard = 2) :
    G.IsMetamourRegular 2 := by
  classical
  have hcard : ∀ T : Finset V, (∀ x y, G.Adj x y → x ∈ T → y ∈ T) → T.Nonempty →
      Fintype.card V ≤ T.card := by
    intro T hT ⟨v, hv⟩
    rw [← Finset.card_univ]
    refine Finset.card_le_card fun w _ => ?_
    exact mem_of_closed hG (T := (T : Set V)) hT hv w
  intro v
  obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp (h v)
  have hva : G.Adj v a := by rw [← mem_neighborSet, hN]; simp
  have hvb : G.Adj v b := by rw [← mem_neighborSet, hN]; simp
  obtain ⟨a', ha'⟩ := exists_eq_pair_of_mem (h a) (show v ∈ G.neighborSet a from hva.symm)
  obtain ⟨b', hb'⟩ := exists_eq_pair_of_mem (h b) (show v ∈ G.neighborSet b from hvb.symm)
  have hNv : ∀ y, G.Adj v y ↔ y = a ∨ y = b := fun y => by
    rw [← mem_neighborSet, hN]; simp
  have hNa : ∀ y, G.Adj a y ↔ y = v ∨ y = a' := fun y => by
    rw [← mem_neighborSet, ha']; simp
  have hNb : ∀ y, G.Adj b y ↔ y = v ∨ y = b' := fun y => by
    rw [← mem_neighborSet, hb']; simp
  have haa' : G.Adj a a' := (hNa a').mpr (Or.inr rfl)
  have hbb' : G.Adj b b' := (hNb b').mpr (Or.inr rfl)
  have hva' : v ≠ a' := by
    intro h'
    have := h a
    rw [ha', ← h', Set.pair_eq_singleton, Set.ncard_singleton] at this
    omega
  have hvb' : v ≠ b' := by
    intro h'
    have := h b
    rw [hb', ← h', Set.pair_eq_singleton, Set.ncard_singleton] at this
    omega
  -- `a' ≠ b`: otherwise `{v, a, b}` is a connected component, i.e. `n = 3`.
  have ha'b : a' ≠ b := by
    intro he
    have hba : G.Adj b a := by rw [← he]; exact haa'.symm
    have hb'a : b' = a := by
      have : a ∈ G.neighborSet b := hba
      rw [hb'] at this
      rcases this with h'' | h''
      · exact absurd h''.symm (G.ne_of_adj hva)
      · exact h''.symm
    have : Fintype.card V ≤ ({v, a, b} : Finset V).card := by
      refine hcard _ ?_ ⟨v, by simp⟩
      intro x y hxy hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx <;> rw [hx] at hxy
      · exact Or.inr ((hNv y).mp hxy)
      · rcases (hNa y).mp hxy with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (h'.trans he))
      · rcases (hNb y).mp hxy with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (h'.trans hb'a))
    have := this.trans Finset.card_le_three
    omega
  have hb'a : b' ≠ a := by
    intro he
    have hab' : G.Adj a b := by rw [← he]; exact hbb'.symm
    have ha'b : a' = b := by
      have : b ∈ G.neighborSet a := hab'
      rw [ha'] at this
      rcases this with h'' | h''
      · exact absurd h''.symm (G.ne_of_adj hvb)
      · exact h''.symm
    have : Fintype.card V ≤ ({v, a, b} : Finset V).card := by
      refine hcard _ ?_ ⟨v, by simp⟩
      intro x y hxy hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx <;> rw [hx] at hxy
      · exact Or.inr ((hNv y).mp hxy)
      · rcases (hNa y).mp hxy with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (h'.trans ha'b))
      · rcases (hNb y).mp hxy with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl (h'.trans he))
    have := this.trans Finset.card_le_three
    omega
  -- `a' ≠ b'`: otherwise `{v, a, b, a'}` is a connected component, i.e. `n = 4`.
  have ha'b' : a' ≠ b' := by
    intro he
    have hNa' : ∀ y, G.Adj a' y → y = a ∨ y = b := by
      intro y hy
      have hs : G.neighborSet a' = {a, b} := by
        have h1 : a ∈ G.neighborSet a' := haa'.symm
        have h2 : b ∈ G.neighborSet a' := by rw [he]; exact hbb'.symm
        obtain ⟨c, hc⟩ := exists_eq_pair_of_mem (h a') h1
        rw [hc] at h2 ⊢
        rcases h2 with h2 | h2
        · exact absurd h2 (Ne.symm hab)
        · simp only [Set.mem_singleton_iff] at h2; rw [h2]
      have : y ∈ G.neighborSet a' := hy
      rw [hs] at this
      simpa using this
    have : Fintype.card V ≤ ({v, a, b, a'} : Finset V).card := by
      refine hcard _ ?_ ⟨v, by simp⟩
      intro x y hxy hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx | hx <;> rw [hx] at hxy
      · rcases (hNv y).mp hxy with h' | h' <;> simp [h']
      · rcases (hNa y).mp hxy with h' | h' <;> simp [h']
      · rcases (hNb y).mp hxy with h' | h' <;> simp [h', he]
      · rcases hNa' y hxy with h' | h' <;> simp [h']
    have := this.trans Finset.card_le_four
    omega
  -- The metamours of `v` are exactly `a'` and `b'`.
  have hmet : {w | G.IsMetamour v w} = {a', b'} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isMetamour_iff]
    constructor
    · rintro ⟨hne, -, u, hvu, huw⟩
      rcases (hNv u).mp hvu with rfl | rfl
      · rcases (hNa w).mp huw with h' | h'
        · exact absurd h'.symm hne
        · exact Or.inl h'
      · rcases (hNb w).mp huw with h' | h'
        · exact absurd h'.symm hne
        · exact Or.inr h'
    · rintro (rfl | rfl)
      · refine ⟨hva', fun h' => ?_, a, hva, haa'⟩
        rcases (hNv _).mp h' with h'' | h''
        · exact G.irrefl (h'' ▸ haa')
        · exact ha'b h''
      · refine ⟨hvb', fun h' => ?_, b, hvb, hbb'⟩
        rcases (hNv _).mp h' with h'' | h''
        · exact hb'a h''
        · exact G.irrefl (h'' ▸ hbb')
  rw [metamourDegree, hmet, Set.ncard_pair ha'b']

/-- **Corollary 3.16.** Let `G` be a connected graph with `n ≥ 9` vertices. Then `G` is
`2`-metamour-regular if and only if `G` is either `2`-regular or `(n − 3)`-regular. -/
theorem corollary316 [Fintype V] (hG : G.Connected) (h9 : 9 ≤ Fintype.card V) :
    G.IsMetamourRegular 2 ↔ (∀ v, (G.neighborSet v).ncard = 2) ∨
      (∀ v, (G.neighborSet v).ncard = Fintype.card V - 3) := by
  have hcompl : G.IsComplTwoRegular ↔ ∀ v, (G.neighborSet v).ncard = Fintype.card V - 3 := by
    refine forall_congr' fun v => ?_
    have := ncard_neighborSet_add_compl (G := G) v
    omega
  rw [corollary315 hG h9, hcompl]
  constructor
  · rintro (he | h)
    · obtain ⟨e⟩ := he
      left
      intro v
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [hm] at e
      rw [← e.ncard_neighborSet v]
      exact cycleGraph_ncard_neighborSet _
    · exact Or.inr h
  · rintro (h | h)
    · rw [← hcompl] at *
      have h2 := isMetamourRegular_two_of_regular_two hG (by omega) h
      rcases (corollary315 hG h9).mp h2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · exact Or.inr h

/-! ### Corollary 3.17 -/

theorem cycleGraph_five_compl_eq : (cycleGraph 5)ᶜ = (cycleGraph 5).metamourGraph := by
  ext v w
  rw [compl_adj, metamourGraph_adj, cycleGraph_isMetamour_iff (n := 0)]
  revert v w
  decide

/-- **Corollary 3.17.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices. Then
the following statements are equivalent:
* (a) The metamour graph of `G` is a proper subgraph of `Gᶜ`.
* (b) Either `G = C_n` and `n ≥ 6` (Theorem 3.13(b)), or `G` is one of the graphs in
  Theorem 3.13(c).
* (c) The graph `G` has diameter larger than `2`. -/
theorem corollary317 [Fintype V] (hG : G.Connected) (h₂ : G.IsMetamourRegular 2) :
    [G.metamourGraph < Gᶜ,
      (6 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨ G.IsExceptional,
      2 < G.ediam].TFAE := by
  have ha : G.metamourGraph < Gᶜ ↔ Gᶜ ≠ G.metamourGraph := by
    rw [lt_iff_le_and_ne]
    exact ⟨fun h => Ne.symm h.2, fun h => ⟨G.metamourGraph_le_compl, Ne.symm h⟩⟩
  have hc : 2 < G.ediam ↔ Gᶜ ≠ G.metamourGraph := by
    rw [Ne, prop26, not_le]
  have hb : ((6 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
      G.IsExceptional) ↔ Gᶜ ≠ G.metamourGraph := by
    constructor
    · rintro (⟨h6, he⟩ | h)
      · obtain ⟨e⟩ := he
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 6 := ⟨_, (Nat.sub_add_cancel h6).symm⟩
        rw [hm] at e
        exact fun h => cycleGraph_compl_ne_metamourGraph (e.compl_eq_metamourGraph_iff.mpr h)
      · exact h.props.2.2.1
    · intro hne
      obtain ⟨h5, h | he | h⟩ := (theorem313 hG).mp h₂
      · exact absurd (h.compl_eq_metamourGraph h5) hne
      · obtain ⟨e⟩ := he
        left
        refine ⟨?_, ⟨e⟩⟩
        by_contra h6
        have h5' : Fintype.card V = 5 := by omega
        rw [h5'] at e
        exact hne (e.compl_eq_metamourGraph_iff.mp cycleGraph_five_compl_eq)
      · exact Or.inr h
  tfae_have 1 ↔ 2 := ha.trans hb.symm
  tfae_have 1 ↔ 3 := ha.trans hc.symm
  tfae_finish

end SimpleGraph
