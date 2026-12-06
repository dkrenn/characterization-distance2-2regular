module

public import MetamourGraphs.Lemmas9
public import MetamourGraphs.Prop96Local

/-!
# Lemmas 9.1–9.5: direct proofs following the paper

`MetamourGraphs.Lemmas9` derives Lemmas 9.1–9.5 from Proposition 9.6. Here they are proved directly,
following the proofs in the paper claim by claim, without Proposition 9.6. This file contains the
common tools and Lemmas 9.3, 9.4 and 9.5; Lemma 9.2 is in `MetamourGraphs.Lemma92Direct` and Lemma 9.1
in `MetamourGraphs.Lemma91Direct`.

Tools (for a `2`-metamour-regular graph `G` with connected metamour graph):

* `L9.meta_eq_or`: a third metamour of `v` equals one of two known distinct metamours;
* `L9.false_of_mcycle`: a set of vertices in which every vertex has two distinct metamours is
  everything, so "a cycle in the metamour graph that does not contain all vertices" is impossible
  (`L9.mcycle3`, `L9.mcycle4`, `L9.mcycle5`);
* `L9.meta_of_deg`: a vertex of degree `n − 3` is a metamour of every vertex it is not adjacent to.
-/

@[expose] public section

namespace SimpleGraph

namespace L9

open scoped Fin.CommRing

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Building a metamour pair. -/
theorem mk_meta {v w u : V} (hne : v ≠ w) (hn : ¬ G.Adj v w) (h₁ : G.Adj v u) (h₂ : G.Adj u w) :
    G.IsMetamour v w :=
  isMetamour_iff.mpr ⟨hne, hn, u, h₁, h₂⟩

/-! ### Sets with two elements -/

theorem mem_pair_of_ncard_two {S : Set V} (hS : S.ncard = 2) {a b x : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hx : x ∈ S) : x = a ∨ x = b := by
  by_contra h
  push Not at h
  have hsub : ({a, b, x} : Set V) ⊆ S := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, x} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, Ne.symm h.1]), Set.ncard_pair (Ne.symm h.2)]
  have := Set.ncard_le_ncard hsub (Set.toFinite S)
  omega

/-! ### Metamour counting -/

variable (h₂ : G.IsMetamourRegular 2)
include h₂

/-- A metamour of `v` is one of two known distinct metamours of `v`. -/
theorem meta_eq_or {v a b c : V} (ha : G.IsMetamour v a) (hb : G.IsMetamour v b) (hab : a ≠ b)
    (hc : G.IsMetamour v c) : c = a ∨ c = b :=
  mem_pair_of_ncard_two (S := {w | G.IsMetamour v w}) (h₂ v) ha hb hab hc

/-- Three distinct metamours are impossible. -/
theorem three_meta {v a b c : V} (ha : G.IsMetamour v a) (hb : G.IsMetamour v b)
    (hc : G.IsMetamour v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases meta_eq_or h₂ ha hb hab hc with h | h
  · exact hac h.symm
  · exact hbc h.symm

omit [Fintype V] in
/-- Two distinct metamours exist. -/
theorem exists_two_meta (v : V) : ∃ a b, a ≠ b ∧ G.IsMetamour v a ∧ G.IsMetamour v b := by
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp (h₂ v)
  have ha : a ∈ ({a, b} : Set V) := by simp
  have hb : b ∈ ({a, b} : Set V) := by simp
  rw [← hs] at ha hb
  exact ⟨a, b, hab, ha, hb⟩

/-- **Cycles in the metamour graph.** If every vertex of `S` has two distinct metamours in `S`,
then `S` contains every vertex (the metamour graph is connected and `2`-regular). -/
theorem mem_of_mcycle (hM : G.metamourGraph.Connected) {S : Set V}
    (hS : ∀ x ∈ S, ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ G.IsMetamour x a ∧ G.IsMetamour x b)
    {x : V} (hx : x ∈ S) (y : V) : y ∈ S := by
  have hcl : ∀ u w, G.metamourGraph.Adj u w → u ∈ S → w ∈ S := by
    intro u w huw hu
    obtain ⟨a, b, hab, ha, hb, hua, hub⟩ := hS u hu
    rcases meta_eq_or h₂ hua hub hab huw with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨p⟩ := hM.preconnected x y
  exact Walk.propagate (S := (· ∈ S)) hcl p hx

/-- A `3`-cycle `a, b, c` in the metamour graph contains every vertex. -/
theorem mcycle3 (hM : G.metamourGraph.Connected) {a b c : V} (hab : G.IsMetamour a b)
    (hbc : G.IsMetamour b c) (hca : G.IsMetamour c a) (z : V) : z = a ∨ z = b ∨ z = c := by
  have hne1 := hab.ne; have hne2 := hbc.ne; have hne3 := hca.ne
  have := mem_of_mcycle h₂ hM (S := {a, b, c}) (x := a) ?_ (by simp) z
  · simpa using this
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨b, c, fun h => hne2 h, by simp, by simp, hab, hca.symm⟩
  · exact ⟨a, c, fun h => hne3 h.symm, by simp, by simp, hab.symm, hbc⟩
  · exact ⟨a, b, hne1, by simp, by simp, hca, hbc.symm⟩

/-- A `4`-cycle `a, b, c, d` in the metamour graph contains every vertex. -/
theorem mcycle4 (hM : G.metamourGraph.Connected) {a b c d : V} (hab : G.IsMetamour a b)
    (hbc : G.IsMetamour b c) (hcd : G.IsMetamour c d) (hda : G.IsMetamour d a) (hac : a ≠ c)
    (hbd : b ≠ d) (z : V) : z = a ∨ z = b ∨ z = c ∨ z = d := by
  have := mem_of_mcycle h₂ hM (S := {a, b, c, d}) (x := a) ?_ (by simp) z
  · simpa using this
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨b, d, hbd, by simp, by simp, hab, hda.symm⟩
  · exact ⟨a, c, hac, by simp, by simp, hab.symm, hbc⟩
  · exact ⟨b, d, hbd, by simp, by simp, hbc.symm, hcd⟩
  · exact ⟨a, c, hac, by simp, by simp, hda, hcd.symm⟩

/-- A `5`-cycle `a, b, c, d, e` in the metamour graph contains every vertex. -/
theorem mcycle5 (hM : G.metamourGraph.Connected) {a b c d e : V} (hab : G.IsMetamour a b)
    (hbc : G.IsMetamour b c) (hcd : G.IsMetamour c d) (hde : G.IsMetamour d e)
    (hea : G.IsMetamour e a) (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) (hda : d ≠ a)
    (heb : e ≠ b) (z : V) : z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
  have := mem_of_mcycle h₂ hM (S := {a, b, c, d, e}) (x := a) ?_ (by simp) z
  · simpa using this
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨b, e, heb.symm, by simp, by simp, hab, hea.symm⟩
  · exact ⟨a, c, hac, by simp, by simp, hab.symm, hbc⟩
  · exact ⟨b, d, hbd, by simp, by simp, hbc.symm, hcd⟩
  · exact ⟨c, e, hce, by simp, by simp, hcd.symm, hde⟩
  · exact ⟨d, a, hda, by simp, by simp, hde.symm, hea⟩

/-- **Degree `n − 3`.** A vertex of degree `n − 3` is a metamour of every other vertex it is not
adjacent to (its two non-neighbours are its two metamours). -/
theorem meta_of_deg {v : V} (hd : (G.neighborSet v).ncard + 3 = Fintype.card V) {w : V}
    (hwv : w ≠ v) (hn : ¬ G.Adj v w) : G.IsMetamour v w := by
  have hc := ncard_neighborSet_add_compl (G := G) v
  have h2 : (Gᶜ.neighborSet v).ncard = 2 := by omega
  have hsub : {w | G.IsMetamour v w} ⊆ Gᶜ.neighborSet v := fun x hx =>
    (compl_adj G v x).mpr ⟨hx.ne, hx.not_adj⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [h2]; exact (h₂ v).ge) (Set.toFinite _)
  have : w ∈ Gᶜ.neighborSet v := (compl_adj G v w).mpr ⟨Ne.symm hwv, hn⟩
  rw [← heq] at this
  exact this

end L9

/-! ### Lemma 9.3 -/

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Lemma 9.3** (direct proof as in the paper). A vertex of degree `n − 3` is adjacent to all
but its two metamours, so `G` is the complement of its metamour graph `C_n`. -/
theorem lemma93_direct (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (_hC : G.ContainsCycle (Fintype.card V))
    (hd : ∀ v, (G.neighborSet v).ncard = Fintype.card V - 3) :
    Gᶜ = G.metamourGraph ∧ Nonempty (G ≃g (cycleGraph (Fintype.card V))ᶜ) := by
  have h : Gᶜ = G.metamourGraph := ((prop213 h₂).out 1 4).mpr fun v => by rw [hd v]; omega
  obtain ⟨e⟩ := hMC
  refine ⟨h, ⟨?_⟩⟩
  have hG' : G = G.metamourGraphᶜ := by rw [← h, compl_compl]
  rw [hG']
  exact e.complIso

/-! ### Lemma 9.4 -/

/-- In a `2`-metamour-regular graph of minimum degree `≥ 2` there are at least `5` vertices: a
vertex, two neighbours and two metamours. -/
theorem five_le_card_of_two (h₂ : G.IsMetamourRegular 2) {v : V}
    (hv : 2 ≤ (G.neighborSet v).ncard) : 5 ≤ Fintype.card V := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ v
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
    obtain ⟨s, hs⟩ := Set.exists_subset_card_eq (s := G.neighborSet v) hv
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hs.2
    exact ⟨x, y, hxy, hs.1 (by simp), hs.1 (by simp)⟩
  have hS : ({v, x, y, a, b} : Finset V).card = 5 := by
    have hvx : v ≠ x := G.ne_of_adj hx
    have hvy : v ≠ y := G.ne_of_adj hy
    have hxa : x ≠ a := fun h => ha.not_adj (h ▸ hx)
    have hxb : x ≠ b := fun h => hb.not_adj (h ▸ hx)
    have hya : y ≠ a := fun h => ha.not_adj (h ▸ hy)
    have hyb : y ≠ b := fun h => hb.not_adj (h ▸ hy)
    rw [Finset.card_insert_of_notMem (by simp [hvx, hvy, ha.ne, hb.ne]),
      Finset.card_insert_of_notMem (by simp [hxy, hxa, hxb]),
      Finset.card_insert_of_notMem (by simp [hya, hyb]), Finset.card_pair hab]
  rw [← hS]
  exact Finset.card_le_univ _

/-- **Lemma 9.4** (direct proof as in the paper). If every vertex has degree `2`, then `G = C_n`;
for even `n` the metamour graph of `C_n` consists of two cycles, so `n` is odd. -/
theorem lemma94_direct (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (_hC : G.ContainsCycle (Fintype.card V)) (hd : ∀ v, (G.neighborSet v).ncard = 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) ∧ Odd (Fintype.card V) := by
  obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hG hd
  obtain ⟨eM⟩ := hMC
  obtain ⟨v⟩ := hG.nonempty
  have h5 := five_le_card_of_two h₂ (hd v).ge
  refine ⟨⟨e⟩, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 5 := ⟨_, (Nat.sub_add_cancel h5).symm⟩
  rw [hm] at e eM ⊢
  have hMconn : G.metamourGraph.Connected := eM.connected_iff.mpr connected_cycleGraph_add_one
  exact cycleGraph_metamourGraph_connected_iff.mp (e.metamourGraph.connected_iff.mp hMconn)

/-! ### Graphs on `Fin N` with a Hamiltonian cycle `0, 1, …, N − 1` -/

section Ham

open scoped Fin.CommRing

variable {N : ℕ} [NeZero N]

/-- A cycle through all vertices of `G` gives an isomorphic copy on `Fin n` in which
`0, 1, …, n − 1` is a cycle. -/
theorem exists_ham_model {V : Type*} [Fintype V] {G : SimpleGraph V}
    [NeZero (Fintype.card V)] (h3 : 3 ≤ Fintype.card V) (hC : G.ContainsCycle (Fintype.card V)) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, (G.comap e).Adj i (i + 1) := by
  obtain ⟨f, hf⟩ := hC
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  change G.Adj (f i) (f (i + 1))
  exact f.map_adj ((cycleGraph_adj_iff' (by omega)).mpr (Or.inr rfl))

/-- Rotating a graph on `Fin N` along the cycle preserves the cycle `0, 1, …, N − 1`. -/
theorem ham_comap_addRight {G : SimpleGraph (Fin N)} (hH : ∀ i, G.Adj i (i + 1)) (k : Fin N) :
    ∀ i, (G.comap (Equiv.addRight k)).Adj i (i + 1) := by
  intro i
  change G.Adj (i + k) (i + 1 + k)
  rw [show i + 1 + k = i + k + 1 by ring]
  exact hH _

/-- If not all vertices on the cycle have the same property `P`, there is a vertex `i` with `P i`
and `¬ P (i + 1)`. -/
theorem exists_switch {P : Fin N → Prop} {a b : Fin N} (ha : P a) (hb : ¬ P b) :
    ∃ i, P i ∧ ¬ P (i + 1) := by
  by_contra h
  push Not at h
  have hall : ∀ k : ℕ, P (a + k) := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have := h _ ih
      rwa [show a + (k : Fin N) + 1 = a + ((k + 1 : ℕ) : Fin N) by push_cast; ring] at this
  have := hall (b - a).val
  rw [Fin.cast_val_eq_self, add_sub_cancel] at this
  exact hb this

end Ham

/-! ### Lemma 9.5 -/

section Lemma95

open scoped Fin.CommRing

theorem fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

/-- Closes `G.Adj a b ↔ H.Adj a' b'` from a fact in the context (`H` decidable). -/
macro "adj_case" : tactic => `(tactic| first
  | exact iff_of_true (by assumption) (by decide)
  | exact iff_of_false (by assumption) (by decide)
  | exact iff_of_false (SimpleGraph.irrefl _) (by decide))

/-- **Lemma 9.5, Claim C** (`n = 6`): `G = H₆ᶜ`. -/
theorem lemma95_six {G : SimpleGraph (Fin 6)} (h₂ : G.IsMetamourRegular 2)
    (hM : G.metamourGraph.Connected) (hH : ∀ i, G.Adj i (i + 1)) (a01 : G.Adj 0 1)
    (a0m : G.Adj 0 (-1)) (a12 : G.Adj 1 2) (nbr0 : ∀ x, G.Adj 0 x → x = 1 ∨ x = -1)
    (m02 : G.IsMetamour 0 2) (m0m2 : G.IsMetamour 0 (-2))
    (meta0 : ∀ x, G.IsMetamour 0 x → x = 2 ∨ x = -2) : Nonempty (G ≃g H6c) := by
    have e1 : (-1 : Fin 6) = 5 := by decide
    have e2 : (-2 : Fin 6) = 4 := by decide
    rw [e1] at nbr0 a0m
    rw [e2] at m0m2 meta0
    have hH' : ∀ i j : Fin 6, j = i + 1 → G.Adj i j := fun i j h => h ▸ hH i
    have a23 : G.Adj 2 3 := hH' 2 3 (by decide)
    have a34 : G.Adj 3 4 := hH' 3 4 (by decide)
    have a45 : G.Adj 4 5 := hH' 4 5 (by decide)
    -- `v₃ ∼ v₅`: otherwise `0, 2, 4` is a `3`-cycle of the metamour graph
    have a24 : G.Adj 2 4 := by
      by_contra h
      have m24 : G.IsMetamour 2 4 := L9.mk_meta (by decide) h a23 a34
      rcases L9.mcycle3 h₂ hM m02 m24 m0m2.symm 1 with h | h | h <;> exact absurd h (by decide)
    -- the second metamour of `v₃` is `v₆`, the second metamour of `v₅` is `v₂`
    have m25 : G.IsMetamour 2 5 := by
      have meta2 : ∀ x, G.IsMetamour 2 x → x = 0 ∨ x = 5 := by
        intro x hx
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd a12.symm hx.not_adj
        · exact absurd rfl hx.ne
        · exact absurd a23 hx.not_adj
        · exact absurd a24 hx.not_adj
        · exact Or.inr rfl
      obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (2 : Fin 6)
      rcases meta2 a ha with rfl | rfl <;> rcases meta2 b hb with rfl | rfl
      · exact absurd rfl hab
      · exact hb
      · exact ha
      · exact absurd rfl hab
    have m41 : G.IsMetamour 4 1 := by
      have meta4 : ∀ x, G.IsMetamour 4 x → x = 0 ∨ x = 1 := by
        intro x hx
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd a24.symm hx.not_adj
        · exact absurd a34.symm hx.not_adj
        · exact absurd rfl hx.ne
        · exact absurd a45 hx.not_adj
      obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (4 : Fin 6)
      rcases meta4 a ha with rfl | rfl <;> rcases meta4 b hb with rfl | rfl
      · exact absurd rfl hab
      · exact hb
      · exact ha
      · exact absurd rfl hab
    -- `v₂ ∼ v₆`: otherwise `0, 2, 5, 1, 4` is a `5`-cycle of the metamour graph missing `3`
    have a15 : G.Adj 1 5 := by
      by_contra h
      have m15 : G.IsMetamour 1 5 := L9.mk_meta (by decide) h a01.symm a0m
      rcases L9.mcycle5 h₂ hM m02 m25 m15.symm m41.symm m0m2.symm (by decide) (by decide)
        (by decide) (by decide) (by decide) 3 with h | h | h | h | h <;> exact absurd h (by decide)
    -- `v₄` is adjacent neither to `v₂` nor to `v₆` (else it is a third metamour of `v₁`)
    have n13 : ¬ G.Adj 1 3 := fun h => by
      have : G.IsMetamour 0 3 := L9.mk_meta (by decide)
        (fun h' => by rcases nbr0 _ h' with h' | h' <;> exact absurd h' (by decide)) a01 h
      rcases meta0 _ this with h' | h' <;> exact absurd h' (by decide)
    have n35 : ¬ G.Adj 3 5 := fun h => by
      have : G.IsMetamour 0 3 := L9.mk_meta (by decide)
        (fun h' => by rcases nbr0 _ h' with h' | h' <;> exact absurd h' (by decide)) a0m h.symm
      rcases meta0 _ this with h' | h' <;> exact absurd h' (by decide)
    -- all edges and non-edges are determined
    have n02 := m02.not_adj
    have n04 := m0m2.not_adj
    have n03 : ¬ G.Adj 0 3 := fun h' => by
      rcases nbr0 _ h' with h' | h' <;> exact absurd h' (by decide)
    have n25 := m25.not_adj
    have n41 := m41.not_adj
    have a10 := a01.symm; have a21 := a12.symm; have a32 := a23.symm; have a43 := a34.symm
    have a54 := a45.symm; have a50 := a0m.symm; have a42 := a24.symm; have a51 := a15.symm
    have n20 : ¬ G.Adj 2 0 := fun h => n02 h.symm
    have n40 : ¬ G.Adj 4 0 := fun h => n04 h.symm
    have n30 : ¬ G.Adj 3 0 := fun h => n03 h.symm
    have n52 : ¬ G.Adj 5 2 := fun h => n25 h.symm
    have n14 : ¬ G.Adj 1 4 := fun h => n41 h.symm
    have n31 : ¬ G.Adj 3 1 := fun h => n13 h.symm
    have n53 : ¬ G.Adj 5 3 := fun h => n35 h.symm
    let p : Fin 6 ≃ Fin 6 :=
      ⟨![3, 0, 2, 5, 4, 1], ![1, 5, 2, 0, 4, 3], by decide, by decide⟩
    refine ⟨⟨p, fun {a b} => ?_⟩⟩
    rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (symm; adj_case)

/-- **Lemma 9.5, Claim D**: `n = 7` is impossible. -/
theorem lemma95_seven {G : SimpleGraph (Fin 7)} (h₂ : G.IsMetamourRegular 2)
    (hH : ∀ i, G.Adj i (i + 1)) (hd : ∀ v, G.ndeg v = 2 ∨ G.ndeg v + 3 = 7) (h1 : G.ndeg 1 + 3 = 7)
    (nbr0 : ∀ x, G.Adj 0 x → x = 1 ∨ x = -1) (meta0 : ∀ x, G.IsMetamour 0 x → x = 2 ∨ x = -2) :
    False := by
    have hcard : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
    have e1 : (-1 : Fin 7) = 6 := by decide
    have e2 : (-2 : Fin 7) = 5 := by decide
    rw [e1] at nbr0
    rw [e2] at meta0
    have hH' : ∀ i j : Fin 7, j = i + 1 → G.Adj i j := fun i j h => h ▸ hH i
    -- `v₁` and `v₅` are neither adjacent nor metamours, so `deg v₅ = 2`
    have n04 : ¬ G.Adj 0 4 := fun h => by
      rcases nbr0 _ h with h | h <;> exact absurd h (by decide)
    have nm04 : ¬ G.IsMetamour 0 4 := fun h => by
      rcases meta0 _ h with h | h <;> exact absurd h (by decide)
    have deg4 : G.ndeg 4 = 2 := by
      rcases hd 4 with h | h
      · exact h
      · exact absurd (L9.meta_of_deg h₂ (by rw [hcard]; exact h) (by decide)
          (fun h' => n04 h'.symm)).symm nm04
    have a43 : G.Adj 4 3 := (hH' 3 4 (by decide)).symm
    have a45 : G.Adj 4 5 := hH' 4 5 (by decide)
    have nbr4 : ∀ x, G.Adj 4 x → x = 3 ∨ x = 5 := fun x hx =>
      L9.mem_pair_of_ncard_two deg4 (a := 3) (b := 5) a43 a45 (by decide) hx
    -- the metamours of `v₅` are `v₃` and `v₇`
    have m42 : G.IsMetamour 4 2 := L9.mk_meta (by decide)
      (fun h => by rcases nbr4 _ h with h | h <;> exact absurd h (by decide)) a43
      (hH' 2 3 (by decide)).symm
    have m46 : G.IsMetamour 4 6 := L9.mk_meta (by decide)
      (fun h => by rcases nbr4 _ h with h | h <;> exact absurd h (by decide)) a45
      (hH' 5 6 (by decide))
    -- so `v₂` and `v₅` are neither adjacent nor metamours, contradicting `deg v₂ = 4`
    have nm41 : ¬ G.IsMetamour 4 1 := fun h => by
      rcases L9.meta_eq_or h₂ m42 m46 (by decide) h with h | h <;> exact absurd h (by decide)
    exact nm41 (L9.meta_of_deg h₂ (by rw [hcard]; exact h1) (by decide)
      (fun h => by rcases nbr4 _ h.symm with h | h <;> exact absurd h (by decide))).symm


variable {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)}

/-- **Lemma 9.5, Fin version.** `0, 1, …, N − 1` is a cycle of `G`, `deg 0 = 2`,
`deg 1 = N − 3`, and all degrees are `2` or `N − 3`. -/
theorem lemma95_fin (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hM : G.metamourGraph.Connected) (hH : ∀ i, G.Adj i (i + 1))
    (hd : ∀ v, G.ndeg v = 2 ∨ G.ndeg v + 3 = N) (h0 : G.ndeg 0 = 2) (h1 : G.ndeg 1 + 3 = N) :
    Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g H6c) := by
  classical
  have h5 : 5 ≤ N := by simpa using five_le_card_of_two h₂ (v := (0 : Fin N)) h0.ge
  -- **A.** `0` is adjacent only to `1` and `-1`; its metamours are `2` and `-2`; `N ≤ 7`.
  have a01 : G.Adj 0 1 := by simpa using hH 0
  have a0m : G.Adj 0 (-1) := by simpa using (hH (-1)).symm
  have a12 : G.Adj 1 2 := by simpa [one_add_one_eq_two] using hH 1
  have am2 : G.Adj (-1) (-2) := by
    have := (hH (-2)).symm
    rwa [show (-2 : Fin N) + 1 = -1 by ring] at this
  have nbr0 : ∀ x, G.Adj 0 x → x = 1 ∨ x = -1 := fun x hx =>
    L9.mem_pair_of_ncard_two h0 (a := 1) (b := -1) a01 a0m (by intro h; fin_contra h) hx
  have m02 : G.IsMetamour 0 2 := L9.mk_meta (by intro h; fin_contra h)
    (fun h => by rcases nbr0 _ h with h | h <;> fin_contra h) a01 a12
  have m0m2 : G.IsMetamour 0 (-2) := L9.mk_meta (by intro h; fin_contra h)
    (fun h => by rcases nbr0 _ h with h | h <;> fin_contra h) a0m am2
  have meta0 : ∀ x, G.IsMetamour 0 x → x = 2 ∨ x = -2 := fun x hx =>
    L9.meta_eq_or h₂ m02 m0m2 (by intro h; fin_contra h) hx
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  -- vertex `1` is not adjacent to `3, …, N − 3`, hence `N ≤ 7`
  have hN7 : N ≤ 7 := by
    by_contra hN
    push Not at hN
    have no1 : ∀ i : Fin N, (i = 3 ∨ i = 4 ∨ i = 5) → ¬ G.Adj 1 i := by
      intro i hi h1i
      have hmi : G.IsMetamour 0 i := L9.mk_meta
        (by rcases hi with rfl | rfl | rfl <;> intro h <;> fin_contra h)
        (fun h => by rcases nbr0 _ h with h | h <;> rcases hi with rfl | rfl | rfl <;> fin_contra h)
        a01 h1i
      rcases meta0 i hmi with h | h <;> rcases hi with rfl | rfl | rfl <;> fin_contra h
    have hm : ∀ i : Fin N, (i = 3 ∨ i = 4 ∨ i = 5) → G.IsMetamour 1 i := fun i hi =>
      L9.meta_of_deg h₂ (by rw [hcard]; exact h1)
        (by rcases hi with rfl | rfl | rfl <;> intro h <;> fin_contra h) (no1 i hi)
    exact L9.three_meta h₂ (hm 3 (Or.inl rfl)) (hm 4 (Or.inr (Or.inl rfl)))
      (hm 5 (Or.inr (Or.inr rfl))) (by intro h; fin_contra h) (by intro h; fin_contra h)
      (by intro h; fin_contra h)
  obtain rfl | rfl | rfl : N = 5 ∨ N = 6 ∨ N = 7 := by omega
  · -- **B.** `N = 5`: all degrees are `2`, so `G` is the cycle `C₅`.
    left
    have hreg : ∀ v, (G.neighborSet v).ncard = 2 := fun v => by
      rcases hd v with h | h
      · exact h
      · simp only [ndeg] at h; omega
    obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hG hreg
    exact ⟨e⟩
  · -- **C.** `N = 6`: `G = H₆ᶜ`.
    exact Or.inr (lemma95_six h₂ hM hH a01 a0m a12 nbr0 m02 m0m2 meta0)
  · -- **D.** `N = 7` is impossible.
    exact (lemma95_seven h₂ hH hd h1 nbr0 meta0).elim

end Lemma95

/-- The metamour graph is connected if it is isomorphic to `C_n`. -/
theorem metamourGraph_connected_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Nonempty V] (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V))) :
    G.metamourGraph.Connected := by
  obtain ⟨e⟩ := hMC
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  rw [hm] at e
  exact e.connected_iff.mpr connected_cycleGraph_add_one

/-- **Lemma 9.5** (direct proof as in the paper). Let `G` be a connected `2`-metamour-regular
graph with `n` vertices whose metamour graph equals `C_n`, that contains a cycle of length `n`, in
which every vertex has degree `2` or `n − 3`, and that has a vertex of degree `2` and a vertex of
degree `n − 3`. Then `G ∈ {C₅, H₆ᶜ}`. -/
theorem lemma95_direct {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (hC : G.ContainsCycle (Fintype.card V))
    (hd : ∀ v, (G.neighborSet v).ncard = 2 ∨ (G.neighborSet v).ncard = Fintype.card V - 3)
    (h2 : ∃ v, (G.neighborSet v).ncard = 2)
    (hn3 : ∃ v, (G.neighborSet v).ncard = Fintype.card V - 3) :
    Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g H6c) := by
  classical
  have := hG.nonempty
  obtain ⟨v₂, hv₂⟩ := h2
  obtain ⟨v₃, hv₃⟩ := hn3
  have h5 := five_le_card_of_two h₂ hv₂.ge
  have hM := metamourGraph_connected_of_iso hMC
  -- all degrees `2`: then `n − 3 = 2` and `G = C₅`
  by_cases hall : ∀ v, (G.neighborSet v).ncard = 2
  · left
    have hn : Fintype.card V = 5 := by have := hall v₃; omega
    obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hG hall
    rw [hn] at e
    exact ⟨e⟩
  push Not at hall
  obtain ⟨w, hw⟩ := hall
  -- label the vertices along the cycle of length `n`
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨e, hH⟩ := exists_ham_model (G := G) (by omega) hC
  set G₁ := G.comap e
  let i₁ : G₁ ≃g G := Iso.comap e G
  have deg₁ : ∀ v, G₁.ndeg v = (G.neighborSet (e v)).ncard := fun v =>
    (Iso.ncard_neighborSet i₁ v).symm
  -- a vertex of degree `2` followed on the cycle by a vertex of degree `n − 3`
  obtain ⟨i, hi, hi'⟩ := exists_switch (P := fun v => G₁.ndeg v = 2) (a := e.symm v₂)
    (b := e.symm w) (by show G₁.ndeg _ = 2; rw [deg₁, Equiv.apply_symm_apply]; exact hv₂)
    (by show ¬ G₁.ndeg _ = 2; rw [deg₁, Equiv.apply_symm_apply]; exact hw)
  -- rotate it to `0`
  set G₂ := G₁.comap (Equiv.addRight i)
  let i₂ : G₂ ≃g G₁ := Iso.comap (Equiv.addRight i) G₁
  have deg₂ : ∀ v, G₂.ndeg v = (G.neighborSet (e (v + i))).ncard := fun v => by
    rw [ndeg_comap, deg₁]; rfl
  have hd₂ : ∀ v, G₂.ndeg v = 2 ∨ G₂.ndeg v + 3 = Fintype.card V := fun v => by
    rw [deg₂]
    rcases hd (e (v + i)) with h | h
    · exact Or.inl h
    · right; omega
  have h0 : G₂.ndeg 0 = 2 := by rw [deg₂, zero_add, ← deg₁]; exact hi
  have h1 : G₂.ndeg 1 + 3 = Fintype.card V := by
    rcases hd₂ 1 with h | h
    · rw [deg₂, add_comm, ← deg₁] at h; exact absurd h hi'
    · exact h
  have j : G₂ ≃g G := i₂.trans i₁
  rcases lemma95_fin (j.connected_iff.mpr hG) (j.isMetamourRegular_iff.mp h₂)
      (j.metamourGraph.connected_iff.mpr hM) (ham_comap_addRight hH i) hd₂ h0 h1 with
    ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl ⟨j.symm.trans f⟩
  · exact Or.inr ⟨j.symm.trans f⟩

end SimpleGraph
