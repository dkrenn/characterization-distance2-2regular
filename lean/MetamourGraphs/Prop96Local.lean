module

public import MetamourGraphs.CycleIso
public import MetamourGraphs.Theorem320

/-!
# Proposition 9.6: the structural part

We consider graphs `G` on `Fin N` whose metamours are exactly given by the cycle `0, 1, …, N - 1`,
i.e. `v` and `w` are metamours if and only if `w = v ± 1` (`SimpleGraph.CycMet`). Every graph
whose metamour graph is a cycle is isomorphic to such a graph.

This file contains the part of the proof of Proposition 9.6 that works for all `N`; it replaces
the paper's Lemmas 9.1–9.5 by a shorter case analysis on a vertex `z` of maximum degree:

* `CycMet.ndeg_eq_two`: if all degrees are at most `2`, then `G` is `2`-regular (hence a cycle).
* `CycMet.false_of_far` (Case II): if `deg z ≥ 3` is maximal and some vertex has distance `≥ 3`
  from `z`, then we obtain a contradiction (for `N ≥ 5`).
* `CycMet.compl_eq_metamourGraph_of_full` (Case I): if `z` is adjacent to all vertices except
  `z ± 1` and `N ≥ 9`, then `Gᶜ` is the metamour graph.

The remaining small orders `N ≤ 8` are checked exhaustively in `MetamourGraphs.Prop96Small`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Degrees via `Set.ncard` -/

section Degree

variable {V : Type*} {G : SimpleGraph V}

/-- The degree of `v` (as `Set.ncard`, so that no decidability or finiteness instances are
needed). -/
noncomputable abbrev ndeg (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

theorem ncard_triple_le (a b c : V) : ({a, b, c} : Set V).ncard ≤ 3 := by
  have h₁ := Set.ncard_insert_le a ({b, c} : Set V)
  have h₂ := Set.ncard_insert_le b ({c} : Set V)
  rw [Set.ncard_singleton] at h₂
  omega

variable [Finite V] {v : V}

theorem ndeg_le_two {p q : V} (h : ∀ x, G.Adj v x → x = p ∨ x = q) : G.ndeg v ≤ 2 := by
  have hs : G.neighborSet v ⊆ {p, q} := fun x hx => by simpa using h x hx
  refine (Set.ncard_le_ncard hs).trans ?_
  have h₁ := Set.ncard_insert_le p ({q} : Set V)
  rw [Set.ncard_singleton] at h₁
  exact h₁

theorem ndeg_le_three {p q r : V} (h : ∀ x, G.Adj v x → x = p ∨ x = q ∨ x = r) :
    G.ndeg v ≤ 3 := by
  have hs : G.neighborSet v ⊆ {p, q, r} := fun x hx => by simpa using h x hx
  exact (Set.ncard_le_ncard hs).trans (ncard_triple_le p q r)

theorem ndeg_le_five {p q r s t : V}
    (h : ∀ x, G.Adj v x → x = p ∨ x = q ∨ x = r ∨ x = s ∨ x = t) : G.ndeg v ≤ 5 := by
  have hs : G.neighborSet v ⊆ {p, q, r, s, t} := fun x hx => by simpa using h x hx
  refine (Set.ncard_le_ncard hs).trans ?_
  have h₁ := Set.ncard_insert_le p ({q, r, s, t} : Set V)
  have h₂ := Set.ncard_insert_le q ({r, s, t} : Set V)
  have h₃ := ncard_triple_le r s t
  omega

theorem le_ndeg_two {a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    2 ≤ G.ndeg v := by
  have hsub : ({a, b} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub
  rwa [Set.ncard_pair hab] at this

theorem le_ndeg_three {a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.ndeg v := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub
  rwa [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc] at this

theorem le_ndeg_four {a b c d : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hd : G.Adj v d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ G.ndeg v := by
  have hsub : ({a, b, c, d} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub
  rwa [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
    Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd] at this

/-- If all neighbours of `v` are among `p, q, r` and `v` has degree at least `3`, then `p, q, r`
are distinct neighbours of `v`. -/
theorem adj_of_three_le_ndeg {p q r : V} (h : ∀ x, G.Adj v x → x = p ∨ x = q ∨ x = r)
    (hc : 3 ≤ G.ndeg v) : G.Adj v p ∧ G.Adj v q ∧ G.Adj v r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hp
    have := ndeg_le_two (p := q) (q := r) fun x hx => by
      rcases h x hx with rfl | h' | h'
      · exact absurd hx hp
      · exact Or.inl h'
      · exact Or.inr h'
    omega
  · by_contra hq
    have := ndeg_le_two (p := p) (q := r) fun x hx => by
      rcases h x hx with h' | rfl | h'
      · exact Or.inl h'
      · exact absurd hx hq
      · exact Or.inr h'
    omega
  · by_contra hr
    have := ndeg_le_two (p := p) (q := q) fun x hx => by
      rcases h x hx with h' | h' | rfl
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd hx hr
    omega
  · rintro rfl
    have := ndeg_le_two (p := p) (q := r) fun x hx => by
      rcases h x hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inl h'
      · exact Or.inr h'
    omega
  · rintro rfl
    have := ndeg_le_two (p := p) (q := q) fun x hx => by
      rcases h x hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact Or.inl h'
    omega
  · rintro rfl
    have := ndeg_le_two (p := p) (q := q) fun x hx => by
      rcases h x hx with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact Or.inr h'
    omega

end Degree

/-! ### Arithmetic in `Fin N` -/

section FinArith

open scoped Fin.CommRing

/-- Two elements of `Fin N` whose difference is a small nonzero constant are different. -/
theorem fin_eq_absurd {N : ℕ} [NeZero N] {a b : Fin N} (h : a = b) (k : ℕ) (hk0 : k ≠ 0)
    (hk : k < N) (hab : a - b = k ∨ b - a = k) : False := by
  have hk' : (k : Fin N) ≠ 0 := by
    rw [Ne, Fin.natCast_eq_zero]
    exact fun hd => hk0 (Nat.eq_zero_of_dvd_of_lt hd hk)
  rcases hab with hab | hab
  · exact hk' (by rw [← hab, h, sub_self])
  · exact hk' (by rw [← hab, h, sub_self])

/-- `fin_contra h` closes the goal if `h : a = b` is an equation in `Fin N` whose sides differ by
a constant `1 ≤ k ≤ 7` and `k < N` follows from the context by `omega`. -/
macro "fin_contra " h:term : tactic => `(tactic| first
  | exact (fin_eq_absurd $h 1 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim
  | exact (fin_eq_absurd $h 2 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim
  | exact (fin_eq_absurd $h 3 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim
  | exact (fin_eq_absurd $h 4 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim
  | exact (fin_eq_absurd $h 5 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim
  | exact (fin_eq_absurd $h 6 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim
  | exact (fin_eq_absurd $h 7 (by decide) (by omega)
      (by first | exact Or.inl (by ring1) | exact Or.inr (by ring1))).elim)

/-- For `s = ±1`, the neighbours `x ± 1` of `x` on the cycle are `x ± s`. -/
theorem pm_iff {N : ℕ} [NeZero N] {s : Fin N} (hs : s = 1 ∨ s = -1) {x w : Fin N} :
    (w = x + 1 ∨ w = x - 1) ↔ (w = x + s ∨ w = x - s) := by
  rcases hs with rfl | rfl
  · exact Iff.rfl
  · rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact or_comm

end FinArith

/-! ### Graphs whose metamour graph is the cycle `0, 1, …, N - 1` -/

section CycMet

open scoped Fin.CommRing

variable {N : ℕ} [NeZero N]

/-- The metamours of `i` are exactly `i ± 1`, i.e. the metamour graph of `G` is the cycle
`0, 1, …, N - 1`. -/
def CycMet (G : SimpleGraph (Fin N)) : Prop :=
  ∀ i j, G.IsMetamour i j ↔ j = i + 1 ∨ j = i - 1

variable {G : SimpleGraph (Fin N)}

namespace CycMet

variable (hC : CycMet G)
include hC

theorem not_adj_of {i j : Fin N} (h : j = i + 1 ∨ j = i - 1) : ¬ G.Adj i j :=
  ((hC i j).mpr h).not_adj

theorem exists_common {i j : Fin N} (h : j = i + 1 ∨ j = i - 1) :
    ∃ u, G.Adj i u ∧ G.Adj u j :=
  (isMetamour_iff.mp ((hC i j).mpr h)).2.2

/-- Claim (C2): a non-adjacent vertex at distance `2` is a cycle neighbour. -/
theorem eq_of_adj_adj {x z w : Fin N} (hxz : G.Adj x z) (hzw : G.Adj z w) (hxw : x ≠ w)
    (hn : ¬ G.Adj x w) : w = x + 1 ∨ w = x - 1 :=
  (hC x w).mp (isMetamour_iff.mpr ⟨hxw, hn, z, hxz, hzw⟩)

theorem three_le : 3 ≤ N := by
  obtain ⟨hne, -, u, h₁, h₂⟩ := isMetamour_iff.mp ((hC 0 (0 + 1)).mpr (Or.inl rfl))
  have := three_le_card_of_ne hne (G.ne_of_adj h₁) (G.ne_of_adj h₂).symm
  rwa [Fintype.card_fin] at this

theorem isMetamourRegular_two : G.IsMetamourRegular 2 := by
  have hN := hC.three_le
  intro v
  have : {w | G.IsMetamour v w} = {v + 1, v - 1} := by
    ext w
    simp [hC v w]
  rw [metamourDegree, this, Set.ncard_pair]
  intro h
  fin_contra h

/-- Transport along a bijection that preserves the cycle structure. -/
theorem comap {f : Fin N ≃ Fin N}
    (hf : ∀ i j, (f j = f i + 1 ∨ f j = f i - 1) ↔ (j = i + 1 ∨ j = i - 1)) :
    CycMet (G.comap f) := by
  intro i j
  rw [← hf, ← hC]
  exact (Iso.comap f G).isMetamour_iff.symm

/-- Rotation. -/
theorem comap_addRight (z : Fin N) : CycMet (G.comap (Equiv.addRight z)) := by
  refine hC.comap fun i j => ?_
  change (j + z = i + z + 1 ∨ j + z = i + z - 1) ↔ _
  constructor <;> rintro (h | h)
  · left; linear_combination h
  · right; linear_combination h
  · left; linear_combination h
  · right; linear_combination h

/-- Reflection. -/
theorem comap_subLeft (z : Fin N) : CycMet (G.comap (Equiv.subLeft z)) := by
  refine hC.comap fun i j => ?_
  change (z - j = z - i + 1 ∨ z - j = z - i - 1) ↔ _
  constructor <;> rintro (h | h)
  · right; linear_combination -h
  · left; linear_combination -h
  · right; linear_combination -h
  · left; linear_combination -h

end CycMet

omit [NeZero N] in
theorem ndeg_comap (f : Fin N ≃ Fin N) (v : Fin N) : (G.comap f).ndeg v = G.ndeg (f v) :=
  ((Iso.comap f G).ncard_neighborSet v).symm

namespace CycMet

variable (hC : CycMet G)
include hC

/-- If all degrees are at most `2`, then all degrees are exactly `2`. -/
theorem ndeg_eq_two (hΔ : ∀ v, G.ndeg v ≤ 2) (v : Fin N) : G.ndeg v = 2 := by
  have hN := hC.three_le
  obtain ⟨u₁, hv₁, h₁⟩ := hC.exists_common (i := v) (j := v + 1) (Or.inl rfl)
  obtain ⟨u₂, hv₂, h₂⟩ := hC.exists_common (i := v) (j := v - 1) (Or.inr rfl)
  by_cases hu : u₁ = u₂
  · subst hu
    have := le_ndeg_three hv₁.symm h₁ h₂ (fun h => by fin_contra h) (fun h => by fin_contra h)
      (fun h => by fin_contra h)
    have := hΔ u₁
    omega
  · have := le_ndeg_two hv₁ hv₂ hu
    have := hΔ v
    omega

/-- **Case II** (normalised): vertex `0` has maximum degree `≥ 3`, and `1` has a neighbour `y`
at distance `≥ 3` from `0`. This is impossible. -/
theorem false_of_far_aux (hN : 5 ≤ N) (hΔ : ∀ v, G.ndeg v ≤ G.ndeg 0) (h3 : 3 ≤ G.ndeg 0)
    {y : Fin N} (h1y : G.Adj 1 y) (hy0 : ¬ G.Adj 0 y) (hy0' : y ≠ 0) (hym : y ≠ -1) : False := by
  have n01 : ¬ G.Adj 0 1 := hC.not_adj_of (Or.inl (zero_add 1).symm)
  have n12 : ¬ G.Adj 1 2 := hC.not_adj_of (Or.inl one_add_one_eq_two.symm)
  have hne2 : ∀ x, G.Adj 1 x → x ≠ 2 := fun x hx e => n12 (e ▸ hx)
  -- (A3) neighbours of neighbours of `0` stay close to `0`
  have hA3 : ∀ w x, G.Adj 0 w → G.Adj w x → x = 0 ∨ G.Adj 0 x ∨ x = 1 ∨ x = -1 := by
    intro w x hw hx
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases ha : G.Adj 0 x
    · exact Or.inr (Or.inl ha)
    rcases hC.eq_of_adj_adj hw hx (Ne.symm h0) ha with h | h
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; ring)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; ring)))
  have hy1 : y ≠ 1 := (G.ne_of_adj h1y).symm
  -- (Y1) neighbours of `0` are not adjacent to `y`
  have hY1 : ∀ w, G.Adj 0 w → ¬ G.Adj w y := by
    intro w hw hwy
    rcases hA3 w y hw hwy with h | h | h | h
    · exact hy0' h
    · exact hy0 h
    · exact hy1 h
    · exact hym h
  have hwy : ∀ w, G.Adj 0 w → w ≠ y := fun w hw e => hy0 (e ▸ hw)
  -- (Y2) common neighbours of `0` and `1` are cycle neighbours of `y`
  have hY2 : ∀ w, G.Adj 0 w → G.Adj 1 w → w = y + 1 ∨ w = y - 1 := fun w hw h1w =>
    hC.eq_of_adj_adj h1y.symm h1w (hwy w hw).symm (fun h => hY1 w hw h.symm)
  -- (Y4) neighbours of `0` that are not adjacent to `1`
  have hY4 : ∀ b w, G.Adj 0 b → G.Adj 1 b → G.Adj 0 w → ¬ G.Adj 1 w →
      w = 2 ∨ w = b + 1 ∨ w = b - 1 := by
    intro b w hb0 hb1 hw0 hw1
    by_cases hbw : G.Adj b w
    · rcases hC.eq_of_adj_adj hb1 hbw (fun h => n01 (h ▸ hw0)) hw1 with h | h
      · exact Or.inl (by rw [h]; ring)
      · exact absurd hw0 (by rw [show w = 0 by rw [h]; ring]; exact G.irrefl)
    · exact Or.inr (hC.eq_of_adj_adj hb0.symm hw0 (fun h => hw1 (h ▸ hb1)) hbw)
  obtain ⟨a, ha0, ha1⟩ := hC.exists_common (i := 0) (j := 1) (Or.inl (zero_add 1).symm)
  obtain ⟨s, hs, rfl⟩ : ∃ s : Fin N, (s = 1 ∨ s = -1) ∧ a = y + s := by
    rcases hY2 a ha0 ha1.symm with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  by_cases hii : G.Adj 0 (y - s) ∧ G.Adj 1 (y - s)
  · -- both cycle neighbours of `y` are common neighbours of `0` and `1`
    obtain ⟨hb0, hb1⟩ := hii
    have hsub : ∀ w, G.Adj 0 w → w = y + s ∨ w = y - s ∨ w = 2 := by
      intro w hw
      by_cases h1w : G.Adj 1 w
      · rcases (pm_iff hs).mp (hY2 w hw h1w) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hY4 _ w ha0 ha1.symm hw h1w with h | h
        · exact Or.inr (Or.inr h)
        rcases hY4 _ w hb0 hb1 hw h1w with h' | h'
        · exact Or.inr (Or.inr h')
        exfalso
        rw [pm_iff hs] at h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · exact hwy w hw (by rw [h']; ring)
        · rcases hs with rfl | rfl <;> fin_contra (h.symm.trans h')
        · exact hwy w hw (by rw [h]; ring)
        · exact hwy w hw (by rw [h]; ring)
    obtain ⟨-, -, h20, hne, -, -⟩ := adj_of_three_le_ndeg hsub h3
    have hle : G.ndeg 0 ≤ 3 := ndeg_le_three hsub
    have haa : G.Adj (y + s) (y - s) := by
      by_contra h
      rcases (pm_iff hs).mp (hC.eq_of_adj_adj ha0.symm hb0 hne h) with h' | h'
      · rcases hs with rfl | rfl <;> fin_contra h'
      · rcases hs with rfl | rfl <;> fin_contra h'
    have key : ∀ x x', G.Adj 0 x → G.Adj 1 x → G.Adj x x' → G.Adj 1 x' → G.Adj x 2 → False := by
      intro x x' hx0 hx1 hxx' h1x' hx2
      have := le_ndeg_four (v := x) hx0.symm hx1.symm hxx' hx2 (fun h => by fin_contra h)
        (fun h => n01 (h ▸ h1x'.symm)) (fun h => by fin_contra h) (G.ne_of_adj h1x')
        (fun h => by fin_contra h) (hne2 x' h1x')
      have := hΔ x
      omega
    by_cases ha2 : G.Adj (y + s) 2
    · exact key _ _ ha0 ha1.symm haa hb1 ha2
    have h2a : (2 : Fin N) = y + s + s := by
      rcases (pm_iff hs).mp (hC.eq_of_adj_adj ha0.symm h20 (hne2 _ ha1.symm) ha2) with e | e
      · exact e
      · exact absurd (by rw [e]; ring) (hwy 2 h20)
    have hb2 : G.Adj (y - s) 2 := by
      by_contra hb2
      rcases (pm_iff hs).mp (hC.eq_of_adj_adj hb0.symm h20 (hne2 _ hb1) hb2) with e | e
      · exact hwy 2 h20 (by rw [e]; ring)
      · rcases hs with rfl | rfl <;> fin_contra (h2a.symm.trans e)
    exact key _ _ hb0 hb1 haa.symm ha1.symm hb2
  · -- only `y + s` is a common neighbour of `0` and `1`
    have hsub : ∀ w, G.Adj 0 w → w = y + s ∨ w = 2 ∨ w = y + s + s := by
      intro w hw
      by_cases h1w : G.Adj 1 w
      · rcases (pm_iff hs).mp (hY2 w hw h1w) with h | h
        · exact Or.inl h
        · exact absurd ⟨h ▸ hw, h ▸ h1w⟩ hii
      · rcases hY4 _ w ha0 ha1.symm hw h1w with h | h
        · exact Or.inr (Or.inl h)
        rcases (pm_iff hs).mp h with h | h
        · exact Or.inr (Or.inr h)
        · exact absurd (by rw [h]; ring) (hwy w hw)
    obtain ⟨-, h20, ha'0, -, -, h2a'⟩ := adj_of_three_le_ndeg hsub h3
    have hle : G.ndeg 0 ≤ 3 := ndeg_le_three hsub
    have ha2 : G.Adj (y + s) 2 := by
      by_contra h
      rcases (pm_iff hs).mp (hC.eq_of_adj_adj ha0.symm h20 (hne2 _ ha1.symm) h) with e | e
      · exact h2a' e
      · exact hwy 2 h20 (by rw [e]; ring)
    -- the neighbours of `y + s` are exactly `0`, `1`, `2`
    have hNa : ∀ x, G.Adj (y + s) x → x = 0 ∨ x = 1 ∨ x = 2 := by
      intro x hx
      by_contra hx'
      simp only [not_or] at hx'
      have := le_ndeg_four (v := y + s) ha0.symm ha1 ha2 hx (fun h => by fin_contra h)
        (fun h => by fin_contra h) (Ne.symm hx'.1) (fun h => by fin_contra h) (Ne.symm hx'.2.1)
        (Ne.symm hx'.2.2)
      have := hΔ (y + s)
      omega
    -- the neighbours of `1` are `y + s` and `y`
    have hN1 : ∀ x, G.Adj 1 x → x = y + s ∨ x = y := by
      intro x hx
      by_cases hxa : x = y + s
      · exact Or.inl hxa
      by_cases hax : G.Adj (y + s) x
      · rcases hNa x hax with rfl | rfl | rfl
        · exact absurd hx.symm n01
        · exact absurd hx (G.irrefl)
        · exact absurd hx n12
      · rcases (pm_iff hs).mp (hC.eq_of_adj_adj ha1 hx (Ne.symm hxa) hax) with e | e
        · exfalso
          have hx0 : G.Adj 0 x := by rw [e]; exact ha'0
          rcases (pm_iff hs).mp (hY2 x hx0 hx) with e' | e'
          · rcases hs with rfl | rfl <;> fin_contra (e.symm.trans e')
          · rcases hs with rfl | rfl <;> fin_contra (e.symm.trans e')
        · exact Or.inr (by rw [e]; ring)
    -- the only neighbour of `y` is `1`
    have hNy : ∀ x, G.Adj y x → x = 1 := by
      intro x hx
      by_contra hx1
      by_cases h1x : G.Adj 1 x
      · rcases hN1 x h1x with rfl | rfl
        · exact hY1 _ ha0 hx.symm
        · exact G.irrefl hx
      · rcases hC.eq_of_adj_adj h1y hx (Ne.symm hx1) h1x with e | e
        · have : x = 2 := by rw [e]; ring
          subst this
          exact hY1 2 h20 hx.symm
        · have : x = 0 := by rw [e]; ring
          subst this
          exact hy0 hx.symm
    -- but `y` and `y - s` need a common neighbour
    obtain ⟨u, hyu, hu⟩ :=
      hC.exists_common (i := y) (j := y - s) ((pm_iff hs).mpr (Or.inr rfl))
    obtain rfl := hNy u hyu
    rcases hN1 _ hu with e | e
    · rcases hs with rfl | rfl <;> fin_contra e
    · rcases hs with rfl | rfl <;> fin_contra e

/-- **Case II.** If `z` has maximum degree `≥ 3`, then every vertex is within distance `2`
of `z`. -/
theorem false_of_far (hN : 5 ≤ N) (hG : G.Connected) {z : Fin N}
    (hΔ : ∀ v, G.ndeg v ≤ G.ndeg z) (h3 : 3 ≤ G.ndeg z) {v : Fin N} (hvz : v ≠ z)
    (hzv : ¬ G.Adj z v) (hv₁ : v ≠ z + 1) (hv₂ : v ≠ z - 1) : False := by
  let P : Fin N → Prop := fun x => x = z ∨ G.Adj z x ∨ x = z + 1 ∨ x = z - 1
  have main : ∀ x y, G.Adj x y → P x → ¬ P y → False := by
    intro x y hxy hx hy
    simp only [P, not_or] at hy
    obtain ⟨hyz, hzy, hy₁, hy₂⟩ := hy
    rcases hx with rfl | hzx | rfl | rfl
    · exact hzy hxy
    · rcases hC.eq_of_adj_adj hzx hxy (Ne.symm hyz) hzy with h | h
      · exact hy₁ h
      · exact hy₂ h
    · -- rotate `z` to `0`
      refine (hC.comap_addRight z).false_of_far_aux hN (y := y - z) (fun w => ?_) ?_ ?_ ?_ ?_ ?_
      · rw [ndeg_comap, ndeg_comap]
        change G.ndeg (w + z) ≤ G.ndeg (0 + z)
        rw [zero_add]
        exact hΔ _
      · rw [ndeg_comap]
        change 3 ≤ G.ndeg (0 + z)
        rwa [zero_add]
      · change G.Adj (1 + z) (y - z + z)
        rwa [sub_add_cancel, add_comm]
      · change ¬ G.Adj (0 + z) (y - z + z)
        rwa [zero_add, sub_add_cancel]
      · intro e
        exact hyz (by linear_combination e)
      · intro e
        exact hy₂ (by linear_combination e)
    · -- reflect and rotate `z` to `0`
      refine (hC.comap_subLeft z).false_of_far_aux hN (y := z - y) (fun w => ?_) ?_ ?_ ?_ ?_ ?_
      · rw [ndeg_comap, ndeg_comap]
        change G.ndeg (z - w) ≤ G.ndeg (z - 0)
        rw [sub_zero]
        exact hΔ _
      · rw [ndeg_comap]
        change 3 ≤ G.ndeg (z - 0)
        rwa [sub_zero]
      · change G.Adj (z - 1) (z - (z - y))
        rwa [sub_sub_cancel]
      · change ¬ G.Adj (z - 0) (z - (z - y))
        rwa [sub_zero, sub_sub_cancel]
      · intro e
        exact hyz (by linear_combination -e)
      · intro e
        exact hy₁ (by linear_combination -e)
  obtain ⟨p⟩ := hG.preconnected z v
  obtain ⟨x, y, -, hxy, hP⟩ := exists_crossing_edge (P := P) p
    (by simp only [P, true_or, true_iff]; simp [hvz, hzv, hv₁, hv₂])
  by_cases hPx : P x
  · exact main x y hxy hPx fun hPy => hP ⟨fun _ => hPy, fun _ => hPx⟩
  · exact main y x hxy.symm (by tauto) hPx

/-- **Case I**, first step (normalised): if `0` is adjacent to all vertices except `±1` and
`N ≥ 9`, then `1` is adjacent to all neighbours of `0` except `2`. -/
theorem adj_one_of_full (hN : 9 ≤ N) (hfull : ∀ v, v ≠ 0 → v ≠ 1 → v ≠ -1 → G.Adj 0 v)
    {k : Fin N} (hk0 : G.Adj 0 k) (hk2 : k ≠ 2) : G.Adj 1 k := by
  by_contra hk1
  have n01 : ¬ G.Adj 0 1 := hC.not_adj_of (Or.inl (zero_add 1).symm)
  have hnon : ∀ b w, G.Adj 0 b → G.Adj 1 b → G.Adj 0 w → ¬ G.Adj 1 w → w ≠ 2 →
      w = b + 1 ∨ w = b - 1 := by
    intro b w hb0 hb1 hw0 hw1 hw2
    by_cases hbw : G.Adj b w
    · exfalso
      rcases hC.eq_of_adj_adj hb1 hbw (fun h => n01 (h ▸ hw0)) hw1 with e | e
      · exact hw2 (by rw [e]; ring)
      · exact G.irrefl (show G.Adj 0 0 by rwa [show w = 0 by rw [e]; ring] at hw0)
    · exact hC.eq_of_adj_adj hb0.symm hw0 (fun h => hw1 (h ▸ hb1)) hbw
  obtain ⟨a, ha0, ha1⟩ := hC.exists_common (i := 0) (j := 1) (Or.inl (zero_add 1).symm)
  have hsub : ∀ w, G.Adj 0 w → w = k - 1 ∨ w = k + 1 ∨ w = a + 1 ∨ w = a - 1 ∨ w = 2 := by
    intro w hw
    by_cases h1w : G.Adj 1 w
    · rcases hnon w k hw h1w hk0 hk1 hk2 with e | e
      · exact Or.inl (by rw [e]; ring)
      · exact Or.inr (Or.inl (by rw [e]; ring))
    · by_cases hw2 : w = 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr hw2)))
      · rcases hnon a w ha0 ha1.symm hw h1w hw2 with e | e
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  have h5 : (G.neighborSet 0).ncard ≤ 5 := ndeg_le_five hsub
  have hU : (Set.univ : Set (Fin N)) ⊆ G.neighborSet 0 ∪ {0, 1, -1} := by
    intro v _
    by_cases h0 : v = 0
    · exact Or.inr (by simp [h0])
    by_cases h1 : v = 1
    · exact Or.inr (by simp [h1])
    by_cases h2 : v = -1
    · exact Or.inr (by simp [h2])
    exact Or.inl (hfull v h0 h1 h2)
  have h₁ := Set.ncard_le_ncard hU
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h₁
  have h₂ := Set.ncard_union_le (G.neighborSet 0) {0, 1, -1}
  have h₃ := ncard_triple_le (0 : Fin N) 1 (-1)
  omega

/-- **Case I** (normalised): if `0` is adjacent to all vertices except `±1` and `N ≥ 9`, then
`Gᶜ` is the metamour graph. -/
theorem compl_eq_metamourGraph_of_full_aux (hN : 9 ≤ N)
    (hfull : ∀ v, v ≠ 0 → v ≠ 1 → v ≠ -1 → G.Adj 0 v) : Gᶜ = G.metamourGraph := by
  have hp : ∀ k, G.Adj 0 k → k ≠ 2 → G.Adj 1 k := fun k hk hk2 =>
    hC.adj_one_of_full hN hfull hk hk2
  have hm : ∀ k, G.Adj 0 k → k ≠ -2 → G.Adj (-1) k := by
    intro k hk hk2
    have hfull' : ∀ v, v ≠ 0 → v ≠ 1 → v ≠ -1 → (G.comap (Equiv.subLeft 0)).Adj 0 v := by
      intro v h0 h1 h2
      change G.Adj (0 - 0) (0 - v)
      rw [sub_zero]
      refine hfull _ (fun e => h0 (by linear_combination -e)) (fun e => h2 (by linear_combination -e))
        (fun e => h1 (by linear_combination -e))
    have := (hC.comap_subLeft 0).adj_one_of_full hN hfull' (k := -k)
      (by change G.Adj (0 - 0) (0 - -k); rwa [sub_zero, zero_sub, neg_neg])
      (fun e => hk2 (by linear_combination -e))
    change G.Adj (0 - 1) (0 - -k) at this
    rwa [zero_sub, zero_sub, neg_neg] at this
  have h3 : G.Adj 0 3 := hfull 3 (fun e => by fin_contra e) (fun e => by fin_contra e)
    (fun e => by fin_contra e)
  have h11 : G.Adj 1 (-1) := by
    by_contra h
    have hmet : G.IsMetamour 1 (-1) := isMetamour_iff.mpr ⟨fun e => by fin_contra e, h, 3,
      hp 3 h3 (fun e => by fin_contra e), (hm 3 h3 (fun e => by fin_contra e)).symm⟩
    rcases (hC 1 (-1)).mp hmet with e | e <;> fin_contra e
  have cls : ∀ x, x = 0 ∨ x = 1 ∨ x = -1 ∨ G.Adj 0 x := by
    intro x
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h1 : x = 1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x = -1
    · exact Or.inr (Or.inr (Or.inl h2))
    exact Or.inr (Or.inr (Or.inr (hfull x h0 h1 h2)))
  have key : ∀ v w, v ≠ w → ¬ G.Adj v w → w = v + 1 ∨ w = v - 1 := by
    intro v w hvw hn
    rcases cls v with rfl | rfl | rfl | hv <;> rcases cls w with rfl | rfl | rfl | hw
    · exact absurd rfl hvw
    · left; ring
    · right; ring
    · exact absurd hw hn
    · right; ring
    · exact absurd rfl hvw
    · exact absurd h11 hn
    · by_cases h2 : w = 2
      · left; rw [h2]; ring
      · exact absurd (hp w hw h2) hn
    · left; ring
    · exact absurd h11.symm hn
    · exact absurd rfl hvw
    · by_cases h2 : w = -2
      · right; rw [h2]; ring
      · exact absurd (hm w hw h2) hn
    · exact absurd hv.symm hn
    · by_cases h2 : v = 2
      · right; rw [h2]; ring
      · exact absurd (hp v hv h2).symm hn
    · by_cases h2 : v = -2
      · left; rw [h2]; ring
      · exact absurd (hm v hv h2).symm hn
    · exact hC.eq_of_adj_adj hv.symm hw hvw hn
  ext v w
  rw [compl_adj, metamourGraph_adj, hC]
  constructor
  · rintro ⟨hvw, hn⟩
    exact key v w hvw hn
  · intro h
    refine ⟨fun e => ?_, hC.not_adj_of h⟩
    subst e
    rcases h with h | h <;> fin_contra h

/-- **Case I.** If `z` is adjacent to all vertices except `z ± 1` and `N ≥ 9`, then `Gᶜ` is the
metamour graph. -/
theorem compl_eq_metamourGraph_of_full (hN : 9 ≤ N) {z : Fin N}
    (hfull : ∀ v, v ≠ z → v ≠ z + 1 → v ≠ z - 1 → G.Adj z v) : Gᶜ = G.metamourGraph := by
  rw [(Iso.comap (Equiv.addRight z) G).compl_eq_metamourGraph_iff]
  refine (hC.comap_addRight z).compl_eq_metamourGraph_of_full_aux hN fun v h0 h1 h2 => ?_
  change G.Adj (0 + z) (v + z)
  rw [zero_add]
  exact hfull _ (fun e => h0 (by linear_combination e)) (fun e => h1 (by linear_combination e))
    (fun e => h2 (by linear_combination e))

end CycMet

end CycMet

end SimpleGraph
