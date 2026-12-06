module

public import MetamourGraphs.Lemmas9Direct

/-!
# Lemma 9.2: direct proof following the paper

`G` is a connected `2`-metamour-regular graph whose metamour graph is `C_n`, with a cycle of length
`n` and a vertex `v₁` with `2 < deg v₁ < n − 3`. The vertices are labelled along the cycle of
length `n` as `0, 1, …, N − 1` (`v₁ = 0`); positions on the cycle are natural numbers `k < N`
(the vertex `(k : Fin N)`; the paper's `v_{k+1}`).

* Claims A and B are proved for the vertex `0` (`claimA`, `claimB`) and transported to every
  vertex by rotation (`claimA_at`, `claimB_at`).
* The metamours of `0` are at positions `a < b` (the paper's `p − 1 < q − 1`); after a reflection
  we may assume `b + 3 ≤ N` (the paper's `q + 1 < n`).
* Claims C–L (`lemma92_core`) determine `G` completely: `a = 2`, `b = 4`, `N = 7` and `G = H₇ᵇ`.
-/

@[expose] public section

namespace SimpleGraph

namespace L92

open scoped Fin.CommRing

/-! ### Switching points on a path of positions -/

/-- If `P s` and `¬ P t` with `s ≤ t`, then `P` switches from true to false between `s` and `t`. -/
theorem exists_up {P : ℕ → Prop} {s t : ℕ} (hst : s ≤ t) (hs : P s) (ht : ¬ P t) :
    ∃ k, s ≤ k ∧ k < t ∧ P k ∧ ¬ P (k + 1) := by
  induction t, hst using Nat.le_induction with
  | base => exact absurd hs ht
  | succ t hst ih =>
    by_cases h : P t
    · exact ⟨t, hst, Nat.lt_succ_self t, h, ht⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih h
      exact ⟨k, h1, by omega, h3, h4⟩

/-- If `P s` and `¬ P t` with `t ≤ s`, then `P` switches from true to false going down. -/
theorem exists_down {P : ℕ → Prop} {s t : ℕ} (hts : t ≤ s) (hs : P s) (ht : ¬ P t) :
    ∃ k, t < k ∧ k ≤ s ∧ P k ∧ ¬ P (k - 1) := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_up (P := fun i => P (s - i)) (s := 0) (t := s - t)
    (Nat.zero_le _) (by simpa using hs) (by rwa [show s - (s - t) = t by omega])
  refine ⟨s - k, by omega, by omega, h3, ?_⟩
  rwa [show s - k - 1 = s - (k + 1) by omega]

variable {N : ℕ} [NeZero N]

/-! ### Positions on the cycle -/

theorem cast_val {k : ℕ} (hk : k < N) : ((k : Fin N)).val = k := Fin.val_cast_of_lt hk

theorem cast_inj {i j : ℕ} (hi : i < N) (hj : j < N) : (i : Fin N) = (j : Fin N) ↔ i = j := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rwa [cast_val hi, cast_val hj] at this
  · rintro rfl; rfl

theorem cast_ne {i j : ℕ} (hi : i < N) (hj : j < N) (h : i ≠ j) : (i : Fin N) ≠ (j : Fin N) :=
  fun e => h ((cast_inj hi hj).mp e)

theorem cast_ne_zero {i : ℕ} (hi : i < N) (h : i ≠ 0) : (i : Fin N) ≠ 0 := by
  simpa using cast_ne (j := 0) hi (Nat.pos_of_ne_zero (NeZero.ne N)) h

/-- Every vertex is at some position. -/
theorem eq_cast (x : Fin N) : x = ((x.val : ℕ) : Fin N) := (Fin.cast_val_eq_self x).symm

variable {G : SimpleGraph (Fin N)}

section Ham

variable (hH : ∀ i, G.Adj i (i + 1))
include hH

theorem adj_succ {k : ℕ} : G.Adj (k : Fin N) ((k + 1 : ℕ) : Fin N) := by
  have := hH (k : Fin N)
  rwa [show (k : Fin N) + 1 = ((k + 1 : ℕ) : Fin N) by push_cast; rfl] at this

theorem adj_pred {k : ℕ} (hk : 1 ≤ k) : G.Adj (k : Fin N) ((k - 1 : ℕ) : Fin N) := by
  have := adj_succ hH (k := k - 1)
  rw [show k - 1 + 1 = k by omega] at this
  exact this.symm

theorem adj_last_zero : G.Adj ((N - 1 : ℕ) : Fin N) 0 := by
  have := adj_succ hH (k := N - 1)
  rwa [show N - 1 + 1 = N by have := NeZero.ne N; omega, Fin.natCast_self] at this

theorem adj_zero_one : G.Adj 0 ((1 : ℕ) : Fin N) := by
  simpa using adj_succ hH (k := 0)

/-! ### Claims A and B for the vertex `0` -/

variable (h₂ : G.IsMetamourRegular 2)
include h₂

omit h₂ in
/-- A switch `k ∼ 0`, `k + 1 ≁ 0` gives the metamour `k + 1` of `0`. -/
theorem meta_of_up {k : ℕ} (hk : k + 1 < N) (h1 : G.Adj 0 (k : Fin N))
    (h2 : ¬ G.Adj 0 ((k + 1 : ℕ) : Fin N)) : G.IsMetamour 0 ((k + 1 : ℕ) : Fin N) :=
  L9.mk_meta (Ne.symm (cast_ne_zero hk (by omega))) h2 h1 (adj_succ hH)

omit h₂ in
/-- A switch `k ∼ 0`, `k − 1 ≁ 0` (`k ≥ 2`) gives the metamour `k − 1` of `0`. -/
theorem meta_of_down {k : ℕ} (hk1 : 2 ≤ k) (hk : k < N) (h1 : G.Adj 0 (k : Fin N))
    (h2 : ¬ G.Adj 0 ((k - 1 : ℕ) : Fin N)) : G.IsMetamour 0 ((k - 1 : ℕ) : Fin N) :=
  L9.mk_meta (Ne.symm (cast_ne_zero (by omega) (by omega))) h2 h1 (adj_pred hH (by omega))

omit h₂ in
/-- The metamours of `0` lie at positions `2 ≤ a < b ≤ N − 2`. -/
theorem meta_pos {a : ℕ} (ha : a < N) (hm : G.IsMetamour 0 (a : Fin N)) : 2 ≤ a ∧ a + 2 ≤ N := by
  constructor
  · by_contra h
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact hm.ne (by simp)
    · exact hm.not_adj (adj_zero_one hH)
  · by_contra h
    have : a = N - 1 := by omega
    subst this
    exact hm.not_adj (adj_last_zero hH).symm

/-- **Claim A** (for `0`). If the metamours of `0` are at positions `a < b`, then `0` is adjacent
to its fellows `1, …, a − 1` and `b + 1, …, N − 1`. -/
theorem claimA {a b : ℕ} (hab : a < b) (hb : b < N) (hma : G.IsMetamour 0 (a : Fin N))
    (hmb : G.IsMetamour 0 (b : Fin N)) :
    (∀ k, 1 ≤ k → k < a → G.Adj 0 (k : Fin N)) ∧ (∀ k, b < k → k < N → G.Adj 0 (k : Fin N)) := by
  have hne : (a : Fin N) ≠ (b : Fin N) := cast_ne (by omega) hb (by omega)
  have meta2 : ∀ k, k < N → G.IsMetamour 0 (k : Fin N) → k = a ∨ k = b := fun k hk hm => by
    rcases L9.meta_eq_or h₂ hma hmb hne hm with h | h
    · exact Or.inl ((cast_inj hk (by omega)).mp h)
    · exact Or.inr ((cast_inj hk hb).mp h)
  constructor
  · intro k hk1 hka
    by_contra hn
    obtain ⟨j, h1, h2, h3, h4⟩ := exists_up (P := fun i => G.Adj 0 (i : Fin N)) (s := 1) (t := k)
      hk1 (adj_zero_one hH) hn
    rcases meta2 (j + 1) (by omega) (meta_of_up hH (by omega) h3 h4) with h | h <;> omega
  · intro k hbk hk
    by_contra hn
    have hl := adj_last_zero hH
    rw [G.adj_comm] at hl
    obtain ⟨j, h1, h2, h3, h4⟩ := exists_down (P := fun i => G.Adj 0 (i : Fin N)) (s := N - 1)
      (t := k) (by omega) hl hn
    rcases meta2 (j - 1) (by omega) (meta_of_down hH (by omega) (by omega) h3 h4) with h | h <;>
      omega

/-- **Claim B** (for `0`). If `0` is adjacent to one of its opponents (positions strictly between
its metamours `a < b`), then to all of them. -/
theorem claimB {a b : ℕ} (hab : a < b) (hb : b < N) (hma : G.IsMetamour 0 (a : Fin N))
    (hmb : G.IsMetamour 0 (b : Fin N)) {k k' : ℕ} (hk : a < k ∧ k < b) (hk' : a < k' ∧ k' < b)
    (hadj : G.Adj 0 (k : Fin N)) : G.Adj 0 (k' : Fin N) := by
  have hne : (a : Fin N) ≠ (b : Fin N) := cast_ne (by omega) hb (by omega)
  have meta2 : ∀ k, k < N → G.IsMetamour 0 (k : Fin N) → k = a ∨ k = b := fun k hk hm => by
    rcases L9.meta_eq_or h₂ hma hmb hne hm with h | h
    · exact Or.inl ((cast_inj hk (by omega)).mp h)
    · exact Or.inr ((cast_inj hk hb).mp h)
  have h2a := (meta_pos hH (by omega) hma).1
  by_contra hn
  rcases le_total k k' with hle | hle
  · obtain ⟨j, h1, h2, h3, h4⟩ := exists_up (P := fun i => G.Adj 0 (i : Fin N)) hle hadj hn
    rcases meta2 (j + 1) (by omega) (meta_of_up hH (by omega) h3 h4) with h | h <;> omega
  · obtain ⟨j, h1, h2, h3, h4⟩ := exists_down (P := fun i => G.Adj 0 (i : Fin N)) hle hadj hn
    rcases meta2 (j - 1) (by omega) (meta_of_down hH (by omega) (by omega) h3 h4) with h | h <;>
      omega

/-- **Claim C.** If `deg 0 < N − 3` and the metamours of `0` are at `a < b`, then `0` has an
opponent and is adjacent to none of its opponents. -/
theorem claimC (hdeg : G.ndeg 0 + 3 < N) {a b : ℕ} (hab : a < b) (hb : b < N)
    (hma : G.IsMetamour 0 (a : Fin N)) (hmb : G.IsMetamour 0 (b : Fin N)) :
    a + 1 < b ∧ ∀ k, a < k → k < b → ¬ G.Adj 0 (k : Fin N) := by
  classical
  have hA := claimA hH h₂ hab hb hma hmb
  have h2a := (meta_pos hH (by omega) hma).1
  -- some opponent is not adjacent to `0`, otherwise `deg 0 ≥ N − 3`
  have hex : ∃ k, a < k ∧ k < b ∧ ¬ G.Adj 0 (k : Fin N) := by
    by_contra hno
    push Not at hno
    have hsub : (Set.univ \ {0, (a : Fin N), (b : Fin N)} : Set (Fin N)) ⊆ G.neighborSet 0 := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_and, not_or] at hx
      rw [mem_neighborSet, eq_cast x]
      have hxN := x.isLt
      have h0 : x.val ≠ 0 := fun h => hx.1 (Fin.ext h)
      have ha : x.val ≠ a := fun h => hx.2.1 (by rw [eq_cast x, h])
      have hb' : x.val ≠ b := fun h => hx.2.2 (by rw [eq_cast x, h])
      rcases Nat.lt_or_gt_of_ne ha with h | h
      · exact hA.1 _ (by omega) h
      · rcases Nat.lt_or_gt_of_ne hb' with h' | h'
        · exact hno _ h h'
        · exact hA.2 _ h' hxN
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hne1 : (0 : Fin N) ≠ (a : Fin N) := Ne.symm (cast_ne_zero (by omega) (by omega))
    have hne2 : (0 : Fin N) ≠ (b : Fin N) := Ne.symm (cast_ne_zero hb (by omega))
    have hne3 : (a : Fin N) ≠ (b : Fin N) := cast_ne (by omega) hb (by omega)
    rw [Set.ncard_sdiff (by simp), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      Set.ncard_insert_of_notMem (by simp [hne1, hne2]), Set.ncard_pair hne3] at hc
    simp only [ndeg] at hdeg
    omega
  obtain ⟨k₀, hk₀a, hk₀b, hk₀⟩ := hex
  exact ⟨by omega, fun k hka hkb hk => hk₀ (claimB hH h₂ hab hb hma hmb ⟨hka, hkb⟩ ⟨hk₀a, hk₀b⟩ hk)⟩

end Ham

/-! ### Claims A and B for an arbitrary vertex (by rotation) -/

section Rot

variable (hH : ∀ i, G.Adj i (i + 1)) (h₂ : G.IsMetamourRegular 2)
include hH h₂

omit hH h₂ in
theorem rot_meta {c x : ℕ} :
    (G.comap (Equiv.addRight (c : Fin N))).IsMetamour 0 (x : Fin N) ↔
      G.IsMetamour (c : Fin N) ((c + x : ℕ) : Fin N) := by
  rw [← (Iso.comap (Equiv.addRight (c : Fin N)) G).isMetamour_iff]
  change G.IsMetamour (0 + (c : Fin N)) ((x : Fin N) + (c : Fin N)) ↔ _
  rw [zero_add, show (x : Fin N) + (c : Fin N) = ((c + x : ℕ) : Fin N) by push_cast; ring]

/-- **Claim A** for the vertex at position `c`, with metamours at relative positions `a < b`. -/
theorem claimA_at {c a b : ℕ} (hab : a < b) (hb : b < N)
    (hma : G.IsMetamour (c : Fin N) ((c + a : ℕ) : Fin N))
    (hmb : G.IsMetamour (c : Fin N) ((c + b : ℕ) : Fin N)) :
    (∀ k, 1 ≤ k → k < a → G.Adj (c : Fin N) ((c + k : ℕ) : Fin N)) ∧
      (∀ k, b < k → k < N → G.Adj (c : Fin N) ((c + k : ℕ) : Fin N)) := by
  have hH' := ham_comap_addRight hH (c : Fin N)
  have h₂' := (Iso.comap (Equiv.addRight (c : Fin N)) G).isMetamourRegular_iff.mp h₂
  have hA := claimA hH' h₂' hab hb (rot_meta.mpr hma) (rot_meta.mpr hmb)
  have key : ∀ k : ℕ, (G.comap (Equiv.addRight (c : Fin N))).Adj 0 (k : Fin N) →
      G.Adj (c : Fin N) ((c + k : ℕ) : Fin N) := fun k h => by
    change G.Adj (0 + (c : Fin N)) ((k : Fin N) + (c : Fin N)) at h
    rwa [zero_add, show (k : Fin N) + (c : Fin N) = ((c + k : ℕ) : Fin N) by push_cast; ring] at h
  exact ⟨fun k h1 h2 => key k (hA.1 k h1 h2), fun k h1 h2 => key k (hA.2 k h1 h2)⟩

/-- **Claim B** for the vertex at position `c`, with metamours at relative positions `a < b`. -/
theorem claimB_at {c a b : ℕ} (hab : a < b) (hb : b < N)
    (hma : G.IsMetamour (c : Fin N) ((c + a : ℕ) : Fin N))
    (hmb : G.IsMetamour (c : Fin N) ((c + b : ℕ) : Fin N)) {k k' : ℕ} (hk : a < k ∧ k < b)
    (hk' : a < k' ∧ k' < b) (hadj : G.Adj (c : Fin N) ((c + k : ℕ) : Fin N)) :
    G.Adj (c : Fin N) ((c + k' : ℕ) : Fin N) := by
  have hH' := ham_comap_addRight hH (c : Fin N)
  have h₂' := (Iso.comap (Equiv.addRight (c : Fin N)) G).isMetamourRegular_iff.mp h₂
  have e : ∀ k : ℕ, (G.comap (Equiv.addRight (c : Fin N))).Adj 0 (k : Fin N) ↔
      G.Adj (c : Fin N) ((c + k : ℕ) : Fin N) := fun k => by
    change G.Adj (0 + (c : Fin N)) ((k : Fin N) + (c : Fin N)) ↔ _
    rw [zero_add, show (k : Fin N) + (c : Fin N) = ((c + k : ℕ) : Fin N) by push_cast; ring]
  exact (e k').mp (claimB hH' h₂' hab hb (rot_meta.mpr hma) (rot_meta.mpr hmb)
    hk hk' ((e k).mpr hadj))

end Rot

/-! ### Claim L: the final graph -/

theorem fin7_cases (x : Fin 7) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  revert x; decide

/-- **Claim L.** With all edges and non-edges determined, `G = H₇ᵇ`. -/
theorem lemma92_seven {G : SimpleGraph (Fin 7)} (hH : ∀ i, G.Adj i (i + 1))
    (n02 : ¬ G.Adj 0 2) (n03 : ¬ G.Adj 0 3) (n04 : ¬ G.Adj 0 4) (a05 : G.Adj 0 5)
    (n13 : ¬ G.Adj 1 3) (a14 : G.Adj 1 4) (a15 : G.Adj 1 5) (n16 : ¬ G.Adj 1 6)
    (a24 : G.Adj 2 4) (n25 : ¬ G.Adj 2 5) (n26 : ¬ G.Adj 2 6) (n35 : ¬ G.Adj 3 5)
    (n36 : ¬ G.Adj 3 6) (n46 : ¬ G.Adj 4 6) : Nonempty (G ≃g H7b) := by
  have hH' : ∀ i j : Fin 7, j = i + 1 → G.Adj i j := fun i j h => h ▸ hH i
  have a01 := hH' 0 1 (by decide); have a12 := hH' 1 2 (by decide)
  have a23 := hH' 2 3 (by decide); have a34 := hH' 3 4 (by decide)
  have a45 := hH' 4 5 (by decide); have a56 := hH' 5 6 (by decide)
  have a60 := hH' 6 0 (by decide)
  have a10 := a01.symm; have a21 := a12.symm; have a32 := a23.symm; have a43 := a34.symm
  have a54 := a45.symm; have a65 := a56.symm; have a06 := a60.symm; have a50 := a05.symm
  have a41 := a14.symm; have a51 := a15.symm; have a42 := a24.symm
  have n20 : ¬ G.Adj 2 0 := fun h => n02 h.symm
  have n30 : ¬ G.Adj 3 0 := fun h => n03 h.symm
  have n40 : ¬ G.Adj 4 0 := fun h => n04 h.symm
  have n31 : ¬ G.Adj 3 1 := fun h => n13 h.symm
  have n61 : ¬ G.Adj 6 1 := fun h => n16 h.symm
  have n52 : ¬ G.Adj 5 2 := fun h => n25 h.symm
  have n62 : ¬ G.Adj 6 2 := fun h => n26 h.symm
  have n53 : ¬ G.Adj 5 3 := fun h => n35 h.symm
  have n63 : ¬ G.Adj 6 3 := fun h => n36 h.symm
  have n64 : ¬ G.Adj 6 4 := fun h => n46 h.symm
  let p : Fin 7 ≃ Fin 7 :=
    ⟨![1, 3, 5, 6, 2, 0, 4], ![5, 0, 4, 1, 6, 2, 3], by decide, by decide⟩
  refine ⟨⟨p, fun {a b} => ?_⟩⟩
  rcases fin7_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (symm; adj_case)

/-! ### Claims C–L -/

section Core

variable (hH : ∀ i, G.Adj i (i + 1)) (h₂ : G.IsMetamourRegular 2)
  (hM : G.metamourGraph.Connected)
include hH h₂ hM

/-- **Claims C–L.** If `deg 0 < N − 3` and the metamours of `0` are at positions `a < b` with
`b + 3 ≤ N` (the fellow `b + 1` is not `N − 1`), then `G = H₇ᵇ`. -/
theorem lemma92_core (hdeg : G.ndeg 0 + 3 < N) {a b : ℕ} (hab : a < b) (hbN : b + 3 ≤ N)
    (hma : G.IsMetamour 0 (a : Fin N)) (hmb : G.IsMetamour 0 (b : Fin N)) :
    Nonempty (G ≃g H7b) := by
  have hb : b < N := by omega
  have h2a := (meta_pos hH (by omega) hma).1
  -- **C.** `0` is adjacent to its fellows and to none of its opponents
  obtain ⟨hab1, hC⟩ := claimC hH h₂ hdeg hab hb hma hmb
  have hA := claimA hH h₂ hab hb hma hmb
  have meta0 : ∀ k, k < N → G.IsMetamour 0 (k : Fin N) → k = a ∨ k = b := fun k hk hm => by
    rcases L9.meta_eq_or h₂ hma hmb (cast_ne (by omega) hb (by omega)) hm with h | h
    · exact Or.inl ((cast_inj hk (by omega)).mp h)
    · exact Or.inr ((cast_inj hk hb).mp h)
  have adjS : ∀ k : ℕ, G.Adj (k : Fin N) ((k + 1 : ℕ) : Fin N) := fun k => adj_succ hH
  have adjP : ∀ k : ℕ, 1 ≤ k → G.Adj ((k - 1 : ℕ) : Fin N) (k : Fin N) := fun k hk => by
    have := adjS (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  -- **D.** No opponent is adjacent to a fellow.
  have hD : ∀ j i, a < j → j < b → (1 ≤ i ∧ i < a ∨ b < i ∧ i < N) →
      ¬ G.Adj (j : Fin N) (i : Fin N) := by
    intro j i hj1 hj2 hi hji
    have h0i : G.Adj 0 (i : Fin N) := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hA.1 i h1 h2
      · exact hA.2 i h1 h2
    have hm : G.IsMetamour 0 (j : Fin N) :=
      L9.mk_meta (Ne.symm (cast_ne_zero (by omega) (by omega))) (hC j hj1 hj2) h0i hji.symm
    rcases meta0 j (by omega) hm with h | h <;> omega
  -- **E.** `b − 1, b + 1` and `a − 1, a + 1` are metamours.
  have mE1 : G.IsMetamour ((b - 1 : ℕ) : Fin N) ((b + 1 : ℕ) : Fin N) :=
    L9.mk_meta (cast_ne (by omega) (by omega) (by omega))
      (hD (b - 1) (b + 1) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
      (adjP b (by omega)) (adjS b)
  have mE2 : G.IsMetamour ((a - 1 : ℕ) : Fin N) ((a + 1 : ℕ) : Fin N) :=
    L9.mk_meta (cast_ne (by omega) (by omega) (by omega))
      (fun h => hD (a + 1) (a - 1) (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) h.symm)
      (adjP a (by omega)) (adjS a)
  -- **F.** `b` and `b + 2` are metamours.
  have mF : G.IsMetamour (b : Fin N) ((b + 2 : ℕ) : Fin N) := by
    have hnot : ¬ G.Adj (b : Fin N) ((b + 2 : ℕ) : Fin N) := by
      intro hbb
      have m2 : G.IsMetamour ((b - 1 : ℕ) : Fin N) ((b + 2 : ℕ) : Fin N) :=
        L9.mk_meta (cast_ne (by omega) (by omega) (by omega))
          (hD (b - 1) (b + 2) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
          (adjP b (by omega)) hbb
      -- every vertex but `b + 1, b + 2` is a fellow of `b − 1`, in particular `0`
      have hA' := claimA_at hH h₂ (c := b - 1) (a := 2) (b := 3) (by omega) (by omega)
        (by rwa [show b - 1 + 2 = b + 1 by omega]) (by rwa [show b - 1 + 3 = b + 2 by omega])
      have := hA'.2 (N - b + 1) (by omega) (by omega)
      rw [show b - 1 + (N - b + 1) = N by omega, Fin.natCast_self] at this
      exact hC (b - 1) (by omega) (by omega) this.symm
    have := adjS (b + 1)
    rw [show b + 1 + 1 = b + 2 by omega] at this
    exact L9.mk_meta (cast_ne hb (by omega) (by omega)) hnot (adjS b) this
  -- **G.** `b` is adjacent to `1, …, b − 1`.
  have hG : ∀ k, 1 ≤ k → k < b → G.Adj (b : Fin N) (k : Fin N) := by
    have hA' := claimA_at hH h₂ (c := b) (a := 2) (b := N - b) (by omega) (by omega) mF
      (by rw [show b + (N - b) = N by omega, Fin.natCast_self]; exact hmb.symm)
    intro k hk1 hkb
    have := hA'.2 (N - b + k) (by omega) (by omega)
    rwa [show b + (N - b + k) = N + k by omega, Nat.cast_add, Fin.natCast_self, zero_add] at this
  -- **H.** `a = 2`, and `1` is a metamour of `b − 1`.
  have hmi : ∀ i, 1 ≤ i → i < a → G.IsMetamour ((b - 1 : ℕ) : Fin N) (i : Fin N) :=
    fun i h1 h2 => L9.mk_meta (cast_ne (by omega) (by omega) (by omega))
      (hD (b - 1) i (by omega) (by omega) (Or.inl ⟨h1, h2⟩)) (adjP b (by omega))
      (hG i h1 (by omega))
  have ha2 : a = 2 := by
    by_contra h
    exact L9.three_meta h₂ (hmi 1 le_rfl (by omega)) (hmi 2 (by omega) (by omega)) mE1
      (cast_ne (by omega) (by omega) (by omega)) (cast_ne (by omega) (by omega) (by omega))
      (cast_ne (by omega) (by omega) (by omega))
  subst ha2
  have mH := hmi 1 le_rfl (by omega)
  -- **I.** `b = 4`: otherwise `b − 1, b + 1, 3, 1` is a `4`-cycle of the metamour graph.
  have hb4 : b = 4 := by
    by_contra h
    have m3 : G.IsMetamour ((3 : ℕ) : Fin N) ((b + 1 : ℕ) : Fin N) :=
      L9.mk_meta (cast_ne (by omega) (by omega) (by omega))
        (hD 3 (b + 1) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
        (hG 3 (by omega) (by omega)).symm (adjS b)
    rcases L9.mcycle4 h₂ hM mE1 m3.symm mE2.symm mH.symm
        (cast_ne (by omega) (by omega) (by omega)) (cast_ne (by omega) (by omega) (by omega))
        0 with h | h | h | h <;>
      exact cast_ne_zero (by omega) (by omega) h.symm
  subst hb4
  -- **J.** `2` and `5` are metamours, and `2` is not adjacent to `6, …, N − 1`.
  have nJ : ∀ i, 6 ≤ i → i < N → ¬ G.Adj ((2 : ℕ) : Fin N) (i : Fin N) := by
    intro i hi hiN h
    have m : G.IsMetamour ((3 : ℕ) : Fin N) (i : Fin N) :=
      L9.mk_meta (cast_ne (by omega) hiN (by omega))
        (hD 3 i (by omega) (by omega) (Or.inr ⟨by omega, hiN⟩)) (adjS 2).symm h
    rcases L9.meta_eq_or h₂ mE2.symm mE1 (cast_ne (by omega) (by omega) (by omega)) m with h | h
    · exact absurd ((cast_inj hiN (by omega)).mp h) (by omega)
    · exact absurd ((cast_inj hiN (by omega)).mp h) (by omega)
  have n25 : ¬ G.Adj ((2 : ℕ) : Fin N) ((5 : ℕ) : Fin N) := by
    intro h
    have m26 : G.IsMetamour ((2 : ℕ) : Fin N) ((6 : ℕ) : Fin N) :=
      L9.mk_meta (cast_ne (by omega) (by omega) (by omega)) (nJ 6 le_rfl (by omega)) h (adjS 5)
    rcases L9.mcycle4 h₂ hM hma.symm hmb mF m26.symm
        (cast_ne (by omega) (by omega) (by omega))
        (Ne.symm (cast_ne_zero (by omega) (by omega))) ((1 : ℕ) : Fin N) with h | h | h | h
    · exact absurd ((cast_inj (by omega) (by omega)).mp h) (by omega)
    · exact cast_ne_zero (by omega) (by omega) h
    · exact absurd ((cast_inj (by omega) (by omega)).mp h) (by omega)
    · exact absurd ((cast_inj (by omega) (by omega)).mp h) (by omega)
  have m25 : G.IsMetamour ((2 : ℕ) : Fin N) ((5 : ℕ) : Fin N) :=
    L9.mk_meta (cast_ne (by omega) (by omega) (by omega)) n25 (hG 2 (by omega) (by omega)).symm
      (adjS 4)
  -- **K.** `N = 7`; the metamours of `1` are `3` and `6`, and `1` is adjacent to all others.
  have m13 : G.IsMetamour ((1 : ℕ) : Fin N) ((3 : ℕ) : Fin N) := mH.symm
  obtain ⟨m, hm, hm3⟩ : ∃ m, G.IsMetamour ((1 : ℕ) : Fin N) m ∧ m ≠ ((3 : ℕ) : Fin N) := by
    obtain ⟨x, y, hxy, hx, hy⟩ := L9.exists_two_meta h₂ ((1 : ℕ) : Fin N)
    by_cases hx3 : x = ((3 : ℕ) : Fin N)
    · exact ⟨y, hy, fun h => hxy (hx3.trans h.symm)⟩
    · exact ⟨x, hx, hx3⟩
  have hmeq : m = ((m.val : ℕ) : Fin N) := eq_cast m
  have hmN := m.isLt
  have hm5 : 5 ≤ m.val := by
    rw [hmeq] at hm hm3
    by_contra h
    rcases (show m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 by omega) with
      h | h | h | h | h <;> rw [h] at hm hm3
    · exact hm.not_adj (by simpa using (adjS 0).symm)
    · exact hm.ne rfl
    · exact hm.not_adj (adjS 1)
    · exact hm3 rfl
    · exact hm.not_adj (hG 1 le_rfl (by omega)).symm
  have hm' : G.IsMetamour ((1 : ℕ) : Fin N) ((1 + (m.val - 1) : ℕ) : Fin N) := by
    rw [show 1 + (m.val - 1) = m.val by omega, ← hmeq]; exact hm
  have hA1 := claimA_at hH h₂ (c := 1) (a := 2) (b := m.val - 1) (by omega) (by omega) m13 hm'
  have a14 : G.Adj ((1 : ℕ) : Fin N) ((1 + 3 : ℕ) : Fin N) := (hG 1 le_rfl (by omega)).symm
  have all1 : ∀ k, 2 ≤ k → k < N → k ≠ 3 → k ≠ m.val →
      G.Adj ((1 : ℕ) : Fin N) (k : Fin N) := by
    intro k hk2 hkN hk3 hkm
    have e : ((1 + (k - 1) : ℕ) : Fin N) = (k : Fin N) := by rw [show 1 + (k - 1) = k by omega]
    rw [← e]
    rcases (show k - 1 < 2 ∨ (2 < k - 1 ∧ k - 1 < m.val - 1) ∨ m.val - 1 < k - 1 by omega) with
      h | h | h
    · exact hA1.1 (k - 1) (by omega) h
    · exact claimB_at hH h₂ (c := 1) (a := 2) (b := m.val - 1) (by omega) (by omega) m13 hm'
        (k := 3) ⟨by omega, by omega⟩ h a14
    · exact hA1.2 (k - 1) h (by omega)
  have nK : ∀ i, 6 ≤ i → i < N → ¬ G.Adj ((1 : ℕ) : Fin N) (i : Fin N) := by
    intro i hi hiN h
    have m2i : G.IsMetamour ((2 : ℕ) : Fin N) (i : Fin N) :=
      L9.mk_meta (cast_ne (by omega) hiN (by omega)) (nJ i hi hiN) (adjS 1).symm h
    rcases L9.meta_eq_or h₂ hma.symm m25 (Ne.symm (cast_ne_zero (by omega) (by omega))) m2i with
      h | h
    · exact cast_ne_zero hiN (by omega) h
    · exact absurd ((cast_inj hiN (by omega)).mp h) (by omega)
  have hm6 : m.val = 6 := by
    by_contra h6
    exact nK 6 le_rfl (by omega) (all1 6 (by omega) (by omega) (by omega) (Ne.symm h6))
  have hN7 : N = 7 := by
    by_contra h
    exact nK 7 (by omega) (by omega) (all1 7 (by omega) (by omega) (by omega) (by omega))
  have m16 : G.IsMetamour ((1 : ℕ) : Fin N) ((6 : ℕ) : Fin N) := by
    rw [hmeq, hm6] at hm; exact hm
  have a15 := all1 5 (by omega) (by omega) (by omega) (by omega)
  subst hN7
  -- **L.** All edges and non-edges are determined: `G = H₇ᵇ`.
  exact lemma92_seven hH hma.not_adj (hC 3 (by omega) (by omega)) hmb.not_adj
    (hA.2 5 (by omega) (by omega)) m13.not_adj a14 a15 m16.not_adj
    (hG 2 (by omega) (by omega)).symm n25 (nJ 6 le_rfl (by omega)) mE1.not_adj
    (hD 3 6 (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)) mF.not_adj

end Core

/-! ### Without loss of generality: reflection -/

theorem ham_comap_neg (hH : ∀ i, G.Adj i (i + 1)) :
    ∀ i, (G.comap (Equiv.neg (Fin N))).Adj i (i + 1) := by
  intro i
  change G.Adj (-i) (-(i + 1))
  have := hH (-i - 1)
  rw [show -i - 1 + 1 = -i by ring] at this
  rw [show -(i + 1) = -i - 1 by ring]
  exact this.symm

/-- **Lemma 9.2, Fin version.** `0, 1, …, N − 1` is a cycle of `G` and `2 < deg 0 < N − 3`. -/
theorem lemma92_fin (hH : ∀ i, G.Adj i (i + 1)) (h₂ : G.IsMetamourRegular 2)
    (hM : G.metamourGraph.Connected) (hlo : 2 < G.ndeg 0) (hhi : G.ndeg 0 + 3 < N) :
    Nonempty (G ≃g H7b) := by
  -- the metamours of `0` at positions `a < b`
  obtain ⟨a, b, hab, hb, hma, hmb⟩ : ∃ a b, a < b ∧ b < N ∧ G.IsMetamour 0 (a : Fin N) ∧
      G.IsMetamour 0 (b : Fin N) := by
    obtain ⟨x, y, hxy, hx, hy⟩ := L9.exists_two_meta h₂ (0 : Fin N)
    rw [eq_cast x] at hx
    rw [eq_cast y] at hy
    rcases Nat.lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
    · exact ⟨x.val, y.val, h, y.isLt, hx, hy⟩
    · exact ⟨y.val, x.val, h, x.isLt, hy, hx⟩
  have hb2 := (meta_pos hH hb hmb).2
  have ha2 := (meta_pos hH (by omega) hma).1
  by_cases hb3 : b + 3 ≤ N
  · exact lemma92_core hH h₂ hM hhi hab hb3 hma hmb
  -- otherwise `b = N − 2`; then `deg 0 > 2` forces `a ≥ 3`, and we reflect
  obtain ⟨-, hC⟩ := claimC hH h₂ hhi hab hb hma hmb
  have hA := claimA hH h₂ hab hb hma hmb
  have ha3 : 3 ≤ a := by
    by_contra h
    have hsub : G.neighborSet 0 ⊆ {((1 : ℕ) : Fin N), ((N - 1 : ℕ) : Fin N)} := by
      intro x hx
      rw [mem_neighborSet, eq_cast x] at hx
      have hxN := x.isLt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [eq_cast x]
      by_cases h0 : x.val = 0
      · rw [h0] at hx; exact absurd hx (by simp)
      by_cases h1 : x.val = 1
      · left; rw [h1]
      by_cases hl : x.val = N - 1
      · right; rw [hl]
      exfalso
      by_cases hxa : x.val = a
      · rw [hxa] at hx; exact hma.not_adj hx
      by_cases hxb : x.val = b
      · rw [hxb] at hx; exact hmb.not_adj hx
      exact hC x.val (by omega) (by omega) hx
    have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    simp only [Set.ncard_singleton] at this
    simp only [ndeg] at hlo
    omega
  -- the reflected graph
  set Gr := G.comap (Equiv.neg (Fin N))
  let ir : Gr ≃g G := Iso.comap (Equiv.neg (Fin N)) G
  have hmeta : ∀ k, k < N → (G.IsMetamour 0 (k : Fin N) ↔ Gr.IsMetamour 0 ((N - k : ℕ) : Fin N)) :=
    fun k hk => by
      rw [← ir.isMetamour_iff]
      change _ ↔ G.IsMetamour (-0) (-((N - k : ℕ) : Fin N))
      rw [neg_zero, Nat.cast_sub hk.le, Fin.natCast_self, zero_sub, neg_neg]
  have hdeg : Gr.ndeg 0 = G.ndeg 0 := by
    have := Iso.ncard_neighborSet ir 0
    change (G.neighborSet (-0)).ncard = _ at this
    rw [neg_zero] at this
    exact this.symm
  obtain ⟨f⟩ := lemma92_core (G := Gr) (ham_comap_neg hH)
    (ir.isMetamourRegular_iff.mp h₂) (ir.metamourGraph.connected_iff.mpr hM) (by rw [hdeg]; exact hhi)
    (a := N - b) (b := N - a) (by omega) (by omega) ((hmeta b hb).mp hmb) ((hmeta a (by omega)).mp hma)
  exact ⟨ir.symm.trans f⟩

end L92

/-- **Lemma 9.2** (direct proof as in the paper). Let `G` be a connected `2`-metamour-regular graph
with `n` vertices whose metamour graph equals `C_n`, that contains a cycle of length `n`, and that
has a vertex of degree larger than `2` and smaller than `n − 3`. Then `G = H₇ᵇ`. -/
theorem lemma92_direct {V : Type*} [Fintype V] {G : SimpleGraph V} (_hG : G.Connected)
    (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (hC : G.ContainsCycle (Fintype.card V))
    (hv : ∃ v, 2 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard < Fintype.card V - 3) :
    Nonempty (G ≃g H7b) := by
  obtain ⟨v, hv₁, hv₂⟩ := hv
  have : Nonempty V := ⟨v⟩
  have hM := metamourGraph_connected_of_iso hMC
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨e, hH⟩ := exists_ham_model (G := G) (by omega) hC
  set G₁ := G.comap e
  let i₁ : G₁ ≃g G := Iso.comap e G
  set G₂ := G₁.comap (Equiv.addRight (e.symm v))
  let i₂ : G₂ ≃g G₁ := Iso.comap (Equiv.addRight (e.symm v)) G₁
  let j : G₂ ≃g G := i₂.trans i₁
  have hdeg : G₂.ndeg 0 = (G.neighborSet v).ncard := by
    have := Iso.ncard_neighborSet j 0
    change (G.neighborSet (e (0 + e.symm v))).ncard = _ at this
    rw [zero_add, Equiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨f⟩ := L92.lemma92_fin (G := G₂) (ham_comap_addRight hH _) (j.isMetamourRegular_iff.mp h₂)
    (j.metamourGraph.connected_iff.mpr hM) (by rw [hdeg]; exact hv₁) (by rw [hdeg]; omega)
  exact ⟨j.symm.trans f⟩

end SimpleGraph
