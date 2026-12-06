module

public import MetamourGraphs.Lemma92Direct

/-!
# Lemma 9.1: direct proof following the paper

`G` is a connected `2`-metamour-regular graph whose metamour graph is `C_n`, which is not a tree
and does not contain a cycle of length `n`. We take a longest cycle `γ = (γ 0, …, γ (r − 1))`
(`r < n`) and follow the claims A–I of the paper. Indices of the cycle are in `Fin r`; the paper's
`v_i` is `γ (i − 1)`.

Two places of the paper's proof are completed:

* **Claim A, `r = 4`.** The paper uses the `5`-cycle `(u, v₁, v₂, v₄, v₃)`, which needs the edge
  `v₂ v₄`. It exists: otherwise `u, v₂, v₄` would form a triangle in the metamour graph.
* **Claim D.** If no further vertex is adjacent to `v₂` (the paper: "there needs to be a path from
  `v₃'` to `w`"), we argue locally: then `w` has exactly one further neighbour `m`, the second
  metamour of `v₁`, and `m` is a leaf with only one metamour.

A small omission is filled as well: in Claim H (case "exactly one chord") the paper does not rule
out further vertices at `v₂` and `v₅`; each of them would be a third metamour of `v₁`.
-/

@[expose] public section

namespace SimpleGraph

namespace L91

open scoped Fin.CommRing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### Cycles as maps `Fin r → V` -/

omit [Fintype V] [DecidableEq V] in
/-- A cycle given by an injective map along which consecutive vertices are adjacent. -/
theorem containsCycle_of_fn {m : ℕ} [NeZero m] (hm : 2 ≤ m) (g : Fin m → V)
    (hinj : Function.Injective g) (hadj : ∀ i, G.Adj (g i) (g (i + 1))) : G.ContainsCycle m := by
  refine ⟨⟨g, fun {a b} h => ?_⟩, hinj⟩
  rcases (cycleGraph_adj_iff' hm).mp h with rfl | rfl
  · have := hadj (a - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  · exact hadj a

omit [Fintype V] [DecidableEq V] in
/-- A cycle of length `m` as a map. -/
theorem fn_of_containsCycle {m : ℕ} [NeZero m] (hm : 2 ≤ m) (h : G.ContainsCycle m) :
    ∃ g : Fin m → V, Function.Injective g ∧ ∀ i, G.Adj (g i) (g (i + 1)) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, fun i => f.map_adj ((cycleGraph_adj_iff' hm).mpr (Or.inr rfl))⟩

omit [Fintype V] [DecidableEq V] in
/-- Rotation of a cycle. -/
theorem rot_adj {r : ℕ} [NeZero r] {γ : Fin r → V} (hadj : ∀ i, G.Adj (γ i) (γ (i + 1)))
    (c : Fin r) : ∀ i, G.Adj (γ (i + c)) (γ (i + 1 + c)) := fun i => by
  rw [show i + 1 + c = i + c + 1 by ring]; exact hadj _

omit [Fintype V] [DecidableEq V] in
/-- Reflection of a cycle. -/
theorem refl_adj {r : ℕ} [NeZero r] {γ : Fin r → V} (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) :
    ∀ i, G.Adj (γ (-i)) (γ (-(i + 1))) := fun i => by
  have := hadj (-i - 1)
  rw [show -i - 1 + 1 = -i by ring] at this
  rw [show -(i + 1) = -i - 1 by ring]
  exact this.symm

omit [Fintype V] [DecidableEq V] in
/-- **Inserting a vertex.** If `u` is not on the cycle and adjacent to two consecutive cycle
vertices, there is a cycle of length `r + 1`. -/
theorem insert_cycle {r : ℕ} [NeZero r] (hr : 2 ≤ r) {γ : Fin r → V}
    (hinj : Function.Injective γ) (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) {u : V}
    (hu : ∀ i, γ i ≠ u) (i : Fin r) (h1 : G.Adj (γ i) u) (h2 : G.Adj u (γ (i + 1))) :
    G.ContainsCycle (r + 1) := by
  -- rotate so that the insertion point is between `r − 1` and `0`
  set δ : Fin r → V := fun k => γ (k + (i + 1))
  have δinj : Function.Injective δ := fun a b h => add_right_cancel (hinj h)
  have δadj : ∀ k, G.Adj (δ k) (δ (k + 1)) := rot_adj hadj (i + 1)
  have δlast : δ (-1) = γ i := by simp only [δ]; congr 1; ring
  have δ0 : δ 0 = γ (i + 1) := by simp only [δ, zero_add]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let g : Fin (m + 1 + 1) → V := fun k => if h : k.val < m + 1 then δ ⟨k.val, h⟩ else u
  have glast : g (Fin.last (m + 1)) = u := by simp [g]
  refine containsCycle_of_fn (by omega) g ?_ ?_
  · intro a b hab
    by_cases ha : a.val < m + 1 <;> by_cases hb : b.val < m + 1 <;> simp only [g, ha, hb,
      dite_true, dite_false] at hab
    · exact Fin.ext (by simpa using congrArg Fin.val (δinj hab))
    · exact absurd hab (hu _)
    · exact absurd hab.symm (hu _)
    · exact Fin.ext (by omega)
  · intro k
    by_cases hk : k = Fin.last (m + 1)
    · subst hk
      rw [Fin.last_add_one, glast]
      have : g 0 = δ 0 := by simp [g]
      rw [this, δ0]
      exact h2
    by_cases hk' : k.val = m
    · have e1 : g k = γ i := by
        rw [← δlast]
        simp only [g, show k.val < m + 1 by omega, dite_true]
        congr 1
        ext
        simp [hk', Fin.coe_neg_one]
      have e2 : k + 1 = Fin.last (m + 1) := by
        ext; rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp only [Fin.val_last]; omega)]
        simp [hk']
      rw [e1, e2, glast]
      exact h1
    · have hk1 : k.val < m := by
        have := k.isLt
        have : k.val ≠ m + 1 := fun h => hk (Fin.ext (by simpa using h))
        omega
      have e1 : g k = δ ⟨k.val, by omega⟩ := by
        simp only [g]; rw [dif_pos (show k.val < m + 1 by omega)]
      have hv : (k + 1).val = k.val + 1 := Fin.val_add_one_of_lt (by
        rw [Fin.lt_def]; simp only [Fin.val_last]; omega)
      have e2 : g (k + 1) = δ (⟨k.val, by omega⟩ + 1) := by
        have h' : (k + 1).val < m + 1 := by omega
        simp only [g]; rw [dif_pos h']
        congr 1
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (i := (⟨k.val, by omega⟩ : Fin (m + 1)))
          (by rw [Fin.lt_def]; simp only [Fin.val_last]; omega)]
        exact hv
      rw [e1, e2]
      exact δadj _

/-! ### Explicit small cycles and labellings -/

section Vec

variable {W : Type*} {H : SimpleGraph W}

theorem inj4 {a b c d : W} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h12 : b ≠ c) (h13 : b ≠ d)
    (h23 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp at h ⊢ <;>
    first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem inj5 {a b c d e : W} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e)
    (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e) (h23 : c ≠ d) (h24 : c ≠ e) (h34 : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp at h ⊢ <;>
    first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem inj6 {a b c d e f : W} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e)
    (h05 : a ≠ f) (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e) (h15 : b ≠ f) (h23 : c ≠ d)
    (h24 : c ≠ e) (h25 : c ≠ f) (h34 : d ≠ e) (h35 : d ≠ f) (h45 : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp at h ⊢ <;>
    first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem inj7 {a b c d e f g : W} (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e)
    (h05 : a ≠ f) (h06 : a ≠ g) (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e) (h15 : b ≠ f)
    (h16 : b ≠ g) (h23 : c ≠ d) (h24 : c ≠ e) (h25 : c ≠ f) (h26 : c ≠ g) (h34 : d ≠ e)
    (h35 : d ≠ f) (h36 : d ≠ g) (h45 : e ≠ f) (h46 : e ≠ g) (h56 : f ≠ g) :
    Function.Injective ![a, b, c, d, e, f, g] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp at h ⊢ <;>
    first | exact absurd h ‹_› | exact absurd h.symm ‹_›

theorem cyc4 {a b c d : W} (h01 : H.Adj a b) (h12 : H.Adj b c) (h23 : H.Adj c d)
    (h30 : H.Adj d a) : ∀ i : Fin 4, H.Adj (![a, b, c, d] i) (![a, b, c, d] (i + 1)) := by
  intro i
  fin_cases i <;> simpa

theorem cyc5 {a b c d e : W} (h01 : H.Adj a b) (h12 : H.Adj b c) (h23 : H.Adj c d)
    (h34 : H.Adj d e) (h40 : H.Adj e a) :
    ∀ i : Fin 5, H.Adj (![a, b, c, d, e] i) (![a, b, c, d, e] (i + 1)) := by
  intro i
  fin_cases i <;> simpa

end Vec

/-! ### Tools -/

omit [Fintype V] [DecidableEq V] in
/-- An isomorphism to a graph on `Fin k` from an explicit bijective labelling. -/
theorem iso_of_fn {k : ℕ} (H : SimpleGraph (Fin k)) (g : Fin k → V)
    (hinj : Function.Injective g) (hsurj : ∀ z, ∃ a, g a = z)
    (hadj : ∀ a b, G.Adj (g a) (g b) ↔ H.Adj a b) : Nonempty (G ≃g H) :=
  ⟨(⟨Equiv.ofBijective g ⟨hinj, fun z => hsurj z⟩, fun {a b} => hadj a b⟩ : H ≃g G).symm⟩

/-- Positions `k : Fin r` with `r` given. -/
theorem fin_enum {r : ℕ} [NeZero r] (k : Fin r) (hr : r ≤ 7) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  have hk := k.isLt
  rw [L92.eq_cast k]
  rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
      k.val = 6 by omega) with h | h | h | h | h | h | h <;> rw [h] <;> simp

theorem fin_enum_of {r n : ℕ} [NeZero r] (hr : r = n) (hn : n ≤ 7) (k : Fin r) :
    k = 0 ∨ (1 < n ∧ k = 1) ∨ (2 < n ∧ k = 2) ∨ (3 < n ∧ k = 3) ∨ (4 < n ∧ k = 4) ∨
      (5 < n ∧ k = 5) ∨ (6 < n ∧ k = 6) := by
  have hk := k.isLt
  rw [L92.eq_cast k]
  rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
      k.val = 6 by omega) with h | h | h | h | h | h | h <;> rw [h] <;> simp <;> omega

omit [Fintype V] [DecidableEq V] in
theorem on_or_extra {r : ℕ} (γ : Fin r → V) (x : V) : (∃ k, γ k = x) ∨ ∀ i, γ i ≠ x := by
  by_cases h : ∃ k, γ k = x
  · exact Or.inl h
  · push Not at h; exact Or.inr h

theorem cast_eq_zero_of {r k : ℕ} [NeZero r] (hk : r = k) : ((k : ℕ) : Fin r) = 0 := by
  subst hk; exact Fin.natCast_self _

section MC

variable (h₂ : G.IsMetamourRegular 2) (hM : G.metamourGraph.Connected)
include h₂ hM

/-- A `6`-cycle in the metamour graph contains every vertex. -/
theorem mcycle6 {a b c d e f : V} (hab : G.IsMetamour a b) (hbc : G.IsMetamour b c)
    (hcd : G.IsMetamour c d) (hde : G.IsMetamour d e) (hef : G.IsMetamour e f)
    (hfa : G.IsMetamour f a) (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) (hdf : d ≠ f)
    (hea : e ≠ a) (hfb : f ≠ b) (z : V) : z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f := by
  have := L9.mem_of_mcycle h₂ hM (S := {a, b, c, d, e, f}) (x := a) ?_ (by simp) z
  · simpa using this
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨b, f, hfb.symm, by simp, by simp, hab, hfa.symm⟩
  · exact ⟨a, c, hac, by simp, by simp, hab.symm, hbc⟩
  · exact ⟨b, d, hbd, by simp, by simp, hbc.symm, hcd⟩
  · exact ⟨c, e, hce, by simp, by simp, hcd.symm, hde⟩
  · exact ⟨d, f, hdf, by simp, by simp, hde.symm, hef⟩
  · exact ⟨e, a, hea, by simp, by simp, hef.symm, hfa⟩

/-- A `7`-cycle in the metamour graph contains every vertex. -/
theorem mcycle7 {a b c d e f g : V} (hab : G.IsMetamour a b) (hbc : G.IsMetamour b c)
    (hcd : G.IsMetamour c d) (hde : G.IsMetamour d e) (hef : G.IsMetamour e f)
    (hfg : G.IsMetamour f g) (hga : G.IsMetamour g a) (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e)
    (hdf : d ≠ f) (heg : e ≠ g) (hfa : f ≠ a) (hgb : g ≠ b) (z : V) :
    z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f ∨ z = g := by
  have := L9.mem_of_mcycle h₂ hM (S := {a, b, c, d, e, f, g}) (x := a) ?_ (by simp) z
  · simpa using this
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨b, g, hgb.symm, by simp, by simp, hab, hga.symm⟩
  · exact ⟨a, c, hac, by simp, by simp, hab.symm, hbc⟩
  · exact ⟨b, d, hbd, by simp, by simp, hbc.symm, hcd⟩
  · exact ⟨c, e, hce, by simp, by simp, hcd.symm, hde⟩
  · exact ⟨d, f, hdf, by simp, by simp, hde.symm, hef⟩
  · exact ⟨e, g, heg, by simp, by simp, hef.symm, hfg⟩
  · exact ⟨f, a, hfa, by simp, by simp, hfg.symm, hga⟩

end MC

/-! ### Claim A -/

section ClaimA

variable (h₂ : G.IsMetamourRegular 2) (hM : G.metamourGraph.Connected) {r : ℕ} [NeZero r]
  (hr : 3 ≤ r) {γ : Fin r → V} (hinj : Function.Injective γ)
  (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (hmax : ∀ m, r < m → ¬ G.ContainsCycle m)
include h₂ hM hr hinj hadj hmax

/-- **Claim A.** A vertex `u` not on the longest cycle `γ` is adjacent to at most one vertex of
`γ`. -/
theorem claimA {u : V} (hu : ∀ i, γ i ≠ u) {i j : Fin r} (hi : G.Adj u (γ i))
    (hj : G.Adj u (γ j)) : i = j := by
  by_contra hij
  -- `u` is not adjacent to two consecutive vertices (otherwise a longer cycle)
  have consec : ∀ a, G.Adj u (γ a) → ¬ G.Adj u (γ (a + 1)) := fun a h1 h2 =>
    hmax (r + 1) (by omega) (insert_cycle (by omega) hinj hadj hu a h1.symm h2)
  have hcons1 : j ≠ i + 1 := fun h => consec i hi (h ▸ hj)
  have hcons2 : i ≠ j + 1 := fun h => consec j hj (h ▸ hi)
  -- `u` is a metamour of the cycle neighbours of `i` and `j`
  have mup : ∀ a, G.Adj u (γ a) → G.IsMetamour u (γ (a + 1)) := fun a h =>
    L9.mk_meta (hu _).symm (consec a h) h (hadj a)
  have mdown : ∀ a, G.Adj u (γ a) → G.IsMetamour u (γ (a - 1)) := fun a h =>
    L9.mk_meta (hu _).symm (fun h' => consec (a - 1) h' (by rwa [sub_add_cancel])) h
      (by have := hadj (a - 1); rw [sub_add_cancel] at this; exact this.symm)
  have hd0 : j - i ≠ 0 := fun h => hij (sub_eq_zero.mp h).symm
  have hd1 : j - i ≠ 1 := fun h => hcons1 (by rw [← h]; ring)
  have hd2 : j - i ≠ -1 := fun h => hcons2 (by rw [show j = i + -1 by rw [← h]; ring]; ring)
  have hdval := (j - i).isLt
  have hd0' : (j - i).val ≠ 0 := fun h => hd0 (Fin.ext h)
  rcases (show r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with hr3 | hr4 | hr5
  · -- `r = 3`: any two vertices of `γ` are consecutive
    have : (j - i).val = 1 ∨ (j - i).val = 2 := by omega
    rcases this with h | h
    · exact hd1 (by rw [L92.eq_cast (j - i), h]; simp)
    · apply hd2
      have h3 := cast_eq_zero_of hr3
      push_cast at h3
      rw [L92.eq_cast (j - i), h]
      push_cast
      linear_combination h3
  · -- `r = 4`: `j = i + 2`
    have h4 := cast_eq_zero_of hr4
    push_cast at h4
    have hj2 : j = i + 2 := by
      have : (j - i).val = 2 := by
        have h1' : (j - i).val ≠ 1 := fun h => hd1 (by rw [L92.eq_cast (j - i), h]; simp)
        have h3' : (j - i).val ≠ 3 := fun h => hd2 (by
          rw [L92.eq_cast (j - i), h]; push_cast; linear_combination h4)
        omega
      have : j - i = 2 := by rw [L92.eq_cast (j - i), this]; simp
      rw [← this]; ring
    subst hj2
    have m1 := mup i hi
    have m3 := mdown i hi
    -- `v₂ ∼ v₄`, otherwise `u, v₂, v₄` is a triangle of the metamour graph
    by_cases hc : G.Adj (γ (i + 1)) (γ (i - 1))
    · -- then `(u, v₁, v₂, v₄, v₃)` is a `5`-cycle
      apply hmax 5 (by omega)
      have e3 : i + 2 + 1 = i - 1 := by linear_combination h4
      have hne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
      refine containsCycle_of_fn (m := 5) (by norm_num) ![u, γ i, γ (i + 1), γ (i - 1), γ (i + 2)]
        (inj5 (hu _).symm (hu _).symm (hu _).symm (hu _).symm
          (hne _ _ (by intro h; fin_contra h)) (hne _ _ (by intro h; fin_contra h))
          (hne _ _ (by intro h; fin_contra h)) (hne _ _ (by intro h; fin_contra h))
          (hne _ _ (by intro h; fin_contra h)) (hne _ _ (by intro h; fin_contra h)))
        (cyc5 hi (hadj i) hc (by have := hadj (i + 2); rw [e3] at this; exact this.symm) hj.symm)
    · exact absurd (L9.mcycle3 h₂ hM m1 (L9.mk_meta (hinj.ne (by intro h; fin_contra h)) hc
        (hadj i).symm (by have := hadj (i - 1); rw [sub_add_cancel] at this; exact this.symm))
        m3.symm (γ i)) (by
          rintro (h | h | h)
          · exact hu i h
          · exact absurd (hinj h) (by intro h; fin_contra h)
          · exact absurd (hinj h) (by intro h; fin_contra h))
  · -- `r ≥ 5`: three distinct metamours of `u`
    have mA := mup i hi
    have mB := mdown i hi
    have mC := mup j hj
    have mD := mdown j hj
    have nAB : γ (i + 1) ≠ γ (i - 1) := hinj.ne (by intro h; fin_contra h)
    by_cases hC1 : γ (j + 1) = γ (i + 1)
    · exact hij (add_right_cancel (hinj hC1)).symm
    by_cases hC2 : γ (j + 1) = γ (i - 1)
    · have hj' : j = i - 2 := by have := hinj hC2; linear_combination this
      subst hj'
      exact L9.three_meta h₂ mA mB mD nAB (hinj.ne (by intro h; fin_contra h))
        (hinj.ne (by intro h; fin_contra h))
    · exact L9.three_meta h₂ mA mB mC nAB (fun h => hC1 h.symm) (fun h => hC2 h.symm)

/-- **Claim A, second part.** If `u` is adjacent to `γ i`, then it is a metamour of `γ (i ± 1)`. -/
theorem claimA2 {u : V} (hu : ∀ i, γ i ≠ u) {i : Fin r} (hi : G.Adj u (γ i)) :
    G.IsMetamour u (γ (i + 1)) ∧ G.IsMetamour u (γ (i - 1)) := by
  have hn : ∀ j, j ≠ i → ¬ G.Adj u (γ j) := fun j hj h =>
    hj (claimA h₂ hM hr hinj hadj hmax hu h hi)
  refine ⟨L9.mk_meta (hu _).symm (hn _ (by intro h; fin_contra h)) hi (hadj i),
    L9.mk_meta (hu _).symm (hn _ (by intro h; fin_contra h)) hi ?_⟩
  have := hadj (i - 1)
  rw [sub_add_cancel] at this
  exact this.symm

end ClaimA

/-! ### Claims C, E, G -/

omit [Fintype V] [DecidableEq V] in
theorem adj01 {r : ℕ} [NeZero r] {γ : Fin r → V} (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) :
    G.Adj (γ 0) (γ 1) := by simpa using hadj 0

omit [Fintype V] [DecidableEq V] in
theorem adj0m {r : ℕ} [NeZero r] {γ : Fin r → V} (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) :
    G.Adj (γ 0) (γ (-1)) := by
  have := hadj (-1); rw [neg_add_cancel] at this; exact this.symm

section Claims

variable (h₂ : G.IsMetamourRegular 2) (hM : G.metamourGraph.Connected) {r : ℕ} [NeZero r]
  (hr : 3 ≤ r) {γ : Fin r → V} (hinj : Function.Injective γ)
  (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (hmax : ∀ m, r < m → ¬ G.ContainsCycle m)
  {w : V} (hw : ∀ i, γ i ≠ w) (hw0 : G.Adj w (γ 0))
include h₂ hM hr hinj hadj hmax hw hw0


/-- The metamours of `w` are `γ 1` and `γ (-1)`. -/
theorem metaW : G.IsMetamour w (γ 1) ∧ G.IsMetamour w (γ (-1)) := by
  have := claimA2 h₂ hM hr hinj hadj hmax hw hw0
  simpa using this

/-- `w` is adjacent to no other vertex of `γ`. -/
theorem notAdjW {i : Fin r} (hi : i ≠ 0) : ¬ G.Adj w (γ i) := fun h =>
  hi (claimA h₂ hM hr hinj hadj hmax hw h hw0)

/-- **Claim C.** `γ 1 ∼ γ (-1)`. -/
theorem claimC : G.Adj (γ 1) (γ (-1)) := by
  by_contra h
  obtain ⟨m1, m2⟩ := metaW h₂ hM hr hinj hadj hmax hw hw0
  have m12 : G.IsMetamour (γ 1) (γ (-1)) :=
    L9.mk_meta (hinj.ne (by intro h; fin_contra h)) h (adj01 hadj).symm
      (adj0m hadj)
  rcases L9.mcycle3 h₂ hM m1 m12 m2.symm (γ 0) with h | h | h
  · exact hw 0 h
  · exact absurd (hinj h) (by intro h; fin_contra h)
  · exact absurd (hinj h) (by intro h; fin_contra h)

/-- **Claim E.** For `r ≥ 4`, the only vertices of `γ` adjacent to `γ 0` are `γ (±1)`. -/
theorem claimE (hr4 : 4 ≤ r) {i : Fin r} (hi : G.Adj (γ 0) (γ i)) : i = 1 ∨ i = -1 := by
  by_contra hne
  push Not at hne
  have hi0 : i ≠ 0 := fun h => G.irrefl (by rw [h] at hi; exact hi)
  obtain ⟨m1, m2⟩ := metaW h₂ hM hr hinj hadj hmax hw hw0
  have m3 : G.IsMetamour w (γ i) :=
    L9.mk_meta (hw i).symm (notAdjW h₂ hM hr hinj hadj hmax hw hw0 hi0) hw0 hi
  exact L9.three_meta h₂ m1 m2 m3 (hinj.ne (by intro h; fin_contra h)) (hinj.ne (Ne.symm hne.1))
    (hinj.ne (Ne.symm hne.2))

/-- Claim E: `γ 0` and `γ 2` are metamours. -/
theorem meta02 (hr4 : 4 ≤ r) : G.IsMetamour (γ 0) (γ 2) :=
  L9.mk_meta (hinj.ne (by intro h; fin_contra h))
    (fun h => by
      rcases claimE h₂ hM hr hinj hadj hmax hw hw0 hr4 h with h | h <;> fin_contra h)
    (adj01 hadj) (by simpa [one_add_one_eq_two] using hadj 1)

/-- Claim E: `γ 0` and `γ (-2)` are metamours. -/
theorem meta0m2 (hr4 : 4 ≤ r) : G.IsMetamour (γ 0) (γ (-2)) :=
  L9.mk_meta (hinj.ne (by intro h; fin_contra h))
    (fun h => by
      rcases claimE h₂ hM hr hinj hadj hmax hw hw0 hr4 h with h | h <;> fin_contra h)
    (adj0m hadj)
    (by have := hadj (-2); rw [show (-2 : Fin r) + 1 = -1 by ring] at this; exact this.symm)

/-- **Claim G**, first part: for `r ≥ 5` the neighbours of `γ 1` on `γ` are among
`γ 0, γ 2, γ (-2), γ (-1)`. -/
theorem claimG1 (hr5 : 5 ≤ r) {i : Fin r} (hi : G.Adj (γ 1) (γ i)) :
    i = 0 ∨ i = 2 ∨ i = -2 ∨ i = -1 := by
  by_contra hne
  push Not at hne
  have hi1 : i ≠ 1 := fun h => G.irrefl (by rw [h] at hi; exact hi)
  have m : G.IsMetamour (γ 0) (γ i) := L9.mk_meta (hinj.ne (Ne.symm hne.1))
    (fun h => by
      rcases claimE h₂ hM hr hinj hadj hmax hw hw0 (by omega) h with h | h
      · exact hi1 h
      · exact hne.2.2.2 h)
    (adj01 hadj) hi
  rcases L9.meta_eq_or h₂ (meta02 h₂ hM hr hinj hadj hmax hw hw0 (by omega))
    (meta0m2 h₂ hM hr hinj hadj hmax hw hw0 (by omega)) (hinj.ne (by intro h; fin_contra h)) m with
    h | h
  · exact hne.2.1 (hinj h)
  · exact hne.2.2.1 (hinj h)

/-- `γ 1` and `γ 3` are metamours (for `r ≥ 6`). -/
theorem meta13 (hr6 : 6 ≤ r) : G.IsMetamour (γ 1) (γ 3) :=
  L9.mk_meta (hinj.ne (by intro h; fin_contra h))
    (fun h => by
      rcases claimG1 h₂ hM hr hinj hadj hmax hw hw0 (by omega) h with h | h | h | h <;>
        fin_contra h)
    (by simpa [one_add_one_eq_two] using hadj 1)
    (by have := hadj 2; rwa [show (2 : Fin r) + 1 = 3 by norm_num] at this)

/-- **Claim G.** For `r ≥ 6`, `γ 1 ∼ γ (-2)`. -/
theorem claimG_adj (hr6 : 6 ≤ r) : G.Adj (γ 1) (γ (-2)) := by
  by_contra h
  have m : G.IsMetamour (γ 1) (γ (-2)) := L9.mk_meta (hinj.ne (by intro h; fin_contra h)) h
    (claimC h₂ hM hr hinj hadj hmax hw hw0)
    (by have := hadj (-2); rw [show (-2 : Fin r) + 1 = -1 by ring] at this; exact this.symm)
  exact L9.three_meta h₂ (metaW h₂ hM hr hinj hadj hmax hw hw0).1.symm
    (meta13 h₂ hM hr hinj hadj hmax hw hw0 hr6) m (hw 3).symm (hw _).symm
    (hinj.ne (by intro h; fin_contra h))

/-- **Claim G.** `r ≤ 6`. -/
theorem claimG_le (hr5 : 5 ≤ r) : r ≤ 6 := by
  by_contra h
  have ha := claimG_adj h₂ hM hr hinj hadj hmax hw hw0 (by omega)
  have m : G.IsMetamour (γ 1) (γ (-3)) := L9.mk_meta (hinj.ne (by intro h; fin_contra h))
    (fun h => by
      rcases claimG1 h₂ hM hr hinj hadj hmax hw hw0 hr5 h with h | h | h | h <;> fin_contra h)
    ha (by have := hadj (-3); rw [show (-3 : Fin r) + 1 = -2 by ring] at this; exact this.symm)
  exact L9.three_meta h₂ (metaW h₂ hM hr hinj hadj hmax hw hw0).1.symm
    (meta13 h₂ hM hr hinj hadj hmax hw hw0 (by omega)) m (hw 3).symm (hw _).symm
    (hinj.ne (by intro h; fin_contra h))

end Claims

/-! ### Claims F and I: `r = 4` and `r = 6` are impossible -/

section FI

variable (h₂ : G.IsMetamourRegular 2) (hM : G.metamourGraph.Connected) {r : ℕ} [NeZero r]
  (hr : 3 ≤ r) {γ : Fin r → V} (hinj : Function.Injective γ)
  (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (hmax : ∀ m, r < m → ¬ G.ContainsCycle m)
  {w : V} (hw : ∀ i, γ i ≠ w) (hw0 : G.Adj w (γ 0))
include h₂ hM hr hinj hadj hmax hw hw0

/-- **Claim F.** `r = 4` is impossible. -/
theorem claimF (hr4 : r = 4) : False := by
  have h4 := cast_eq_zero_of hr4
  push_cast at h4
  have e1 : (-1 : Fin r) = 3 := by linear_combination -h4
  have a12 : G.Adj (γ 1) (γ 2) := by simpa [one_add_one_eq_two] using hadj 1
  have a23 : G.Adj (γ 2) (γ 3) := by
    have := hadj 2; rwa [show (2 : Fin r) + 1 = 3 by norm_num] at this
  have a30 : G.Adj (γ 3) (γ 0) := by
    have := hadj 3; rwa [show (3 : Fin r) + 1 = 0 by linear_combination h4] at this
  have m02 := meta02 h₂ hM hr hinj hadj hmax hw hw0 (by omega)
  obtain ⟨mw1, mw3⟩ := metaW h₂ hM hr hinj hadj hmax hw hw0
  rw [e1] at mw3
  have ne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
  -- no further vertex is adjacent to `γ 2`: it would close a `4`-cycle `w, γ 1, z, γ 3`
  have noX2 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 2) := by
    intro z hz h
    have hzw : w ≠ z := fun e => notAdjW h₂ hM hr hinj hadj hmax hw hw0 (i := 2)
      (by intro h; fin_contra h) (e ▸ h)
    obtain ⟨m3, m1⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    rw [show (2 : Fin r) + 1 = 3 by norm_num] at m3
    rw [show (2 : Fin r) - 1 = 1 by norm_num] at m1
    rcases L9.mcycle4 h₂ hM mw1 m1.symm m3 mw3.symm hzw (ne _ _ (by intro h; fin_contra h)) (γ 0)
      with h | h | h | h
    · exact hw 0 h
    · exact ne _ _ (by intro h; fin_contra h) h
    · exact hz 0 h
    · exact ne _ _ (by intro h; fin_contra h) h
  -- no further vertex is adjacent to `γ 1` or `γ 3`: it would close a triangle `z, γ 0, γ 2`
  have noX13 : ∀ z, (∀ i, γ i ≠ z) → ∀ k : Fin r, (k = 1 ∨ k = 3) → ¬ G.Adj z (γ k) := by
    intro z hz k hk h
    obtain ⟨mu, md⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    obtain ⟨m0, m2⟩ : G.IsMetamour z (γ 0) ∧ G.IsMetamour z (γ 2) := by
      rcases hk with rfl | rfl
      · rw [one_add_one_eq_two] at mu; rw [sub_self] at md; exact ⟨md, mu⟩
      · rw [show (3 : Fin r) + 1 = 0 by linear_combination h4] at mu
        rw [show (3 : Fin r) - 1 = 2 by norm_num] at md
        exact ⟨mu, md⟩
    rcases L9.mcycle3 h₂ hM m0 m02 m2.symm (γ 1) with h | h | h
    · exact hz 1 h
    · exact ne _ _ (by intro h; fin_contra h) h
    · exact ne _ _ (by intro h; fin_contra h) h
  -- so every metamour of `γ 2` is `γ 0`
  have onγ : ∀ x : V, (∃ k, γ k = x) ∨ ∀ i, γ i ≠ x := fun x => by
    by_cases h : ∃ k, γ k = x
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have key : ∀ t, G.IsMetamour (γ 2) t → t = γ 0 := by
    intro t ht
    obtain ⟨-, hn, c, h1, h2⟩ := isMetamour_iff.mp ht
    rcases onγ c with ⟨k, rfl⟩ | hc
    · rcases fin_enum_of hr4 (by norm_num) k with
        rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h1 m02.symm.not_adj
      · rcases onγ t with ⟨j, rfl⟩ | ht'
        · rcases fin_enum_of hr4 (by norm_num) j with
            rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · rfl
          · exact absurd a12.symm hn
          · exact absurd rfl ht.ne
          · exact absurd a23 hn
          all_goals omega
        · exact absurd h2.symm (noX13 t ht' 1 (Or.inl rfl))
      · exact absurd h1 (G.irrefl)
      · rcases onγ t with ⟨j, rfl⟩ | ht'
        · rcases fin_enum_of hr4 (by norm_num) j with
            rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · rfl
          · exact absurd a12.symm hn
          · exact absurd rfl ht.ne
          · exact absurd a23 hn
          all_goals omega
        · exact absurd h2.symm (noX13 t ht' 3 (Or.inr rfl))
      all_goals omega
    · exact absurd h1.symm (noX2 c hc)
  obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (γ 2)
  exact hab ((key a ha).trans (key b hb).symm)

/-- **Claim I.** `r = 6` is impossible. -/
theorem claimI (hr6 : r = 6) : False := by
  have h6 := cast_eq_zero_of hr6
  push_cast at h6
  have ne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
  have adjN : ∀ a b : Fin r, b = a + 1 → G.Adj (γ a) (γ b) := fun a b h => h ▸ hadj a
  have a23 := adjN 2 3 (by norm_num)
  have a34 := adjN 3 4 (by norm_num)
  have a45 := adjN 4 5 (by norm_num)
  have a50 := adjN 5 0 (by linear_combination -h6)
  have a12 := adjN 1 2 (by norm_num)
  have a01 := adjN 0 1 (by norm_num)
  have a14 : G.Adj (γ 1) (γ 4) := by
    have := claimG_adj h₂ hM hr hinj hadj hmax hw hw0 (by omega)
    rwa [show (-2 : Fin r) = 4 by linear_combination -h6] at this
  have m02 := meta02 h₂ hM hr hinj hadj hmax hw hw0 (by omega)
  have m04 : G.IsMetamour (γ 0) (γ 4) := by
    have := meta0m2 h₂ hM hr hinj hadj hmax hw hw0 (by omega)
    rwa [show (-2 : Fin r) = 4 by linear_combination -h6] at this
  have m13 := meta13 h₂ hM hr hinj hadj hmax hw hw0 (by omega)
  obtain ⟨mw1, mw5⟩ := metaW h₂ hM hr hinj hadj hmax hw hw0
  rw [show (-1 : Fin r) = 5 by linear_combination -h6] at mw5
  have onγ : ∀ x : V, (∃ k, γ k = x) ∨ ∀ i, γ i ≠ x := fun x => by
    by_cases h : ∃ k, γ k = x
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  -- `γ 2 ∼ γ 4`: otherwise `γ 0, γ 2, γ 4` is a triangle of the metamour graph
  have a24 : G.Adj (γ 2) (γ 4) := by
    by_contra h
    have m24 := L9.mk_meta (ne 2 4 (by intro h; fin_contra h)) h a23 a34
    rcases L9.mcycle3 h₂ hM m02 m24 m04.symm (γ 1) with h | h | h <;>
      exact ne _ _ (by intro h; fin_contra h) h
  -- `γ 3 ∼ γ 5`: otherwise `w, γ 1, γ 3, γ 5` is a `4`-cycle of the metamour graph
  have a35 : G.Adj (γ 3) (γ 5) := by
    by_contra h
    have m35 := L9.mk_meta (ne 3 5 (by intro h; fin_contra h)) h a34 a45
    rcases L9.mcycle4 h₂ hM mw1 m13 m35 mw5.symm (hw 3).symm (ne 1 5 (by intro h; fin_contra h))
      (γ 0) with h | h | h | h
    · exact hw 0 h
    all_goals exact ne _ _ (by intro h; fin_contra h) h
  -- `γ 0` has the metamours `γ 2, γ 4`; `γ 1` has the metamours `w, γ 3`
  have three0 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.IsMetamour (γ 0) z := fun z hz h =>
    L9.three_meta h₂ m02 m04 h (ne 2 4 (by intro h; fin_contra h)) (hz 2) (hz 4)
  have three1 : ∀ z, (∀ i, γ i ≠ z) → z ≠ w → ¬ G.IsMetamour (γ 1) z := fun z hz hzw h =>
    L9.three_meta h₂ mw1.symm m13 h (hw 3).symm (Ne.symm hzw) (hz 3)
  -- no further vertex is adjacent to `γ 1`, `γ 5`, `γ 0`, `γ 2`, `γ 4`
  have noX1 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 1) := fun z hz h => by
    have := (claimA2 h₂ hM hr hinj hadj hmax hz h).2
    rw [sub_self] at this
    exact three0 z hz this.symm
  have noX5 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 5) := fun z hz h => by
    have := (claimA2 h₂ hM hr hinj hadj hmax hz h).1
    rw [show (5 : Fin r) + 1 = 0 by linear_combination h6] at this
    exact three0 z hz this.symm
  have noX0 : ∀ z, (∀ i, γ i ≠ z) → z ≠ w → ¬ G.Adj z (γ 0) := fun z hz hzw h => by
    have := (claimA2 h₂ hM hr hinj hadj hmax hz h).1
    rw [zero_add] at this
    exact three1 z hz hzw this.symm
  have noX2 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 2) := fun z hz h => by
    have := (claimA2 h₂ hM hr hinj hadj hmax hz h).2
    rw [show (2 : Fin r) - 1 = 1 by norm_num] at this
    refine three1 z hz (fun e => notAdjW h₂ hM hr hinj hadj hmax hw hw0 (i := 2)
      (by intro h; fin_contra h) (e ▸ h)) this.symm
  have noX4 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 4) := fun z hz h => by
    have hzw : z ≠ w := fun e => notAdjW h₂ hM hr hinj hadj hmax hw hw0 (i := 4)
      (by intro h; fin_contra h) (e ▸ h)
    exact three1 z hz hzw (L9.mk_meta (hz 1) (fun h' => noX1 z hz h'.symm) a14 h.symm)
  -- the second metamour of `γ 3` forces a further vertex `x ∼ γ 3`
  obtain ⟨x, hx, hx3⟩ : ∃ x, (∀ i, γ i ≠ x) ∧ G.Adj x (γ 3) := by
    obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (γ 3)
    obtain ⟨t, ht, ht1⟩ : ∃ t, G.IsMetamour (γ 3) t ∧ t ≠ γ 1 := by
      by_cases ha1 : a = γ 1
      · exact ⟨b, hb, fun e => hab (ha1.trans e.symm)⟩
      · exact ⟨a, ha, ha1⟩
    obtain ⟨-, hn, c, h1, h2⟩ := isMetamour_iff.mp ht
    rcases onγ c with ⟨k, rfl⟩ | hc
    · exfalso
      rcases onγ t with ⟨j, rfl⟩ | ht'
      · -- `t = γ j` is not adjacent to `γ 3`, so `j ∈ {0, 1}`
        rcases fin_enum_of hr6 (by norm_num) j with
          rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
        · exact L9.three_meta h₂ m02 m04 ht.symm (ne 2 4 (by intro h; fin_contra h))
            (ne 2 3 (by intro h; fin_contra h)) (ne 4 3 (by intro h; fin_contra h))
        · exact ht1 rfl
        · exact hn a23.symm
        · exact ht.ne rfl
        · exact hn a34
        · exact hn a35
        · omega
      · -- `t` is a further vertex adjacent to `γ k`
        rcases fin_enum_of hr6 (by norm_num) k with
          rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
        · rcases claimE h₂ hM hr hinj hadj hmax hw hw0 (by omega) h1.symm with h | h <;>
            fin_contra h
        · exact m13.symm.not_adj h1
        · exact noX2 t ht' h2.symm
        · exact G.irrefl h1
        · exact noX4 t ht' h2.symm
        · exact noX5 t ht' h2.symm
        · omega
    · exact ⟨c, hc, h1.symm⟩
  -- `x` is a metamour of `γ 2` and `γ 4`: the `4`-cycle `γ 0, γ 2, x, γ 4`
  obtain ⟨mx4, mx2⟩ := claimA2 h₂ hM hr hinj hadj hmax hx hx3
  rw [show (3 : Fin r) + 1 = 4 by norm_num] at mx4
  rw [show (3 : Fin r) - 1 = 2 by norm_num] at mx2
  have hxw : w ≠ x := fun e => notAdjW h₂ hM hr hinj hadj hmax hw hw0 (i := 3)
    (by intro h; fin_contra h) (e ▸ hx3)
  rcases L9.mcycle4 h₂ hM m02 mx2.symm mx4 m04.symm (hx 0) (ne 2 4 (by intro h; fin_contra h)) w
    with h | h | h | h
  · exact hw 0 h.symm
  · exact hw 2 h.symm
  · exact hxw h
  · exact hw 4 h.symm

/-! ### Claim H: `r = 5` -/

section H5

variable (hr5 : r = 5)
include hr5

/-- Common facts for `r = 5`. -/
theorem h5_facts : (5 : Fin r) = 0 ∧ G.Adj (γ 0) (γ 1) ∧ G.Adj (γ 1) (γ 2) ∧ G.Adj (γ 2) (γ 3) ∧
    G.Adj (γ 3) (γ 4) ∧ G.Adj (γ 4) (γ 0) ∧ G.Adj (γ 1) (γ 4) ∧ G.IsMetamour (γ 0) (γ 2) ∧
    G.IsMetamour (γ 0) (γ 3) ∧ G.IsMetamour w (γ 1) ∧ G.IsMetamour w (γ 4) := by
  have h5 := cast_eq_zero_of hr5
  push_cast at h5
  have adjN : ∀ a b : Fin r, b = a + 1 → G.Adj (γ a) (γ b) := fun a b h => h ▸ hadj a
  have e1 : (-1 : Fin r) = 4 := by linear_combination -h5
  have e2 : (-2 : Fin r) = 3 := by linear_combination -h5
  obtain ⟨mw1, mw4⟩ := metaW h₂ hM hr hinj hadj hmax hw hw0
  rw [e1] at mw4
  refine ⟨h5, adjN 0 1 (by norm_num), adjN 1 2 (by norm_num), adjN 2 3 (by norm_num),
    adjN 3 4 (by norm_num), adjN 4 0 (by linear_combination -h5), ?_,
    meta02 h₂ hM hr hinj hadj hmax hw hw0 (by omega), ?_, mw1, mw4⟩
  · have := claimC h₂ hM hr hinj hadj hmax hw hw0; rwa [e1] at this
  · have := meta0m2 h₂ hM hr hinj hadj hmax hw hw0 (by omega); rwa [e2] at this

/-- Claim H: a further vertex adjacent to `γ 0` is `w` (otherwise `w, γ 1, z, γ 4` is a
`4`-cycle of the metamour graph). -/
theorem h5_noX0 {z : V} (hz : ∀ i, γ i ≠ z) (h : G.Adj z (γ 0)) : z = w := by
  obtain ⟨h5, -, -, -, -, -, -, -, -, mw1, mw4⟩ := h5_facts h₂ hM hr hinj hadj hmax hw hw0 hr5
  by_contra hzw
  obtain ⟨m1, m4⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
  rw [zero_add] at m1
  rw [zero_sub, show (-1 : Fin r) = 4 by linear_combination -h5] at m4
  rcases L9.mcycle4 h₂ hM mw1 m1.symm m4 mw4.symm (Ne.symm hzw)
    (hinj.ne (by intro h; fin_contra h)) (γ 0) with h | h | h | h
  · exact hw 0 h
  · exact absurd (hinj h) (by intro h; fin_contra h)
  · exact hz 0 h
  · exact absurd (hinj h) (by intro h; fin_contra h)

/-- **Claim H, no chord.** If neither `γ 1 γ 3` nor `γ 2 γ 4` is an edge, then `G = H₆ᵇ`. -/
theorem claimH_none (b13 : ¬ G.Adj (γ 1) (γ 3)) (b24 : ¬ G.Adj (γ 2) (γ 4)) :
    Nonempty (G ≃g H6b) := by
  obtain ⟨h5, a01, a12, a23, a34, a40, a14, m02, m03, mw1, mw4⟩ :=
    h5_facts h₂ hM hr hinj hadj hmax hw hw0 hr5
  have ne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
  have m13 := L9.mk_meta (ne 1 3 (by intro h; fin_contra h)) b13 a12 a23
  have m24 := L9.mk_meta (ne 2 4 (by intro h; fin_contra h)) b24 a23 a34
  -- the `6`-cycle `w, γ 1, γ 3, γ 0, γ 2, γ 4` of the metamour graph contains every vertex
  have hall := mcycle6 h₂ hM mw1 m13 m03.symm m02 m24 mw4.symm (hw 3).symm
    (ne 1 0 (by intro h; fin_contra h)) (ne 3 2 (by intro h; fin_contra h))
    (ne 0 4 (by intro h; fin_contra h)) (hw 2) (ne 4 1 (by intro h; fin_contra h))
  have nW : ∀ k : Fin r, k ≠ 0 → ¬ G.Adj w (γ k) := fun k hk =>
    notAdjW h₂ hM hr hinj hadj hmax hw hw0 hk
  have n1 := nW 1 (by intro h; fin_contra h); have n2 := nW 2 (by intro h; fin_contra h)
  have n3 := nW 3 (by intro h; fin_contra h); have n4 := nW 4 (by intro h; fin_contra h)
  set g : Fin 6 → V := ![γ 0, γ 1, γ 4, w, γ 2, γ 3]
  have g0 : g 0 = γ 0 := rfl; have g1 : g 1 = γ 1 := rfl; have g2 : g 2 = γ 4 := rfl
  have g3 : g 3 = w := rfl; have g4 : g 4 = γ 2 := rfl; have g5 : g 5 = γ 3 := rfl
  refine iso_of_fn H6b g ?_ ?_ ?_
  · exact inj6 (ne 0 1 (by intro h; fin_contra h)) (ne 0 4 (by intro h; fin_contra h)) (hw 0)
      (ne 0 2 (by intro h; fin_contra h)) (ne 0 3 (by intro h; fin_contra h))
      (ne 1 4 (by intro h; fin_contra h)) (hw 1) (ne 1 2 (by intro h; fin_contra h))
      (ne 1 3 (by intro h; fin_contra h)) (hw 4) (ne 4 2 (by intro h; fin_contra h))
      (ne 4 3 (by intro h; fin_contra h)) (hw 2).symm (hw 3).symm
      (ne 2 3 (by intro h; fin_contra h))
  · intro z
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
  · have a10 := a01.symm; have a21 := a12.symm; have a32 := a23.symm; have a43 := a34.symm
    have a04 := a40.symm; have a41 := a14.symm; have aw0 := hw0; have a0w := hw0.symm
    have n02 := m02.not_adj; have n03 := m03.not_adj; have n13 := m13.not_adj
    have n24 := m24.not_adj
    have n20 : ¬ G.Adj (γ 2) (γ 0) := fun h => n02 h.symm
    have n30 : ¬ G.Adj (γ 3) (γ 0) := fun h => n03 h.symm
    have n31 : ¬ G.Adj (γ 3) (γ 1) := fun h => n13 h.symm
    have n42 : ¬ G.Adj (γ 4) (γ 2) := fun h => n24 h.symm
    have n1' : ¬ G.Adj (γ 1) w := fun h => n1 h.symm
    have n2' : ¬ G.Adj (γ 2) w := fun h => n2 h.symm
    have n3' : ¬ G.Adj (γ 3) w := fun h => n3 h.symm
    have n4' : ¬ G.Adj (γ 4) w := fun h => n4 h.symm
    intro a b
    rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [g0, g1, g2, g3, g4, g5] <;> adj_case

/-- Claim H: no further vertex is adjacent to `γ 1` or `γ 4` (it would be a third metamour of
`γ 0`). -/
theorem h5_noX14 {z : V} (hz : ∀ i, γ i ≠ z) : ¬ G.Adj z (γ 1) ∧ ¬ G.Adj z (γ 4) := by
  obtain ⟨h5, -, -, -, -, -, -, m02, m03, -, -⟩ := h5_facts h₂ hM hr hinj hadj hmax hw hw0 hr5
  have ne23 : γ 2 ≠ γ 3 := fun e => absurd (hinj e) (by intro h; fin_contra h)
  have key : ¬ G.IsMetamour (γ 0) z := fun h => by
    rcases L9.meta_eq_or h₂ m02 m03 ne23 h with e | e
    · exact hz 2 e.symm
    · exact hz 3 e.symm
  constructor
  · intro h
    obtain ⟨-, m0⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    rw [sub_self] at m0
    exact key m0.symm
  · intro h
    obtain ⟨m0, -⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    rw [show (4 : Fin r) + 1 = 0 by linear_combination h5] at m0
    exact key m0.symm

/-- **Claim H, one chord.** If `γ 2 γ 4` is an edge but `γ 1 γ 3` is not, then `G = H₇ᵃ`. -/
theorem claimH_one (b13 : ¬ G.Adj (γ 1) (γ 3)) (a24 : G.Adj (γ 2) (γ 4)) :
    Nonempty (G ≃g H7a) := by
  obtain ⟨h5, a01, a12, a23, a34, a40, a14, m02, m03, mw1, mw4⟩ :=
    h5_facts h₂ hM hr hinj hadj hmax hw hw0 hr5
  have ne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
  have m13 := L9.mk_meta (ne 1 3 (by intro h; fin_contra h)) b13 a12 a23
  have nW : ∀ k : Fin r, k ≠ 0 → ¬ G.Adj w (γ k) := fun k hk =>
    notAdjW h₂ hM hr hinj hadj hmax hw hw0 hk
  have noX14 := fun z (hz : ∀ i, γ i ≠ z) => h5_noX14 h₂ hM hr hinj hadj hmax hw hw0 hr5 hz
  -- no further vertex is adjacent to `γ 2`: it would be a third metamour of `γ 3`
  have noX2 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 2) := by
    intro z hz h
    obtain ⟨m3, -⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    rw [show (2 : Fin r) + 1 = 3 by norm_num] at m3
    rcases L9.meta_eq_or h₂ m03.symm m13.symm (ne 0 1 (by intro h; fin_contra h)) m3.symm with e | e
    · exact hz 0 e.symm
    · exact hz 1 e.symm
  -- the metamours of `γ 2`: `γ 0` and further vertices adjacent to `γ 3`
  have key : ∀ t, G.IsMetamour (γ 2) t → t = γ 0 ∨ ((∀ i, γ i ≠ t) ∧ G.Adj t (γ 3)) := by
    intro t ht
    obtain ⟨-, hn, c, h1, h2⟩ := isMetamour_iff.mp ht
    rcases on_or_extra γ t with ⟨j, rfl⟩ | ht'
    · left
      rcases fin_enum_of hr5 (by norm_num) j with
        rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rfl
      · exact absurd a12.symm hn
      · exact absurd rfl ht.ne
      · exact absurd a23 hn
      · exact absurd a24 hn
      all_goals omega
    · right
      refine ⟨ht', ?_⟩
      rcases on_or_extra γ c with ⟨k, rfl⟩ | hc
      · rcases fin_enum_of hr5 (by norm_num) k with
          rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h1 m02.symm.not_adj
        · exact absurd h2.symm (noX14 t ht').1
        · exact absurd h1 (G.irrefl)
        · exact h2.symm
        · exact absurd h2.symm (noX14 t ht').2
        all_goals omega
      · exact absurd h1.symm (noX2 c hc)
  obtain ⟨z, hz, hz3, mz2⟩ : ∃ z, (∀ i, γ i ≠ z) ∧ G.Adj z (γ 3) ∧ G.IsMetamour (γ 2) z := by
    obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (γ 2)
    rcases key a ha with ea | ⟨ha', ha3⟩
    · rcases key b hb with eb | ⟨hb', hb3⟩
      · exact absurd (ea.trans eb.symm) hab
      · exact ⟨b, hb', hb3, hb⟩
    · exact ⟨a, ha', ha3, ha⟩
  obtain ⟨mz4, -⟩ := claimA2 h₂ hM hr hinj hadj hmax hz hz3
  rw [show (3 : Fin r) + 1 = 4 by norm_num] at mz4
  have hzw : z ≠ w := fun e => nW 3 (by intro h; fin_contra h) (e ▸ hz3)
  have nz : ∀ i : Fin r, i ≠ 3 → ¬ G.Adj z (γ i) := fun i hi h =>
    hi (claimA h₂ hM hr hinj hadj hmax hz h hz3)
  have nwz : ¬ G.Adj w z := fun h => by
    have := L9.mk_meta (hw 3).symm (nW 3 (by intro h; fin_contra h)) h hz3
    rcases L9.meta_eq_or h₂ mw1 mw4 (ne 1 4 (by intro h; fin_contra h)) this with e | e
    · exact (ne 3 1 (by intro h; fin_contra h)) e
    · exact (ne 3 4 (by intro h; fin_contra h)) e
  -- the `7`-cycle `w, γ 1, γ 3, γ 0, γ 2, z, γ 4` of the metamour graph contains every vertex
  have hall := mcycle7 h₂ hM mw1 m13 m03.symm m02 mz2 mz4 mw4.symm (hw 3).symm (ne 1 0 (by intro h; fin_contra h)) (ne 3 2 (by intro h; fin_contra h))
    (hz 0) (ne 2 4 (by intro h; fin_contra h)) hzw (ne 4 1 (by intro h; fin_contra h))
  have n1 := nW 1 (by intro h; fin_contra h); have n2 := nW 2 (by intro h; fin_contra h)
  have n3 := nW 3 (by intro h; fin_contra h); have n4 := nW 4 (by intro h; fin_contra h)
  have nz0 := nz 0 (by intro h; fin_contra h); have nz1 := nz 1 (by intro h; fin_contra h)
  have nz2 := nz 2 (by intro h; fin_contra h); have nz4 := nz 4 (by intro h; fin_contra h)
  set g : Fin 7 → V := ![γ 0, γ 4, γ 1, w, γ 3, γ 2, z]
  have g0 : g 0 = γ 0 := rfl; have g1 : g 1 = γ 4 := rfl; have g2 : g 2 = γ 1 := rfl
  have g3 : g 3 = w := rfl; have g4 : g 4 = γ 3 := rfl; have g5 : g 5 = γ 2 := rfl
  have g6 : g 6 = z := rfl
  refine iso_of_fn H7a g ?_ ?_ ?_
  · exact inj7 (ne 0 4 (by intro h; fin_contra h)) (ne 0 1 (by intro h; fin_contra h)) (hw 0) (ne 0 3 (by intro h; fin_contra h)) (ne 0 2 (by intro h; fin_contra h)) (hz 0) (ne 4 1 (by intro h; fin_contra h)) (hw 4) (ne 4 3 (by intro h; fin_contra h)) (ne 4 2 (by intro h; fin_contra h)) (hz 4) (hw 1) (ne 1 3 (by intro h; fin_contra h)) (ne 1 2 (by intro h; fin_contra h))
      (hz 1) (hw 3).symm (hw 2).symm hzw.symm (ne 3 2 (by intro h; fin_contra h)) (hz 3) (hz 2)
  · intro x
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨1, rfl⟩
  · have a10 := a01.symm; have a21 := a12.symm; have a32 := a23.symm; have a43 := a34.symm
    have a04 := a40.symm; have a41 := a14.symm; have a42 := a24.symm; have a3z := hz3.symm
    have a0w := hw0.symm
    have n02 := m02.not_adj; have n03 := m03.not_adj
    have n20 : ¬ G.Adj (γ 2) (γ 0) := fun h => n02 h.symm
    have n30 : ¬ G.Adj (γ 3) (γ 0) := fun h => n03 h.symm
    have n31 : ¬ G.Adj (γ 3) (γ 1) := fun h => b13 h.symm
    have n1' : ¬ G.Adj (γ 1) w := fun h => n1 h.symm
    have n2' : ¬ G.Adj (γ 2) w := fun h => n2 h.symm
    have n3' : ¬ G.Adj (γ 3) w := fun h => n3 h.symm
    have n4' : ¬ G.Adj (γ 4) w := fun h => n4 h.symm
    have nz0' : ¬ G.Adj (γ 0) z := fun h => nz0 h.symm
    have nz1' : ¬ G.Adj (γ 1) z := fun h => nz1 h.symm
    have nz2' : ¬ G.Adj (γ 2) z := fun h => nz2 h.symm
    have nz4' : ¬ G.Adj (γ 4) z := fun h => nz4 h.symm
    have nzw : ¬ G.Adj z w := fun h => nwz h.symm
    intro a b
    rcases L92.fin7_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases L92.fin7_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [g0, g1, g2, g3, g4, g5, g6] <;> adj_case

/-- **Claim H, two chords.** `γ 1 γ 3` and `γ 2 γ 4` are not both edges. -/
theorem claimH_both (c13 : G.Adj (γ 1) (γ 3)) (c24 : G.Adj (γ 2) (γ 4)) : False := by
  obtain ⟨h5, a01, a12, -, -, -, a14, -, -, -, -⟩ := h5_facts h₂ hM hr hinj hadj hmax hw hw0 hr5
  have ne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
  have noX14 := fun z (hz : ∀ i, γ i ≠ z) => h5_noX14 h₂ hM hr hinj hadj hmax hw hw0 hr5 hz
  -- a further vertex at `γ 2` has the metamours `γ 3, γ 1, γ 4`
  have noX2 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 2) := by
    intro z hz h
    obtain ⟨m3, m1⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    rw [show (2 : Fin r) + 1 = 3 by norm_num] at m3
    rw [show (2 : Fin r) - 1 = 1 by norm_num] at m1
    have n4 : ¬ G.Adj z (γ 4) := fun h' =>
      absurd (claimA h₂ hM hr hinj hadj hmax hz h' h) (by intro h; fin_contra h)
    exact L9.three_meta h₂ m3 m1 (L9.mk_meta (hz 4).symm n4 h c24) (ne 3 1 (by intro h; fin_contra h)) (ne 3 4 (by intro h; fin_contra h)) (ne 1 4 (by intro h; fin_contra h))
  -- a further vertex at `γ 3` has the metamours `γ 4, γ 2, γ 1`
  have noX3 : ∀ z, (∀ i, γ i ≠ z) → ¬ G.Adj z (γ 3) := by
    intro z hz h
    obtain ⟨m4, m2⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
    rw [show (3 : Fin r) + 1 = 4 by norm_num] at m4
    rw [show (3 : Fin r) - 1 = 2 by norm_num] at m2
    have n1 : ¬ G.Adj z (γ 1) := fun h' =>
      absurd (claimA h₂ hM hr hinj hadj hmax hz h' h) (by intro h; fin_contra h)
    exact L9.three_meta h₂ m4 m2 (L9.mk_meta (hz 1).symm n1 h c13.symm) (ne 4 2 (by intro h; fin_contra h)) (ne 4 1 (by intro h; fin_contra h)) (ne 2 1 (by intro h; fin_contra h))
  -- so every metamour of `γ 1` is `w`
  have key : ∀ t, G.IsMetamour (γ 1) t → t = w := by
    intro t ht
    obtain ⟨-, hn, c, h1, h2⟩ := isMetamour_iff.mp ht
    rcases on_or_extra γ t with ⟨j, rfl⟩ | ht'
    · exfalso
      rcases fin_enum_of hr5 (by norm_num) j with
        rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hn a01.symm
      · exact ht.ne rfl
      · exact hn a12
      · exact hn c13
      · exact hn a14
      all_goals omega
    · rcases on_or_extra γ c with ⟨k, rfl⟩ | hc
      · rcases fin_enum_of hr5 (by norm_num) k with
          rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h5_noX0 h₂ hM hr hinj hadj hmax hw hw0 hr5 ht' h2.symm
        · exact absurd h1 (G.irrefl)
        · exact absurd h2.symm (noX2 t ht')
        · exact absurd h2.symm (noX3 t ht')
        · exact absurd h2.symm (noX14 t ht').2
        all_goals omega
      · exact absurd h1.symm (noX14 c hc).1
  obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (γ 1)
  exact hab ((key a ha).trans (key b hb).symm)

/-- **Claim H.** For `r = 5`, `G` is `H₆ᵇ` or `H₇ᵃ`. -/
theorem claimH : Nonempty (G ≃g H6b) ∨ Nonempty (G ≃g H7a) := by
  have h5 := (h5_facts h₂ hM hr hinj hadj hmax hw hw0 hr5).1
  by_cases c13 : G.Adj (γ 1) (γ 3) <;> by_cases c24 : G.Adj (γ 2) (γ 4)
  · exact (claimH_both h₂ hM hr hinj hadj hmax hw hw0 hr5 c13 c24).elim
  · -- reflect the cycle: `k ↦ γ (-k)`
    right
    refine claimH_one (γ := fun k => γ (-k)) h₂ hM hr (fun a b h => neg_injective (hinj h))
      (refl_adj hadj) hmax (fun i => hw _) (by simpa using hw0) hr5 ?_ ?_
    · show ¬ G.Adj (γ (-1)) (γ (-3))
      rw [show (-1 : Fin r) = 4 by linear_combination -h5,
        show (-3 : Fin r) = 2 by linear_combination -h5]
      exact fun h => c24 h.symm
    · show G.Adj (γ (-2)) (γ (-4))
      rw [show (-2 : Fin r) = 3 by linear_combination -h5,
        show (-4 : Fin r) = 1 by linear_combination -h5]
      exact c13.symm
  · exact Or.inr (claimH_one h₂ hM hr hinj hadj hmax hw hw0 hr5 c13 c24)
  · exact Or.inl (claimH_none h₂ hM hr hinj hadj hmax hw hw0 hr5 c13 c24)

end H5

/-! ### Claim D: `r = 3` -/

section D3

variable (hr3 : r = 3)
include hr3

/-- Common facts for `r = 3`. -/
theorem d3_facts : (3 : Fin r) = 0 ∧ G.Adj (γ 0) (γ 1) ∧ G.Adj (γ 1) (γ 2) ∧ G.Adj (γ 2) (γ 0) ∧
    G.IsMetamour w (γ 1) ∧ G.IsMetamour w (γ 2) := by
  have h3 := cast_eq_zero_of hr3
  push_cast at h3
  have adjN : ∀ a b : Fin r, b = a + 1 → G.Adj (γ a) (γ b) := fun a b h => h ▸ hadj a
  obtain ⟨mw1, mw2⟩ := metaW h₂ hM hr hinj hadj hmax hw hw0
  rw [show (-1 : Fin r) = 2 by linear_combination -h3] at mw2
  exact ⟨h3, adjN 0 1 (by norm_num), adjN 1 2 (by norm_num),
    adjN 2 0 (by linear_combination -h3), mw1, mw2⟩

/-- Claim D: a further vertex adjacent to `γ 0` is `w` (otherwise `w, γ 1, z, γ 2` is a
`4`-cycle of the metamour graph). -/
theorem d3_noX0 {z : V} (hz : ∀ i, γ i ≠ z) (h : G.Adj z (γ 0)) : z = w := by
  obtain ⟨h3, -, -, -, mw1, mw2⟩ := d3_facts h₂ hM hr hinj hadj hmax hw hw0 hr3
  by_contra hzw
  obtain ⟨m1, m2⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
  rw [zero_add] at m1
  rw [zero_sub, show (-1 : Fin r) = 2 by linear_combination -h3] at m2
  rcases L9.mcycle4 h₂ hM mw1 m1.symm m2 mw2.symm (Ne.symm hzw)
    (hinj.ne (by intro h; fin_contra h)) (γ 0) with h | h | h | h
  · exact hw 0 h
  · exact absurd (hinj h) (by intro h; fin_contra h)
  · exact hz 0 h
  · exact absurd (hinj h) (by intro h; fin_contra h)

/-- **Claim D** with a further vertex `x` adjacent to `γ 2`: then `G = H₆ᵃ`. -/
theorem claimD_x {x : V} (hx : ∀ i, γ i ≠ x) (hx2 : G.Adj x (γ 2)) : Nonempty (G ≃g H6a) := by
  obtain ⟨h3, a01, a12, a20, mw1, mw2⟩ := d3_facts h₂ hM hr hinj hadj hmax hw hw0 hr3
  have ne : ∀ a b : Fin r, a ≠ b → γ a ≠ γ b := fun a b h e => h (hinj e)
  have nW : ∀ k : Fin r, k ≠ 0 → ¬ G.Adj w (γ k) := fun k hk =>
    notAdjW h₂ hM hr hinj hadj hmax hw hw0 hk
  have noX0 := fun z (hz : ∀ i, γ i ≠ z) (h : G.Adj z (γ 0)) =>
    d3_noX0 h₂ hM hr hinj hadj hmax hw hw0 hr3 hz h
  obtain ⟨mx0, mx1⟩ := claimA2 h₂ hM hr hinj hadj hmax hx hx2
  rw [show (2 : Fin r) + 1 = 0 by linear_combination h3] at mx0
  rw [show (2 : Fin r) - 1 = 1 by norm_num] at mx1
  have hxw : x ≠ w := fun e => nW 2 (by intro h; fin_contra h) (e ▸ hx2)
  have nx : ∀ i : Fin r, i ≠ 2 → ¬ G.Adj x (γ i) := fun i hi h =>
    hi (claimA h₂ hM hr hinj hadj hmax hx h hx2)
  -- `r = 3` is maximal, so there are no `4`-cycles
  have no4 : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False :=
    fun a b c d h01 h02 h03 h12 h13 h23 e1 e2 e3 e4 =>
      hmax 4 (by omega) (containsCycle_of_fn (m := 4) (by norm_num) ![a, b, c, d]
        (inj4 h01 h02 h03 h12 h13 h23) (cyc4 e1 e2 e3 e4))
  have nwx : ¬ G.Adj w x := fun h => no4 w (γ 0) (γ 2) x (hw 0).symm (hw 2).symm hxw.symm
    (ne 0 2 (by intro h; fin_contra h)) (hx 0) (hx 2) hw0 a20.symm hx2.symm h.symm
  -- a further vertex at `γ 1`
  obtain ⟨y, hy, hy1⟩ : ∃ y, (∀ i, γ i ≠ y) ∧ G.Adj y (γ 1) := by
    by_contra hno
    push Not at hno
    -- the further vertices at `γ 2`: only `x` (a third metamour of `γ 1` otherwise)
    have uniq2 : ∀ z, (∀ i, γ i ≠ z) → G.Adj z (γ 2) → z = x := by
      intro z hz h
      obtain ⟨-, m1⟩ := claimA2 h₂ hM hr hinj hadj hmax hz h
      rw [show (2 : Fin r) - 1 = 1 by norm_num] at m1
      rcases L9.meta_eq_or h₂ mw1.symm mx1.symm hxw.symm m1.symm with e | e
      · exact absurd (e ▸ h) (nW 2 (by intro h; fin_contra h))
      · exact e
    -- the second metamour `m` of `γ 0`
    obtain ⟨m, hmx, mm⟩ : ∃ m, m ≠ x ∧ G.IsMetamour (γ 0) m := by
      obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (γ 0)
      by_cases hax : a = x
      · exact ⟨b, fun e => hab (hax.trans e.symm), hb⟩
      · exact ⟨a, hax, ha⟩
    have hm : ∀ i, γ i ≠ m := by
      intro i e
      subst e
      rcases fin_enum_of hr3 (by norm_num) i with
        rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact mm.ne rfl
      · exact mm.not_adj a01
      · exact mm.not_adj a20.symm
      all_goals omega
    have nmγ : ∀ k : Fin r, ¬ G.Adj m (γ k) := by
      intro k h
      rcases fin_enum_of hr3 (by norm_num) k with
        rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact mm.not_adj h.symm
      · exact hno m hm h
      · exact hmx (uniq2 m hm h)
      all_goals omega
    -- `m` is adjacent to `w`
    have hmw : G.Adj m w := by
      obtain ⟨-, -, c, h1, h2⟩ := isMetamour_iff.mp mm
      rcases on_or_extra γ c with ⟨k, rfl⟩ | hc
      · exact absurd h2.symm (nmγ k)
      · obtain rfl := noX0 c hc h1.symm
        exact h2.symm
    -- further neighbours of `w` are metamours of `γ 0`, hence `m`
    have nbrW : ∀ t, (∀ i, γ i ≠ t) → G.Adj t w → t = m := by
      intro t ht h
      have ht0 : ¬ G.Adj (γ 0) t := fun h' => by
        obtain rfl := noX0 t ht h'.symm
        exact G.irrefl h
      rcases L9.meta_eq_or h₂ mx0.symm mm (Ne.symm hmx) (L9.mk_meta (ht 0) ht0 hw0.symm h.symm)
        with e | e
      · exact absurd (e ▸ h.symm) nwx
      · exact e
    -- `w` is the only neighbour of `m`
    have nbrM : ∀ t, G.Adj m t → t = w := by
      intro t h
      by_contra htw
      have ht : ∀ i, γ i ≠ t := fun i e => nmγ i (e ▸ h)
      by_cases htw' : G.Adj w t
      · obtain rfl := nbrW t ht htw'.symm
        exact G.irrefl h
      · rcases L9.meta_eq_or h₂ mw1 mw2 (ne 1 2 (by intro h; fin_contra h)) (L9.mk_meta (Ne.symm htw) htw' hmw.symm h)
          with e | e
        · exact ht 1 e.symm
        · exact ht 2 e.symm
    -- so every metamour of `m` is `γ 0`
    have key : ∀ t, G.IsMetamour m t → t = γ 0 := by
      intro t ht
      obtain ⟨-, -, c, h1, h2⟩ := isMetamour_iff.mp ht
      obtain rfl := nbrM c h1
      rcases on_or_extra γ t with ⟨j, rfl⟩ | ht'
      · by_contra hj
        exact nW j (fun e => hj (e ▸ rfl)) h2
      · exact absurd (nbrW t ht' h2.symm) ht.ne.symm
    obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ m
    exact hab ((key a ha).trans (key b hb).symm)
  obtain ⟨my2, my0⟩ := claimA2 h₂ hM hr hinj hadj hmax hy hy1
  rw [one_add_one_eq_two] at my2
  rw [sub_self] at my0
  have hyw : y ≠ w := fun e => nW 1 (by intro h; fin_contra h) (e ▸ hy1)
  have hyx : y ≠ x := fun e =>
    absurd (claimA h₂ hM hr hinj hadj hmax hx (e ▸ hy1) hx2) (by intro h; fin_contra h)
  have ny : ∀ i : Fin r, i ≠ 1 → ¬ G.Adj y (γ i) := fun i hi h =>
    hi (claimA h₂ hM hr hinj hadj hmax hy h hy1)
  have nwy : ¬ G.Adj w y := fun h => no4 w (γ 0) (γ 1) y (hw 0).symm (hw 1).symm hyw.symm
    (ne 0 1 (by intro h; fin_contra h)) (hy 0) (hy 1) hw0 a01 hy1.symm h.symm
  have nxy : ¬ G.Adj x y := fun h => no4 x (γ 2) (γ 1) y (hx 2).symm (hx 1).symm hyx.symm
    (ne 2 1 (by intro h; fin_contra h)) (hy 2) (hy 1) hx2 a12.symm hy1.symm h.symm
  -- the `6`-cycle `w, γ 1, x, γ 0, y, γ 2` of the metamour graph contains every vertex
  have hall := mcycle6 h₂ hM mw1 mx1.symm mx0 my0.symm my2 mw2.symm hxw.symm (ne 1 0 (by intro h; fin_contra h)) hyx.symm
    (ne 0 2 (by intro h; fin_contra h)) hyw (ne 2 1 (by intro h; fin_contra h))
  have n1 := nW 1 (by intro h; fin_contra h); have n2 := nW 2 (by intro h; fin_contra h)
  have nx0 := nx 0 (by intro h; fin_contra h); have nx1 := nx 1 (by intro h; fin_contra h)
  have ny0 := ny 0 (by intro h; fin_contra h); have ny2 := ny 2 (by intro h; fin_contra h)
  set g : Fin 6 → V := ![γ 0, γ 1, γ 2, w, y, x]
  have g0 : g 0 = γ 0 := rfl; have g1 : g 1 = γ 1 := rfl; have g2 : g 2 = γ 2 := rfl
  have g3 : g 3 = w := rfl; have g4 : g 4 = y := rfl; have g5 : g 5 = x := rfl
  refine iso_of_fn H6a g ?_ ?_ ?_
  · exact inj6 (ne 0 1 (by intro h; fin_contra h)) (ne 0 2 (by intro h; fin_contra h)) (hw 0) (hy 0) (hx 0) (ne 1 2 (by intro h; fin_contra h)) (hw 1) (hy 1) (hx 1) (hw 2) (hy 2) (hx 2)
      hyw.symm hxw.symm hyx
  · intro z
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
  · have a10 := a01.symm; have a21 := a12.symm; have a02 := a20.symm; have a0w := hw0.symm
    have a1y := hy1.symm; have a2x := hx2.symm
    have n1' : ¬ G.Adj (γ 1) w := fun h => n1 h.symm
    have n2' : ¬ G.Adj (γ 2) w := fun h => n2 h.symm
    have nx0' : ¬ G.Adj (γ 0) x := fun h => nx0 h.symm
    have nx1' : ¬ G.Adj (γ 1) x := fun h => nx1 h.symm
    have ny0' : ¬ G.Adj (γ 0) y := fun h => ny0 h.symm
    have ny2' : ¬ G.Adj (γ 2) y := fun h => ny2 h.symm
    have nxw : ¬ G.Adj x w := fun h => nwx h.symm
    have nyw : ¬ G.Adj y w := fun h => nwy h.symm
    have nyx : ¬ G.Adj y x := fun h => nxy h.symm
    intro a b
    rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [g0, g1, g2, g3, g4, g5] <;> adj_case

/-- **Claim D.** For `r = 3`, `G = H₆ᵃ`. -/
theorem claimD : Nonempty (G ≃g H6a) := by
  obtain ⟨h3, a01, a12, -, -, -⟩ := d3_facts h₂ hM hr hinj hadj hmax hw hw0 hr3
  by_cases hX2 : ∃ x, (∀ i, γ i ≠ x) ∧ G.Adj x (γ 2)
  · obtain ⟨x, hx, hx2⟩ := hX2
    exact claimD_x h₂ hM hr hinj hadj hmax hw hw0 hr3 hx hx2
  by_cases hX1 : ∃ y, (∀ i, γ i ≠ y) ∧ G.Adj y (γ 1)
  · -- reflect the cycle: `k ↦ γ (-k)`
    obtain ⟨y, hy, hy1⟩ := hX1
    refine claimD_x (γ := fun k => γ (-k)) h₂ hM hr (fun a b h => neg_injective (hinj h))
      (refl_adj hadj) hmax (fun i => hw _) (by simpa using hw0) hr3 (x := y) (fun i => hy _) ?_
    show G.Adj y (γ (-2))
    rwa [show (-2 : Fin r) = 1 by linear_combination -h3]
  -- otherwise every metamour of `γ 1` is `w`
  push Not at hX1 hX2
  have key : ∀ t, G.IsMetamour (γ 1) t → t = w := by
    intro t ht
    obtain ⟨-, hn, c, h1, h2⟩ := isMetamour_iff.mp ht
    rcases on_or_extra γ t with ⟨j, rfl⟩ | ht'
    · exfalso
      rcases fin_enum_of hr3 (by norm_num) j with
        rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hn a01.symm
      · exact ht.ne rfl
      · exact hn a12
      all_goals omega
    · rcases on_or_extra γ c with ⟨k, rfl⟩ | hc
      · rcases fin_enum_of hr3 (by norm_num) k with
          rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact d3_noX0 h₂ hM hr hinj hadj hmax hw hw0 hr3 ht' h2.symm
        · exact absurd h1 (G.irrefl)
        · exact absurd h2.symm (hX2 t ht')
        all_goals omega
      · exact absurd h1.symm (hX1 c hc)
  obtain ⟨a, b, hab, ha, hb⟩ := L9.exists_two_meta h₂ (γ 1)
  exact (hab ((key a ha).trans (key b hb).symm)).elim

end D3

end FI

/-! ### Assembly -/

omit [DecidableEq V] in
/-- A cycle of length `m` in `G` has at most `|V|` vertices. -/
theorem le_card_of_containsCycle {m : ℕ} (h : G.ContainsCycle m) : m ≤ Fintype.card V := by
  obtain ⟨f, hf⟩ := h
  simpa using Fintype.card_le_of_injective f hf

omit [DecidableEq V] in
/-- A connected graph that is not a tree contains a cycle. -/
theorem exists_containsCycle (hG : G.Connected) (hT : ¬ G.IsTree) :
    ∃ L, 3 ≤ L ∧ G.ContainsCycle L := by
  have hA : ¬ G.IsAcyclic := fun h => hT ⟨hG, h⟩
  simp only [IsAcyclic, not_forall, not_not] at hA
  obtain ⟨v, c, hc⟩ := hA
  have h3 := hc.three_le_length
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := G) (by omega)).mpr ⟨v, c, hc, rfl⟩
  exact ⟨c.length, h3, f.toHom, f.injective⟩

end L91

open L91 in
/-- **Lemma 9.1** (direct proof following the paper). Let `G` be a connected `2`-metamour-regular
graph with `n` vertices whose metamour graph equals `C_n`, that is not a tree and that does not
contain a cycle of length `n`. Then `G ∈ {H₆ᵃ, H₆ᵇ, H₇ᵃ}`. -/
theorem lemma91_direct {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V))) (hT : ¬ G.IsTree)
    (hC : ¬ G.ContainsCycle (Fintype.card V)) :
    G.IsOneOf [H6a, H6b] ∨ G.IsOneOf [H7a] := by
  classical
  have : Nonempty V := hG.nonempty
  have hM : G.metamourGraph.Connected := metamourGraph_connected_of_iso hMC
  obtain ⟨L, hL3, hL⟩ := exists_containsCycle hG hT
  -- a longest cycle, of length `r`
  set P : ℕ → Prop := fun m => 3 ≤ m ∧ G.ContainsCycle m with hP
  set r := Nat.findGreatest P (Fintype.card V) with hr_def
  have hPr : P r := Nat.findGreatest_spec (le_card_of_containsCycle hL) ⟨hL3, hL⟩
  have hr : 3 ≤ r := hPr.1
  have hrn : r < Fintype.card V := lt_of_le_of_ne (Nat.findGreatest_le _)
    (fun e => hC (e ▸ hPr.2))
  have hmax : ∀ m, r < m → ¬ G.ContainsCycle m := fun m hm h =>
    Nat.findGreatest_is_greatest hm (le_card_of_containsCycle h) ⟨by omega, h⟩
  have : NeZero r := ⟨by omega⟩
  obtain ⟨γ₀, hinj₀, hadj₀⟩ := fn_of_containsCycle (by omega) hPr.2
  -- a vertex `w` outside the cycle, adjacent to `γ₀ c` (Claim B)
  obtain ⟨u, hu⟩ : ∃ u, ∀ i, γ₀ i ≠ u := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective γ₀ h
    simp at this
    omega
  obtain ⟨p⟩ := hG.preconnected (γ₀ 0) u
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart (Set.range γ₀) ⟨0, rfl⟩
    (by rintro ⟨i, hi⟩; exact hu i hi)
  obtain ⟨c, hc⟩ := hd₁
  set w := d.toProd.2
  have hw' : ∀ i, γ₀ i ≠ w := fun i e => hd₂ ⟨i, e⟩
  -- rotate the cycle so that `w` is adjacent to `γ 0`
  set γ : Fin r → V := fun i => γ₀ (i + c)
  have hinj : Function.Injective γ := fun a b h => add_right_cancel (hinj₀ h)
  have hadj : ∀ i, G.Adj (γ i) (γ (i + 1)) := rot_adj hadj₀ c
  have hw : ∀ i, γ i ≠ w := fun i => hw' _
  have hw0 : G.Adj w (γ 0) := by
    show G.Adj w (γ₀ (0 + c))
    rw [zero_add, hc]
    exact d.adj.symm
  -- case distinction on `r`
  rcases (show r = 3 ∨ r = 4 ∨ r = 5 ∨ 6 ≤ r by omega) with h3 | h4 | h5 | h6
  · exact Or.inl ⟨H6a, by simp, L91.claimD h₂ hM hr hinj hadj hmax hw hw0 h3⟩
  · exact (L91.claimF h₂ hM hr hinj hadj hmax hw hw0 h4).elim
  · rcases L91.claimH h₂ hM hr hinj hadj hmax hw hw0 h5 with e | e
    · exact Or.inl ⟨H6b, by simp, e⟩
    · exact Or.inr ⟨H7a, by simp, e⟩
  · have := L91.claimG_le h₂ hM hr hinj hadj hmax hw hw0 (by omega)
    exact (L91.claimI h₂ hM hr hinj hadj hmax hw hw0 (by omega)).elim

end SimpleGraph
