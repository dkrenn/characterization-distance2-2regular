module

public import MetamourGraphs.Prop96Decide
public import MetamourGraphs.Prop96Local

/-!
# Proposition 9.6: small orders

For `N ≤ 7`, and for `N = 8` with a vertex adjacent to all vertices but its two metamours, a graph
on `Fin N` with metamour graph `0, 1, …, N - 1` (`SimpleGraph.CycMet`) coincides with one of the
graphs `pairGraph …` enumerated in `MetamourGraphs.Prop96Decide` (the free pairs are exactly the pairs of
vertices that are not cycle neighbours). The exhaustive kernel checks then give the classification.
-/

@[expose] public section

namespace SimpleGraph

open scoped Fin.CommRing

/-- A graph on `Fin n` agreeing with a Boolean adjacency function is `ofBool` of it. -/
theorem eq_ofBool {n : ℕ} {G : SimpleGraph (Fin n)} (A : Fin n → Fin n → Bool)
    (hA : ∀ i j, i ≠ j → (A i j = true ↔ G.Adj i j)) : G = ofBool A := by
  ext i j
  change G.Adj i j ↔ i ≠ j ∧ (A i j || A j i) = true
  constructor
  · intro h
    have hij := G.ne_of_adj h
    exact ⟨hij, by rw [Bool.or_eq_true, hA i j hij]; exact Or.inl h⟩
  · rintro ⟨hij, h⟩
    rw [Bool.or_eq_true, hA i j hij, hA j i (Ne.symm hij)] at h
    exact h.elim id fun h' => h'.symm

variable {n : ℕ} [NeZero n]

theorem CycMet.not_adj_of' {G : SimpleGraph (Fin n)} (hC : CycMet G) :
    ∀ i j : Fin n, (j = i + 1 ∨ i = j + 1) → ¬ G.Adj i j := by
  rintro i j (h | h)
  · exact hC.not_adj_of (Or.inl h)
  · exact hC.not_adj_of (Or.inr (by rw [h]; ring))

theorem cycMetProp_of {G H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hC : CycMet G)
    (h : G = H) : CycMetProp H := by
  subst h
  intro i
  exact hC.exists_common (Or.inl rfl)

theorem twoMMRProp_of {G H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hC : CycMet G)
    (h : G = H) : TwoMMRProp H := by
  subst h
  exact (twoMMRProp_iff _).mpr hC.isMetamourRegular_two

omit [NeZero n] in
theorem compl_eq_of_not_nonGeneric {G H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (h : G = H)
    (hng : ¬ NonGenericProp H) : Gᶜ = G.metamourGraph := by
  subst h
  by_contra hne
  exact hng ((nonGenericProp_iff _).mpr hne)

omit [NeZero n] in
theorem iso_of_isoWitness {G H T : SimpleGraph (Fin n)} [DecidableRel H.Adj] [DecidableRel T.Adj]
    {σ : Fin n → Fin n} (h : G = H) (hw : IsoWitness H T σ) : Nonempty (G ≃g T) := by
  subst h
  exact hw.nonempty_iso

set_option maxHeartbeats 1000000 in
theorem eq_pairGraph_3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (hC : CycMet G) :
    G = pairGraph 3 fixed96_3 free96_3 [] := by
  have hM := hC.not_adj_of'
  apply eq_ofBool
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact iff_of_false Bool.false_ne_true (hM _ _ (by decide))

theorem false_of_cycMet_3 (G : SimpleGraph (Fin 3)) (hC : CycMet G) : False := by
  classical
  have h := eq_pairGraph_3 G hC
  have hc := compl_eq_of_not_nonGeneric h
    (check96_3  (cycMetProp_of hC h) (twoMMRProp_of hC h))
  have := five_le_card_of_compl_eq hC.isMetamourRegular_two hc
  simp at this

set_option maxHeartbeats 1000000 in
theorem eq_pairGraph_4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (hC : CycMet G) :
    G = pairGraph 4 fixed96_4 free96_4 [decide (G.Adj 0 2), decide (G.Adj 1 3)] := by
  have hM := hC.not_adj_of'
  apply eq_ofBool
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact decide_eq_true_iff
    | exact decide_eq_true_iff.trans (G.adj_comm _ _)
    | exact iff_of_false Bool.false_ne_true (hM _ _ (by decide))

theorem false_of_cycMet_4 (G : SimpleGraph (Fin 4)) (hC : CycMet G) : False := by
  classical
  have h := eq_pairGraph_4 G hC
  have hc := compl_eq_of_not_nonGeneric h
    (check96_4 (decide (G.Adj 0 2)) (decide (G.Adj 1 3)) (cycMetProp_of hC h) (twoMMRProp_of hC h))
  have := five_le_card_of_compl_eq hC.isMetamourRegular_two hc
  simp at this

set_option maxHeartbeats 1000000 in
theorem eq_pairGraph_5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hC : CycMet G) :
    G = pairGraph 5 fixed96_5 free96_5 [decide (G.Adj 0 2), decide (G.Adj 0 3), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 2 4)] := by
  have hM := hC.not_adj_of'
  apply eq_ofBool
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact decide_eq_true_iff
    | exact decide_eq_true_iff.trans (G.adj_comm _ _)
    | exact iff_of_false Bool.false_ne_true (hM _ _ (by decide))

theorem compl_eq_of_cycMet_5 (G : SimpleGraph (Fin 5)) (hC : CycMet G) :
    Gᶜ = G.metamourGraph := by
  classical
  have h := eq_pairGraph_5 G hC
  exact compl_eq_of_not_nonGeneric h
    (check96_5 (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 2 4)) (cycMetProp_of hC h) (twoMMRProp_of hC h))

set_option maxHeartbeats 1000000 in
theorem eq_pairGraph_6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hC : CycMet G) :
    G = pairGraph 6 fixed96_6 free96_6 [decide (G.Adj 0 2), decide (G.Adj 0 3), decide (G.Adj 0 4), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 2 4), decide (G.Adj 2 5), decide (G.Adj 3 5)] := by
  have hM := hC.not_adj_of'
  apply eq_ofBool
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact decide_eq_true_iff
    | exact decide_eq_true_iff.trans (G.adj_comm _ _)
    | exact iff_of_false Bool.false_ne_true (hM _ _ (by decide))

theorem classify_cycMet_6 (G : SimpleGraph (Fin 6)) (hC : CycMet G) :
    Gᶜ = G.metamourGraph ∨ G.IsOneOf [H6a, H6b, H6c] := by
  classical
  have h := eq_pairGraph_6 G hC
  by_cases hng : NonGenericProp (pairGraph 6 fixed96_6 free96_6 [decide (G.Adj 0 2), decide (G.Adj 0 3), decide (G.Adj 0 4), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 2 4), decide (G.Adj 2 5), decide (G.Adj 3 5)])
  · right
    rcases check96_6 (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5)) (cycMetProp_of hC h) (twoMMRProp_of hC h) hng with w | w | w
    · exact ⟨H6a, by simp only [List.mem_cons, true_or], iso_of_isoWitness h w⟩
    · exact ⟨H6b, by simp only [List.mem_cons, true_or, or_true], iso_of_isoWitness h w⟩
    · exact ⟨H6c, by simp only [List.mem_cons, true_or, or_true], iso_of_isoWitness h w⟩
  · exact Or.inl (compl_eq_of_not_nonGeneric h hng)

set_option maxHeartbeats 1000000 in
theorem eq_pairGraph_7 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (hC : CycMet G) :
    G = pairGraph 7 fixed96_7 free96_7 [decide (G.Adj 0 2), decide (G.Adj 0 3), decide (G.Adj 0 4), decide (G.Adj 0 5), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 1 6), decide (G.Adj 2 4), decide (G.Adj 2 5), decide (G.Adj 2 6), decide (G.Adj 3 5), decide (G.Adj 3 6), decide (G.Adj 4 6)] := by
  have hM := hC.not_adj_of'
  apply eq_ofBool
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact decide_eq_true_iff
    | exact decide_eq_true_iff.trans (G.adj_comm _ _)
    | exact iff_of_false Bool.false_ne_true (hM _ _ (by decide))

theorem classify_cycMet_7 (G : SimpleGraph (Fin 7)) (hC : CycMet G) :
    Gᶜ = G.metamourGraph ∨ Nonempty (G ≃g cycleGraph 7) ∨ G.IsOneOf [H7a, H7b] := by
  classical
  have h := eq_pairGraph_7 G hC
  by_cases hng : NonGenericProp (pairGraph 7 fixed96_7 free96_7 [decide (G.Adj 0 2), decide (G.Adj 0 3), decide (G.Adj 0 4), decide (G.Adj 0 5), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 1 6), decide (G.Adj 2 4), decide (G.Adj 2 5), decide (G.Adj 2 6), decide (G.Adj 3 5), decide (G.Adj 3 6), decide (G.Adj 4 6)])
  · right
    rcases check96_7 (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 6)) (cycMetProp_of hC h) (twoMMRProp_of hC h) hng with w | w | w
    · exact Or.inl (iso_of_isoWitness h w)
    · exact Or.inr ⟨H7a, by simp only [List.mem_cons, true_or], iso_of_isoWitness h w⟩
    · exact Or.inr ⟨H7b, by simp only [List.mem_cons, true_or, or_true], iso_of_isoWitness h w⟩
  · exact Or.inl (compl_eq_of_not_nonGeneric h hng)

set_option maxHeartbeats 1000000 in
theorem eq_pairGraph_8r (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (hC : CycMet G)
    (hfull : ∀ v, v ≠ 0 → v ≠ 1 → v ≠ -1 → G.Adj 0 v) :
    G = pairGraph 8 fixed96_8r free96_8r [decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 1 6), decide (G.Adj 2 7), decide (G.Adj 3 7), decide (G.Adj 4 7), decide (G.Adj 5 7), decide (G.Adj 1 7)] := by
  have hM := hC.not_adj_of'
  have hAA : ∀ i j, G.Adj 0 i → G.Adj 0 j → i ≠ j → j ≠ i + 1 → j ≠ i - 1 → G.Adj i j := by
    intro i j hi hj hij h₁ h₂
    by_contra h
    rcases hC.eq_of_adj_adj hi.symm hj hij h with e | e
    · exact h₁ e
    · exact h₂ e
  apply eq_ofBool
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact decide_eq_true_iff
    | exact decide_eq_true_iff.trans (G.adj_comm _ _)
    | exact iff_of_false Bool.false_ne_true (hM _ _ (by decide))
    | exact iff_of_true rfl (hfull _ (by decide) (by decide) (by decide))
    | exact iff_of_true rfl (hfull _ (by decide) (by decide) (by decide)).symm
    | exact iff_of_true rfl (hAA _ _ (hfull _ (by decide) (by decide) (by decide))
        (hfull _ (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))

theorem compl_eq_of_cycMet_8r (G : SimpleGraph (Fin 8)) (hC : CycMet G)
    (hfull : ∀ v, v ≠ 0 → v ≠ 1 → v ≠ -1 → G.Adj 0 v) :
    Gᶜ = G.metamourGraph := by
  classical
  have h := eq_pairGraph_8r G hC hfull
  exact compl_eq_of_not_nonGeneric h
    (check96_8r (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 7)) (decide (G.Adj 3 7)) (decide (G.Adj 4 7)) (decide (G.Adj 5 7)) (decide (G.Adj 1 7)) (cycMetProp_of hC h) (twoMMRProp_of hC h))

end SimpleGraph
