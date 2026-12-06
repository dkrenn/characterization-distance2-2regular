module

public import MetamourGraphs.Prop97Finite
public import MetamourGraphs.Prop97F
public import MetamourGraphs.Exceptional

/-!
# Proposition 9.7: 2-metamour-regular graphs with disconnected metamour graph

As Theorem 3.20(c) is false as stated in the paper (see `theorem320c_counterexample`), the
hypothesis "statement (c) of Theorem 3.20 is satisfied" is replaced by the corrected (c′):
the metamour graph is not connected and `Gᶜ ≠ M`. (Under the original hypothesis, Proposition 9.7
would also be false: `K₃,₃ = C̄₃ ∇ C̄₃` satisfies the original (c), but is not in the list.)

Proof structure:
* The two connected components of the metamour graph are the two sides; by Claim B
  (`Side.classification`) each side is of type `(2,2)`, `(2,1,1)`, `(1,1,1)` or `F`.
* Claim F (`Side.regular_two_of_typeF`): if a side is of type `F`, then `G` is `2`-regular, hence
  a cycle, of even length as the metamour graph is disconnected.
* Claims C, D, E, G, H, I (`case_22_22`, …, `case_111_111`): the remaining nine combinations
  (six up to symmetry) are finite and checked exhaustively.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem SideType22.congr {Q Q' : V → Prop} (h : ∀ w, Q w ↔ Q' w) {x p y q : V}
    (hA : SideType22 G Q x p y q) : SideType22 G Q' x p y q :=
  ⟨fun w => (h w).symm.trans (hA.1 w), hA.2⟩

theorem SideType211.congr {Q Q' : V → Prop} (h : ∀ w, Q w ↔ Q' w) {x p y y' : V}
    (hA : SideType211 G Q x p y y') : SideType211 G Q' x p y y' :=
  ⟨fun w => (h w).symm.trans (hA.1 w), hA.2⟩

theorem SideType111.congr {Q Q' : V → Prop} (h : ∀ w, Q w ↔ Q' w) {x y y' : V}
    (hA : SideType111 G Q x y y') : SideType111 G Q' x y y' :=
  ⟨fun w => (h w).symm.trans (hA.1 w), hA.2⟩

theorem six_le_card_of_ne [Fintype V] {a b c d e f : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f)
    (hef : e ≠ f) : 6 ≤ Fintype.card V := by
  have hinj : Function.Injective ![a, b, c, d, e, f] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Proposition 9.7** (with corrected hypothesis). Let `G` be a connected `2`-metamour-regular
graph with `n` vertices whose metamour graph `M` is not connected, and with `Gᶜ ≠ M`. Then `n ≥ 6`
and one of
* (a) `G = C_n` and `n` is even, or
* (b) `G ∈ {H₄,₄ᵃ, H₄,₄ᵇ, H₄,₄ᶜ, H₄,₃ᵃ, …, H₄,₃ᵈ, H₃,₃ᵃ, …, H₃,₃ᵉ}`
holds. -/
theorem prop97 [Fintype V] (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hM : ¬ G.metamourGraph.Connected) (hc : Gᶜ ≠ G.metamourGraph) :
    6 ≤ Fintype.card V ∧
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        G.IsOneOf [H44a, H44b, H44c] ∨ G.IsOneOf [H43a, H43b, H43c, H43d] ∨
        G.IsOneOf [H33a, H33b, H33c, H33d, H33e]) := by
  have : Nonempty V := hG.nonempty
  set M := G.metamourGraph
  obtain ⟨x₀, y₀, hxy⟩ := exists_not_reachable_of_not_connected hM
  let P : V → Prop := fun w => M.Reachable x₀ w
  have hP : RespectsMetamours G P := respectsMetamours_reachable x₀
  have hnP' : RespectsMetamours G (fun w => ¬ P w) := fun u v h => not_congr (hP u v h)
  have hdich : ∀ w, ¬ P w ↔ M.Reachable y₀ w := by
    intro w
    constructor
    · intro hw
      rcases theorem320c hG hc hxy w with h | h
      · exact absurd h hw
      · exact h
    · intro hw hw'
      exact hxy (hw'.trans hw.symm)
  have hPx₀ : P x₀ := Reachable.refl x₀
  have hPy₀ : ¬ P y₀ := (hdich y₀).mpr (Reachable.refl y₀)
  -- Neither side is connected (otherwise `G` is a join and `Gᶜ = M`).
  have hnP : ¬ ∀ u v, P u → P v → (G.sideGraph P).Reachable u v := fun hconn =>
    hc (compl_eq_metamourGraph_of_join hPx₀ hPy₀ (claimB hG hP hconn))
  have hnQ : ¬ ∀ u v, ¬ P u → ¬ P v → (G.sideGraph (fun w => ¬ P w)).Reachable u v :=
    fun hconn => hc (compl_eq_metamourGraph_of_join (P := fun w => ¬ P w) hPy₀
      (fun h => h hPx₀) (claimB hG hnP' hconn))
  have hPc : ∀ w w', P w → (P w' ↔ M.Reachable w w') := fun w w' hw =>
    ⟨fun h => hw.symm.trans h, fun h => hw.trans h⟩
  have hQc : ∀ w w', ¬ P w → (¬ P w' ↔ M.Reachable w w') := by
    intro w w' hw
    rw [hdich] at hw
    rw [hdich]
    exact ⟨fun h => hw.symm.trans h, fun h => hw.trans h⟩
  -- `n ≥ 6`: both sides contain a metamour triangle or longer cycle.
  have h6 : 6 ≤ Fintype.card V := by
    obtain ⟨a, hxa⟩ := exists_metamour h₂ x₀
    obtain ⟨b, hba, hxb⟩ := exists_other_metamour h₂ hxa
    obtain ⟨c, hyc⟩ := exists_metamour h₂ y₀
    obtain ⟨d, hdc, hyd⟩ := exists_other_metamour h₂ hyc
    have ha : P a := Side.side_of_isMetamour hP hPx₀ hxa
    have hb : P b := Side.side_of_isMetamour hP hPx₀ hxb
    have hc' : ¬ P c := Side.side_of_isMetamour hnP' hPy₀ hyc
    have hd : ¬ P d := Side.side_of_isMetamour hnP' hPy₀ hyd
    have hne : ∀ u v, P u → ¬ P v → u ≠ v := fun u v hu hv h => hv (h ▸ hu)
    exact six_le_card_of_ne (a := x₀) (b := a) (c := b) (d := y₀) (e := c) (f := d)
      hxa.ne hxb.ne (hne _ _ hPx₀ hPy₀) (hne _ _ hPx₀ hc') (hne _ _ hPx₀ hd) hba.symm
      (hne _ _ ha hPy₀) (hne _ _ ha hc') (hne _ _ ha hd) (hne _ _ hb hPy₀) (hne _ _ hb hc')
      (hne _ _ hb hd) hyc.ne hyd.ne hdc.symm
  refine ⟨h6, ?_⟩
  -- Claim F.
  have caseF : ∀ Q : V → Prop, RespectsMetamours G Q → SideTypeF G Q → (∃ x, Q x) →
      (Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
    intro Q hQ hF hne
    obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hG
      (Side.regular_two_of_typeF hG h₂ hQ hF hne)
    refine ⟨?_, ⟨e⟩⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 5 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [hm] at e hodd
    exact hM ((Iso.metamourGraph e).connected_iff.mpr
      (cycleGraph_metamourGraph_connected_iff.mpr hodd))
  have hnn : ∀ w, ¬ ¬ P w ↔ P w := fun w => not_not
  have sideP := Side.classification hG h₂ hP hnP hPc hPx₀
  have sideQ := Side.classification (Q := fun w => ¬ P w) hG h₂ hnP' hnQ hQc hPy₀
  -- Helpers to produce the conclusion from the finite cases.
  have mk8 : G.IsOneOf [H44a] ∨ G.IsOneOf [H44b] ∨ G.IsOneOf [H44c] →
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        G.IsOneOf [H44a, H44b, H44c] ∨ G.IsOneOf [H43a, H43b, H43c, H43d] ∨
        G.IsOneOf [H33a, H33b, H33c, H33d, H33e]) := by
    intro h
    refine Or.inr (Or.inl ?_)
    rcases h with h | h | h
    · exact h.mono fun K hK => List.subset_append_left [H44a] [H44b, H44c] hK
    · exact h.mono fun K hK => List.subset_append_right [H44a] [H44b, H44c]
        (List.subset_append_left [H44b] [H44c] hK)
    · exact h.mono fun K hK => List.subset_append_right [H44a] [H44b, H44c]
        (List.subset_append_right [H44b] [H44c] hK)
  have mk7 : G.IsOneOf [H43a, H43b] ∨ G.IsOneOf [H43c, H43d] →
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        G.IsOneOf [H44a, H44b, H44c] ∨ G.IsOneOf [H43a, H43b, H43c, H43d] ∨
        G.IsOneOf [H33a, H33b, H33c, H33d, H33e]) := by
    intro h
    refine Or.inr (Or.inr (Or.inl ?_))
    rcases h with h | h
    · exact h.mono fun K hK => List.subset_append_left [H43a, H43b] [H43c, H43d] hK
    · exact h.mono fun K hK => List.subset_append_right [H43a, H43b] [H43c, H43d] hK
  have mk6 : (Nonempty (G ≃g cycleGraph 6) ∨ G.IsOneOf [H33a, H33b, H33c, H33d, H33e]) →
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        G.IsOneOf [H44a, H44b, H44c] ∨ G.IsOneOf [H43a, H43b, H43c, H43d] ∨
        G.IsOneOf [H33a, H33b, H33c, H33d, H33e]) := by
    rintro (he | h)
    · obtain ⟨e⟩ := he
      left
      have hcard : Fintype.card V = 6 := by simpa using Fintype.card_congr e.toEquiv
      rw [hcard]
      exact ⟨by decide, ⟨e⟩⟩
    · exact Or.inr (Or.inr (Or.inr h))
  rcases sideP with ⟨a0, a1, a2, a3, hA⟩ | ⟨a0, a1, a2, a3, hA⟩ | ⟨a0, a1, a2, hA⟩ | hF
  rotate_right
  · exact Or.inl (caseF P hP hF ⟨x₀, hPx₀⟩)
  all_goals
    rcases sideQ with ⟨c0, c1, c2, c3, hC⟩ | ⟨c0, c1, c2, c3, hC⟩ | ⟨c0, c1, c2, hC⟩ | hF
    rotate_right
    · exact Or.inl (caseF _ hnP' hF ⟨y₀, hPy₀⟩)
  -- The nine finite combinations.
  · exact mk8 (Or.inl (case_22_22 h₂ hP hc hA hC))
  · exact mk8 (Or.inr (Or.inl (case_22_211 h₂ hP hc hA hC)))
  · exact mk7 (Or.inl (case_22_111 h₂ hP hc hA hC))
  · exact mk8 (Or.inr (Or.inl (case_22_211 h₂ hnP' hc hC (hA.congr fun w => (hnn w).symm))))
  · exact mk8 (Or.inr (Or.inr (case_211_211 h₂ hP hc hA hC)))
  · exact mk7 (Or.inr (case_211_111 h₂ hP hc hA hC))
  · exact mk7 (Or.inl (case_22_111 h₂ hnP' hc hC (hA.congr fun w => (hnn w).symm)))
  · exact mk7 (Or.inr (case_211_111 h₂ hnP' hc hC (hA.congr fun w => (hnn w).symm)))
  · exact mk6 (case_111_111 h₂ hP hc hA hC)

end SimpleGraph
