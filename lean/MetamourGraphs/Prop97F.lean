module

public import MetamourGraphs.Prop97Sides

/-!
# Proposition 9.7, Claim F

If one side is of type `F` (all components single vertices, metamour cycle of length `≥ 4`), then
`G` is `2`-regular, hence `G = C_n` (and `n` is even).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Side

variable {P : V → Prop} (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
  (hP : RespectsMetamours G P) (hF : SideTypeF G P)

theorem isMetamour_of_not_reachable_not {a b c : V} (ha : ¬ P a) (hc : ¬ P c)
    (hac : ¬ (G.sideGraph P).Reachable a c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.IsMetamour a c := by
  have := isMetamour_of_not_reachable (P := fun v => ¬ P v) (G := G) ha hc
    (by rwa [sideGraph_not]) hab hbc
  exact this

include hF in
/-- (F1) Other `P`-neighbours of a neighbour of `x` are metamours of `x`. -/
theorem F1 {x z w : V} (hx : P x) (hxz : G.Adj x z) (hzw : G.Adj z w) (hw : P w) (hwx : w ≠ x) :
    G.IsMetamour x w :=
  isMetamour_iff.mpr ⟨hwx.symm, hF.1 x w hx hw, z, hxz, hzw⟩

include hF in
/-- Neighbours of a vertex on side `P` are on the other side. -/
theorem F_cross {x z : V} (hx : P x) (hxz : G.Adj x z) : ¬ P z :=
  fun hz => hF.1 x z hx hz hxz

include hF hP in
/-- (F2) No vertex is adjacent to both metamours `a`, `b` of `x`. -/
theorem F2 {x a b z : V} (hx : P x) (hxa : G.IsMetamour x a) (hxb : G.IsMetamour x b)
    (hab : a ≠ b) (hza : G.Adj z a) (hzb : G.Adj z b) : False := by
  have ha : P a := side_of_isMetamour hP hx hxa
  have hb : P b := side_of_isMetamour hP hx hxb
  exact hF.2 x a b hx hxa hxb hab (isMetamour_iff.mpr ⟨hab, hF.1 a b ha hb, z, hza.symm, hzb⟩)

include hF hP in
/-- Key step for (F5) and (F6): if `x` has metamours `a ≠ b` and `zb` is a common neighbour of `x`
and `b`, then `zb` has the metamour `z_{b'}` (via `b` and the other metamour `b'` of `b`); every
common neighbour `z` of `x` and some vertex other than `b` (or of `x` alone) that is not adjacent
to `b` is a metamour of `zb`. -/
theorem F_metamour_via {x b zb z : V} (hx : P x) (hxb : G.IsMetamour x b) (hxzb : G.Adj x zb)
    (hzbb : G.Adj zb b) (hxz : G.Adj x z) (hzb : ¬ G.Adj z b) : G.IsMetamour zb z := by
  have hzb' : ¬ P zb := F_cross hF hx hxzb
  have hz' : ¬ P z := F_cross hF hx hxz
  refine isMetamour_of_not_reachable_not hzb' hz' ?_ hxzb.symm hxz
  intro hr
  -- Otherwise `z` would be adjacent to `b` by Claim A.
  have hb : P b := side_of_isMetamour hP hx hxb
  exact hzb (claimA hP hr (Reachable.refl b) (fun h => hzb' (h.mpr hb)) hzbb)

include h₂ hF hP in
/-- The second metamour of `zb` (a common neighbour of `x` and `b`) obtained via `b`. -/
theorem F_other {x b zb : V} (hx : P x) (hxb : G.IsMetamour x b) (hxzb : G.Adj x zb)
    (hzbb : G.Adj zb b) (a : V) (hxa : G.IsMetamour x a) (hab : a ≠ b) :
    ∃ zb', G.IsMetamour zb zb' ∧ ¬ G.Adj zb' x ∧ G.Adj zb' b := by
  have hb : P b := side_of_isMetamour hP hx hxb
  obtain ⟨b', hb'x, hbb'⟩ := exists_other_metamour h₂ hxb.symm
  have hb'b : b' ≠ b := hbb'.ne.symm
  have hb'a : b' ≠ a := by
    rintro rfl
    exact hF.2 x b' b hx hxa hxb hab hbb'.symm
  have hb' : P b' := side_of_isMetamour hP hb hbb'
  obtain ⟨-, -, zb', hbzb', hzb'b'⟩ := isMetamour_iff.mp hbb'
  have hzb'P : ¬ P zb' := F_cross hF hb hbzb'
  have hzbP : ¬ P zb := F_cross hF hx hxzb
  -- `zb'` is not adjacent to `x`: otherwise `b'` would be a metamour of `x`.
  have hnx : ¬ G.Adj zb' x := by
    intro h
    have := F1 hF hx h.symm hzb'b' hb' hb'x
    rcases eq_or_eq_of_isMetamour h₂ hxa hxb hab this with h' | h'
    · exact hb'a h'
    · exact hb'b h'
  refine ⟨zb', ?_, hnx, hbzb'.symm⟩
  refine isMetamour_of_not_reachable_not hzbP hzb'P ?_ hzbb hbzb'
  intro hr
  exact hnx (claimA hP hr (Reachable.refl x) (fun h => hzbP (h.mpr hx)) hxzb.symm)

include h₂ hF hP in
/-- (F5) Every neighbour of `x` is adjacent to `a` or to `b`. -/
theorem F5 {x a b z : V} (hx : P x) (hxa : G.IsMetamour x a) (hxb : G.IsMetamour x b)
    (hab : a ≠ b) (hxz : G.Adj x z) : G.Adj z a ∨ G.Adj z b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hza, hzb⟩ := hcon
  obtain ⟨-, -, za, hxza, hzaa⟩ := isMetamour_iff.mp hxa
  obtain ⟨-, -, zb, hxzb, hzbb⟩ := isMetamour_iff.mp hxb
  -- `za` has the three metamours `z`, `zb` and `za'`.
  have hzab : ¬ G.Adj zb a := fun h => F2 hP hF hx hxa hxb hab h hzbb
  have m1 : G.IsMetamour za z := F_metamour_via hP hF hx hxa hxza hzaa hxz hza
  have m2 : G.IsMetamour za zb := F_metamour_via hP hF hx hxa hxza hzaa hxzb hzab
  obtain ⟨za', m3, hza'x, hza'a⟩ := F_other h₂ hP hF hx hxa hxza hzaa b hxb hab.symm
  refine not_three_metamours h₂ m1 m2 m3 ?_ ?_ ?_
  · rintro rfl; exact hzb hzbb
  · rintro rfl; exact hza hza'a
  · rintro rfl; exact hza'x hxzb.symm

include h₂ hF hP in
/-- (F6) `x` has only one neighbour adjacent to `a`. -/
theorem F6 {x a b z z' : V} (hx : P x) (hxa : G.IsMetamour x a) (hxb : G.IsMetamour x b)
    (hab : a ≠ b) (hxz : G.Adj x z) (hxz' : G.Adj x z') (hza : G.Adj z a) (hz'a : G.Adj z' a) :
    z = z' := by
  by_contra hne
  obtain ⟨-, -, zb, hxzb, hzbb⟩ := isMetamour_iff.mp hxb
  have hzb : ¬ G.Adj z b := fun h => F2 hP hF hx hxa hxb hab hza h
  have hz'b : ¬ G.Adj z' b := fun h => F2 hP hF hx hxa hxb hab hz'a h
  have m1 : G.IsMetamour zb z := F_metamour_via hP hF hx hxb hxzb hzbb hxz hzb
  have m2 : G.IsMetamour zb z' := F_metamour_via hP hF hx hxb hxzb hzbb hxz' hz'b
  obtain ⟨zb', m3, hzb'x, hzb'b⟩ := F_other h₂ hP hF hx hxb hxzb hzbb a hxa hab
  refine not_three_metamours h₂ m1 m2 m3 hne ?_ ?_
  · rintro rfl; exact hzb'x hxz.symm
  · rintro rfl; exact hzb'x hxz'.symm

include hG h₂ hF hP in
/-- Claim F: if the side `P` is of type `F`, then `G` is `2`-regular. -/
theorem regular_two_of_typeF (hne : ∃ x, P x) (v : V) : (G.neighborSet v).ncard = 2 := by
  -- Vertices on side `P`.
  have hP2 : ∀ x, P x → (G.neighborSet x).ncard = 2 := by
    intro x hx
    obtain ⟨a, hxa⟩ := exists_metamour h₂ x
    obtain ⟨b, hba, hxb⟩ := exists_other_metamour h₂ hxa
    obtain ⟨-, -, za, hxza, hzaa⟩ := isMetamour_iff.mp hxa
    obtain ⟨-, -, zb, hxzb, hzbb⟩ := isMetamour_iff.mp hxb
    have hN : G.neighborSet x = {za, zb} := by
      ext z
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hxz
        rcases F5 h₂ hP hF hx hxa hxb hba.symm hxz with h | h
        · exact Or.inl (F6 h₂ hP hF hx hxa hxb hba.symm hxz hxza h hzaa)
        · exact Or.inr (F6 h₂ hP hF hx hxb hxa hba hxz hxzb h hzbb)
      · rintro (rfl | rfl)
        · exact hxza
        · exact hxzb
    rw [hN, Set.ncard_pair]
    rintro rfl
    exact F2 hP hF hx hxa hxb hba.symm hzaa hzbb
  by_cases hv : P v
  · exact hP2 v hv
  -- A vertex `v` on the other side has a neighbour `x` on side `P` (by Claim A), and then
  -- its neighbours are exactly `x` and one metamour `a` of `x`.
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p⟩ := hG.preconnected v x₀
  obtain ⟨c, d, hvc, hcd, hcd'⟩ := exists_crossing_edge (P := P) p (fun h => hv (h.mpr hx₀))
  have hc : ¬ P c := fun h => hv ((sideGraph_reachable_side hvc).mpr h)
  have hd : P d := by
    by_contra hd
    exact hcd' ⟨fun h => absurd h hc, fun h => absurd h hd⟩
  have hvd : G.Adj v d :=
    claimA hP hvc.symm (Reachable.refl d) (fun h => hc (h.mpr hd)) hcd
  obtain ⟨a, hda⟩ := exists_metamour h₂ d
  obtain ⟨b, hba, hdb⟩ := exists_other_metamour h₂ hda
  -- Without loss of generality `v` is adjacent to `a`.
  have key : ∀ a b, G.IsMetamour d a → G.IsMetamour d b → a ≠ b → G.Adj v a →
      (G.neighborSet v).ncard = 2 := by
    intro a b hda hdb hab hva
    have ha : P a := side_of_isMetamour hP hd hda
    have hN : G.neighborSet v = {d, a} := by
      ext w
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hvw
        by_cases hw : P w
        · by_cases hwd : w = d
          · exact Or.inl hwd
          · right
            have := F1 hF hd hvd.symm hvw hw hwd
            rcases eq_or_eq_of_isMetamour h₂ hda hdb hab this with h | h
            · exact h
            · exfalso; subst h; exact F2 hP hF hd hda hdb hab hva hvw
        · -- `w` would be in the side component of `v`, hence adjacent to `d` and `a`.
          exfalso
          have hr : (G.sideGraph P).Reachable v w :=
            sideGraph_reachable_of_adj hvw ⟨fun h => absurd h hv, fun h => absurd h hw⟩
          have hwd : G.Adj w d := claimA hP hr (Reachable.refl d) (fun h => hv (h.mpr hd)) hvd
          have hwa : G.Adj w a := claimA hP hr (Reachable.refl a) (fun h => hv (h.mpr ha)) hva
          have := F6 h₂ hP hF hd hda hdb hab hvd.symm hwd.symm hva hwa
          subst this
          exact G.irrefl hvw
      · rintro (rfl | rfl)
        · exact hvd
        · exact hva
    rw [hN, Set.ncard_pair hda.ne]
  rcases F5 h₂ hP hF hd hda hdb hba.symm hvd.symm with h | h
  · exact key a b hda hdb hba.symm h
  · exact key b a hdb hda hba h

end Side

end SimpleGraph
