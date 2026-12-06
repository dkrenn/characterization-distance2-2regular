module

public import MetamourGraphs.Theorem320
public import MetamourGraphs.CycleIso

/-!
# Proposition 9.7, part 1: the structure of the two sides

Setting: `G` is connected and `2`-metamour-regular, and `Q` is (the vertex set of) a connected
component of the metamour graph such that the side `G[Q]` is not connected (this is the situation
of Theorem 3.20(c′), applied to both components of the metamour graph).

* Theorem 3.20(c)(i) for `k = 2`: every vertex has at most one neighbour on its own side
  (`SimpleGraph.Side.partner_unique`).
* Claim B of Proposition 9.7 (vertex version): the side `Q` is of one of the types `(2,2)`,
  `(2,1,1)`, `(1,1,1)`, or all components are single vertices and the metamour cycle has length
  at least `4` (type `F`). See `SimpleGraph.Side.classification`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Metamours in 2-metamour-regular graphs -/

section TwoMetamours

variable (h₂ : G.IsMetamourRegular 2)
include h₂

theorem exists_metamour (v : V) : ∃ a, G.IsMetamour v a := by
  obtain ⟨a, b, -, h⟩ := Set.ncard_eq_two.mp (h₂ v)
  exact ⟨a, show a ∈ {w | G.IsMetamour v w} by rw [h]; simp⟩

theorem exists_other_metamour {v a : V} (ha : G.IsMetamour v a) :
    ∃ b, b ≠ a ∧ G.IsMetamour v b := by
  obtain ⟨d, hd⟩ := exists_eq_pair_of_mem (h₂ v) (show a ∈ {w | G.IsMetamour v w} from ha)
  refine ⟨d, fun h => ?_, show d ∈ {w | G.IsMetamour v w} by rw [hd]; simp⟩
  have := h₂ v
  rw [metamourDegree, hd, h, Set.pair_eq_singleton, Set.ncard_singleton] at this
  omega

theorem eq_or_eq_of_isMetamour {v a b c : V} (ha : G.IsMetamour v a) (hb : G.IsMetamour v b)
    (hab : a ≠ b) (hc : G.IsMetamour v c) : c = a ∨ c = b := by
  obtain ⟨d, hd⟩ := exists_eq_pair_of_mem (h₂ v) (show a ∈ {w | G.IsMetamour v w} from ha)
  have hb' : b ∈ ({a, d} : Set V) := by rw [← hd]; exact hb
  have hc' : c ∈ ({a, d} : Set V) := by rw [← hd]; exact hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb' hc'
  rcases hb' with rfl | rfl
  · exact absurd rfl hab
  · exact hc'

theorem not_three_metamours {v a b c : V} (ha : G.IsMetamour v a) (hb : G.IsMetamour v b)
    (hc : G.IsMetamour v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases eq_or_eq_of_isMetamour h₂ ha hb hab hc with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- A set in which every vertex has two distinct metamours is closed under the metamour
relation. -/
theorem metamour_closed {T : Set V}
    (hT : ∀ t ∈ T, ∃ a b, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ G.IsMetamour t a ∧ G.IsMetamour t b)
    {x y : V} (hx : x ∈ T) (hxy : G.metamourGraph.Reachable x y) : y ∈ T := by
  refine Reachable.propagate (S := (· ∈ T)) ?_ hxy hx
  intro t y hty ht
  obtain ⟨a, b, ha, hb, hab, hta, htb⟩ := hT t ht
  rcases eq_or_eq_of_isMetamour h₂ hta htb hab hty with rfl | rfl
  · exact ha
  · exact hb

end TwoMetamours

theorem sideGraph_not (P : V → Prop) : G.sideGraph (fun v => ¬ P v) = G.sideGraph P := by
  ext u v
  simp only [sideGraph_adj, not_iff_not]

/-! ### Side types -/

/-- Side of type `(2,2)`: two components `{x, p}` and `{y, q}`. -/
def SideType22 (G : SimpleGraph V) (Q : V → Prop) (x p y q : V) : Prop :=
  (∀ w, Q w ↔ w = x ∨ w = p ∨ w = y ∨ w = q) ∧
  x ≠ p ∧ x ≠ y ∧ x ≠ q ∧ p ≠ y ∧ p ≠ q ∧ y ≠ q ∧
  G.Adj x p ∧ G.Adj y q ∧ ¬ G.Adj x y ∧ ¬ G.Adj x q ∧ ¬ G.Adj p y ∧ ¬ G.Adj p q

/-- Side of type `(2,1,1)`: components `{x, p}`, `{y}`, `{y'}`. -/
def SideType211 (G : SimpleGraph V) (Q : V → Prop) (x p y y' : V) : Prop :=
  (∀ w, Q w ↔ w = x ∨ w = p ∨ w = y ∨ w = y') ∧
  x ≠ p ∧ x ≠ y ∧ x ≠ y' ∧ p ≠ y ∧ p ≠ y' ∧ y ≠ y' ∧
  G.Adj x p ∧ ¬ G.Adj x y ∧ ¬ G.Adj x y' ∧ ¬ G.Adj p y ∧ ¬ G.Adj p y' ∧ ¬ G.Adj y y'

/-- Side of type `(1,1,1)`: three single-vertex components. -/
def SideType111 (G : SimpleGraph V) (Q : V → Prop) (x y y' : V) : Prop :=
  (∀ w, Q w ↔ w = x ∨ w = y ∨ w = y') ∧
  x ≠ y ∧ x ≠ y' ∧ y ≠ y' ∧ ¬ G.Adj x y ∧ ¬ G.Adj x y' ∧ ¬ G.Adj y y'

/-- Side of type `F`: all components are single vertices and the metamour cycle has length at
least `4`. -/
def SideTypeF (G : SimpleGraph V) (Q : V → Prop) : Prop :=
  (∀ x y, Q x → Q y → ¬ G.Adj x y) ∧
  ∀ x a b, Q x → G.IsMetamour x a → G.IsMetamour x b → a ≠ b → ¬ G.IsMetamour a b

namespace Side

variable {Q : V → Prop} (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
  (hQ : RespectsMetamours G Q)
  (hnQ : ¬ ∀ u v, Q u → Q v → (G.sideGraph Q).Reachable u v)
  (hQc : ∀ w w', Q w → (Q w' ↔ G.metamourGraph.Reachable w w'))

include hG h₂ hQ hnQ in
/-- **Theorem 3.20(c)(i)** for `k = 2`: a vertex has at most one neighbour on its own side. -/
theorem partner_unique {x y y' : V} (hx : Q x) (hy : Q y) (hy' : Q y') (hxy : G.Adj x y)
    (hxy' : G.Adj x y') : y = y' := by
  by_contra hne
  obtain ⟨z, -, -, hcomm⟩ := claimD_witness hG hQ hnQ hx
  have r1 : (G.sideGraph Q).Reachable x y := sideGraph_reachable_of_adj hxy ⟨fun _ => hy, fun _ => hx⟩
  have r2 : (G.sideGraph Q).Reachable x y' :=
    sideGraph_reachable_of_adj hxy' ⟨fun _ => hy', fun _ => hx⟩
  exact not_three_metamours h₂ (hcomm x (Reachable.refl x)).symm (hcomm y r1).symm
    (hcomm y' r2).symm (G.ne_of_adj hxy) (G.ne_of_adj hxy') hne

include hG h₂ hQ hnQ in
/-- The side component of a vertex with a partner `p` is `{x, p}`. -/
theorem comp_pair {x p : V} (hx : Q x) (hp : Q p) (hxp : G.Adj x p) {w : V}
    (hw : (G.sideGraph Q).Reachable x w) : w = x ∨ w = p := by
  refine Reachable.propagate (S := fun w => w = x ∨ w = p) ?_ hw (Or.inl rfl)
  rintro u u' ⟨huu', hside⟩ (rfl | rfl)
  · exact Or.inr (partner_unique hG h₂ hQ hnQ hx (hside.mp hx) hp huu' hxp)
  · exact Or.inl (partner_unique hG h₂ hQ hnQ hp (hside.mp hp) hx huu' hxp.symm)

/-- The side component of a vertex without partner is a single vertex. -/
theorem comp_single {x : V} (hx : Q x) (hno : ∀ y, Q y → ¬ G.Adj x y) {w : V}
    (hw : (G.sideGraph Q).Reachable x w) : w = x := by
  refine Reachable.propagate (S := fun w => w = x) ?_ hw rfl
  rintro u u' ⟨huu', hside⟩ rfl
  exact absurd huu' (hno u' (hside.mp hx))

include hQ in
/-- Metamours lie on the same side. -/
theorem side_of_isMetamour {x a : V} (hx : Q x) (h : G.IsMetamour x a) : Q a :=
  (hQ x a h).mp hx

include hQ in
/-- **Claim C** (Theorem 3.20(c)(v)): metamours are inherited within side components. -/
theorem isMetamour_of_reachable {x x' a : V} (hx : Q x)
    (hxx' : (G.sideGraph Q).Reachable x x') (hxa : G.IsMetamour x a)
    (hna : ¬ (G.sideGraph Q).Reachable x a) : G.IsMetamour x' a := by
  obtain ⟨-, -, u, hxu, hua⟩ := isMetamour_iff.mp hxa
  have ha : Q a := side_of_isMetamour hQ hx hxa
  have hx' : Q x' := (sideGraph_reachable_side hxx').mp hx
  -- The common neighbour `u` is on the other side.
  have hu : ¬ Q u := by
    intro hu
    exact hna ((sideGraph_reachable_of_adj hxu ⟨fun _ => hu, fun _ => hx⟩).trans
      (sideGraph_reachable_of_adj hua ⟨fun _ => ha, fun _ => hu⟩))
  have hx'u : G.Adj x' u :=
    claimA hQ hxx' (Reachable.refl u) (fun h => hu (h.mp hx)) hxu
  exact isMetamour_of_not_reachable hx' ha (fun h => hna (hxx'.trans h)) hx'u hua

include h₂ hQc in
/-- If every vertex of `T` (on side `Q`) has two distinct metamours in `T`, then `T` is the side
`Q`. -/
theorem side_eq_of_closed {T : Set V} {x : V} (hx : Q x) (hxT : x ∈ T) (hTQ : ∀ t ∈ T, Q t)
    (hT : ∀ t ∈ T, ∃ a b, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ G.IsMetamour t a ∧ G.IsMetamour t b)
    (w : V) : Q w ↔ w ∈ T := by
  constructor
  · intro hw
    exact metamour_closed h₂ hT hxT ((hQc x w hx).mp hw)
  · exact hTQ w

include hG h₂ hQ hnQ hQc in
/-- **Claim B** (vertex version): classification of the side `Q`. -/
theorem classification {x₀ : V} (hx₀ : Q x₀) :
    (∃ x p y q, SideType22 G Q x p y q) ∨ (∃ x p y y', SideType211 G Q x p y y') ∨
      (∃ x y y', SideType111 G Q x y y') ∨ SideTypeF G Q := by
  by_cases hpart : ∃ x p, Q x ∧ Q p ∧ G.Adj x p
  · obtain ⟨x, p, hx, hp, hxp⟩ := hpart
    obtain ⟨a, hxa⟩ := exists_metamour h₂ x
    obtain ⟨b, hba, hxb⟩ := exists_other_metamour h₂ hxa
    have ha : Q a := side_of_isMetamour hQ hx hxa
    have hb : Q b := side_of_isMetamour hQ hx hxb
    have hrp : (G.sideGraph Q).Reachable x p :=
      sideGraph_reachable_of_adj hxp ⟨fun _ => hp, fun _ => hx⟩
    -- `a` and `b` are not in the component `{x, p}` of `x`.
    have hna : ∀ c, G.IsMetamour x c → ¬ (G.sideGraph Q).Reachable x c := by
      intro c hc hr
      rcases comp_pair hG h₂ hQ hnQ hx hp hxp hr with rfl | rfl
      · exact hc.ne rfl
      · exact hc.not_adj hxp
    have hpa : G.IsMetamour p a := isMetamour_of_reachable hQ hx hrp hxa (hna a hxa)
    have hpb : G.IsMetamour p b := isMetamour_of_reachable hQ hx hrp hxb (hna b hxb)
    have hxp' : x ≠ p := G.ne_of_adj hxp
    -- Type `(2,2)` if a metamour `c ∈ {a, b}` of `x` has a partner.
    have type22 : ∀ c d, c ≠ d → G.IsMetamour x c → G.IsMetamour x d → G.IsMetamour p c →
        G.IsMetamour p d → ∀ q, Q q → G.Adj c q → ∃ x p y q, SideType22 G Q x p y q := by
      intro c d hcd hxc hxd hpc hpd q hq hcq
      have hc : Q c := side_of_isMetamour hQ hx hxc
      have hrcq : (G.sideGraph Q).Reachable c q :=
        sideGraph_reachable_of_adj hcq ⟨fun _ => hq, fun _ => hc⟩
      have hncx : ¬ (G.sideGraph Q).Reachable c x := fun h => hna c hxc h.symm
      have hqx : G.IsMetamour q x :=
        isMetamour_of_reachable hQ hc hrcq hxc.symm hncx
      have hqp : G.IsMetamour q p :=
        isMetamour_of_reachable hQ hc hrcq hpc.symm
          (fun h => hncx (h.trans hrp.symm))
      have hqc : q ≠ c := (G.ne_of_adj hcq).symm
      have hqx' : q ≠ x := hqx.ne
      have hqp' : q ≠ p := hqp.ne
      have hcx : c ≠ x := hxc.ne.symm
      have hcp : c ≠ p := hpc.ne.symm
      -- `d = q`, as `x` has the metamours `c` and `q`.
      have hdq : d = q := by
        rcases eq_or_eq_of_isMetamour h₂ hxc hqx.symm hqc.symm hxd with h | h
        · exact absurd h hcd.symm
        · exact h
      let T : Set V := {x, p, c, q}
      have hside := side_eq_of_closed h₂ hQc (T := T) hx (by simp [T])
        (by
          intro t ht
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact hx
          · exact hp
          · exact hc
          · exact hq)
        (by
          intro t ht
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨c, q, by simp [T], by simp [T], hqc.symm, hxc, hqx.symm⟩
          · exact ⟨c, q, by simp [T], by simp [T], hqc.symm, hpc, hqp.symm⟩
          · exact ⟨x, p, by simp [T], by simp [T], hxp', hxc.symm, hpc.symm⟩
          · exact ⟨x, p, by simp [T], by simp [T], hxp', hqx, hqp⟩)
      refine ⟨x, p, c, q, fun w => by rw [hside]; simp [T], hxp', hcx.symm, hqx'.symm, hcp.symm,
        hqp'.symm, hqc.symm, hxp, hcq, hxc.not_adj, hqx.symm.not_adj, hpc.not_adj,
        hqp.symm.not_adj⟩
    by_cases hqa : ∃ q, Q q ∧ G.Adj a q
    · obtain ⟨q, hq, haq⟩ := hqa
      exact Or.inl (type22 a b hba.symm hxa hxb hpa hpb q hq haq)
    by_cases hqb : ∃ q, Q q ∧ G.Adj b q
    · obtain ⟨q, hq, hbq⟩ := hqb
      exact Or.inl (type22 b a hba hxb hxa hpb hpa q hq hbq)
    -- Type `(2,1,1)`.
    push Not at hqa hqb
    right; left
    let T : Set V := {x, p, a, b}
    have hside := side_eq_of_closed h₂ hQc (T := T) hx (by simp [T])
      (by
        intro t ht
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact hx
        · exact hp
        · exact ha
        · exact hb)
      (by
        intro t ht
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨a, b, by simp [T], by simp [T], hba.symm, hxa, hxb⟩
        · exact ⟨a, b, by simp [T], by simp [T], hba.symm, hpa, hpb⟩
        · exact ⟨x, p, by simp [T], by simp [T], hxp', hxa.symm, hpa.symm⟩
        · exact ⟨x, p, by simp [T], by simp [T], hxp', hxb.symm, hpb.symm⟩)
    exact ⟨x, p, a, b, fun w => by rw [hside]; simp [T], hxp', hxa.ne, hxb.ne, hpa.ne,
      hpb.ne, hba.symm, hxp, hxa.not_adj, hxb.not_adj, hpa.not_adj, hpb.not_adj, hqa b hb⟩
  · push Not at hpart
    obtain ⟨a, hxa⟩ := exists_metamour h₂ x₀
    obtain ⟨b, hba, hxb⟩ := exists_other_metamour h₂ hxa
    have ha : Q a := side_of_isMetamour hQ hx₀ hxa
    have hb : Q b := side_of_isMetamour hQ hx₀ hxb
    by_cases hab : G.IsMetamour a b
    · -- Type `(1,1,1)`.
      right; right; left
      let T : Set V := {x₀, a, b}
      have hside := side_eq_of_closed h₂ hQc (T := T) hx₀ (by simp [T])
        (by
          intro t ht
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl
          · exact hx₀
          · exact ha
          · exact hb)
        (by
          intro t ht
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨a, b, by simp [T], by simp [T], hba.symm, hxa, hxb⟩
          · exact ⟨x₀, b, by simp [T], by simp [T], hxb.ne, hxa.symm, hab⟩
          · exact ⟨x₀, a, by simp [T], by simp [T], hxa.ne, hxb.symm, hab.symm⟩)
      exact ⟨x₀, a, b, fun w => by rw [hside]; simp [T], hxa.ne, hxb.ne, hba.symm,
        hpart x₀ a hx₀ ha, hpart x₀ b hx₀ hb, hpart a b ha hb⟩
    · -- Type `F`.
      right; right; right
      refine ⟨hpart, ?_⟩
      intro x a' b' hx hxa' hxb' hab' ha'b'
      -- Otherwise the side is the triangle `{x, a', b'}` and `a`, `b` are metamours.
      have ha' : Q a' := side_of_isMetamour hQ hx hxa'
      have hb' : Q b' := side_of_isMetamour hQ hx hxb'
      let T : Set V := {x, a', b'}
      have hside := side_eq_of_closed h₂ hQc (T := T) hx (by simp [T])
        (by
          intro t ht
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl
          · exact hx
          · exact ha'
          · exact hb')
        (by
          intro t ht
          simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨a', b', by simp [T], by simp [T], hab', hxa', hxb'⟩
          · exact ⟨x, b', by simp [T], by simp [T], hxb'.ne, hxa'.symm, ha'b'⟩
          · exact ⟨x, a', by simp [T], by simp [T], hxa'.ne, hxb'.symm, ha'b'.symm⟩)
      -- Any two distinct vertices of `T` are metamours.
      have hpair : ∀ u v, u ∈ T → v ∈ T → u ≠ v → G.IsMetamour u v := by
        intro u v hu hv huv
        simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl huv
          | assumption
          | exact IsMetamour.symm (by assumption)
      have hx₀T : x₀ ∈ T := (hside x₀).mp hx₀
      have haT : a ∈ T := (hside a).mp ha
      have hbT : b ∈ T := (hside b).mp hb
      exact hab (hpair a b haT hbT hba.symm)

end Side

end SimpleGraph
