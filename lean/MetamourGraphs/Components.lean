module

public import MetamourGraphs.Unlabeled
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Basic.Finite.Sum

/-!
# Decomposing graphs into connected components

Infrastructure for Corollary 3.8: a (not necessarily connected) `1`-metamour-regular graph is
determined up to isomorphism by the multiset of "types" of its connected components.

* A graph `G` is *fibred* over `π : V → I` if there are no edges between different fibres of `π`.
  The *fibre graph* `G.fibre π i` is the subgraph induced on `π⁻¹(i)`.
* `IsFibred.nonempty_iso`: gluing isomorphisms of fibre graphs.
* `graphType H = (|V(H)| / 2, [H ≅ P₄])` and `componentTypes G`, the multiset of types of the
  connected components of `G`.
* `count_componentTypes_of_isFibred`: if `π` is surjective with connected fibres, the fibres are
  (up to isomorphism) the connected components.
* `nonempty_iso_of_componentTypes_eq`: `1`-metamour-regular graphs with the same component types
  are isomorphic (uses the classification of connected `1`-metamour-regular graphs, Theorem 3.5).
-/

@[expose] public section

universe u

namespace SimpleGraph

variable {V : Type u} {V' : Type*} {I I' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

theorem nonempty_equiv_of_card_eq {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α = Nat.card β) : Nonempty (α ≃ β) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact ⟨Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using h)⟩

/-! ### Fibred graphs -/

/-- `G` is fibred over `π` if adjacent vertices lie in the same fibre. -/
def IsFibred (G : SimpleGraph V) (π : V → I) : Prop :=
  ∀ u v, G.Adj u v → π u = π v

/-- The fibre graph over `i`: the subgraph of `G` induced on `π⁻¹(i)`. -/
abbrev fibre (G : SimpleGraph V) (π : V → I) (i : I) : SimpleGraph {v // π v = i} :=
  G.comap Subtype.val

/-- **Gluing.** If `G` and `G'` are fibred over `π` and `π'`, and there is a bijection `e` of the
index sets with isomorphisms of the corresponding fibre graphs, then `G` and `G'` are isomorphic. -/
theorem IsFibred.nonempty_iso {π : V → I} {π' : V' → I'} (hπ : G.IsFibred π)
    (hπ' : G'.IsFibred π') (e : I ≃ I') (φ : ∀ i, G.fibre π i ≃g G'.fibre π' (e i)) :
    Nonempty (G ≃g G') := by
  let ψ : ∀ i, {v // π v = i} ≃ {v' // e.symm (π' v') = i} := fun i =>
    (φ i).toEquiv.trans (Equiv.subtypeEquivRight fun _ => Equiv.symm_apply_eq e |>.symm)
  let E := Equiv.ofFiberEquiv ψ
  have hE : ∀ v i (h : π v = i), E v = ((φ i) ⟨v, h⟩).1 := by
    intro v i h
    subst h
    rfl
  have hEπ : ∀ v, e.symm (π' (E v)) = π v := Equiv.ofFiberEquiv_map ψ
  refine ⟨⟨E, fun {u w} => ?_⟩⟩
  by_cases huw : π u = π w
  · rw [hE u (π u) rfl, hE w (π u) huw.symm]
    exact (φ (π u)).map_adj_iff
  · constructor
    · intro h
      exact absurd (by rw [← hEπ u, ← hEπ w, hπ' _ _ h]) huw
    · intro h
      exact absurd (hπ u w h) huw

/-- In a fibred graph with connected fibres, reachability means lying in the same fibre. -/
theorem IsFibred.reachable_iff {π : V → I} (hπ : G.IsFibred π)
    (hconn : ∀ i, (G.fibre π i).Preconnected) {u v : V} : G.Reachable u v ↔ π u = π v := by
  constructor
  · intro h
    exact Reachable.propagate (S := fun x => π u = π x) (fun x y hxy hx => hx.trans (hπ x y hxy))
      h rfl
  · intro h
    have hr := hconn (π u) ⟨u, rfl⟩ ⟨v, h.symm⟩
    let φ : G.fibre π (π u) →g G := ⟨Subtype.val, fun h => h⟩
    exact hr.map φ

/-- An isomorphism `G ≃g G'` restricts to isomorphisms of fibre graphs over `π' ∘ e`. -/
def Iso.fibreIso (e : G ≃g G') (π' : V' → I) (i : I) :
    G.fibre (π' ∘ e) i ≃g G'.fibre π' i where
  toEquiv := e.toEquiv.subtypeEquiv fun _ => Iff.rfl
  map_rel_iff' := e.map_adj_iff

/-- Fibre graphs over equivalent predicates are isomorphic. -/
def fibreCongr {π : V → I} {π' : V → I'} {i : I} {i' : I'} (h : ∀ v, π v = i ↔ π' v = i') :
    G.fibre π i ≃g G.fibre π' i' where
  toEquiv := Equiv.subtypeEquivRight h
  map_rel_iff' := Iff.rfl

/-! ### Metamours in fibred graphs -/

/-- Metamours lie in the same fibre. -/
theorem IsFibred.eq_of_isMetamour {π : V → I} (hπ : G.IsFibred π) {v w : V}
    (h : G.IsMetamour v w) : π v = π w := by
  obtain ⟨-, -, u, hvu, huw⟩ := isMetamour_iff.mp h
  exact (hπ v u hvu).trans (hπ u w huw)

/-- Metamours in a fibre graph are exactly the metamours in `G`. -/
theorem IsFibred.fibre_isMetamour_iff {π : V → I} (hπ : G.IsFibred π) {i : I}
    {a b : {v // π v = i}} : (G.fibre π i).IsMetamour a b ↔ G.IsMetamour a.1 b.1 := by
  simp only [isMetamour_iff, comap_adj, ne_eq, Subtype.ext_iff]
  constructor
  · rintro ⟨h₁, h₂, u, hu₁, hu₂⟩
    exact ⟨h₁, h₂, u.1, hu₁, hu₂⟩
  · rintro ⟨h₁, h₂, u, hu₁, hu₂⟩
    exact ⟨h₁, h₂, ⟨u, (hπ a.1 u hu₁).symm.trans a.2⟩, hu₁, hu₂⟩

/-- A fibred finite graph is `1`-metamour-regular iff all its fibre graphs are. -/
theorem IsFibred.isMetamourRegular_one_iff [Finite V] {π : V → I} (hπ : G.IsFibred π) :
    G.IsMetamourRegular 1 ↔ ∀ i, (G.fibre π i).IsMetamourRegular 1 := by
  simp only [SimpleGraph.isMetamourRegular_one_iff]
  constructor
  · intro h i a
    obtain ⟨w, hw, hu⟩ := h a.1
    refine ⟨⟨w, (hπ.eq_of_isMetamour hw).symm.trans a.2⟩, hπ.fibre_isMetamour_iff.mpr hw,
      fun b hb => Subtype.ext (hu b.1 (hπ.fibre_isMetamour_iff.mp hb))⟩
  · intro h v
    obtain ⟨w, hw, hu⟩ := h (π v) ⟨v, rfl⟩
    refine ⟨w.1, hπ.fibre_isMetamour_iff.mp hw, fun x hx => ?_⟩
    have := hu ⟨x, (hπ.eq_of_isMetamour hx).symm⟩ (hπ.fibre_isMetamour_iff.mpr hx)
    exact congrArg Subtype.val this

/-! ### Connected components as fibres -/

theorem isFibred_connectedComponentMk (G : SimpleGraph V) : G.IsFibred G.connectedComponentMk :=
  fun _ _ h => ConnectedComponent.connectedComponentMk_eq_of_adj h

/-- The fibre graph of a connected component is connected. -/
theorem fibre_connectedComponentMk_connected (C : G.ConnectedComponent) :
    (G.fibre G.connectedComponentMk C).Connected := by
  obtain ⟨v, hv⟩ := C.exists_rep
  have : Nonempty {w // G.connectedComponentMk w = C} := ⟨⟨v, hv⟩⟩
  refine ⟨fun a b => ?_⟩
  have hr := C.reachable_toSimpleGraph (u := a.1) (v := b.1) a.2 b.2
  let φ : C.toSimpleGraph →g G.fibre G.connectedComponentMk C := ⟨fun x => ⟨x.1, x.2⟩, fun h => h⟩
  exact hr.map φ

theorem finite_connectedComponent [Finite V] (G : SimpleGraph V) : Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk fun C => C.exists_rep

/-! ### Component types -/

/-- The *type* of a graph `H`: half its number of vertices, and whether it is `P₄`. -/
noncomputable def graphType {W : Type*} (H : SimpleGraph W) : ℕ × Bool :=
  (Nat.card W / 2, @decide (Nonempty (H ≃g pathGraph 4)) (Classical.dec _))

theorem graphType_snd {W : Type*} {H : SimpleGraph W} :
    (graphType H).2 = true ↔ Nonempty (H ≃g pathGraph 4) := by
  simp [graphType]

theorem graphType_eq_of_iso {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : graphType H = graphType H' := by
  unfold graphType
  rw [Nat.card_congr e.toEquiv]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The multiset of types of the connected components of a finite graph. -/
noncomputable def componentTypes [Finite V] (G : SimpleGraph V) : Multiset (ℕ × Bool) :=
  letI := G.finite_connectedComponent
  letI := Fintype.ofFinite G.ConnectedComponent
  Finset.univ.val.map fun C => graphType (G.fibre G.connectedComponentMk C)

theorem count_componentTypes [Finite V] (G : SimpleGraph V) (t : ℕ × Bool) :
    (componentTypes G).count t =
      Nat.card {C : G.ConnectedComponent // graphType (G.fibre G.connectedComponentMk C) = t} := by
  classical
  unfold componentTypes
  let := G.finite_connectedComponent
  let := Fintype.ofFinite G.ConnectedComponent
  rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro C _
  exact eq_comm

/-- **Components via a decomposition.** If `G` is fibred over a surjective `π` with connected
fibres, then the component types of `G` are the types of the fibre graphs. -/
theorem count_componentTypes_of_isFibred [Finite V] {π : V → I} (hπ : G.IsFibred π)
    (hsurj : Function.Surjective π) (hconn : ∀ i, (G.fibre π i).Preconnected) (t : ℕ × Bool) :
    (componentTypes G).count t = Nat.card {i : I // graphType (G.fibre π i) = t} := by
  rw [count_componentTypes]
  -- The bijection between connected components and `I`.
  let f : G.ConnectedComponent → I := ConnectedComponent.lift π fun v w p _ =>
    (hπ.reachable_iff hconn).mp p.reachable
  have hf : ∀ v, f (G.connectedComponentMk v) = π v := fun _ => rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro C D hCD
      induction C using ConnectedComponent.ind with
      | h v =>
        induction D using ConnectedComponent.ind with
        | h w =>
          rw [hf, hf] at hCD
          exact ConnectedComponent.sound ((hπ.reachable_iff hconn).mpr hCD)
    · intro i
      obtain ⟨v, rfl⟩ := hsurj i
      exact ⟨_, hf v⟩
  let ε := Equiv.ofBijective f hbij
  refine Nat.card_congr (Equiv.subtypeEquiv ε fun C => ?_)
  induction C using ConnectedComponent.ind with
  | h v =>
    have : graphType (G.fibre G.connectedComponentMk (G.connectedComponentMk v)) =
        graphType (G.fibre π (π v)) := by
      apply graphType_eq_of_iso
      refine fibreCongr fun w => ?_
      rw [ConnectedComponent.eq]
      exact (hπ.reachable_iff hconn)
    change _ = t ↔ graphType (G.fibre π (f (G.connectedComponentMk v))) = t
    rw [this, hf]

/-- Component types are invariant under isomorphism. -/
theorem componentTypes_eq_of_iso [Finite V] [Finite V'] (e : G ≃g G') :
    componentTypes G = componentTypes G' := by
  ext t
  rw [count_componentTypes_of_isFibred (π := G'.connectedComponentMk ∘ e)
    (fun u v h => G'.isFibred_connectedComponentMk _ _ (e.map_adj_iff.mpr h))
    (fun C => by
      induction C using ConnectedComponent.ind with
      | h v => exact ⟨e.symm v, by simp⟩)
    (fun C => ((e.fibreIso _ C).connected_iff.mpr
      (fibre_connectedComponentMk_connected C)).preconnected)]
  rw [count_componentTypes]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun C => by
    rw [graphType_eq_of_iso (e.fibreIso _ C)])

/-- Component types of a connected graph. -/
theorem count_componentTypes_of_connected [Finite V] (hG : G.Connected) (t : ℕ × Bool) :
    (componentTypes G).count t = if graphType G = t then 1 else 0 := by
  have hiso : G.fibre (fun _ => ()) () ≃g G :=
    ⟨Equiv.subtypeUnivEquiv fun _ => rfl, Iff.rfl⟩
  rw [count_componentTypes_of_isFibred (π := fun _ => ()) (fun _ _ _ => rfl)
    (fun _ => ⟨hG.nonempty.some, rfl⟩)
    (fun ⟨⟩ => ((Iso.connected_iff hiso).mpr hG).preconnected)]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun _ => graphType G = t)
    (fun ⟨⟩ => by rw [graphType_eq_of_iso hiso]))]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Component types of a disjoint union. -/
theorem componentTypes_sum {W : Type*} [Finite V] [Finite W] (H : SimpleGraph W) :
    componentTypes (G ⊕g H) = componentTypes G + componentTypes H := by
  ext t
  let π : V ⊕ W → G.ConnectedComponent ⊕ H.ConnectedComponent :=
    Sum.map G.connectedComponentMk H.connectedComponentMk
  have hπ : (G ⊕g H).IsFibred π := by
    rintro (v | w) (v' | w') h
    · simp only [π, Sum.map_inl, Sum.inl.injEq]
      exact G.isFibred_connectedComponentMk _ _ (by simpa using h)
    · simp at h
    · simp at h
    · simp only [π, Sum.map_inr, Sum.inr.injEq]
      exact H.isFibred_connectedComponentMk _ _ (by simpa using h)
  -- Fibres over `inl C` are the fibres of `G`, those over `inr C` the fibres of `H`.
  let φl : ∀ C, G.fibre G.connectedComponentMk C ≃g (G ⊕g H).fibre π (Sum.inl C) := fun C =>
    { toFun := fun v => ⟨Sum.inl v.1, by simp [π, v.2]⟩
      invFun := fun x => match x with
        | ⟨Sum.inl v, h⟩ => ⟨v, by simpa [π] using h⟩
        | ⟨Sum.inr _, h⟩ => absurd h (by simp [π])
      left_inv := fun _ => rfl
      right_inv := fun x => by
        match x with
        | ⟨Sum.inl v, h⟩ => rfl
        | ⟨Sum.inr _, h⟩ => exact absurd h (by simp [π])
      map_rel_iff' := by simp }
  let φr : ∀ C, H.fibre H.connectedComponentMk C ≃g (G ⊕g H).fibre π (Sum.inr C) := fun C =>
    { toFun := fun v => ⟨Sum.inr v.1, by simp [π, v.2]⟩
      invFun := fun x => match x with
        | ⟨Sum.inr v, h⟩ => ⟨v, by simpa [π] using h⟩
        | ⟨Sum.inl _, h⟩ => absurd h (by simp [π])
      left_inv := fun _ => rfl
      right_inv := fun x => by
        match x with
        | ⟨Sum.inr v, h⟩ => rfl
        | ⟨Sum.inl _, h⟩ => exact absurd h (by simp [π])
      map_rel_iff' := by simp }
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  have : Finite H.ConnectedComponent := H.finite_connectedComponent
  rw [count_componentTypes_of_isFibred hπ
    (by
      rintro (C | C)
      · obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨Sum.inl v, rfl⟩
      · obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨Sum.inr v, rfl⟩)
    (by
      rintro (C | C)
      · exact ((φl C).connected_iff.mp (fibre_connectedComponentMk_connected C)).preconnected
      · exact ((φr C).connected_iff.mp (fibre_connectedComponentMk_connected C)).preconnected)]
  rw [Multiset.count_add, count_componentTypes, count_componentTypes, Nat.card_congr Equiv.subtypeSum,
    Nat.card_sum]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun C => by rw [graphType_eq_of_iso (φl C)])
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun C => by rw [graphType_eq_of_iso (φr C)])

/-- The empty graph has no components. -/
theorem componentTypes_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    componentTypes G = 0 := by
  ext t
  rw [count_componentTypes, Multiset.count_zero, Nat.card_eq_zero]
  left
  exact ⟨fun ⟨C, _⟩ => by
    obtain ⟨v, -⟩ := C.exists_rep
    exact isEmptyElim v⟩

/-! ### Components of 1-metamour-regular graphs -/

/-- The connected components of a `1`-metamour-regular graph are `1`-metamour-regular. -/
theorem fibre_connectedComponentMk_isMetamourRegular_one [Finite V]
    (hG : G.IsMetamourRegular 1) (C : G.ConnectedComponent) :
    (G.fibre G.connectedComponentMk C).IsMetamourRegular 1 :=
  (G.isFibred_connectedComponentMk.isMetamourRegular_one_iff.mp hG) C

/-- The types of connected `1`-metamour-regular graphs: `(2, true)` (that is, `P₄`) or
`(λ, false)` with `λ ≥ 2` (that is, `K_{2λ} − µ`). -/
def ValidType (t : ℕ × Bool) : Prop :=
  t = (2, true) ∨ (2 ≤ t.1 ∧ t.2 = false)

theorem validType_graphType [Finite V] (hG : G.Connected) (h₁ : G.IsMetamourRegular 1) :
    ValidType (graphType G) := by
  have := Fintype.ofFinite V
  obtain ⟨h4, heven, -⟩ := (theorem35 hG).mp h₁
  by_cases hp : Nonempty (G ≃g pathGraph 4)
  · left
    obtain ⟨e⟩ := hp
    rw [graphType_eq_of_iso e]
    simp only [graphType, Nat.card_eq_fintype_card, Fintype.card_fin, Prod.mk.injEq,
      decide_eq_true_eq]
    exact ⟨trivial, ⟨RelIso.refl _⟩⟩
  · right
    simp only [graphType, Nat.card_eq_fintype_card, decide_eq_false_iff_not]
    exact ⟨by omega, hp⟩

theorem even_card_of_isMetamourRegular_one [Finite V] (h₁ : G.IsMetamourRegular 1) :
    Even (Nat.card V) := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact (prop34b h₁).1

/-- **Injectivity.** `1`-metamour-regular graphs with the same component types are isomorphic. -/
theorem nonempty_iso_of_componentTypes_eq [Finite V] [Finite V']
    (hG : G.IsMetamourRegular 1) (hG' : G'.IsMetamourRegular 1)
    (h : componentTypes G = componentTypes G') : Nonempty (G ≃g G') := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  have : Finite G'.ConnectedComponent := G'.finite_connectedComponent
  let τ : G.ConnectedComponent → ℕ × Bool := fun C => graphType (G.fibre G.connectedComponentMk C)
  let τ' : G'.ConnectedComponent → ℕ × Bool :=
    fun C => graphType (G'.fibre G'.connectedComponentMk C)
  have hfib : ∀ t, Nonempty ({C // τ C = t} ≃ {C' // τ' C' = t}) := fun t =>
    nonempty_equiv_of_card_eq (by
      rw [← count_componentTypes, ← count_componentTypes, h])
  let ε : G.ConnectedComponent ≃ G'.ConnectedComponent :=
    Equiv.ofFiberEquiv fun t => (hfib t).some
  have hε : ∀ C, τ' (ε C) = τ C := Equiv.ofFiberEquiv_map _
  refine G.isFibred_connectedComponentMk.nonempty_iso G'.isFibred_connectedComponentMk ε
    fun C => Classical.choice ?_
  have hC := fibre_connectedComponentMk_connected C
  have hC' := fibre_connectedComponentMk_connected (ε C)
  have h1 := fibre_connectedComponentMk_isMetamourRegular_one hG C
  have h1' := fibre_connectedComponentMk_isMetamourRegular_one hG' (ε C)
  have ht := hε C
  simp only [τ, τ', graphType, Prod.mk.injEq] at ht
  refine nonempty_iso_of_connected_isMetamourRegular_one hC hC' h1 h1' ?_ ?_
  · have e1 := even_card_of_isMetamourRegular_one h1
    have e2 := even_card_of_isMetamourRegular_one h1'
    obtain ⟨a, ha⟩ := e1
    obtain ⟨b, hb⟩ := e2
    omega
  · have := ht.2
    rw [Bool.eq_iff_iff] at this
    simpa using this.symm

end SimpleGraph
