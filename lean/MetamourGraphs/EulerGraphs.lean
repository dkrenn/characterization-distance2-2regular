module

public import MetamourGraphs.Corollaries
public import MetamourGraphs.EulerCount
public import MetamourGraphs.Corollary38

/-!
# Not necessarily connected graphs: the Euler transform (remarks in Section 3)

The paper obtains the numbers `m'` of unlabeled, not necessarily connected graphs with a given
metamour-degree condition from the numbers `m` of connected ones by the Euler transform. We prove
this in general: for a property `R` of natural numbers, a graph satisfies "every vertex has a
metamour-degree in `R`" if and only if each of its components does, and the isomorphism class of
such a graph is the multiset of the isomorphism classes of its components
(`numAll_eq_euler`).

Applications (the tables in Section 3):
* `remark_m'_eq_one_table`: `m'₌₁(2n)` for `n = 1, …, 18`;
* `remark_m'_le_one_table`: `m'≤₁(n)` for `n = 1, …, 13`;
* `remark_m'_eq_two_table`: `m'₌₂(n)` for `n = 1, …, 18`.
(The case `m'₌₀(n) = p(n)` is `numZeroMetamourRegular_eq`.)
-/

@[expose] public section

namespace SimpleGraph

variable (R : ℕ → Prop)

/-- Connected graphs with all metamour-degrees in `R`. -/
def ConnPred {W : Type*} (H : SimpleGraph W) : Prop :=
  H.Connected ∧ ∀ v, R (H.metamourDegree v)

variable {R}

theorem ConnPred.of_iso {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H')
    (h : ConnPred R H) : ConnPred R H' := by
  refine ⟨e.connected_iff.mp h.1, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [e.metamourDegree_eq]
  exact h.2 w

variable (R)

/-- Isomorphism of connected graphs on `Fin k` (with varying `k`). -/
def connSetoid : Setoid (Σ k, {H : SimpleGraph (Fin k) // ConnPred R H}) where
  r a b := Nonempty (a.2.1 ≃g b.2.1)
  iseqv := ⟨fun _ => ⟨RelIso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Unlabeled connected graphs (of all orders) with all metamour-degrees in `R`. -/
abbrev ConnClasses : Type := Quotient (connSetoid R)

variable {R}

/-- The number of vertices. -/
def ConnClasses.size : ConnClasses R → ℕ :=
  Quotient.lift (fun a => a.1) fun a b ⟨e⟩ => by simpa using Fintype.card_congr e.toEquiv

/-- The class of a connected graph. -/
noncomputable def classOf {W : Type} [Fintype W] (H : SimpleGraph W) (hP : ConnPred R H) :
    ConnClasses R :=
  Quotient.mk (connSetoid R)
    ⟨Fintype.card W, H.map (Fintype.equivFin W).toEmbedding, hP.of_iso (Iso.map _ H)⟩

theorem size_classOf {W : Type} [Fintype W] (H : SimpleGraph W) (hP : ConnPred R H) :
    (classOf H hP).size = Fintype.card W := rfl

theorem classOf_eq_iff {W W' : Type} {iW : Fintype W} {iW' : Fintype W'} {H : SimpleGraph W}
    {H' : SimpleGraph W'} {hP : ConnPred R H} {hP' : ConnPred R H'} :
    @classOf R W iW H hP = @classOf R W' iW' H' hP' ↔ Nonempty (H ≃g H') := by
  unfold classOf
  rw [Quotient.eq (r := connSetoid R)]
  constructor
  · rintro ⟨e⟩
    exact ⟨((Iso.map _ H).trans e).trans (Iso.map _ H').symm⟩
  · rintro ⟨e⟩
    exact ⟨((Iso.map _ H).symm.trans e).trans (Iso.map _ H')⟩

theorem classOf_fin {k : ℕ} (H : SimpleGraph (Fin k)) (hP : ConnPred R H) :
    classOf H hP = Quotient.mk (connSetoid R) ⟨k, H, hP⟩ :=
  Quotient.sound ⟨(Iso.map _ H).symm⟩

theorem one_le_size (x : ConnClasses R) : 1 ≤ x.size := by
  induction x using Quotient.inductionOn with
  | h a =>
    have := a.2.2.1.nonempty
    exact Fin.pos_iff_nonempty.mpr this

/-- Classes of order `k`. -/
def toSized (k : ℕ) : UnlabeledGraphs k (fun H => ConnPred R H) → {x : ConnClasses R // x.size = k} :=
  Quotient.lift (fun G => (⟨Quotient.mk (connSetoid R) ⟨k, G.1, G.2⟩, rfl⟩ :
    {x : ConnClasses R // x.size = k})) (fun _ _ ⟨e⟩ => Subtype.ext (Quotient.sound ⟨e⟩))

theorem toSized_bijective (k : ℕ) : Function.Bijective (toSized (R := R) k) := by
  refine ⟨fun x y hxy => ?_, fun ⟨x, hx⟩ => ?_⟩
  · induction x using UnlabeledGraphs.ind with
    | h G hG =>
      induction y using UnlabeledGraphs.ind with
      | h H hH =>
        exact UnlabeledGraphs.mk_eq_mk.mpr (Quotient.exact (congrArg Subtype.val hxy))
  · induction x using Quotient.inductionOn with
    | h a =>
      obtain ⟨k', G, hG⟩ := a
      change k' = k at hx
      subst hx
      exact ⟨UnlabeledGraphs.mk G hG, rfl⟩

/-- The classes of a given order are the unlabeled connected graphs of that order. -/
theorem card_size_eq (k : ℕ) :
    Nat.card {x : ConnClasses R // x.size = k} =
      Nat.card (UnlabeledGraphs k fun H => ConnPred R H) :=
  (Nat.card_eq_of_bijective _ (toSized_bijective k)).symm

theorem finite_size_eq (k : ℕ) : Finite {x : ConnClasses R // x.size = k} :=
  Finite.of_surjective _ (toSized_bijective k).2

/-! ### The classes of the components -/

section Comp

variable {V V' : Type} [Finite V] [Finite V'] {G : SimpleGraph V} {G' : SimpleGraph V'}

omit [Finite V] in
theorem IsFibred.fibre_metamourDegree {I : Type*} {π : V → I} (hπ : G.IsFibred π) {i : I}
    (a : {v // π v = i}) : (G.fibre π i).metamourDegree a = G.metamourDegree a.1 := by
  unfold metamourDegree
  have : {w | (G.fibre π i).IsMetamour a w} = Subtype.val ⁻¹' {w | G.IsMetamour a.1 w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact hπ.fibre_isMetamour_iff
  rw [this, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
  intro w hw
  exact ⟨⟨w, (hπ.eq_of_isMetamour hw).symm.trans a.2⟩, rfl⟩

omit [Finite V] in
theorem fibre_connPred (hQ : ∀ v, R (G.metamourDegree v)) (C : G.ConnectedComponent) :
    ConnPred R (G.fibre G.connectedComponentMk C) :=
  ⟨fibre_connectedComponentMk_connected C, fun a => by
    rw [G.isFibred_connectedComponentMk.fibre_metamourDegree]; exact hQ a.1⟩

/-- The multiset of the classes of the connected components. -/
noncomputable def compClasses (G : SimpleGraph V) (hQ : ∀ v, R (G.metamourDegree v)) :
    Multiset (ConnClasses R) :=
  (@Finset.univ _ (@Fintype.ofFinite _ G.finite_connectedComponent)).val.map fun C =>
    @classOf R _ (Fintype.ofFinite _) (G.fibre G.connectedComponentMk C) (fibre_connPred hQ C)

theorem compClasses_of_isFibred {I : Type} [Fintype I] {π : V → I} (hπ : G.IsFibred π)
    (hsurj : Function.Surjective π) (hconn : ∀ i, (G.fibre π i).Preconnected)
    (hQ : ∀ v, R (G.metamourDegree v)) (hP : ∀ i, ConnPred R (G.fibre π i)) :
    compClasses G hQ =
      Finset.univ.val.map fun i => @classOf R _ (Fintype.ofFinite _) (G.fibre π i) (hP i) := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compClasses
  have hg : (fun C => @classOf R _ (Fintype.ofFinite _) (G.fibre G.connectedComponentMk C)
      (fibre_connPred hQ C)) =
      (fun i => @classOf R _ (Fintype.ofFinite _) (G.fibre π i) (hP i)) ∘
        hπ.componentEquiv hsurj hconn := by
    funext C
    induction C using ConnectedComponent.ind with
    | h v =>
      dsimp only [Function.comp_apply]
      refine classOf_eq_iff.mpr ⟨⟨Equiv.subtypeEquivRight fun w => ?_, Iff.rfl⟩⟩
      rw [hπ.componentEquiv_mk, ConnectedComponent.eq]
      exact hπ.reachable_iff hconn
  rw [hg, map_univ_comp_equiv]

theorem compClasses_eq_of_iso (e : G ≃g G') (hQ : ∀ v, R (G.metamourDegree v))
    (hQ' : ∀ v, R (G'.metamourDegree v)) : compClasses G hQ = compClasses G' hQ' := by
  have : Finite G'.ConnectedComponent := G'.finite_connectedComponent
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  have hπ : G.IsFibred (G'.connectedComponentMk ∘ e) :=
    fun u v h => G'.isFibred_connectedComponentMk _ _ (e.map_adj_iff.mpr h)
  have hconn : ∀ C, (G.fibre (G'.connectedComponentMk ∘ e) C).Connected := fun C =>
    (e.fibreIso _ C).connected_iff.mpr (fibre_connectedComponentMk_connected C)
  rw [compClasses_of_isFibred hπ
    (fun C => by
      induction C using ConnectedComponent.ind with
      | h v => exact ⟨e.symm v, by simp⟩)
    (fun C => (hconn C).preconnected) hQ
    (fun C => ⟨hconn C, fun a => by rw [hπ.fibre_metamourDegree]; exact hQ a.1⟩)]
  unfold compClasses
  congr 1
  funext C
  exact classOf_eq_iff.mpr ⟨e.fibreIso _ C⟩

theorem map_size_compClasses (hQ : ∀ v, R (G.metamourDegree v)) :
    (compClasses G hQ).map ConnClasses.size = compSizes G := by
  unfold compClasses compSizes
  rw [Multiset.map_map]
  congr 1
  funext C
  exact (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _)).symm

theorem nonempty_iso_of_compClasses_eq (hQ : ∀ v, R (G.metamourDegree v))
    (hQ' : ∀ v, R (G'.metamourDegree v)) (h : compClasses G hQ = compClasses G' hQ') :
    Nonempty (G ≃g G') := by
  classical
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  have : Finite G'.ConnectedComponent := G'.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  let τ : G.ConnectedComponent → ConnClasses R := fun C =>
    @classOf R _ (Fintype.ofFinite _) (G.fibre G.connectedComponentMk C) (fibre_connPred hQ C)
  let τ' : G'.ConnectedComponent → ConnClasses R := fun C =>
    @classOf R _ (Fintype.ofFinite _) (G'.fibre G'.connectedComponentMk C) (fibre_connPred hQ' C)
  have hfib : ∀ x, Nonempty ({C // τ C = x} ≃ {C' // τ' C' = x}) := fun x =>
    nonempty_equiv_of_card_eq (by
      rw [← count_map_univ, ← count_map_univ]
      exact congrArg (Multiset.count x) h)
  let ε : G.ConnectedComponent ≃ G'.ConnectedComponent :=
    Equiv.ofFiberEquiv fun x => (hfib x).some
  have hε : ∀ C, τ' (ε C) = τ C := Equiv.ofFiberEquiv_map _
  exact G.isFibred_connectedComponentMk.nonempty_iso G'.isFibred_connectedComponentMk ε
    fun C => Classical.choice (classOf_eq_iff.mp (hε C).symm)

theorem compClasses_of_connected (hG : G.Connected) (hQ : ∀ v, R (G.metamourDegree v)) :
    compClasses G hQ = {@classOf R _ (Fintype.ofFinite V) G ⟨hG, hQ⟩} := by
  have hiso : G.fibre (fun _ => ()) () ≃g G :=
    ⟨Equiv.subtypeUnivEquiv fun _ => rfl, Iff.rfl⟩
  rw [compClasses_of_isFibred (π := fun _ => ()) (fun _ _ _ => rfl)
    (fun _ => ⟨hG.nonempty.some, rfl⟩)
    (fun ⟨⟩ => ((Iso.connected_iff hiso).mpr hG).preconnected) hQ
    (fun ⟨⟩ => ConnPred.of_iso hiso.symm ⟨hG, hQ⟩)]
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  congr 1
  exact classOf_eq_iff.mpr ⟨hiso⟩

omit [Finite V] in
theorem sum_metamourDegree_inl {W : Type} {H : SimpleGraph W} (v : V) :
    (G ⊕g H).metamourDegree (Sum.inl v) = G.metamourDegree v := by
  unfold metamourDegree
  have : {x | (G ⊕g H).IsMetamour (Sum.inl v) x} = Sum.inl '' {w | G.IsMetamour v w} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rw [sum_isMetamour_inl]
    constructor
    · rintro ⟨w, rfl, h⟩
      exact ⟨w, h, rfl⟩
    · rintro ⟨w, h, rfl⟩
      exact ⟨w, rfl, h⟩
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]

omit [Finite V] in
theorem sum_metamourDegree_inr {W : Type} {H : SimpleGraph W} (v : W) :
    (G ⊕g H).metamourDegree (Sum.inr v) = H.metamourDegree v := by
  unfold metamourDegree
  have : {x | (G ⊕g H).IsMetamour (Sum.inr v) x} = Sum.inr '' {w | H.IsMetamour v w} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rw [sum_isMetamour_inr]
    constructor
    · rintro ⟨w, rfl, h⟩
      exact ⟨w, h, rfl⟩
    · rintro ⟨w, h, rfl⟩
      exact ⟨w, rfl, h⟩
  rw [this, Set.ncard_image_of_injective _ Sum.inr_injective]

theorem compClasses_sum {W : Type} [Finite W] (H : SimpleGraph W)
    (hQ : ∀ v, R (G.metamourDegree v)) (hQ' : ∀ v, R (H.metamourDegree v))
    (hQs : ∀ v, R ((G ⊕g H).metamourDegree v)) :
    compClasses (G ⊕g H) hQs = compClasses G hQ + compClasses H hQ' := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  have : Finite H.ConnectedComponent := H.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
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
  have hP : ∀ i, ConnPred R ((G ⊕g H).fibre π i) := by
    rintro (C | C)
    · exact (fibre_connPred hQ C).of_iso (φl C)
    · exact (fibre_connPred hQ' C).of_iso (φr C)
  rw [compClasses_of_isFibred hπ
    (by
      rintro (C | C)
      · obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨Sum.inl v, rfl⟩
      · obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨Sum.inr v, rfl⟩)
    (fun i => (hP i).1.preconnected) hQs hP]
  rw [← Finset.univ_disjSum_univ]
  change Multiset.map _ (Multiset.disjSum Finset.univ.val Finset.univ.val) = _
  rw [Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  unfold compClasses
  congr 1
  · congr 1
    funext C
    dsimp only [Function.comp_apply]
    exact classOf_eq_iff.mpr ⟨(φl C).symm⟩
  · congr 1
    funext C
    dsimp only [Function.comp_apply]
    exact classOf_eq_iff.mpr ⟨(φr C).symm⟩

end Comp

/-! ### Disjoint unions of representatives -/

/-- Vertex type of the disjoint union of representatives of the classes in a list. -/
noncomputable def VSig : List (ConnClasses R) → Type
  | [] => Empty
  | x :: L => Fin x.out.1 ⊕ VSig L

noncomputable instance : (L : List (ConnClasses R)) → Fintype (VSig L)
  | [] => inferInstanceAs (Fintype Empty)
  | x :: L => letI := instFintypeVSig L; inferInstanceAs (Fintype (Fin x.out.1 ⊕ VSig L))

/-- The disjoint union of representatives of the classes in a list. -/
noncomputable def ΓSig : (L : List (ConnClasses R)) → SimpleGraph (VSig L)
  | [] => ⊥
  | x :: L => x.out.2.1 ⊕g ΓSig L

theorem out_fst (x : ConnClasses R) : x.out.1 = x.size := by
  conv_rhs => rw [← Quotient.out_eq x]
  rfl

theorem card_VSig : ∀ L : List (ConnClasses R), Nat.card (VSig L) = (L.map ConnClasses.size).sum
  | [] => by simp [VSig]
  | x :: L => by
    rw [List.map_cons, List.sum_cons, ← card_VSig L, ← out_fst]
    change Nat.card (Fin x.out.1 ⊕ VSig L) = _
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin x.out.1), Fintype.card_fin]

theorem ΓSig_metamourDegree : ∀ (L : List (ConnClasses R)) (v : VSig L),
    R ((ΓSig L).metamourDegree v)
  | [] => fun v => isEmptyElim (α := Empty) v
  | x :: L => fun v => by
    change Fin x.out.1 ⊕ VSig L at v
    rcases v with v | v
    · change R ((x.out.2.1 ⊕g ΓSig L).metamourDegree (Sum.inl v))
      rw [sum_metamourDegree_inl]
      exact x.out.2.2.2 v
    · change R ((x.out.2.1 ⊕g ΓSig L).metamourDegree (Sum.inr v))
      rw [sum_metamourDegree_inr]
      exact ΓSig_metamourDegree L v

theorem compClasses_ΓSig : ∀ L : List (ConnClasses R),
    compClasses (ΓSig L) (ΓSig_metamourDegree L) = (L : Multiset (ConnClasses R))
  | [] => by
    have : IsEmpty (VSig ([] : List (ConnClasses R))) := inferInstanceAs (IsEmpty Empty)
    unfold compClasses
    have : IsEmpty (ΓSig ([] : List (ConnClasses R))).ConnectedComponent :=
      ⟨fun C => by obtain ⟨v, -⟩ := C.exists_rep; exact isEmptyElim v⟩
    simp
  | x :: L => by
    refine (compClasses_sum (G := x.out.2.1) (ΓSig L) x.out.2.2.2 (ΓSig_metamourDegree L)
      (ΓSig_metamourDegree (x :: L))).trans ?_
    rw [compClasses_of_connected x.out.2.2.1, compClasses_ΓSig L]
    have : @classOf R _ (Fintype.ofFinite _) x.out.2.1 ⟨x.out.2.2.1, x.out.2.2.2⟩ = x := by
      rw [show @classOf R _ (Fintype.ofFinite _) x.out.2.1 ⟨x.out.2.2.1, x.out.2.2.2⟩ =
        classOf x.out.2.1 x.out.2.2 from classOf_eq_iff.mpr ⟨RelIso.refl _⟩, classOf_fin]
      exact Quotient.out_eq x
    rw [this]
    simp

/-! ### The Euler transform -/

/-- The number of unlabeled graphs with `n` vertices all of whose metamour-degrees lie in `R`. -/
noncomputable def numAll (R : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => ∀ v, R (G.metamourDegree v))

/-- The number of unlabeled connected graphs with `n` vertices all of whose metamour-degrees lie
in `R`. -/
noncomputable def numConn (R : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => ConnPred R G)

/-- **The Euler transform** (remarks in Section 3): the number of unlabeled, not necessarily
connected graphs with `n` vertices all of whose metamour-degrees lie in `R` is the Euler transform
of the numbers of connected ones. -/
theorem numAll_eq_euler (n : ℕ) : numAll R n = Nat.euler (numConn R) n := by
  have hfun : numConn R = fun k => Nat.card {x : ConnClasses R // x.size = k} :=
    funext fun k => (card_size_eq k).symm
  rw [hfun, ← Multiset.card_eq_euler ConnClasses.size finite_size_eq one_le_size n]
  unfold numAll
  let Φ : UnlabeledGraphs n (fun G => ∀ v, R (G.metamourDegree v)) →
      {s : Multiset (ConnClasses R) // (s.map ConnClasses.size).sum = n} :=
    Quotient.lift (fun G => ⟨compClasses G.1 G.2, by
      rw [map_size_compClasses, sum_compSizes, Nat.card_eq_fintype_card, Fintype.card_fin]⟩)
      (fun G H ⟨e⟩ => Subtype.ext (compClasses_eq_of_iso e G.2 H.2))
  refine Nat.card_eq_of_bijective Φ ⟨fun x y hxy => ?_, fun ⟨s, hs⟩ => ?_⟩
  · induction x using UnlabeledGraphs.ind with
    | h G hG =>
      induction y using UnlabeledGraphs.ind with
      | h H hH =>
        exact UnlabeledGraphs.mk_eq_mk.mpr
          (nonempty_iso_of_compClasses_eq hG hH (congrArg Subtype.val hxy))
  · let L := s.toList
    have hcard : Fintype.card (VSig L) = n := by
      rw [← Nat.card_eq_fintype_card, card_VSig, ← Multiset.sum_coe, ← Multiset.map_coe,
        Multiset.coe_toList, hs]
    obtain ⟨G, ⟨iso⟩⟩ : ∃ G : SimpleGraph (Fin n), Nonempty (ΓSig L ≃g G) :=
      ⟨_, ⟨Iso.map (Fintype.equivFinOfCardEq hcard) _⟩⟩
    have hG : ∀ v, R (G.metamourDegree v) := fun v => by
      obtain ⟨w, rfl⟩ := iso.surjective v
      rw [iso.metamourDegree_eq]
      exact ΓSig_metamourDegree L w
    refine ⟨UnlabeledGraphs.mk G hG, Subtype.ext ?_⟩
    change compClasses G hG = s
    rw [← compClasses_eq_of_iso iso (ΓSig_metamourDegree L) hG, compClasses_ΓSig,
      Multiset.coe_toList]

end SimpleGraph
