module

public import MetamourGraphs.Foundations
public import MetamourGraphs.Components
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Sizes of connected components, and partitions

Tools for the counting results (Corollaries 3.3, 3.11, 3.18):

* `compSizes G`: the multiset of the sizes of the connected components of a finite graph, its
  invariance under isomorphism, its behaviour under disjoint unions, and the partition of `n`
  it defines;
* `nonempty_iso_of_compSizes_eq`: graphs whose components are determined (up to isomorphism)
  by their sizes are isomorphic if their component sizes agree; applied to `2`-regular graphs
  (components are cycles) and to graphs of maximum degree `≤ 1` (components are `K₁`, `K₂`);
* `ΓS F L`: the disjoint union of graphs `F m` for `m` in a list `L`;
* `pGe k n`: the number of partitions of `n` with all parts `≥ k`, and a recursion to compute it.
-/

@[expose] public section

universe u

namespace SimpleGraph

variable {V V' : Type u} {I : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

theorem count_map_univ {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β) (b : β) :
    (Finset.univ.val.map g).count b = Nat.card {a // g a = b} := by
  classical
  rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro a _
  exact eq_comm

theorem map_univ_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (h : β → γ) :
    (Finset.univ : Finset α).val.map (h ∘ e) = (Finset.univ : Finset β).val.map h := by
  rw [← Multiset.map_map]
  congr 1
  simp

/-! ### Fibred graphs and connected components -/

/-- For a fibred graph with connected fibres and surjective `π`, the connected components
correspond to the fibres. -/
noncomputable def IsFibred.componentEquiv {π : V → I} (hπ : G.IsFibred π)
    (hsurj : Function.Surjective π) (hconn : ∀ i, (G.fibre π i).Preconnected) :
    G.ConnectedComponent ≃ I :=
  Equiv.ofBijective (ConnectedComponent.lift π fun _ _ p _ => (hπ.reachable_iff hconn).mp p.reachable)
    ⟨fun C D hCD => by
      induction C using ConnectedComponent.ind with
      | h v =>
        induction D using ConnectedComponent.ind with
        | h w => exact ConnectedComponent.sound ((hπ.reachable_iff hconn).mpr hCD),
    fun i => by
      obtain ⟨v, rfl⟩ := hsurj i
      exact ⟨G.connectedComponentMk v, rfl⟩⟩

theorem IsFibred.componentEquiv_mk {π : V → I} (hπ : G.IsFibred π)
    (hsurj : Function.Surjective π) (hconn : ∀ i, (G.fibre π i).Preconnected) (v : V) :
    hπ.componentEquiv hsurj hconn (G.connectedComponentMk v) = π v := rfl

/-- Degrees in a fibre graph are degrees in `G`. -/
theorem IsFibred.fibre_ncard_neighborSet {π : V → I} (hπ : G.IsFibred π) {i : I}
    (a : {v // π v = i}) : ((G.fibre π i).neighborSet a).ncard = (G.neighborSet a.1).ncard := by
  have : (G.fibre π i).neighborSet a = Subtype.val ⁻¹' G.neighborSet a.1 := rfl
  rw [this, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
  intro w hw
  exact ⟨⟨w, (hπ _ _ hw).symm.trans a.2⟩, rfl⟩

/-! ### Component sizes -/

/-- The multiset of the sizes of the connected components of a finite graph. -/
noncomputable def compSizes [Finite V] (G : SimpleGraph V) : Multiset ℕ :=
  (@Finset.univ _ (@Fintype.ofFinite _ G.finite_connectedComponent)).val.map
    fun C => Nat.card {v // G.connectedComponentMk v = C}

/-- **Component sizes via a decomposition.** If `G` is fibred over a surjective `π` with
connected fibres, then the component sizes are the sizes of the fibres. -/
theorem compSizes_of_isFibred [Finite V] [Fintype I] {π : V → I} (hπ : G.IsFibred π)
    (hsurj : Function.Surjective π) (hconn : ∀ i, (G.fibre π i).Preconnected) :
    compSizes G = Finset.univ.val.map fun i => Nat.card {v // π v = i} := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compSizes
  have hg : (fun C => Nat.card {v // G.connectedComponentMk v = C}) =
      (fun i => Nat.card {v // π v = i}) ∘ hπ.componentEquiv hsurj hconn := by
    funext C
    induction C using ConnectedComponent.ind with
    | h v =>
      refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
      rw [hπ.componentEquiv_mk, ConnectedComponent.eq]
      exact hπ.reachable_iff hconn
  rw [hg, map_univ_comp_equiv]

/-- Component sizes are invariant under isomorphism. -/
theorem compSizes_eq_of_iso [Finite V] [Finite V'] (e : G ≃g G') :
    compSizes G = compSizes G' := by
  have : Finite G'.ConnectedComponent := G'.finite_connectedComponent
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  rw [compSizes_of_isFibred (π := G'.connectedComponentMk ∘ e)
    (fun u v h => G'.isFibred_connectedComponentMk _ _ (e.map_adj_iff.mpr h))
    (fun C => by
      induction C using ConnectedComponent.ind with
      | h v => exact ⟨e.symm v, by simp⟩)
    (fun C => ((e.fibreIso _ C).connected_iff.mpr
      (fibre_connectedComponentMk_connected C)).preconnected)]
  unfold compSizes
  congr 1
  funext C
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)

/-- The component sizes add up to the number of vertices. -/
theorem sum_compSizes [Finite V] (G : SimpleGraph V) : (compSizes G).sum = Nat.card V := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compSizes
  rw [Finset.sum_map_val, ← Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk),
    Nat.card_sigma]

theorem pos_of_mem_compSizes [Finite V] {m : ℕ} (hm : m ∈ compSizes G) : 0 < m := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compSizes at hm
  obtain ⟨C, -, rfl⟩ := Multiset.mem_map.mp hm
  obtain ⟨v, hv⟩ := C.exists_rep
  have : Nonempty {v // G.connectedComponentMk v = C} := ⟨⟨v, hv⟩⟩
  exact Nat.card_pos

/-- The partition of `n` given by the component sizes. -/
noncomputable def compPartition [Finite V] (G : SimpleGraph V) : (Nat.card V).Partition where
  parts := compSizes G
  parts_pos := pos_of_mem_compSizes
  parts_sum := sum_compSizes G

theorem count_compSizes [Finite V] (G : SimpleGraph V) (m : ℕ) :
    (compSizes G).count m =
      Nat.card {C : G.ConnectedComponent // Nat.card {v // G.connectedComponentMk v = C} = m} := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compSizes
  exact count_map_univ _ _

/-- Component sizes of a connected graph. -/
theorem compSizes_of_connected [Finite V] (hG : G.Connected) : compSizes G = {Nat.card V} := by
  have hiso : G.fibre (fun _ => ()) () ≃g G :=
    ⟨Equiv.subtypeUnivEquiv fun _ => rfl, Iff.rfl⟩
  rw [compSizes_of_isFibred (π := fun _ => ()) (fun _ _ _ => rfl)
    (fun _ => ⟨hG.nonempty.some, rfl⟩)
    (fun ⟨⟩ => ((Iso.connected_iff hiso).mpr hG).preconnected)]
  rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
  congr 1
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

theorem compSizes_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) : compSizes G = 0 := by
  have := congrArg Multiset.card (compSizes_of_isFibred (G := G) (I := Empty) (π := isEmptyElim)
    (fun v => isEmptyElim v) (fun i => isEmptyElim i) (fun i => isEmptyElim i))
  simpa using this

/-- Component sizes of a disjoint union. -/
theorem compSizes_sum {W : Type u} [Finite V] [Finite W] (H : SimpleGraph W) :
    compSizes (G ⊕g H) = compSizes G + compSizes H := by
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
  rw [compSizes_of_isFibred hπ
    (by
      rintro (C | C)
      · obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨Sum.inl v, rfl⟩
      · obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨Sum.inr v, rfl⟩)
    (by
      rintro (C | C)
      · exact ((φl C).connected_iff.mp (fibre_connectedComponentMk_connected C)).preconnected
      · exact ((φr C).connected_iff.mp (fibre_connectedComponentMk_connected C)).preconnected)]
  rw [← Finset.univ_disjSum_univ]
  change Multiset.map _ (Multiset.disjSum Finset.univ.val Finset.univ.val) = _
  rw [Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  unfold compSizes
  congr 1
  · congr 1
    funext C
    exact (Nat.card_congr (φl C).toEquiv).symm
  · congr 1
    funext C
    exact (Nat.card_congr (φr C).toEquiv).symm

/-! ### Isomorphism from equal component sizes -/

/-- If any two components of `G` and `G'` of the same size are isomorphic, then `G` and `G'`
with the same component sizes are isomorphic. -/
theorem nonempty_iso_of_compSizes_eq [Finite V] [Finite V'] (h : compSizes G = compSizes G')
    (hτ : ∀ (C : G.ConnectedComponent) (C' : G'.ConnectedComponent),
      Nat.card {v // G.connectedComponentMk v = C} = Nat.card {v // G'.connectedComponentMk v = C'} →
      Nonempty (G.fibre G.connectedComponentMk C ≃g G'.fibre G'.connectedComponentMk C')) :
    Nonempty (G ≃g G') := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  have : Finite G'.ConnectedComponent := G'.finite_connectedComponent
  let τ : G.ConnectedComponent → ℕ := fun C => Nat.card {v // G.connectedComponentMk v = C}
  let τ' : G'.ConnectedComponent → ℕ := fun C => Nat.card {v // G'.connectedComponentMk v = C}
  have hfib : ∀ m, Nonempty ({C // τ C = m} ≃ {C' // τ' C' = m}) := fun m =>
    nonempty_equiv_of_card_eq (by rw [← count_compSizes, ← count_compSizes, h])
  let ε : G.ConnectedComponent ≃ G'.ConnectedComponent :=
    Equiv.ofFiberEquiv fun m => (hfib m).some
  have hε : ∀ C, τ' (ε C) = τ C := Equiv.ofFiberEquiv_map _
  exact G.isFibred_connectedComponentMk.nonempty_iso G'.isFibred_connectedComponentMk ε
    fun C => Classical.choice (hτ C (ε C) (hε C).symm)

/-- Components of `2`-regular graphs are cycles; two `2`-regular graphs with the same component
sizes are isomorphic. -/
theorem nonempty_iso_of_compSizes_eq_of_regular_two [Finite V] [Finite V']
    (hG : ∀ v, (G.neighborSet v).ncard = 2) (hG' : ∀ v, (G'.neighborSet v).ncard = 2)
    (h : compSizes G = compSizes G') : Nonempty (G ≃g G') := by
  refine nonempty_iso_of_compSizes_eq h fun C C' hm => ?_
  let _ : Fintype {v // G.connectedComponentMk v = C} := Fintype.ofFinite _
  let _ : Fintype {v // G'.connectedComponentMk v = C'} := Fintype.ofFinite _
  obtain ⟨e₁⟩ := nonempty_iso_cycleGraph_of_regular_two (fibre_connectedComponentMk_connected C)
    fun a => (G.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans (hG a.1)
  obtain ⟨e₂⟩ := nonempty_iso_cycleGraph_of_regular_two (fibre_connectedComponentMk_connected C')
    fun a => (G'.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans (hG' a.1)
  rw [Fintype.card_eq_nat_card, hm, ← Fintype.card_eq_nat_card] at e₁
  exact ⟨e₁.trans e₂.symm⟩

/-- A connected graph in which every vertex has at most one neighbour is complete. -/
theorem eq_top_of_connected_of_ncard_le_one {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.Connected) (hd : ∀ v, (H.neighborSet v).ncard ≤ 1) : H = ⊤ := by
  ext u v
  rw [top_adj]
  refine ⟨H.ne_of_adj, fun huv => ?_⟩
  obtain ⟨p⟩ := hH.preconnected u v
  -- `u` has a neighbour `x`
  obtain ⟨x, hux⟩ : ∃ x, H.Adj u x := by
    cases p with
    | nil => exact absurd rfl huv
    | cons h _ => exact ⟨_, h⟩
  have huniq : ∀ {a b c}, H.Adj a b → H.Adj a c → b = c := fun hab hac =>
    (Set.ncard_le_one_iff).mp (hd _) hab hac
  have := Reachable.propagate (H := H) (S := fun y => y = u ∨ y = x) (fun y z hyz hy => by
    rcases hy with rfl | rfl
    · exact Or.inr (huniq hyz hux)
    · exact Or.inl (huniq hyz hux.symm)) (hH.preconnected u v) (Or.inl rfl)
  rcases this with rfl | rfl
  · exact absurd rfl huv
  · exact hux

/-- Two graphs in which every vertex has at most one neighbour and with the same component sizes
are isomorphic. -/
theorem nonempty_iso_of_compSizes_eq_of_ncard_le_one [Finite V] [Finite V']
    (hG : ∀ v, (G.neighborSet v).ncard ≤ 1) (hG' : ∀ v, (G'.neighborSet v).ncard ≤ 1)
    (h : compSizes G = compSizes G') : Nonempty (G ≃g G') := by
  refine nonempty_iso_of_compSizes_eq h fun C C' hm => ?_
  have h₁ := eq_top_of_connected_of_ncard_le_one (fibre_connectedComponentMk_connected C)
    fun a => (G.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans_le (hG a.1)
  have h₂ := eq_top_of_connected_of_ncard_le_one (fibre_connectedComponentMk_connected C')
    fun a => (G'.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans_le (hG' a.1)
  obtain ⟨e⟩ := nonempty_equiv_of_card_eq hm
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  rw [h₁, h₂, top_adj, top_adj, e.injective.ne_iff]

/-- In a graph in which every vertex has at most one neighbour, components have at most two
vertices. -/
theorem le_two_of_mem_compSizes [Finite V] (hG : ∀ v, (G.neighborSet v).ncard ≤ 1) {m : ℕ}
    (hm : m ∈ compSizes G) : m ≤ 2 := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compSizes at hm
  obtain ⟨C, -, rfl⟩ := Multiset.mem_map.mp hm
  have htop := eq_top_of_connected_of_ncard_le_one (fibre_connectedComponentMk_connected C)
    fun a => (G.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans_le (hG a.1)
  by_contra hlt
  push Not at hlt
  have : Finite {v // G.connectedComponentMk v = C} := inferInstance
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : {v // G.connectedComponentMk v = C},
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    have := Fintype.ofFinite {v // G.connectedComponentMk v = C}
    rw [Nat.card_eq_fintype_card] at hlt
    obtain ⟨f⟩ : Nonempty (Fin 3 ↪ {v // G.connectedComponentMk v = C}) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hlt)
    exact ⟨f 0, f 1, f 2, fun h => by simpa using f.injective h, fun h => by simpa using f.injective h,
      fun h => by simpa using f.injective h⟩
  have h₁ : (G.fibre G.connectedComponentMk C).Adj a b := by rw [htop]; exact hab
  have h₂ : (G.fibre G.connectedComponentMk C).Adj a c := by rw [htop]; exact hac
  exact hbc ((Set.ncard_le_one_iff).mp ((G.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans_le
    (hG a.1)) h₁ h₂)

/-! ### Disjoint unions along a list of sizes -/

/-- Vertex type of the disjoint union of graphs on `Fin m`, `m ∈ L`. -/
def VS : List ℕ → Type
  | [] => Empty
  | m :: L => Fin m ⊕ VS L

instance : (L : List ℕ) → Fintype (VS L)
  | [] => inferInstanceAs (Fintype Empty)
  | m :: L => letI := instFintypeVS L; inferInstanceAs (Fintype (Fin m ⊕ VS L))

theorem card_VS : ∀ L : List ℕ, Nat.card (VS L) = L.sum
  | [] => by simp [VS]
  | m :: L => by
    rw [List.sum_cons, ← card_VS L]
    change Nat.card (Fin m ⊕ VS L) = _
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

/-- The disjoint union of the graphs `F m`, `m ∈ L`. -/
def ΓS (F : (m : ℕ) → SimpleGraph (Fin m)) : (L : List ℕ) → SimpleGraph (VS L)
  | [] => ⊥
  | m :: L => F m ⊕g ΓS F L

theorem compSizes_ΓS (F : (m : ℕ) → SimpleGraph (Fin m)) (hF : ∀ m, 0 < m → (F m).Connected) :
    ∀ L : List ℕ, (∀ m ∈ L, 0 < m) → compSizes (ΓS F L) = (L : Multiset ℕ)
  | [] => fun _ => by
    have : IsEmpty (VS []) := inferInstanceAs (IsEmpty Empty)
    exact compSizes_of_isEmpty _
  | m :: L => fun h => by
    change compSizes (F m ⊕g ΓS F L) = _
    rw [compSizes_sum, compSizes_of_connected (hF m (h m List.mem_cons_self)),
      compSizes_ΓS F hF L fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]
    simp

/-- A property of all degrees in the summands holds for all degrees in `ΓS F L`. -/
theorem ΓS_ncard_neighborSet (F : (m : ℕ) → SimpleGraph (Fin m)) (R : ℕ → Prop) :
    ∀ (L : List ℕ), (∀ m ∈ L, ∀ v : Fin m, R ((F m).neighborSet v).ncard) →
      ∀ v : VS L, R ((ΓS F L).neighborSet v).ncard
  | [] => fun _ v => isEmptyElim (α := Empty) v
  | m :: L => fun hF v => by
    change Fin m ⊕ VS L at v
    rcases v with v | v
    · change R ((F m ⊕g ΓS F L).neighborSet (.inl v)).ncard
      rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hF m List.mem_cons_self v
    · change R ((F m ⊕g ΓS F L).neighborSet (.inr v)).ncard
      rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact ΓS_ncard_neighborSet F R L (fun m' hm' => hF m' (List.mem_cons_of_mem _ hm')) v

/-- Transport of a graph to `Fin n` along a bijection. -/
theorem exists_fin_iso {W : Type} [Finite W] (H : SimpleGraph W) :
    ∃ H' : SimpleGraph (Fin (Nat.card W)), Nonempty (H ≃g H') := by
  have := Fintype.ofFinite W
  let e : W ≃ Fin (Nat.card W) := (Fintype.equivFin W).trans (finCongr (Nat.card_eq_fintype_card).symm)
  exact ⟨H.map e.toEmbedding, ⟨Iso.map e H⟩⟩

end SimpleGraph

/-! ### Partitions with parts `≥ k` -/

namespace Nat

/-- The number of partitions of `n` all of whose parts are at least `k`. -/
noncomputable def pGe (k n : ℕ) : ℕ := Nat.card {P : n.Partition // ∀ i ∈ P.parts, k ≤ i}

theorem pGe_zero (k : ℕ) : pGe k 0 = 1 := by
  unfold pGe
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨default, fun i hi => ?_⟩⟩⟩
  have := (default : Nat.Partition 0).parts_pos hi
  have := Nat.Partition.le_of_mem_parts hi
  omega

theorem pGe_of_lt {k n : ℕ} (hn : 0 < n) (hk : n < k) : pGe k n = 0 := by
  unfold pGe
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨P, hP⟩ => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∈ P.parts := by
    by_contra h
    push Not at h
    have := P.parts_sum
    rw [Multiset.eq_zero_of_forall_notMem h] at this
    simp at this
    omega
  have := Nat.Partition.le_of_mem_parts hi
  have := hP i hi
  omega

/-- The recursion `p_{≥k}(n) = p_{≥k+1}(n) + p_{≥k}(n − k)` for `1 ≤ k ≤ n`. -/
theorem pGe_succ {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    pGe k n = pGe (k + 1) n + pGe k (n - k) := by
  classical
  unfold pGe
  let A := {P : n.Partition // ∀ i ∈ P.parts, k ≤ i}
  have e₁ : {P : A // k ∉ P.1.parts} ≃ {P : n.Partition // ∀ i ∈ P.parts, k + 1 ≤ i} :=
    { toFun := fun P => ⟨P.1.1, fun i hi => by
        have := P.1.2 i hi
        have : i ≠ k := fun h => P.2 (h ▸ hi)
        omega⟩
      invFun := fun P => ⟨⟨P.1, fun i hi => by have := P.2 i hi; omega⟩, fun h => by
        have := P.2 k h; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e₂ : {P : A // k ∈ P.1.parts} ≃ {Q : (n - k).Partition // ∀ i ∈ Q.parts, k ≤ i} :=
    { toFun := fun P => ⟨Nat.Partition.partitionWithPartEquiv hk hkn ⟨P.1.1, P.2⟩, fun i hi => by
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact P.1.2 i (Multiset.mem_of_mem_erase hi)⟩
      invFun := fun Q => ⟨⟨((Nat.Partition.partitionWithPartEquiv hk hkn).symm Q.1).1, fun i hi => by
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · exact le_rfl
        · exact Q.2 i hi⟩, ((Nat.Partition.partitionWithPartEquiv hk hkn).symm Q.1).2⟩
      left_inv := fun P => by
        apply Subtype.ext
        apply Subtype.ext
        change ((Nat.Partition.partitionWithPartEquiv hk hkn).symm
          (Nat.Partition.partitionWithPartEquiv hk hkn ⟨P.1.1, P.2⟩)).1 = P.1.1
        rw [Equiv.symm_apply_apply]
      right_inv := fun Q => by
        apply Subtype.ext
        change Nat.Partition.partitionWithPartEquiv hk hkn
          ⟨((Nat.Partition.partitionWithPartEquiv hk hkn).symm Q.1).1, _⟩ = Q.1
        rw [Subtype.coe_eta, Equiv.apply_symm_apply] }
  rw [← Nat.card_congr e₁, ← Nat.card_congr e₂, ← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl fun P : A => k ∉ P.1.parts).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ => not_not)))

/-- A computable version of `pGe`, by structural recursion with fuel. -/
def pGeAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, k, n => if n = 0 then 1 else if n < k then 0 else pGeAux fuel (k + 1) n + pGeAux fuel k (n - k)

theorem pGe_eq_pGeAux : ∀ fuel k n, 1 ≤ k → 1 ≤ fuel → 2 * n + 2 ≤ fuel + k →
    pGe k n = pGeAux fuel k n
  | 0, k, n, hk, hf, h => by omega
  | fuel + 1, k, n, hk, hf, h => by
    unfold pGeAux
    split_ifs with h0 hlt
    · subst h0; exact pGe_zero k
    · exact pGe_of_lt (Nat.pos_of_ne_zero h0) hlt
    · rw [pGe_succ hk (by omega), pGe_eq_pGeAux fuel (k + 1) n (by omega) (by omega) (by omega),
        pGe_eq_pGeAux fuel k (n - k) hk (by omega) (by omega)]

end Nat
