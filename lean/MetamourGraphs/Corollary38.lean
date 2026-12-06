module

public import Mathlib.Tactic.Ring
public import MetamourGraphs.Components
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Corollary 3.8

**Corollary 3.8.** Let `n ≥ 0`. The set of unlabeled `1`-metamour-regular graphs with `2n`
vertices is in bijective correspondence with the set of partitions of `n + 2` with smallest part
equal to `2` and one part `2` of each partition marked.

## Formalisation

* Unlabeled graphs are isomorphism classes of graphs on `Fin (2 * n)`
  (`SimpleGraph.UnlabeledGraphs`). For `n = 0` this includes the graph with no vertices; this is
  needed for the statement to hold for `n = 0` (the partition `2 = 2` with its part marked),
  although the paper otherwise excludes the empty graph by convention.
* A partition of `n + 2` with one of its parts `2` marked is encoded as a pair `(p, k)` with
  `k < (number of parts 2 of p)`: since the parts `2` are indistinguishable, marking one of them
  amounts to choosing how many of the parts `2` come before the marked one.
* As in the paper, the bijection goes through the pairs `(λ, s)` of a partition `λ` of `n` into
  parts `≥ 2` and a number `s` of parts `2` of `λ`; here these are represented by the multiset of
  component types (`SimpleGraph.TypeMultisets n`): a part `λᵢ ≥ 3` is a component `K_{2λᵢ} − µ`,
  and a part `2` is either `P₄` (type `(2, true)`, counted by `s`) or `C₄` (type `(2, false)`).
-/

@[expose] public section

universe u

namespace SimpleGraph

/-! ### Graphs with prescribed component types -/

/-- The connected `1`-metamour-regular graph of type `t`: `P₄` for `t = (2, true)` and the
cocktail party graph `K_{2m} − µ` for `t = (m, false)`. -/
noncomputable def compGraph (t : ℕ × Bool) : SimpleGraph (Fin (t.1 + t.1)) :=
  if t.2 then pathGraph (t.1 + t.1) else cocktailFin t.1

theorem compGraph_props {t : ℕ × Bool} (ht : ValidType t) :
    (compGraph t).Connected ∧ (compGraph t).IsMetamourRegular 1 ∧ graphType (compGraph t) = t := by
  rcases ht with rfl | ⟨h2, hf⟩
  · have : compGraph (2, true) = pathGraph 4 := by simp [compGraph]
    rw [this]
    refine ⟨connected_pathGraph_add_one 3, prop71, ?_⟩
    simp only [graphType, Nat.card_eq_fintype_card, Fintype.card_fin, Prod.mk.injEq,
      decide_eq_true_eq]
    exact ⟨trivial, ⟨RelIso.refl _⟩⟩
  · obtain ⟨m, b⟩ := t
    simp only at h2 hf
    subst hf
    have : compGraph (m, false) = cocktailFin m := by simp [compGraph]
    rw [this]
    refine ⟨cocktailFin_connected h2, cocktailFin_isMetamourRegular_one h2, ?_⟩
    simp only [graphType, Nat.card_eq_fintype_card, Fintype.card_fin, Prod.mk.injEq,
      decide_eq_false_iff_not]
    refine ⟨by omega, fun ⟨e⟩ => (cocktailFin_not_iso_pathGraph_four h2).false e⟩

/-- Vertex types for disjoint unions of graphs of prescribed types. -/
def VL : List (ℕ × Bool) → Type
  | [] => PEmpty
  | t :: L => Fin (t.1 + t.1) ⊕ VL L

/-- The disjoint union of the graphs `compGraph t` for `t ∈ L`. -/
noncomputable def ΓL : (L : List (ℕ × Bool)) → SimpleGraph (VL L)
  | [] => (⊥ : SimpleGraph PEmpty)
  | t :: L => compGraph t ⊕g ΓL L

instance finite_VL : ∀ L, Finite (VL L)
  | [] => inferInstanceAs (Finite PEmpty)
  | t :: L => have := finite_VL L; inferInstanceAs (Finite (Fin (t.1 + t.1) ⊕ VL L))

theorem card_VL : ∀ L, Nat.card (VL L) = 2 * (L.map Prod.fst).sum
  | [] => by simp [VL]
  | t :: L => by
    have := card_VL L
    change Nat.card (Fin (t.1 + t.1) ⊕ VL L) = _
    rw [Nat.card_sum, this]
    simp
    ring

/-- Metamours in a disjoint union. -/
theorem sum_isMetamour_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V}
    {x : V ⊕ W} : (G ⊕g H).IsMetamour (Sum.inl v) x ↔ ∃ w, x = Sum.inl w ∧ G.IsMetamour v w := by
  rcases x with w | w <;> simp [isMetamour_iff, Sum.exists]

theorem sum_isMetamour_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : W}
    {x : V ⊕ W} : (G ⊕g H).IsMetamour (Sum.inr v) x ↔ ∃ w, x = Sum.inr w ∧ H.IsMetamour v w := by
  rcases x with w | w <;> simp [isMetamour_iff, Sum.exists]

/-- A disjoint union of `1`-metamour-regular graphs is `1`-metamour-regular. -/
theorem isMetamourRegular_one_sum {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.IsMetamourRegular 1) (hH : H.IsMetamourRegular 1) :
    (G ⊕g H).IsMetamourRegular 1 := by
  rw [isMetamourRegular_one_iff] at *
  rintro (v | v)
  · obtain ⟨w, hw, hu⟩ := hG v
    refine ⟨Sum.inl w, sum_isMetamour_inl.mpr ⟨w, rfl, hw⟩, fun x hx => ?_⟩
    obtain ⟨w', rfl, h⟩ := sum_isMetamour_inl.mp hx
    rw [hu w' h]
  · obtain ⟨w, hw, hu⟩ := hH v
    refine ⟨Sum.inr w, sum_isMetamour_inr.mpr ⟨w, rfl, hw⟩, fun x hx => ?_⟩
    obtain ⟨w', rfl, h⟩ := sum_isMetamour_inr.mp hx
    rw [hu w' h]

theorem ΓL_props : ∀ L : List (ℕ × Bool), (∀ t ∈ L, ValidType t) →
    (ΓL L).IsMetamourRegular 1 ∧ componentTypes (ΓL L) = L
  | [], _ => by
    refine ⟨fun v => isEmptyElim (α := PEmpty) v, ?_⟩
    have : IsEmpty (VL []) := inferInstanceAs (IsEmpty PEmpty)
    exact componentTypes_of_isEmpty _
  | t :: L, hL => by
    obtain ⟨h₁, h₂⟩ := ΓL_props L fun s hs => hL s (List.mem_cons_of_mem _ hs)
    obtain ⟨hc, hm, ht⟩ := compGraph_props (hL t List.mem_cons_self)
    have := finite_VL L
    refine ⟨isMetamourRegular_one_sum hm h₁, ?_⟩
    change componentTypes (compGraph t ⊕g ΓL L) = _
    rw [componentTypes_sum, h₂]
    have : componentTypes (compGraph t) = {t} := by
      ext s
      rw [count_componentTypes_of_connected hc, Multiset.count_singleton, ht]
      simp only [eq_comm]
    rw [this, Multiset.singleton_add, Multiset.cons_coe]

/-! ### Component types of 1-metamour-regular graphs -/

variable {V : Type u} {G : SimpleGraph V}

theorem validType_of_mem_componentTypes [Finite V] (hG : G.IsMetamourRegular 1) {t : ℕ × Bool}
    (ht : t ∈ componentTypes G) : ValidType t := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  rw [← Multiset.count_pos, count_componentTypes, Nat.card_pos_iff] at ht
  obtain ⟨⟨C, hC⟩⟩ := ht.1
  rw [← hC]
  exact validType_graphType (fibre_connectedComponentMk_connected C)
    (fibre_connectedComponentMk_isMetamourRegular_one hG C)

theorem two_mul_sum_componentTypes [Finite V] (hG : G.IsMetamourRegular 1) :
    2 * ((componentTypes G).map Prod.fst).sum = Nat.card V := by
  classical
  unfold componentTypes
  let := G.finite_connectedComponent
  let := Fintype.ofFinite G.ConnectedComponent
  rw [Multiset.map_map]
  have h : ((Finset.univ : Finset G.ConnectedComponent).val.map
      (Prod.fst ∘ fun C => graphType (G.fibre G.connectedComponentMk C))).sum =
      ∑ C, Nat.card {v // G.connectedComponentMk v = C} / 2 := rfl
  rw [h, Finset.mul_sum]
  have hev : ∀ C : G.ConnectedComponent,
      2 * (Nat.card {v // G.connectedComponentMk v = C} / 2) =
        Nat.card {v // G.connectedComponentMk v = C} := fun C =>
    Nat.two_mul_div_two_of_even (even_card_of_isMetamourRegular_one
      (fibre_connectedComponentMk_isMetamourRegular_one hG C))
  simp_rw [hev]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk), Nat.card_sigma]

/-! ### Type multisets -/

/-- Multisets of valid component types with `∑ λᵢ = n`; these correspond to the pairs `(λ, s)` in
the proof of Corollary 3.8. -/
def TypeMultisets (n : ℕ) : Type :=
  {X : Multiset (ℕ × Bool) // (∀ t ∈ X, ValidType t) ∧ (X.map Prod.fst).sum = n}

/-- Every valid type multiset is realised by a `1`-metamour-regular graph on `2n` vertices. -/
theorem exists_graph_of_typeMultiset {n : ℕ} (X : TypeMultisets n) :
    ∃ G : SimpleGraph (Fin (2 * n)), G.IsMetamourRegular 1 ∧ componentTypes G = X.1 := by
  obtain ⟨X, hX, hs⟩ := X
  let L := X.toList
  have hL : ∀ t ∈ L, ValidType t := fun t ht => hX t (Multiset.mem_toList.mp ht)
  obtain ⟨h₁, h₂⟩ := ΓL_props L hL
  have hcard : Nat.card (VL L) = Nat.card (Fin (2 * n)) := by
    rw [card_VL, Nat.card_eq_fintype_card, Fintype.card_fin, ← hs]
    congr 1
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  obtain ⟨e⟩ := nonempty_equiv_of_card_eq hcard
  let φ := Iso.map e (ΓL L)
  refine ⟨(ΓL L).map e.toEmbedding, φ.isMetamourRegular_iff.mpr h₁, ?_⟩
  exact (componentTypes_eq_of_iso φ).symm.trans (h₂.trans (Multiset.coe_toList X))

/-- The map from unlabeled `1`-metamour-regular graphs to type multisets. -/
noncomputable def toTypeMultisets (n : ℕ) :
    UnlabeledGraphs (2 * n) (fun G => G.IsMetamourRegular 1) → TypeMultisets n :=
  Quotient.lift
    (fun G => ⟨componentTypes G.1, fun _ ht => validType_of_mem_componentTypes G.2 ht, by
      have := two_mul_sum_componentTypes G.2
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega⟩)
    (fun _ _ ⟨e⟩ => Subtype.ext (componentTypes_eq_of_iso e))

theorem toTypeMultisets_bijective (n : ℕ) : Function.Bijective (toTypeMultisets n) := by
  constructor
  · intro x y hxy
    induction x using UnlabeledGraphs.ind with
    | h G hG =>
      induction y using UnlabeledGraphs.ind with
      | h H hH =>
        apply UnlabeledGraphs.mk_eq_mk.mpr
        exact nonempty_iso_of_componentTypes_eq hG hH (congrArg Subtype.val hxy)
  · intro X
    obtain ⟨G, hG, hX⟩ := exists_graph_of_typeMultiset X
    exact ⟨UnlabeledGraphs.mk G hG, Subtype.ext hX⟩

/-! ### Marked partitions -/

/-- Partitions of `n + 2` with smallest part `2` and one part `2` marked, encoded as `(p, k)` with
`k <` the number of parts `2` of `p`. -/
def MarkedPartitions (n : ℕ) : Type :=
  {pk : Nat.Partition (n + 2) × ℕ //
    (2 ∈ pk.1.parts ∧ ∀ i ∈ pk.1.parts, 2 ≤ i) ∧ pk.2 < pk.1.parts.count 2}

theorem two_le_of_validType {t : ℕ × Bool} (h : ValidType t) : 2 ≤ t.1 := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.1

theorem count_le_count_map_fst (X : Multiset (ℕ × Bool)) :
    X.count (2, true) ≤ (X.map Prod.fst).count 2 := by
  rw [Multiset.le_count_iff_replicate_le]
  have := Multiset.map_le_map (f := Prod.fst)
    (Multiset.le_count_iff_replicate_le.mp (le_refl (X.count (2, true))))
  simpa [Multiset.map_replicate] using this

/-- From type multisets to marked partitions: `λ ↦ λ + 2`, and the number `s` of components `P₄`
determines the marked part `2`. -/
def toMarked (n : ℕ) (X : TypeMultisets n) : MarkedPartitions n :=
  ⟨(⟨2 ::ₘ X.1.map Prod.fst,
      fun {i} hi => by
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · omega
        · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hi
          have := two_le_of_validType (X.2.1 t ht)
          omega,
      by rw [Multiset.sum_cons, X.2.2, add_comm]⟩,
    X.1.count (2, true)),
    ⟨Multiset.mem_cons_self _ _, fun i hi => by
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact le_rfl
      · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hi
        exact two_le_of_validType (X.2.1 t ht)⟩,
    by
      simp only [Multiset.count_cons_self]
      have := count_le_count_map_fst X.1
      omega⟩

theorem replicate_le_erase {n : ℕ} (P : MarkedPartitions n) :
    Multiset.replicate P.1.2 2 ≤ P.1.1.parts.erase 2 := by
  rw [← Multiset.le_count_iff_replicate_le, Multiset.count_erase_self]
  have := P.2.2
  omega

/-- From marked partitions to type multisets. -/
def ofMarked (n : ℕ) (P : MarkedPartitions n) : TypeMultisets n :=
  ⟨Multiset.replicate P.1.2 (2, true) +
      ((P.1.1.parts.erase 2) - Multiset.replicate P.1.2 2).map (fun l => (l, false)),
    fun t ht => by
      rcases Multiset.mem_add.mp ht with ht | ht
      · exact Or.inl (Multiset.eq_of_mem_replicate ht)
      · obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp ht
        have hl' : l ∈ P.1.1.parts :=
          Multiset.mem_of_mem_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) hl)
        exact Or.inr ⟨P.2.1.2 l hl', rfl⟩,
    by
      rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_map]
      simp only [Function.comp_def, Multiset.map_id']
      rw [add_tsub_cancel_of_le (replicate_le_erase P)]
      have := Multiset.sum_erase P.2.1.1
      rw [P.1.1.parts_sum] at this
      omega⟩

theorem ofMarked_toMarked (n : ℕ) (X : TypeMultisets n) : ofMarked n (toMarked n X) = X := by
  obtain ⟨X, hX, hs⟩ := X
  apply Subtype.ext
  simp only [ofMarked, toMarked, Multiset.erase_cons_head]
  set k := X.count (2, true)
  -- Split `X` into its `P₄`-part and the rest.
  have hsplit := Multiset.filter_add_not (fun t : ℕ × Bool => t.2 = true) X
  have htrue : X.filter (fun t => t.2 = true) = Multiset.replicate k (2, true) := by
    rw [Multiset.eq_replicate]
    constructor
    · show _ = X.count (2, true)
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
      apply Multiset.filter_congr
      intro t ht
      rcases hX t ht with rfl | ⟨-, h⟩
      · simp
      · constructor
        · intro h'; rw [h'] at h; simp at h
        · intro h'; rw [← h']
    · intro t ht
      obtain ⟨ht, h⟩ := Multiset.mem_filter.mp ht
      rcases hX t ht with rfl | ⟨-, h'⟩
      · rfl
      · rw [h'] at h; simp at h
  have hfalse : ((X.filter fun t => ¬ t.2 = true).map Prod.fst).map (fun l => (l, false)) =
      X.filter fun t => ¬ t.2 = true := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (X.filter fun t => ¬ t.2 = true)]
    apply Multiset.map_congr rfl
    intro t ht
    obtain ⟨-, h⟩ := Multiset.mem_filter.mp ht
    ext
    · rfl
    · simpa using h
  have hmap : X.map Prod.fst =
      Multiset.replicate k 2 + (X.filter fun t => ¬ t.2 = true).map Prod.fst := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.map_add, htrue, Multiset.map_replicate]
  rw [hmap, add_tsub_cancel_left, hfalse, ← htrue, hsplit]

theorem toMarked_ofMarked (n : ℕ) (P : MarkedPartitions n) : toMarked n (ofMarked n P) = P := by
  obtain ⟨⟨p, k⟩, ⟨h2, hge⟩, hk⟩ := P
  simp only at h2 hge hk
  apply Subtype.ext
  simp only [toMarked, ofMarked]
  refine Prod.ext ?_ ?_
  · apply Nat.Partition.ext
    simp only
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_map]
    simp only [Function.comp_def, Multiset.map_id']
    have hle : Multiset.replicate k 2 ≤ p.parts.erase 2 := by
      rw [← Multiset.le_count_iff_replicate_le, Multiset.count_erase_self]
      omega
    rw [add_tsub_cancel_of_le hle, Multiset.cons_erase h2]
  · simp only [Multiset.count_add, Multiset.count_replicate_self]
    rw [Multiset.count_eq_zero.mpr]
    · simp
    · intro h
      obtain ⟨l, -, hl⟩ := Multiset.mem_map.mp h
      simp at hl

/-- The bijection between type multisets and marked partitions. -/
def typeMultisetsEquivMarked (n : ℕ) : TypeMultisets n ≃ MarkedPartitions n where
  toFun := toMarked n
  invFun := ofMarked n
  left_inv := ofMarked_toMarked n
  right_inv := toMarked_ofMarked n

/-- **Corollary 3.8.** Let `n ≥ 0`. The set of unlabeled `1`-metamour-regular graphs with `2n`
vertices is in bijective correspondence to the set of partitions of `n + 2` with smallest part
equal to `2` and one part `2` of each partition marked. -/
theorem corollary38 (n : ℕ) :
    Nonempty (UnlabeledGraphs (2 * n) (fun G => G.IsMetamourRegular 1) ≃ MarkedPartitions n) :=
  ⟨(Equiv.ofBijective _ (toTypeMultisets_bijective n)).trans (typeMultisetsEquivMarked n)⟩

end SimpleGraph
