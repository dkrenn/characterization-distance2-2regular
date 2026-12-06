module

public import MetamourGraphs.Counting

/-!
# Corollary 3.18: counting 2-metamour-regular graphs

`m₌₂(n)` is the number of unlabeled connected `2`-metamour-regular graphs with `n` vertices. By
Theorem 3.13 these are the generic graphs `C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}` (`n ≥ 5`), whose isomorphism
classes correspond to the partitions of `n` with parts `≥ 3` (the cycle lengths of the
complement), the cycle `C_n` (`n ≥ 6`, not generic), and the 17 exceptional graphs.

* `corollary318`: `m₌₂(n) = p₃(n) + 1` for `n ≥ 9`;
* `corollary318_table`: the values for `n = 1, …, 20`;
* `numConnectedTwoMetamourRegular_eq`: the general formula for all `n`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### `2`-regular graphs and partitions -/

/-- The components of a `2`-regular graph have at least three vertices. -/
theorem three_le_of_mem_compSizes_of_regular_two [Finite V]
    (hG : ∀ v, (G.neighborSet v).ncard = 2) {m : ℕ} (hm : m ∈ compSizes G) : 3 ≤ m := by
  have : Finite G.ConnectedComponent := G.finite_connectedComponent
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold compSizes at hm
  obtain ⟨C, -, rfl⟩ := Multiset.mem_map.mp hm
  obtain ⟨v, hv⟩ := C.exists_rep
  let a : {w // G.connectedComponentMk w = C} := ⟨v, hv⟩
  have h2 := (G.isFibred_connectedComponentMk.fibre_ncard_neighborSet a).trans (hG v)
  obtain ⟨b, c, hbc, hs⟩ := Set.ncard_eq_two.mp h2
  have hb : (G.fibre G.connectedComponentMk C).Adj a b := by
    change b ∈ (G.fibre G.connectedComponentMk C).neighborSet a
    rw [hs]; simp
  have hc : (G.fibre G.connectedComponentMk C).Adj a c := by
    change c ∈ (G.fibre G.connectedComponentMk C).neighborSet a
    rw [hs]; simp
  let _ : Fintype {w // G.connectedComponentMk w = C} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact three_le_card_of_ne ((G.fibre G.connectedComponentMk C).ne_of_adj hb)
    ((G.fibre G.connectedComponentMk C).ne_of_adj hc) hbc

/-- The complement of a `2`-regular graph with at least `5` vertices is connected. -/
theorem connected_compl_of_regular_two [Fintype V] (h5 : 5 ≤ Fintype.card V)
    (hG : ∀ v, (G.neighborSet v).ncard = 2) : Gᶜ.Connected := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  by_cases hadj : Gᶜ.Adj u v
  · exact hadj.reachable
  have hG' : G.Adj u v := by
    rw [compl_adj] at hadj
    by_contra h
    exact hadj ⟨huv, h⟩
  obtain ⟨a, ha⟩ := exists_eq_pair_of_mem (hG u) (w := v) hG'
  obtain ⟨b, hb⟩ := exists_eq_pair_of_mem (hG v) (w := u) hG'.symm
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({u, v, a, b} : Finset V)) (t := Finset.univ) (by
      refine (Finset.card_le_four).trans_lt ?_
      rw [Finset.card_univ]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwu, hwv, hwa, hwb⟩ := hw
  have h₁ : Gᶜ.Adj u w := by
    refine ⟨Ne.symm hwu, fun h => ?_⟩
    have : w ∈ G.neighborSet u := h
    rw [ha] at this
    rcases this with h' | h'
    · exact hwv h'
    · exact hwa h'
  have h₂ : Gᶜ.Adj w v := by
    refine ⟨hwv, fun h => ?_⟩
    have : w ∈ G.neighborSet v := h.symm
    rw [hb] at this
    rcases this with h' | h'
    · exact hwu h'
    · exact hwb h'
  exact h₁.reachable.trans h₂.reachable

/-- Every partition of `n` with parts `≥ 3` is the multiset of cycle lengths of a `2`-regular
graph on `Fin n`. -/
theorem exists_regular_two_of_partition {n : ℕ} (P : n.Partition) (hP : ∀ i ∈ P.parts, 3 ≤ i) :
    ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard = 2) ∧ compSizes H = P.parts := by
  let L := P.parts.toList
  have hL : ∀ m ∈ L, 3 ≤ m := fun m hm => hP m (Multiset.mem_toList.mp hm)
  let H₀ := ΓS cycleGraph L
  have hcard : Fintype.card (VS L) = n := by
    rw [← Nat.card_eq_fintype_card, card_VS, Multiset.sum_toList, P.parts_sum]
  obtain ⟨H, ⟨iso⟩⟩ : ∃ H : SimpleGraph (Fin n), Nonempty (H₀ ≃g H) :=
    ⟨_, ⟨Iso.map (Fintype.equivFinOfCardEq hcard) H₀⟩⟩
  refine ⟨H, fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := iso.surjective v
    rw [Iso.ncard_neighborSet]
    refine ΓS_ncard_neighborSet cycleGraph (· = 2) L (fun m hm v => ?_) w
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by have := hL m hm; omega⟩
    exact cycleGraph_ncard_neighborSet v
  · rw [← compSizes_eq_of_iso iso, compSizes_ΓS cycleGraph (fun m hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact connected_cycleGraph_add_one) L (fun m hm => by have := hL m hm; omega)]
    exact Multiset.coe_toList _

/-! ### The count -/

/-- `m₌₂(n)`: the number of unlabeled connected `2`-metamour-regular graphs with `n` vertices. -/
noncomputable def numConnectedTwoMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ G.IsMetamourRegular 2)

/-- `p₃(n)`: the number of partitions of `n` with all parts at least `3`. -/
noncomputable abbrev p3 (n : ℕ) : ℕ := Nat.pGe 3 n

section Count

variable {n : ℕ}

/-- Genericity (`Gᶜ = M`) of an unlabeled graph. -/
def IsGenericClass : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) → Prop :=
  UnlabeledGraphs.liftProp (fun G => Gᶜ = G.metamourGraph) fun _ _ ⟨e⟩ =>
    (e.compl_eq_metamourGraph_iff).symm

/-- The generic classes correspond to the partitions of `n` with parts `≥ 3`. -/
theorem card_generic (h5 : 5 ≤ n) :
    Nat.card {x : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      IsGenericClass x} = p3 n := by
  have h5' : 5 ≤ Fintype.card (Fin n) := by simpa using h5
  -- For each partition, choose a `2`-regular graph `H_P`; its complement is generic.
  choose H hH using fun P : {P : n.Partition // ∀ i ∈ P.parts, 3 ≤ i} =>
    exists_regular_two_of_partition P.1 P.2
  have hct : ∀ P, (H P)ᶜ.IsComplTwoRegular := fun P v => by rw [compl_compl]; exact (hH P).1 v
  let g : {P : n.Partition // ∀ i ∈ P.parts, 3 ≤ i} →
      {x : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) // IsGenericClass x} :=
    fun P => ⟨UnlabeledGraphs.mk (H P)ᶜ ⟨connected_compl_of_regular_two h5' (hH P).1,
      (hct P).isMetamourRegular_two h5'⟩, (hct P).compl_eq_metamourGraph h5'⟩
  have hg : Function.Bijective g := by
    constructor
    · intro P Q hPQ
      have := congrArg Subtype.val hPQ
      obtain ⟨e⟩ := UnlabeledGraphs.mk_eq_mk.mp this
      have e' : H P ≃g H Q := by simpa using e.complIso
      apply Subtype.ext
      apply Nat.Partition.ext
      rw [← (hH P).2, ← (hH Q).2]
      exact compSizes_eq_of_iso e'
    · rintro ⟨x, hx⟩
      induction x using UnlabeledGraphs.ind with
      | h G hG =>
        have hx' : Gᶜ = G.metamourGraph := hx
        have hreg : ∀ v, (Gᶜ.neighborSet v).ncard = 2 := by
          rw [hx']; exact obs28.mp hG.2
        let P : n.Partition := ⟨compSizes Gᶜ, pos_of_mem_compSizes, by
          rw [sum_compSizes, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
        have hP : ∀ i ∈ P.parts, 3 ≤ i := fun i hi =>
          three_le_of_mem_compSizes_of_regular_two hreg hi
        refine ⟨⟨P, hP⟩, Subtype.ext (UnlabeledGraphs.mk_eq_mk.mpr ?_)⟩
        obtain ⟨e⟩ := nonempty_iso_of_compSizes_eq_of_regular_two (hH ⟨P, hP⟩).1 hreg
          (hH ⟨P, hP⟩).2
        exact ⟨by simpa using e.complIso⟩
  rw [← Nat.card_eq_of_bijective g hg]
  rfl

/-- The non-generic classes, given a list of representatives. -/
theorem card_nongeneric_of_list (R : List (SimpleGraph (Fin n)))
    (hR : ∀ H ∈ R, (H.Connected ∧ H.IsMetamourRegular 2) ∧ Hᶜ ≠ H.metamourGraph)
    (hpair : R.Pairwise fun G H => ¬ Nonempty (G ≃g H))
    (hcover : ∀ G : SimpleGraph (Fin n), G.Connected → G.IsMetamourRegular 2 →
      Gᶜ ≠ G.metamourGraph → ∃ H ∈ R, Nonempty (G ≃g H)) :
    Nat.card {x : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      ¬ IsGenericClass x} = R.length := by
  let f : Fin R.length →
      {x : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) // ¬ IsGenericClass x} :=
    fun i => ⟨UnlabeledGraphs.mk (R.get i) (hR _ (List.get_mem R i)).1,
      (hR _ (List.get_mem R i)).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have := congrArg Subtype.val hij
      have he := UnlabeledGraphs.mk_eq_mk.mp this
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact List.pairwise_iff_get.mp hpair i j h he
      · obtain ⟨e⟩ := he
        exact List.pairwise_iff_get.mp hpair j i h ⟨e.symm⟩
    · rintro ⟨x, hx⟩
      induction x using UnlabeledGraphs.ind with
      | h G hG =>
        obtain ⟨H, hHR, he⟩ := hcover G hG.1 hG.2 hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hHR
        exact ⟨i, Subtype.ext (UnlabeledGraphs.mk_eq_mk.mpr (he.map fun e => e.symm))⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A graph on `Fin n` cannot be isomorphic to a graph on `Fin m` with `m ≠ n`. -/
theorem not_isOneOf_of_ne {m : ℕ} (G : SimpleGraph (Fin n)) (L : List (SimpleGraph (Fin m)))
    (h : n ≠ m) : ¬ G.IsOneOf L := by
  rintro ⟨H, -, ⟨e⟩⟩
  exact h (by simpa using Fintype.card_congr e.toEquiv)

/-- Classification of the non-generic connected `2`-metamour-regular graphs on `Fin n`. -/
theorem nongeneric_cases (G : SimpleGraph (Fin n)) (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hc : Gᶜ ≠ G.metamourGraph) :
    Nonempty (G ≃g cycleGraph n) ∨ G.IsOneOf exceptional6 ∨ G.IsOneOf exceptional7 ∨
      G.IsOneOf exceptional8 := by
  obtain ⟨h5, h | h | h⟩ := (theorem313 hG).mp h₂
  · exact absurd (h.compl_eq_metamourGraph h5) hc
  · rw [Fintype.card_fin] at h
    exact Or.inl h
  · right; exact h

/-- The fingerprint with classical decidability, to state facts about lists of graphs. -/
noncomputable def fpc (G : SimpleGraph (Fin n)) : List ℕ × Bool :=
  @fingerprint n G (Classical.decRel _)

theorem fpc_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : fpc G = fingerprint G := by
  unfold fpc
  congr

theorem pairwise_of_nodup_fpc {R : List (SimpleGraph (Fin n))} (h : (R.map fpc).Nodup) :
    R.Pairwise fun G H => ¬ Nonempty (G ≃g H) :=
  List.Pairwise.of_map fpc (fun G H hne ⟨e⟩ => hne (by
    classical
    unfold fpc
    exact fingerprint_eq_of_iso e)) h

theorem cycleGraph_props (h6 : 6 ≤ n) :
    ((cycleGraph n).Connected ∧ (cycleGraph n).IsMetamourRegular 2) ∧
      (cycleGraph n)ᶜ ≠ (cycleGraph n).metamourGraph := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  exact ⟨⟨connected_cycleGraph_add_one, cycleGraph_isMetamourRegular_two (n := m + 1)⟩,
    cycleGraph_compl_ne_metamourGraph⟩

end Count

theorem card_nongeneric_of_nine_le {n : ℕ} (h9 : 9 ≤ n) :
    Nat.card {x : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      ¬ IsGenericClass x} = 1 := by
  rw [card_nongeneric_of_list [cycleGraph n]]
  · rfl
  · intro H hH
    rw [List.mem_singleton.mp hH]
    exact cycleGraph_props (by omega)
  · simp
  · intro G hG h₂ hc
    rcases nongeneric_cases G hG h₂ hc with h | h | h | h
    · exact ⟨_, List.mem_singleton_self _, h⟩
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))

theorem card_nongeneric_five :
    Nat.card {x : UnlabeledGraphs 5 (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      ¬ IsGenericClass x} = 0 := by
  rw [card_nongeneric_of_list []]
  · simp
  · simp
  · simp
  · intro G hG h₂ hc
    exfalso
    rcases nongeneric_cases G hG h₂ hc with h | h | h | h
    · obtain ⟨e⟩ := h
      exact hc (e.compl_eq_metamourGraph_iff.mp cycleGraph_five_compl_eq)
    · exact not_isOneOf_of_ne G _ (by omega) h
    · exact not_isOneOf_of_ne G _ (by omega) h
    · exact not_isOneOf_of_ne G _ (by omega) h

set_option maxHeartbeats 1000000 in
theorem card_nongeneric_six :
    Nat.card {x : UnlabeledGraphs 6 (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      ¬ IsGenericClass x} = 9 := by
  rw [card_nongeneric_of_list (cycleGraph 6 :: exceptional6)]
  · rfl
  · intro H hH
    rcases List.mem_cons.mp hH with rfl | hH
    · exact cycleGraph_props le_rfl
    · obtain ⟨a, b, c⟩ := exceptional6_props H hH
      exact ⟨⟨a, b⟩, c⟩
  · apply pairwise_of_nodup_fpc
    simp only [exceptional6, List.map_cons, List.map_nil, fpc_eq]
    decide
  · intro G hG h₂ hc
    rcases nongeneric_cases G hG h₂ hc with h | ⟨H, hH, he⟩ | h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact ⟨H, List.mem_cons_of_mem _ hH, he⟩
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))

set_option maxHeartbeats 1000000 in
theorem card_nongeneric_seven :
    Nat.card {x : UnlabeledGraphs 7 (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      ¬ IsGenericClass x} = 7 := by
  rw [card_nongeneric_of_list (cycleGraph 7 :: exceptional7)]
  · rfl
  · intro H hH
    rcases List.mem_cons.mp hH with rfl | hH
    · exact cycleGraph_props (by norm_num)
    · obtain ⟨a, b, c⟩ := exceptional7_props H hH
      exact ⟨⟨a, b⟩, c⟩
  · apply pairwise_of_nodup_fpc
    simp only [exceptional7, List.map_cons, List.map_nil, fpc_eq]
    decide
  · intro G hG h₂ hc
    rcases nongeneric_cases G hG h₂ hc with h | h | ⟨H, hH, he⟩ | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))
    · exact ⟨H, List.mem_cons_of_mem _ hH, he⟩
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))

set_option maxHeartbeats 1000000 in
theorem card_nongeneric_eight :
    Nat.card {x : UnlabeledGraphs 8 (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
      ¬ IsGenericClass x} = 4 := by
  rw [card_nongeneric_of_list (cycleGraph 8 :: exceptional8)]
  · rfl
  · intro H hH
    rcases List.mem_cons.mp hH with rfl | hH
    · exact cycleGraph_props (by norm_num)
    · obtain ⟨a, b, c⟩ := exceptional8_props H hH
      exact ⟨⟨a, b⟩, c⟩
  · apply pairwise_of_nodup_fpc
    simp only [exceptional8, List.map_cons, List.map_nil, fpc_eq]
    decide
  · intro G hG h₂ hc
    rcases nongeneric_cases G hG h₂ hc with h | h | h | ⟨H, hH, he⟩
    · exact ⟨_, List.mem_cons_self, h⟩
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))
    · exact absurd h (not_isOneOf_of_ne G _ (by omega))
    · exact ⟨H, List.mem_cons_of_mem _ hH, he⟩

/-- There are no connected `2`-metamour-regular graphs with fewer than `5` vertices. -/
theorem numConnectedTwoMetamourRegular_of_lt_five {n : ℕ} (hn : n < 5) :
    numConnectedTwoMetamourRegular n = 0 := by
  unfold numConnectedTwoMetamourRegular
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun x => ?_⟩
  induction x using UnlabeledGraphs.ind with
  | h G hG =>
    have := ((theorem313 hG.1).mp hG.2).1
    simp at this
    omega

theorem numConnectedTwoMetamourRegular_eq_add {n : ℕ} (h5 : 5 ≤ n) :
    numConnectedTwoMetamourRegular n = p3 n +
      Nat.card {x : UnlabeledGraphs n (fun G => G.Connected ∧ G.IsMetamourRegular 2) //
        ¬ IsGenericClass x} := by
  unfold numConnectedTwoMetamourRegular
  rw [card_eq_card_add_card IsGenericClass, card_generic h5]

/-- **Corollary 3.18.** For `n ≥ 9`, `m₌₂(n) = p₃(n) + 1`, where `p₃(n)` is the number of integer
partitions of `n` with parts at least `3`. -/
theorem corollary318 {n : ℕ} (h9 : 9 ≤ n) : numConnectedTwoMetamourRegular n = p3 n + 1 := by
  rw [numConnectedTwoMetamourRegular_eq_add (by omega), card_nongeneric_of_nine_le h9]

/-- The general formula: `m₌₂(n) = 0` for `n ≤ 4`, `m₌₂(5) = p₃(5)`, `m₌₂(6) = p₃(6) + 9`,
`m₌₂(7) = p₃(7) + 7`, `m₌₂(8) = p₃(8) + 4`, and `m₌₂(n) = p₃(n) + 1` for `n ≥ 9`. -/
theorem numConnectedTwoMetamourRegular_eq (n : ℕ) :
    numConnectedTwoMetamourRegular n =
      if n < 5 then 0 else if n = 5 then p3 5 else if n = 6 then p3 6 + 9
      else if n = 7 then p3 7 + 7 else if n = 8 then p3 8 + 4 else p3 n + 1 := by
  split_ifs with h1 h2 h3 h4 h5
  · exact numConnectedTwoMetamourRegular_of_lt_five h1
  · subst h2; rw [numConnectedTwoMetamourRegular_eq_add le_rfl, card_nongeneric_five, add_zero]
  · subst h3; rw [numConnectedTwoMetamourRegular_eq_add (by norm_num), card_nongeneric_six]
  · subst h4; rw [numConnectedTwoMetamourRegular_eq_add (by norm_num), card_nongeneric_seven]
  · subst h5; rw [numConnectedTwoMetamourRegular_eq_add (by norm_num), card_nongeneric_eight]
  · exact corollary318 (by omega)

/-- The values of `p₃(n)` for `n = 1, …, 20`. -/
theorem p3_table :
    (List.range' 1 20).map p3 = [0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 9, 10, 13, 17, 21, 25, 33, 39, 49] := by
  rw [List.map_congr_left (g := Nat.pGeAux 50 3) fun n hn => by
    rw [List.mem_range'_1] at hn
    exact Nat.pGe_eq_pGeAux 50 3 n (by norm_num) (by norm_num) (by omega)]
  decide

/-- **Corollary 3.18**, the table: `m₌₂(n)` for `n = 1, …, 20`. -/
theorem corollary318_table :
    (List.range' 1 20).map numConnectedTwoMetamourRegular =
      [0, 0, 0, 0, 1, 11, 9, 7, 5, 6, 7, 10, 11, 14, 18, 22, 26, 34, 40, 50] := by
  have hp := p3_table
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq] at hp ⊢
  simp only [numConnectedTwoMetamourRegular_eq]
  norm_num [hp]

end SimpleGraph
