module

public import MetamourGraphs.Corollary318

/-!
# Corollaries 3.3, 3.10, 3.11 and Remark 3.14

* Corollary 3.3: `corollary33` (`m₌₀(n) = 1`), and the remark after it, `numZeroMetamourRegular_eq`
  (the number of unlabeled, not necessarily connected `0`-metamour-regular graphs with `n`
  vertices is the partition number `p(n)`).
* Corollary 3.10: `corollary310`.
* Corollary 3.11: `corollary311` (`m≤₁(n) = ⌊n/2⌋ + 1` for `n ≥ 5`) and `corollary311_table`.
* Remark 3.14: `remark314_1`, …, `remark314_4` (item 5 is Corollary 3.17).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Corollary 3.3 -/

/-- `m₌₀(n)`: the number of unlabeled connected `0`-metamour-regular graphs with `n` vertices. -/
noncomputable def numConnectedZeroMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ G.IsMetamourRegular 0)

/-- **Corollary 3.3.** `m₌₀(n) = 1` for every `n ≥ 1` (graphs have at least one vertex). -/
theorem corollary33 {n : ℕ} (hn : 1 ≤ n) : numConnectedZeroMetamourRegular n = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold numConnectedZeroMetamourRegular
  rw [Nat.card_eq_one_iff_unique]
  have hcl : ∀ G : SimpleGraph (Fin n), G.Connected ∧ G.IsMetamourRegular 0 → G = ⊤ :=
    fun G hG => (isMetamourRegular_zero_iff_eq_top hG.1).mp hG.2
  refine ⟨⟨fun x y => ?_⟩, ⟨UnlabeledGraphs.mk ⊤ ⟨connected_top, isMetamourRegular_zero_top⟩⟩⟩
  induction x using UnlabeledGraphs.ind with
  | h G hG =>
    induction y using UnlabeledGraphs.ind with
    | h H hH =>
      exact UnlabeledGraphs.mk_eq_mk.mpr (by rw [hcl G hG, hcl H hH]; exact ⟨RelIso.refl _⟩)

/-! ### The remark after Corollary 3.3: not necessarily connected `0`-metamour-regular graphs -/

/-- In a disjoint union of complete graphs, two vertices with a common neighbour are adjacent or
equal. -/
theorem ΓS_top_adj_trans : ∀ (L : List ℕ) (u v w : VS L), (ΓS (fun _ => ⊤) L).Adj u v →
    (ΓS (fun _ => ⊤) L).Adj v w → u ≠ w → (ΓS (fun _ => ⊤) L).Adj u w
  | [] => fun u => isEmptyElim (α := Empty) u
  | m :: L => fun u v w h₁ h₂ hne => by
    change Fin m ⊕ VS L at u v w
    change ((⊤ : SimpleGraph (Fin m)) ⊕g ΓS (fun _ => ⊤) L).Adj u v at h₁
    change ((⊤ : SimpleGraph (Fin m)) ⊕g ΓS (fun _ => ⊤) L).Adj v w at h₂
    change ((⊤ : SimpleGraph (Fin m)) ⊕g ΓS (fun _ => ⊤) L).Adj u w
    rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;>
      simp only [sum_adj, top_adj, ne_eq] at h₁ h₂ ⊢
    · exact fun h => hne (congrArg Sum.inl h)
    · exact ΓS_top_adj_trans L u v w h₁ h₂ fun h => hne (congrArg Sum.inr h)

/-- A graph is `0`-metamour-regular if and only if adjacency is "transitive". -/
theorem isMetamourRegular_zero_iff_trans [Finite V] :
    G.IsMetamourRegular 0 ↔ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  constructor
  · intro h u v w h₁ h₂ hne
    by_contra hn
    have := metamourDegree_eq_zero_iff.mp (h u) w
    exact this (isMetamour_iff.mpr ⟨hne, hn, v, h₁, h₂⟩)
  · intro h u
    refine metamourDegree_eq_zero_iff.mpr fun w hw => ?_
    obtain ⟨hne, hn, v, h₁, h₂⟩ := isMetamour_iff.mp hw
    exact hn (h u v w h₁ h₂ hne)

/-- `m'₌₀(n)`: the number of unlabeled `0`-metamour-regular graphs with `n` vertices. -/
noncomputable def numZeroMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.IsMetamourRegular 0)

/-- **The remark after Corollary 3.3.** The number of unlabeled (not necessarily connected)
`0`-metamour-regular graphs with `n` vertices is the number `p(n)` of partitions of `n`: such a
graph is a disjoint union of complete graphs. -/
theorem numZeroMetamourRegular_eq (n : ℕ) :
    numZeroMetamourRegular n = Fintype.card n.Partition := by
  -- the components of a `0`-metamour-regular graph are complete
  have hcomp : ∀ {W : Type} [Finite W] {H : SimpleGraph W}, H.IsMetamourRegular 0 →
      ∀ C : H.ConnectedComponent, H.fibre H.connectedComponentMk C = ⊤ := by
    intro W _ H hH C
    refine (isMetamourRegular_zero_iff_eq_top (fibre_connectedComponentMk_connected C)).mp ?_
    intro a
    refine metamourDegree_eq_zero_iff.mpr fun b hb => ?_
    exact metamourDegree_eq_zero_iff.mp (hH a.1) b.1
      (H.isFibred_connectedComponentMk.fibre_isMetamour_iff.mp hb)
  have hiso : ∀ {G G' : SimpleGraph (Fin n)}, G.IsMetamourRegular 0 → G'.IsMetamourRegular 0 →
      compSizes G = compSizes G' → Nonempty (G ≃g G') := by
    intro G G' hG hG' h
    refine nonempty_iso_of_compSizes_eq h fun C C' hm => ?_
    obtain ⟨e⟩ := nonempty_equiv_of_card_eq hm
    refine ⟨⟨e, fun {a b} => ?_⟩⟩
    rw [hcomp hG, hcomp hG', top_adj, top_adj, e.injective.ne_iff]
  -- for each partition, a disjoint union of complete graphs
  have hex : ∀ P : n.Partition, ∃ H : SimpleGraph (Fin n), H.IsMetamourRegular 0 ∧
      compSizes H = P.parts := by
    intro P
    let L := P.parts.toList
    have hcard : Fintype.card (VS L) = n := by
      rw [← Nat.card_eq_fintype_card, card_VS, Multiset.sum_toList, P.parts_sum]
    obtain ⟨H, ⟨iso⟩⟩ : ∃ H : SimpleGraph (Fin n), Nonempty (ΓS (fun _ => ⊤) L ≃g H) :=
      ⟨_, ⟨Iso.map (Fintype.equivFinOfCardEq hcard) _⟩⟩
    refine ⟨H, ?_, ?_⟩
    · rw [iso.isMetamourRegular_iff, isMetamourRegular_zero_iff_trans]
      exact fun u v w => ΓS_top_adj_trans L u v w
    · rw [← compSizes_eq_of_iso iso, compSizes_ΓS _ (fun m hm => by
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        exact connected_top) L (fun m hm => P.parts_pos (Multiset.mem_toList.mp hm))]
      exact Multiset.coe_toList _
  choose H hH using hex
  unfold numZeroMetamourRegular
  rw [← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_eq_of_bijective (fun P => UnlabeledGraphs.mk (H P) (hH P).1) ⟨?_, ?_⟩
  · intro P Q hPQ
    obtain ⟨e⟩ := UnlabeledGraphs.mk_eq_mk.mp hPQ
    apply Nat.Partition.ext
    rw [← (hH P).2, ← (hH Q).2]
    exact compSizes_eq_of_iso e
  · intro x
    induction x using UnlabeledGraphs.ind with
    | h G hG =>
      let P : n.Partition := ⟨compSizes G, pos_of_mem_compSizes, by
        rw [sum_compSizes, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
      exact ⟨P, UnlabeledGraphs.mk_eq_mk.mpr (hiso (hH P).1 hG (hH P).2)⟩

/-! ### Corollary 3.10 -/

/-- For a connected graph with `n ≥ 3` vertices and at most one metamour per vertex that is not
`P₄`, the metamour graph equals the complement (`G = K_n − µ`). -/
theorem compl_eq_of_maxOne [Fintype V] (hG : G.Connected) (h3 : 3 ≤ Fintype.card V)
    (h : ∀ v, G.metamourDegree v ≤ 1) (hP : ¬ Nonempty (G ≃g pathGraph 4)) :
    Gᶜ = G.metamourGraph := by
  rcases (theorem39 hG).mp h with (⟨h2, -⟩ | hP') | ⟨-, μ, hμ, rfl⟩
  · omega
  · exact absurd hP' hP
  · ext u v
    rw [compl_adj, metamourGraph_adj, isMetamour_deleteEdges_top_iff μ h3 hμ, deleteEdges_top_adj]
    constructor
    · rintro ⟨hne, hn⟩
      by_contra h'
      exact hn ⟨hne, h'⟩
    · intro h'
      exact ⟨(top_adj u v).mp (μ.adj_sub h'), fun h'' => h''.2 h'⟩

/-- **Corollary 3.10.** A connected graph with `n ≥ 5` vertices has at most one metamour at every
vertex if and only if its complement equals its metamour graph and this graph has maximum degree
at most `1`. -/
theorem corollary310 [Fintype V] (hG : G.Connected) (h5 : 5 ≤ Fintype.card V) :
    (∀ v, G.metamourDegree v ≤ 1) ↔
      Gᶜ = G.metamourGraph ∧ ∀ v, (G.metamourGraph.neighborSet v).ncard ≤ 1 := by
  constructor
  · intro h
    refine ⟨compl_eq_of_maxOne hG (by omega) h fun ⟨e⟩ => ?_, fun v => ?_⟩
    · have := Fintype.card_congr e.toEquiv
      simp at this
      omega
    · rw [← metamourDegree_eq_ncard_neighborSet]
      exact h v
  · rintro ⟨-, h⟩ v
    rw [metamourDegree_eq_ncard_neighborSet]
    exact h v

/-! ### Corollary 3.11 -/

/-- Multisets of `1`s and `2`s. -/
theorem sum_eq_of_mem_one_two {s : Multiset ℕ} (h : ∀ a ∈ s, a = 1 ∨ a = 2) :
    s.sum = s.count 1 + 2 * s.count 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rcases h a (Multiset.mem_cons_self a s) with rfl | rfl <;>
      simp [ih] <;> omega

theorem eq_of_mem_one_two {s t : Multiset ℕ} (hs : ∀ a ∈ s, a = 1 ∨ a = 2)
    (ht : ∀ a ∈ t, a = 1 ∨ a = 2) (hsum : s.sum = t.sum) (h2 : s.count 2 = t.count 2) : s = t := by
  ext a
  rw [sum_eq_of_mem_one_two hs, sum_eq_of_mem_one_two ht, h2] at hsum
  by_cases ha1 : a = 1
  · subst ha1; omega
  by_cases ha2 : a = 2
  · subst ha2; exact h2
  rw [Multiset.count_eq_zero_of_notMem (fun h => by rcases hs a h with h | h <;> contradiction),
    Multiset.count_eq_zero_of_notMem (fun h => by rcases ht a h with h | h <;> contradiction)]

/-- The complement of a graph of maximum degree `≤ 1` with `n ≥ 3` vertices is connected. -/
theorem connected_compl_of_ncard_le_one [Fintype V] (h3 : 3 ≤ Fintype.card V)
    (hH : ∀ v, (G.neighborSet v).ncard ≤ 1) : Gᶜ.Connected := by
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
  obtain ⟨w, hwu, hwv⟩ := exists_ne_ne_of_three_le h3 u v
  have huniq : ∀ {a b c}, G.Adj a b → G.Adj a c → b = c := fun hab hac =>
    (Set.ncard_le_one_iff).mp (hH _) hab hac
  have h₁ : Gᶜ.Adj u w := ⟨hwu.symm, fun h => hwv (huniq h hG')⟩
  have h₂ : Gᶜ.Adj w v := ⟨hwv, fun h => hwu (huniq h.symm hG'.symm)⟩
  exact h₁.reachable.trans h₂.reachable

/-- `m≤₁(n)`: the number of unlabeled connected graphs with `n` vertices in which every vertex has
at most one metamour. -/
noncomputable def numConnectedMaxOne (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.Connected ∧ ∀ v, G.metamourDegree v ≤ 1)

section MaxOne

variable {n : ℕ}

/-- Being `P₄`, for unlabeled graphs. -/
def IsP4Class : UnlabeledGraphs n (fun G => G.Connected ∧ ∀ v, G.metamourDegree v ≤ 1) → Prop :=
  UnlabeledGraphs.liftProp (fun G => Nonempty (G ≃g pathGraph 4)) fun _ _ ⟨e⟩ =>
    ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

theorem card_P4Class : Nat.card {x : UnlabeledGraphs n
    (fun G => G.Connected ∧ ∀ v, G.metamourDegree v ≤ 1) // IsP4Class x} =
      if n = 4 then 1 else 0 := by
  split_ifs with h4
  · subst h4
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩,
      ⟨⟨UnlabeledGraphs.mk (pathGraph 4) ⟨connected_pathGraph_add_one 3, fun v => by
        rw [prop71 v]⟩, ⟨RelIso.refl _⟩⟩⟩⟩
    induction x using UnlabeledGraphs.ind with
    | h G hG =>
      induction y using UnlabeledGraphs.ind with
      | h H hH =>
        obtain ⟨e⟩ := (hx : Nonempty (G ≃g pathGraph 4))
        obtain ⟨f⟩ := (hy : Nonempty (H ≃g pathGraph 4))
        exact UnlabeledGraphs.mk_eq_mk.mpr ⟨e.trans f.symm⟩
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    induction x using UnlabeledGraphs.ind with
    | h G hG =>
      obtain ⟨e⟩ := (hx : Nonempty (G ≃g pathGraph 4))
      exact h4 (by simpa using Fintype.card_congr e.toEquiv)

/-- In `P̄₄` the vertex `0` has two neighbours. -/
theorem pathGraph_four_compl_ncard : ((pathGraph 4)ᶜ.neighborSet 0).ncard = 2 := by
  have : (pathGraph 4)ᶜ.neighborSet 0 = {2, 3} := by
    ext v
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert v
    decide
  rw [this, Set.ncard_pair (by decide)]

/-- For each `j ≤ n/2`, the graph `K_n` minus `j` disjoint edges. -/
theorem exists_matching_graph {j : ℕ} (hj : 2 * j ≤ n) :
    ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard ≤ 1) ∧
      compSizes H = ((List.replicate j 2 ++ List.replicate (n - 2 * j) 1 : List ℕ) : Multiset ℕ) := by
  let L : List ℕ := List.replicate j 2 ++ List.replicate (n - 2 * j) 1
  have hL : ∀ m ∈ L, m = 1 ∨ m = 2 := by
    intro m hm
    simp only [L, List.mem_append, List.mem_replicate] at hm
    omega
  have hcard : Fintype.card (VS L) = n := by
    rw [← Nat.card_eq_fintype_card, card_VS]
    simp only [L, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  obtain ⟨H, ⟨iso⟩⟩ : ∃ H : SimpleGraph (Fin n), Nonempty (ΓS (fun _ => ⊤) L ≃g H) :=
    ⟨_, ⟨Iso.map (Fintype.equivFinOfCardEq hcard) _⟩⟩
  refine ⟨H, fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := iso.surjective v
    rw [Iso.ncard_neighborSet]
    refine ΓS_ncard_neighborSet (fun _ => ⊤) (· ≤ 1) L (fun m hm v => ?_) w
    refine (Set.ncard_le_one_iff).mpr fun {a b} ha hb => ?_
    have ha' : a ≠ v := (top_adj v a).mp ha |>.symm
    have hb' : b ≠ v := (top_adj v b).mp hb |>.symm
    rcases hL m hm with rfl | rfl
    · exact Subsingleton.elim _ _
    · apply Fin.ext
      have := a.isLt; have := b.isLt; have := v.isLt
      have h1 : a.val ≠ v.val := fun h => ha' (Fin.ext h)
      have h2 : b.val ≠ v.val := fun h => hb' (Fin.ext h)
      omega
  · rw [← compSizes_eq_of_iso iso, compSizes_ΓS _ (fun m hm => by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact connected_top) L (fun m hm => by rcases hL m hm with h | h <;> omega)]

/-- **Corollary 3.11**, general form: for `n ≥ 3`, `m≤₁(n) = ⌊n/2⌋ + 1`, plus `1` for `n = 4`
(the graph `P₄`). -/
theorem numConnectedMaxOne_eq {n : ℕ} (h3 : 3 ≤ n) :
    numConnectedMaxOne n = n / 2 + 1 + if n = 4 then 1 else 0 := by
  have h3' : 3 ≤ Fintype.card (Fin n) := by simpa using h3
  unfold numConnectedMaxOne
  rw [card_eq_card_add_card IsP4Class, card_P4Class, add_comm]
  congr 1
  -- the classes other than `P₄` correspond to `j ∈ {0, …, ⌊n/2⌋}`
  choose H hH using fun j : Fin (n / 2 + 1) => exists_matching_graph (n := n) (j := j.1)
    (by have := j.isLt; omega)
  have hconn : ∀ j, (H j)ᶜ.Connected := fun j => connected_compl_of_ncard_le_one h3' (hH j).1
  have hmet : ∀ j v, (H j)ᶜ.metamourDegree v ≤ 1 := by
    intro j v
    rw [metamourDegree_eq_ncard_neighborSet]
    refine (Set.ncard_le_ncard fun w hw => ?_).trans ((hH j).1 v)
    have := metamourGraph_le_compl _ hw
    rwa [compl_compl] at this
  have hnP : ∀ j, ¬ Nonempty ((H j)ᶜ ≃g pathGraph 4) := by
    rintro j ⟨e⟩
    have e' : H j ≃g (pathGraph 4)ᶜ := by simpa using e.complIso
    have := (hH j).1 (e'.symm 0)
    rw [Iso.ncard_neighborSet e'.symm 0, pathGraph_four_compl_ncard] at this
    omega
  have hcount : ∀ j : Fin (n / 2 + 1), (compSizes (H j)).count 2 = j := by
    intro j
    rw [(hH j).2, Multiset.coe_count, List.count_append, List.count_replicate,
      List.count_replicate]
    simp
  let f : Fin (n / 2 + 1) → {x : UnlabeledGraphs n
      (fun G => G.Connected ∧ ∀ v, G.metamourDegree v ≤ 1) // ¬ IsP4Class x} :=
    fun j => ⟨UnlabeledGraphs.mk (H j)ᶜ ⟨hconn j, hmet j⟩, hnP j⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      obtain ⟨e⟩ := UnlabeledGraphs.mk_eq_mk.mp (congrArg Subtype.val hij)
      have e' : H i ≃g H j := by simpa using e.complIso
      apply Fin.ext
      rw [← hcount i, ← hcount j, compSizes_eq_of_iso e']
    · rintro ⟨x, hx⟩
      induction x using UnlabeledGraphs.ind with
      | h G hG =>
        have hx' : ¬ Nonempty (G ≃g pathGraph 4) := hx
        have hc := compl_eq_of_maxOne hG.1 h3' hG.2 hx'
        have hdeg : ∀ v, (Gᶜ.neighborSet v).ncard ≤ 1 := by
          intro v; rw [hc, ← metamourDegree_eq_ncard_neighborSet]; exact hG.2 v
        have h12 : ∀ a ∈ compSizes Gᶜ, a = 1 ∨ a = 2 := fun a ha => by
          have := pos_of_mem_compSizes ha
          have := le_two_of_mem_compSizes hdeg ha
          omega
        have hsum : (compSizes Gᶜ).sum = n := by
          rw [sum_compSizes, Nat.card_eq_fintype_card, Fintype.card_fin]
        have hj : (compSizes Gᶜ).count 2 < n / 2 + 1 := by
          have := sum_eq_of_mem_one_two h12
          omega
        let j : Fin (n / 2 + 1) := ⟨_, hj⟩
        refine ⟨j, Subtype.ext (UnlabeledGraphs.mk_eq_mk.mpr ?_)⟩
        have h12' : ∀ a ∈ compSizes (H j), a = 1 ∨ a = 2 := fun a ha => by
          have := pos_of_mem_compSizes ha
          have := le_two_of_mem_compSizes (hH j).1 ha
          omega
        have heq : compSizes (H j) = compSizes Gᶜ := by
          refine eq_of_mem_one_two h12' h12 ?_ (by rw [hcount])
          rw [sum_compSizes, sum_compSizes]
        obtain ⟨e⟩ := nonempty_iso_of_compSizes_eq_of_ncard_le_one (hH j).1 hdeg heq
        exact ⟨by simpa using e.complIso⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

end MaxOne

theorem numConnectedMaxOne_of_le_two {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    numConnectedMaxOne n = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, h1⟩⟩
  unfold numConnectedMaxOne
  rw [Nat.card_eq_one_iff_unique]
  have hcl : ∀ G : SimpleGraph (Fin n), G.Connected → (∀ v, G.metamourDegree v ≤ 1) → G = ⊤ := by
    intro G hG h
    rcases (theorem39 hG).mp h with (⟨-, h'⟩ | h') | ⟨h3, -⟩
    · exact h'
    · obtain ⟨e⟩ := h'
      have := Fintype.card_congr e.toEquiv; simp at this; omega
    · simp at h3; omega
  refine ⟨⟨fun x y => ?_⟩, ⟨UnlabeledGraphs.mk ⊤ ⟨connected_top, fun v => by
    rw [metamourDegree_eq_zero_iff.mpr fun w hw => hw.not_adj ((top_adj v w).mpr hw.ne)]
    exact zero_le_one⟩⟩⟩
  induction x using UnlabeledGraphs.ind with
  | h G hG =>
    induction y using UnlabeledGraphs.ind with
    | h H hH =>
      exact UnlabeledGraphs.mk_eq_mk.mpr (by
        rw [hcl G hG.1 hG.2, hcl H hH.1 hH.2]; exact ⟨RelIso.refl _⟩)

/-- **Corollary 3.11.** For `n ≥ 5`, `m≤₁(n) = ⌊n/2⌋ + 1`. -/
theorem corollary311 {n : ℕ} (h5 : 5 ≤ n) : numConnectedMaxOne n = n / 2 + 1 := by
  rw [numConnectedMaxOne_eq (by omega)]
  simp [show n ≠ 4 by omega]

/-- **Corollary 3.11**, the table: `m≤₁(n)` for `n = 1, …, 10`. -/
theorem corollary311_table :
    (List.range' 1 10).map numConnectedMaxOne = [1, 1, 2, 4, 3, 4, 4, 5, 5, 6] := by
  simp only [List.range', List.map_cons, List.map_nil]
  rw [numConnectedMaxOne_of_le_two le_rfl (by norm_num),
    numConnectedMaxOne_of_le_two (by norm_num) le_rfl]
  simp only [numConnectedMaxOne_eq (show 3 ≤ 3 by norm_num), numConnectedMaxOne_eq
    (show 3 ≤ 4 by norm_num), numConnectedMaxOne_eq (show 3 ≤ 5 by norm_num),
    numConnectedMaxOne_eq (show 3 ≤ 6 by norm_num), numConnectedMaxOne_eq (show 3 ≤ 7 by norm_num),
    numConnectedMaxOne_eq (show 3 ≤ 8 by norm_num), numConnectedMaxOne_eq (show 3 ≤ 9 by norm_num),
    numConnectedMaxOne_eq (show 3 ≤ 10 by norm_num)]
  decide

/-! ### Remark 3.14 -/

/-- **Remark 3.14(1).** The smallest connected `2`-metamour-regular graphs have `5` vertices, and
the only one with `5` vertices is `C₅`. -/
theorem remark314_1 :
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.Connected → H.IsMetamourRegular 2 →
      5 ≤ Fintype.card W) ∧
    (cycleGraph 5).Connected ∧ (cycleGraph 5).IsMetamourRegular 2 ∧
    ∀ G : SimpleGraph (Fin 5), G.Connected → G.IsMetamourRegular 2 →
      Nonempty (G ≃g cycleGraph 5) := by
  have hC : (cycleGraph 5).Connected ∧ (cycleGraph 5).IsMetamourRegular 2 :=
    ⟨connected_cycleGraph_add_one, cycleGraph_isMetamourRegular_two (n := 0)⟩
  refine ⟨fun W _ H hH h₂ => ((theorem313 hH).mp h₂).1, hC.1, hC.2, fun G hG h₂ => ?_⟩
  have h1 : numConnectedTwoMetamourRegular 5 = 1 := by
    rw [numConnectedTwoMetamourRegular_eq]
    simp only [lt_self_iff_false, ↓reduceIte]
    rw [p3, Nat.pGe_eq_pGeAux 20 3 5 (by norm_num) (by norm_num) (by norm_num)]
    decide
  unfold numConnectedTwoMetamourRegular at h1
  rw [Nat.card_eq_one_iff_unique] at h1
  have := h1.1.elim (UnlabeledGraphs.mk G ⟨hG, h₂⟩) (UnlabeledGraphs.mk (cycleGraph 5) hC)
  exact UnlabeledGraphs.mk_eq_mk.mp this

/-- **Remark 3.14(2).** For connected `2`-metamour-regular graphs, statement (a) of
Theorem 3.13 (`Gᶜ` is `2`-regular, i.e. `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`) is equivalent to `Gᶜ = M`
(and hence to every statement of Proposition 2.13). -/
theorem remark314_2 [Fintype V] (hG : G.Connected) (h₂ : G.IsMetamourRegular 2) :
    G.IsComplTwoRegular ↔ Gᶜ = G.metamourGraph :=
  ⟨fun h => h.compl_eq_metamourGraph ((theorem313 hG).mp h₂).1,
    isComplTwoRegular_of_compl_eq h₂⟩

/-- **Remark 3.14(3).** For `t = 1`, Theorem 3.13(a) says `G = C̄_n` (with `n ≥ 5`). -/
theorem remark314_3 [Fintype V] (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (h : G.IsComplTwoRegular) (h1 : Gᶜ.Connected) :
    5 ≤ Fintype.card V ∧ Nonempty (Gᶜ ≃g cycleGraph (Fintype.card V)) :=
  ⟨((theorem313 hG).mp h₂).1, nonempty_iso_cycleGraph_of_regular_two h1 h⟩

/-- **Remark 3.14(4).** In Theorem 3.13(a), the graphs `C_{nᵢ}` are the connected components of
the metamour graph: `Gᶜ = M`, i.e. `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`. -/
theorem remark314_4 [Fintype V] (h5 : 5 ≤ Fintype.card V) (h : G.IsComplTwoRegular) :
    Gᶜ = G.metamourGraph ∧
      G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ :=
  ⟨h.compl_eq_metamourGraph h5, isJoinOf_of_compl_eq (h.compl_eq_metamourGraph h5)⟩

end SimpleGraph
