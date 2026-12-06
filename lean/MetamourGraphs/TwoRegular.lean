module

public import Mathlib.Tactic.Ring
public import MetamourGraphs.MaxOne
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.LinearCombination

/-!
# Infrastructure for 2-metamour-regular graphs

* Proposition 2.6 (in the form `Gᶜ = M ↔ ediam G ≤ 2` for connected `G`): `SimpleGraph.prop26`.
* Observation 3.12: `SimpleGraph.obs312`.
* Statement (a) of Theorem 3.13, `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`, is formalised as
  `SimpleGraph.IsComplTwoRegular G`: the complement of `G` is `2`-regular, i.e. a disjoint union of
  cycles `C_{n₁} ∪ ⋯ ∪ C_{nₜ}` (`SimpleGraph.IsComplTwoRegular.exists_cycle`). This is one of the
  equivalent statements of Proposition 2.13 (cf. Remark 3.14.2).
* Cycles `C_n` with `n ≥ 5` are `2`-metamour-regular: `SimpleGraph.cycleGraph_isMetamourRegular_two`.
* Decision procedures for concrete small graphs.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Decidability helpers for concrete graphs -/

/-- A graph on `Fin n` given by a list of edges. -/
def ofEdges (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := ((a.val, b.val) ∈ l ∨ (b.val, a.val) ∈ l) ∧ a ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (n : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (ofEdges n l).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Metamour-regularity of a finite graph with decidable adjacency, as a decidable statement. -/
theorem isMetamourRegular_iff_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} :
    G.IsMetamourRegular k ↔ ∀ v,
      (Finset.univ.filter fun w => v ≠ w ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w).card = k := by
  refine forall_congr' fun v => ?_
  rw [metamourDegree, ← Set.ncard_coe_finset]
  congr! 2
  ext w
  simp [isMetamour_iff]

/-- A graph on `Fin (n + 1)` in which every vertex `v ≠ 0` has a smaller neighbour is
connected. -/
theorem connected_of_forall_exists_adj_lt {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    (h : ∀ v : Fin (n + 1), v ≠ 0 → ∃ u, u < v ∧ H.Adj u v) : H.Connected := by
  have h0 : ∀ k, ∀ v : Fin (n + 1), v.val = k → H.Reachable 0 v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases h' : v = 0
      · subst h'; exact Reachable.refl _
      · obtain ⟨u, hu, huv⟩ := h v h'
        exact (ih u.val (hv ▸ Fin.lt_def.mp hu) u rfl).trans huv.reachable
  exact ⟨fun u v => (h0 _ u rfl).symm.trans (h0 _ v rfl)⟩

/-- A graph with a non-adjacent pair of distinct vertices without common neighbour is not
equal to the complement of its metamour graph. -/
theorem compl_ne_metamourGraph_of {v w : V} (hne : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hnc : ¬ ∃ u, G.Adj v u ∧ G.Adj u w) : Gᶜ ≠ G.metamourGraph := by
  intro h
  have : G.metamourGraph.Adj v w := by
    rw [← h, compl_adj]
    exact ⟨hne, hnadj⟩
  exact hnc (isMetamour_iff.mp this).2.2

/-- Isomorphisms preserve the property `Gᶜ = M`. -/
theorem Iso.compl_eq_metamourGraph_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    Hᶜ = H.metamourGraph ↔ Gᶜ = G.metamourGraph := by
  constructor
  · intro h
    ext v w
    have := congrArg (fun K => K.Adj (e v) (e w)) h
    simp only [compl_adj, metamourGraph_adj, e.injective.ne_iff, e.map_adj_iff,
      e.isMetamour_iff] at this
    simpa [compl_adj] using this
  · intro h
    ext v w
    have := congrArg (fun K => K.Adj (e.symm v) (e.symm w)) h
    simp only [compl_adj, metamourGraph_adj, e.symm.injective.ne_iff, e.symm.map_adj_iff,
      e.symm.isMetamour_iff] at this
    simpa [compl_adj] using this

/-- Five pairwise distinct vertices force at least five vertices. -/
theorem five_le_card_of_ne [Fintype V] {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : 5 ≤ Fintype.card V := by
  have hinj : Function.Injective ![a, b, c, d, e] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  simpa using Fintype.card_le_of_injective _ hinj

/-! ### Proposition 2.6 -/

theorem isMetamour_iff_edist {v w : V} : G.IsMetamour v w ↔ G.edist v w = 2 := by
  unfold IsMetamour
  rw [dist, ENat.toNat_eq_iff two_ne_zero]
  rfl

/-- **Proposition 2.6.** Let `G` be connected. Then the metamour graph of `G` equals the
complement of `G` if and only if `G` has diameter at most `2` (i.e. diameter `2` or `G = K_n`). -/
theorem prop26 : Gᶜ = G.metamourGraph ↔ G.ediam ≤ 2 := by
  rw [ediam_le_iff]
  constructor
  · intro h u v
    by_cases huv : u = v
    · subst huv; simp
    by_cases hadj : G.Adj u v
    · rw [(edist_eq_one_iff_adj).mpr hadj]; norm_num
    · have : G.metamourGraph.Adj u v := by rw [← h, compl_adj]; exact ⟨huv, hadj⟩
      rw [← isMetamour_iff_edist.mp this]
  · intro h
    ext u v
    rw [compl_adj, metamourGraph_adj]
    constructor
    · rintro ⟨hne, hnadj⟩
      rw [isMetamour_iff_edist]
      have h2 := h u v
      have h0 : G.edist u v ≠ 0 := fun h' => hne (edist_eq_zero_iff.mp h')
      have h1 : G.edist u v ≠ 1 := fun h' => hnadj (edist_eq_one_iff_adj.mp h')
      have htop : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h2
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk] at h0 h1 h2 ⊢
      have : k ≤ 2 := by exact_mod_cast h2
      have : k ≠ 0 := fun h' => h0 (by simp [h'])
      have : k ≠ 1 := fun h' => h1 (by simp [h'])
      have : k = 2 := by omega
      simp [this]
    · intro h'
      exact ⟨h'.ne, h'.not_adj⟩

/-! ### Statement (a) of Theorem 3.13: complements of disjoint unions of cycles -/

/-- `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`, formalised as: the complement of `G` is `2`-regular. -/
def IsComplTwoRegular (G : SimpleGraph V) : Prop :=
  ∀ v, (Gᶜ.neighborSet v).ncard = 2

/-- If the complement of `G` is `2`-regular, then each of its connected components is (the vertex
set of) a cycle; that is, `Gᶜ = C_{n₁} ∪ ⋯ ∪ C_{nₜ}` and `G = C̄_{n₁} ∇ ⋯ ∇ C̄_{nₜ}`. -/
theorem IsComplTwoRegular.exists_cycle [Finite V] (h : G.IsComplTwoRegular)
    (c : Gᶜ.ConnectedComponent) :
    ∃ v ∈ c.supp, ∃ p : Gᶜ.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = c.supp := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  have hcyc : Gᶜ.IsCycles := fun w _ => h w
  have hn : (Gᶜ.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h v]; norm_num)
  exact ⟨v, rfl, hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp rfl hn⟩

theorem exists_eq_pair_of_mem {s : Set V} (h : s.ncard = 2) {w : V} (hw : w ∈ s) :
    ∃ a, s = {w, a} := by
  obtain ⟨x, y, -, rfl⟩ := Set.ncard_eq_two.mp h
  rcases hw with rfl | rfl
  · exact ⟨y, rfl⟩
  · exact ⟨x, Set.pair_comm _ _⟩

/-- Generic case of Theorem 3.13, one direction: if `n ≥ 5` and `Gᶜ` is `2`-regular, then
`Gᶜ` is the metamour graph of `G`. -/
theorem IsComplTwoRegular.compl_eq_metamourGraph [Fintype V] (h5 : 5 ≤ Fintype.card V)
    (h : G.IsComplTwoRegular) : Gᶜ = G.metamourGraph := by
  classical
  ext v w
  rw [metamourGraph_adj]
  constructor
  · intro hvw
    obtain ⟨hne, hnadj⟩ := (compl_adj G v w).mp hvw
    obtain ⟨a, ha⟩ := exists_eq_pair_of_mem (h v) (show w ∈ Gᶜ.neighborSet v from hvw)
    obtain ⟨b, hb⟩ := exists_eq_pair_of_mem (h w) (show v ∈ Gᶜ.neighborSet w from hvw.symm)
    -- A vertex outside `{v, w, a, b}` is a common neighbour of `v` and `w`.
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({v, w, a, b} : Finset V)) (t := Finset.univ)
      (by rw [Finset.card_univ]; exact Finset.card_le_four.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨hzv, hzw, hza, hzb⟩ := hz
    have hvz : G.Adj v z := by
      by_contra hc
      have : z ∈ Gᶜ.neighborSet v := (compl_adj G v z).mpr ⟨Ne.symm hzv, hc⟩
      rw [ha] at this
      rcases this with h' | h' <;> simp_all
    have hwz : G.Adj w z := by
      by_contra hc
      have : z ∈ Gᶜ.neighborSet w := (compl_adj G w z).mpr ⟨Ne.symm hzw, hc⟩
      rw [hb] at this
      rcases this with h' | h' <;> simp_all
    exact isMetamour_iff.mpr ⟨hne, hnadj, z, hvz, hwz.symm⟩
  · intro hm
    exact (compl_adj G v w).mpr ⟨hm.ne, hm.not_adj⟩

theorem IsComplTwoRegular.isMetamourRegular_two [Fintype V] (h5 : 5 ≤ Fintype.card V)
    (h : G.IsComplTwoRegular) : G.IsMetamourRegular 2 := by
  intro v
  rw [metamourDegree_eq_ncard_neighborSet, ← h.compl_eq_metamourGraph h5]
  exact h v

/-- Generic case of Theorem 3.13, other direction: a `2`-metamour-regular graph with `Gᶜ = M`
satisfies (a). -/
theorem isComplTwoRegular_of_compl_eq [Finite V] (h₂ : G.IsMetamourRegular 2)
    (hc : Gᶜ = G.metamourGraph) : G.IsComplTwoRegular := by
  intro v
  rw [hc]
  exact h₂ v

/-- A `2`-metamour-regular graph with `Gᶜ = M` has at least five vertices. -/
theorem five_le_card_of_compl_eq [Fintype V] [Nonempty V] (h₂ : G.IsMetamourRegular 2)
    (hc : Gᶜ = G.metamourGraph) : 5 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, y, -, hw⟩ := Set.ncard_eq_two.mp (h₂ v)
  have hvw : G.IsMetamour v w := by
    have : w ∈ {x | G.IsMetamour v x} := by rw [hw]; simp
    exact this
  obtain ⟨hne, -, u, hvu, huw⟩ := isMetamour_iff.mp hvw
  have hu := isComplTwoRegular_of_compl_eq h₂ hc u
  obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp hu
  have ha : Gᶜ.Adj u a := by rw [← mem_neighborSet, hN]; simp
  have hb : Gᶜ.Adj u b := by rw [← mem_neighborSet, hN]; simp
  rw [compl_adj] at ha hb
  exact five_le_card_of_ne hne (G.ne_of_adj hvu) (fun h => ha.2 (by subst h; exact hvu.symm))
    (fun h => hb.2 (by subst h; exact hvu.symm)) (G.ne_of_adj huw).symm
    (fun h => ha.2 (by subst h; exact huw)) (fun h => hb.2 (by subst h; exact huw)) ha.1 hb.1 hab

/-! ### Observation 3.12 -/

/-- **Observation 3.12.** A graph is `2`-metamour-regular if and only if its metamour graph is
`2`-regular; in this case every connected component of the metamour graph is a cycle. -/
theorem obs312 [Finite V] :
    (G.IsMetamourRegular 2 ↔ ∀ v, (G.metamourGraph.neighborSet v).ncard = 2) ∧
    (G.IsMetamourRegular 2 → ∀ c : G.metamourGraph.ConnectedComponent,
      ∃ v ∈ c.supp, ∃ p : G.metamourGraph.Walk v v, p.IsCycle ∧ p.toSubgraph.verts = c.supp) := by
  refine ⟨Iff.rfl, fun h c => ?_⟩
  obtain ⟨v, rfl⟩ := c.exists_rep
  have hcyc : G.metamourGraph.IsCycles := fun w _ => h w
  have hn : (G.metamourGraph.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [← metamourDegree_eq_ncard_neighborSet, h v]; norm_num)
  exact ⟨v, rfl, hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp rfl hn⟩

/-! ### Cycle graphs -/

section Cycle

open scoped Fin.CommRing

variable {n : ℕ}

/-- `(k : Fin N) ≠ 0` for numerals `0 < k < N`. -/
theorem fin_ofNat_ne_zero {N : ℕ} [NeZero N] (k : ℕ) (hk0 : k ≠ 0) (hk : k < N) :
    Fin.ofNat N k ≠ 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_ofNat, Nat.mod_eq_of_lt hk]
  exact hk0

theorem cycleGraph_adj_iff {v w : Fin (n + 2)} :
    (cycleGraph (n + 2)).Adj v w ↔ w = v - 1 ∨ w = v + 1 := by
  rw [← mem_neighborSet, cycleGraph_neighborSet]
  simp

/-- In `C_n` with `n ≥ 5`, the metamours of `v` are `v ± 2`. -/
theorem cycleGraph_isMetamour_iff {v w : Fin (n + 5)} :
    (cycleGraph (n + 5)).IsMetamour v w ↔ w = v + 2 ∨ w = v - 2 := by
  have h1 : (1 : Fin (n + 5)) ≠ 0 := fin_ofNat_ne_zero 1 (by decide) (by omega)
  have h2 : (2 : Fin (n + 5)) ≠ 0 := fin_ofNat_ne_zero 2 (by decide) (by omega)
  have h3 : (3 : Fin (n + 5)) ≠ 0 := fin_ofNat_ne_zero 3 (by decide) (by omega)
  rw [isMetamour_iff]
  simp only [cycleGraph_adj_iff]
  constructor
  · rintro ⟨hne, -, u, hu, hw⟩
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · right; ring
    · exact absurd (by ring) hne
    · exact absurd (by ring) hne
    · left; ring
  · rintro (rfl | rfl)
    · refine ⟨fun h => h2 ?_, ?_, v + 1, Or.inr rfl, Or.inr (by ring)⟩
      · linear_combination -h
      · rintro (h | h)
        · exact h3 (by linear_combination h)
        · exact h1 (by linear_combination h)
    · refine ⟨fun h => h2 ?_, ?_, v - 1, Or.inl rfl, Or.inl (by ring)⟩
      · linear_combination h
      · rintro (h | h)
        · exact h1 (by linear_combination -h)
        · exact h3 (by linear_combination -h)

/-- Cycles `C_n` with `n ≥ 5` are `2`-metamour-regular. -/
theorem cycleGraph_isMetamourRegular_two : (cycleGraph (n + 5)).IsMetamourRegular 2 := by
  intro v
  have h4 : (4 : Fin (n + 5)) ≠ 0 := fin_ofNat_ne_zero 4 (by decide) (by omega)
  have : {w | (cycleGraph (n + 5)).IsMetamour v w} = {v + 2, v - 2} := by
    ext w
    simp [cycleGraph_isMetamour_iff]
  rw [metamourDegree, this, Set.ncard_pair]
  intro h
  exact h4 (by linear_combination h)

/-- For `n ≥ 6`, the metamour graph of `C_n` is not its complement (`C_n` has diameter `≥ 3`). -/
theorem cycleGraph_compl_ne_metamourGraph :
    (cycleGraph (n + 6))ᶜ ≠ (cycleGraph (n + 6)).metamourGraph := by
  have h1 : (1 : Fin (n + 6)) ≠ 0 := fin_ofNat_ne_zero 1 (by decide) (by omega)
  have h2 : (2 : Fin (n + 6)) ≠ 0 := fin_ofNat_ne_zero 2 (by decide) (by omega)
  have h3 : (3 : Fin (n + 6)) ≠ 0 := fin_ofNat_ne_zero 3 (by decide) (by omega)
  have h4 : (4 : Fin (n + 6)) ≠ 0 := fin_ofNat_ne_zero 4 (by decide) (by omega)
  have h5 : (5 : Fin (n + 6)) ≠ 0 := fin_ofNat_ne_zero 5 (by decide) (by omega)
  intro h
  have hadj : (cycleGraph (n + 6))ᶜ.Adj 0 3 := by
    rw [compl_adj]
    refine ⟨fun h' => h3 h'.symm, ?_⟩
    simp only [cycleGraph_adj_iff]
    rintro (h' | h')
    · exact h4 (by linear_combination h')
    · exact h2 (by linear_combination h')
  rw [h, metamourGraph_adj] at hadj
  rcases (cycleGraph_isMetamour_iff (n := n + 1)).mp hadj with h' | h'
  · exact h1 (by linear_combination h')
  · exact h5 (by linear_combination h')

end Cycle

end SimpleGraph
