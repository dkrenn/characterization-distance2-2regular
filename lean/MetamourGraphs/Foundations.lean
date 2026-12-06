module

public import MetamourGraphs.Theorem313
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Tactic.TFAE

/-!
# Section 2 (foundations), Proposition 3.19 and Corollary 3.21

* Definition 2.2: `SimpleGraph.SetAdj`, `SimpleGraph.SetCompletelyAdj`.
* Remark 2.3: `compl_cycleGraph_three`, `compl_cycleGraph_four`, `compl_cycleGraph_five`.
* Observation 2.8: `obs28`. Observation 2.9: `obs29`.
* Proposition 2.6 (in the paper's formulation): `prop26'`.
* Proposition 2.10: `prop210`.
* Definition 2.11: `SimpleGraph.join` (the join `G₁ ∇ G₂` on `V₁ ⊕ V₂`), and
  `SimpleGraph.IsJoinOf` (`G` is the join of the graphs `H[π⁻¹(i)]`, used for
  `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)`).
* Proposition 2.12: `prop212`. Proposition 2.13: `prop213`.
* Proposition 3.19: `prop319`, `prop319_regular`.
* Corollary 3.21: `corollary321`.
* The remark `K₃,…,₃ = C̄₃ ∇ ⋯ ∇ C̄₃` after Definition 2.11: `completeMultipartite_three_isJoinOf`.
-/

@[expose] public section

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-! ### Definition 2.2 -/

/-- `W₁` is adjacent to `W₂` in `G`: some vertex of `W₁` is adjacent to some vertex of `W₂`. -/
def SetAdj (G : SimpleGraph V) (W₁ W₂ : Set V) : Prop :=
  ∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, G.Adj v₁ v₂

/-- `W₁` is completely adjacent to `W₂` in `G`: every vertex of `W₁` is adjacent to every vertex
of `W₂`. -/
def SetCompletelyAdj (G : SimpleGraph V) (W₁ W₂ : Set V) : Prop :=
  ∀ v₁ ∈ W₁, ∀ v₂ ∈ W₂, G.Adj v₁ v₂

/-! ### Remark 2.3 -/

/-- `C̄₃` consists of three isolated vertices. -/
theorem compl_cycleGraph_three : (cycleGraph 3)ᶜ = ⊥ := by
  ext i j
  revert i j
  decide

/-- `C̄₄` consists of two disjoint edges. -/
theorem compl_cycleGraph_four :
    Nonempty ((cycleGraph 4)ᶜ ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  let f : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inl 0, .inr 0, .inl 1, .inr 1]
  let g : Fin 2 ⊕ Fin 2 → Fin 4 := fun x => match x with
    | .inl a => ![0, 2] a
    | .inr a => ![1, 3] a
  have hgf : ∀ i, g (f i) = i := by decide
  have hfg : ∀ x, f (g x) = x := by decide
  have hs : ∀ x y : Fin 2 ⊕ Fin 2,
      ((⊤ : SimpleGraph (Fin 2)) ⊕g ⊤).Adj x y ↔ (x.isLeft = y.isLeft ∧ x ≠ y) := by
    rintro (a | a) (b | b) <;> simp
  have key : ∀ i j, (f i).isLeft = (f j).isLeft ∧ f i ≠ f j ↔ (cycleGraph 4)ᶜ.Adj i j := by
    decide
  refine ⟨⟨⟨f, g, hgf, hfg⟩, fun {i j} => ?_⟩⟩
  change ((⊤ : SimpleGraph (Fin 2)) ⊕g ⊤).Adj (f i) (f j) ↔ (cycleGraph 4)ᶜ.Adj i j
  rw [hs]
  exact key i j

/-- `C̄₅ = C₅`. -/
theorem compl_cycleGraph_five : Nonempty ((cycleGraph 5)ᶜ ≃g cycleGraph 5) := by
  let f : Fin 5 → Fin 5 := fun i => 2 * i
  let g : Fin 5 → Fin 5 := fun i => 3 * i
  have hgf : ∀ i, g (f i) = i := by decide
  have hfg : ∀ i, f (g i) = i := by decide
  have key : ∀ i j, (cycleGraph 5).Adj (f i) (f j) ↔ (cycleGraph 5)ᶜ.Adj i j := by decide
  exact ⟨⟨⟨f, g, hgf, hfg⟩, fun {i j} => key i j⟩⟩

/-! ### Observations 2.8 and 2.9 -/

/-- **Observation 2.8.** `G` is `k`-metamour-regular if and only if its metamour graph is
`k`-regular. -/
theorem obs28 {k : ℕ} :
    G.IsMetamourRegular k ↔ ∀ v, (G.metamourGraph.neighborSet v).ncard = k := by
  simp only [IsMetamourRegular, metamourDegree_eq_ncard_neighborSet]

/-- **Observation 2.9.** If `k` is odd, then a `k`-metamour-regular graph has an even number of
vertices. -/
theorem obs29 [Fintype V] {k : ℕ} (hk : Odd k) (h : G.IsMetamourRegular k) :
    Even (Fintype.card V) := by
  classical
  have hsum := G.metamourGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, G.metamourGraph.degree v = k := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset, ← Set.ncard_eq_toFinset_card',
      ← obs28.mp h v]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have he : Even (Fintype.card V * k) := ⟨_, hsum.trans (two_mul _)⟩
  rcases Nat.even_mul.mp he with h' | h'
  · exact h'
  · exact absurd h' (Nat.not_even_iff_odd.mpr hk)

/-! ### Proposition 2.6 in the formulation of the paper -/

/-- `ediam ≤ 1` means that `G` is complete. -/
theorem ediam_le_one_iff : G.ediam ≤ 1 ↔ G = ⊤ := by
  constructor
  · intro h
    ext u v
    rw [top_adj]
    constructor
    · exact G.ne_of_adj
    · intro huv
      have h1 : G.edist u v ≤ 1 := (edist_le_ediam).trans h
      have h0 : G.edist u v ≠ 0 := fun h' => huv (edist_eq_zero_iff.mp h')
      have : G.edist u v = 1 := le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h0)
      exact edist_eq_one_iff_adj.mp this
  · rintro rfl
    refine ediam_le_iff.mpr fun u v => ?_
    by_cases huv : u = v
    · subst huv
      simp
    · exact (edist_eq_one_iff_adj.mpr ((top_adj u v).mpr huv)).le

/-- **Proposition 2.6** (formulation of the paper). The metamour graph of `G` equals `Gᶜ` if and
only if `G` has diameter `2` or `G = K_n`. -/
theorem prop26' : Gᶜ = G.metamourGraph ↔ G.ediam = 2 ∨ G = ⊤ := by
  rw [prop26, ← ediam_le_one_iff]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by simpa using h')
  · rintro (h | h)
    · exact h.le
    · exact h.trans (by norm_num)

/-! ### Proposition 2.10 -/

/-- **Proposition 2.10.** The metamour graph of `G` equals `Gᶜ` if and only if for every vertex
the sum of its degree and its metamour-degree is `n − 1`. -/
theorem prop210 [Fintype V] :
    Gᶜ = G.metamourGraph ↔
      ∀ v, (G.neighborSet v).ncard + G.metamourDegree v = Fintype.card V - 1 := by
  constructor
  · intro h v
    have := ncard_neighborSet_add_compl (G := G) v
    rw [metamourDegree_eq_ncard_neighborSet, ← h]
    omega
  · intro h
    ext v w
    have hsub : G.metamourGraph.neighborSet v ⊆ Gᶜ.neighborSet v := fun x hx =>
      metamourGraph_le_compl G hx
    have hcard : (Gᶜ.neighborSet v).ncard ≤ (G.metamourGraph.neighborSet v).ncard := by
      have := ncard_neighborSet_add_compl (G := G) v
      have := h v
      rw [metamourDegree_eq_ncard_neighborSet] at this
      omega
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard
    change w ∈ Gᶜ.neighborSet v ↔ w ∈ G.metamourGraph.neighborSet v
    rw [heq]

/-! ### Definition 2.11: joins -/

/-- **Definition 2.11.** The join `G₁ ∇ G₂` of two graphs, on the disjoint union of their vertex
sets: all edges of `G₁` and `G₂`, and all edges between `V(G₁)` and `V(G₂)`. -/
def join {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | .inl a, .inl b => G₁.Adj a b
    | .inr a, .inr b => G₂.Adj a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨fun x y h => match x, y, h with
    | .inl _, .inl _, h => G₁.adj_symm h
    | .inr _, .inr _, h => G₂.adj_symm h
    | .inl _, .inr _, _ => trivial
    | .inr _, .inl _, _ => trivial⟩
  loopless := ⟨fun x h => match x, h with
    | .inl a, h => G₁.loopless.irrefl a h
    | .inr a, h => G₂.loopless.irrefl a h⟩

/-- The join is the complement of the disjoint union of the complements. -/
theorem join_eq_compl_sum {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.join G₂ = (G₁ᶜ ⊕g G₂ᶜ)ᶜ := by
  ext x y
  rcases x with a | a <;> rcases y with b | b
  · change G₁.Adj a b ↔ _
    simp only [compl_adj, ne_eq, Sum.inl.injEq, sum_adj]
    have := fun h : G₁.Adj a b => G₁.ne_of_adj h
    tauto
  · exact ⟨fun _ => by simp, fun _ => trivial⟩
  · exact ⟨fun _ => by simp, fun _ => trivial⟩
  · change G₂.Adj a b ↔ _
    simp only [compl_adj, ne_eq, Sum.inr.injEq, sum_adj]
    have := fun h : G₂.Adj a b => G₂.ne_of_adj h
    tauto

/-- `G` is the join of the graphs `H[π⁻¹(i)]` (`i ∈ ι`): vertices in different fibres of `π`
are adjacent, vertices in the same fibre are adjacent if and only if they are adjacent in `H`.
With `π` the connected components of `M` and `H = M̄`, this is `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with
`{M₁, …, Mₜ} = C(M)`. -/
def IsJoinOf {ι : Type*} (G : SimpleGraph V) (π : V → ι) (H : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v ↔ π u ≠ π v ∨ (π u = π v ∧ H.Adj u v)

/-- The remark after Definition 2.11: `K₃,₃,…,₃ = C̄₃ ∇ C̄₃ ∇ ⋯ ∇ C̄₃` (the parts carry the graph
`C̄₃`, which has no edges). -/
theorem completeMultipartite_three_isJoinOf (ι : Type*) :
    (completeMultipartiteGraph fun _ : ι => Fin 3).IsJoinOf Sigma.fst
      ((cycleGraph 3)ᶜ.comap Sigma.snd) := by
  intro u v
  rw [compl_cycleGraph_three]
  simp [completeMultipartiteGraph]

/-- If `Gᶜ = M`, then `G` is the join of the complements of the components of `M`. -/
theorem isJoinOf_of_compl_eq (h : Gᶜ = G.metamourGraph) :
    G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ := by
  intro u v
  constructor
  · intro huv
    by_cases hc : G.metamourGraph.connectedComponentMk u = G.metamourGraph.connectedComponentMk v
    · refine Or.inr ⟨hc, G.ne_of_adj huv, fun hm => ?_⟩
      exact (metamourGraph_le_compl G hm).2 huv
    · exact Or.inl hc
  · rintro (hc | ⟨-, hne, hm⟩)
    · by_contra hn
      have hne : u ≠ v := by
        rintro rfl
        exact hc rfl
      have : G.metamourGraph.Adj u v := by rw [← h]; exact ⟨hne, hn⟩
      exact hc (ConnectedComponent.connectedComponentMk_eq_of_adj this)
    · by_contra hn
      exact hm (by rw [← h]; exact ⟨hne, hn⟩)

/-- Conversely, if `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`, then `Gᶜ = M`. -/
theorem compl_eq_of_isJoinOf
    (h : G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ) :
    Gᶜ = G.metamourGraph := by
  ext u v
  rw [compl_adj]
  constructor
  · rintro ⟨hne, hn⟩
    rw [h] at hn
    simp only [not_or, not_and, compl_adj, not_not] at hn
    exact hn.2 hn.1 hne
  · intro hm
    refine ⟨hm.ne, fun hadj => ?_⟩
    rcases (h u v).mp hadj with hc | ⟨-, -, hn⟩
    · exact hc (ConnectedComponent.connectedComponentMk_eq_of_adj hm)
    · exact hn hm

/-! ### Proposition 2.12 -/

/-- A graph that is a join (of two nonempty graphs) has its metamour graph equal to the
complement, and the metamour graph is disconnected. -/
theorem compl_eq_and_disconnected_of_iso_join {V₁ V₂ : Type*} [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G ≃g G₁.join G₂) :
    Gᶜ = G.metamourGraph ∧
      ∃ c₁ c₂ : G.metamourGraph.ConnectedComponent, c₁ ≠ c₂ := by
  let P : V → Prop := fun v => (e v).isLeft
  have hjoin : ∀ u v, P u → ¬ P v → G.Adj u v := by
    intro u v hu hv
    rw [← e.map_adj_iff]
    simp only [P, Bool.not_eq_true, Sum.isLeft_eq_false] at hu hv
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp hu
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp hv
    rw [ha, hb]
    trivial
  obtain ⟨x₁⟩ := ‹Nonempty V₁›
  obtain ⟨x₂⟩ := ‹Nonempty V₂›
  have ha : P (e.symm (.inl x₁)) := by simp [P]
  have hb : ¬ P (e.symm (.inr x₂)) := by simp [P]
  refine ⟨compl_eq_metamourGraph_of_join ha hb hjoin,
    G.metamourGraph.connectedComponentMk (e.symm (.inl x₁)),
    G.metamourGraph.connectedComponentMk (e.symm (.inr x₂)), fun hc => ?_⟩
  have hr := ConnectedComponent.exact hc
  have hP : ∀ u v, G.metamourGraph.Adj u v → (P u ↔ P v) := by
    intro u v hm
    by_contra hne
    by_cases hu : P u
    · exact hm.not_adj (hjoin u v hu fun hv => hne ⟨fun _ => hv, fun _ => hu⟩)
    · exact hm.not_adj (hjoin v u (by tauto) hu).symm
  have := Reachable.propagate (S := fun w => P w) (fun x y hxy hx => (hP x y hxy).mp hx) hr ha
  exact hb this

/-- **Proposition 2.12.** For a connected graph `G` with metamour graph `M`, the following are
equivalent:
* (a) `Gᶜ = M` and `M` has at least two connected components;
* (b) `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)` and `t ≥ 2`;
* (c) `G = G₁ ∇ G₂` for some graphs `G₁`, `G₂` (graphs have at least one vertex). -/
theorem prop212 (hG : G.Connected) :
    [Gᶜ = G.metamourGraph ∧ ∃ c₁ c₂ : G.metamourGraph.ConnectedComponent, c₁ ≠ c₂,
      G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ ∧
        ∃ c₁ c₂ : G.metamourGraph.ConnectedComponent, c₁ ≠ c₂,
      ∃ (V₁ V₂ : Type u) (_ : Nonempty V₁) (_ : Nonempty V₂) (G₁ : SimpleGraph V₁)
        (G₂ : SimpleGraph V₂), Nonempty (G ≃g G₁.join G₂)].TFAE := by
  have := hG.nonempty
  tfae_have 1 → 2 := fun ⟨h, ht⟩ => ⟨isJoinOf_of_compl_eq h, ht⟩
  tfae_have 2 → 3 := by
    rintro ⟨hj, c₁, c₂, hne⟩
    classical
    let π := G.metamourGraph.connectedComponentMk
    let P : V → Prop := fun v => π v = c₁
    obtain ⟨v₁, hv₁⟩ := c₁.exists_rep
    obtain ⟨v₂, hv₂⟩ := c₂.exists_rep
    refine ⟨{v // P v}, {v // ¬ P v}, ⟨⟨v₁, hv₁⟩⟩, ⟨⟨v₂, fun h => hne (hv₂.symm.trans h).symm⟩⟩,
      G.comap Subtype.val, G.comap Subtype.val, ⟨⟨(Equiv.sumCompl P).symm, fun {u w} => ?_⟩⟩⟩
    by_cases hu : P u <;> by_cases hw : P w
    · rw [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_pos hw]
      exact Iff.rfl
    · rw [Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCompl_symm_apply_of_neg hw]
      exact ⟨fun _ => (hj u w).mpr (Or.inl fun h => hw (h.symm.trans hu)), fun _ => trivial⟩
    · rw [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_pos hw]
      exact ⟨fun _ => (hj u w).mpr (Or.inl fun h => hu (h.trans hw)), fun _ => trivial⟩
    · rw [Equiv.sumCompl_symm_apply_of_neg hu, Equiv.sumCompl_symm_apply_of_neg hw]
      exact Iff.rfl
  tfae_have 3 → 1 := by
    rintro ⟨V₁, V₂, _, _, G₁, G₂, ⟨e⟩⟩
    exact compl_eq_and_disconnected_of_iso_join e
  tfae_finish

/-! ### Proposition 2.13 -/

/-- **Proposition 2.13.** Let `G` be a connected `k`-metamour-regular graph with `n` vertices and
metamour graph `M`. The following are equivalent:
* (a) `Gᶜ = M`;
* (b) `G` has diameter `2` or `G = K_n`;
* (c) `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)`;
* (d) `G` is `(n − 1 − k)`-regular. -/
theorem prop213 [Fintype V] {k : ℕ} (hk : G.IsMetamourRegular k) :
    [Gᶜ = G.metamourGraph, G.ediam = 2 ∨ G = ⊤,
      G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ,
      ∀ v, (G.neighborSet v).ncard = Fintype.card V - 1 - k].TFAE := by
  tfae_have 1 ↔ 2 := prop26'
  tfae_have 1 → 3 := isJoinOf_of_compl_eq
  tfae_have 3 → 1 := compl_eq_of_isJoinOf
  tfae_have 1 ↔ 4 := by
    rw [prop210]
    refine forall_congr' fun v => ?_
    rw [hk v]
    have h₁ := ncard_neighborSet_add_compl (G := G) v
    have h₂ : G.metamourDegree v ≤ (Gᶜ.neighborSet v).ncard := by
      rw [metamourDegree_eq_ncard_neighborSet]
      exact Set.ncard_le_ncard (fun x hx => metamourGraph_le_compl G hx)
    rw [hk v] at h₂
    omega
  tfae_finish

/-! ### Proposition 3.19 (generic construction) -/

/-- **Proposition 3.19.** Let `M` be a graph with at least two connected components and
`G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)`. Then `G` has metamour graph `M`. -/
theorem prop319 (M : SimpleGraph V) (ht : ∃ c₁ c₂ : M.ConnectedComponent, c₁ ≠ c₂)
    (hG : G.IsJoinOf M.connectedComponentMk Mᶜ) : G.metamourGraph = M := by
  -- `G = M̄`
  have hGM : G = Mᶜ := by
    ext u v
    rw [hG u v, compl_adj]
    constructor
    · rintro (hc | ⟨-, h⟩)
      · exact ⟨fun h => hc (h ▸ rfl), fun hm => hc (ConnectedComponent.connectedComponentMk_eq_of_adj hm)⟩
      · exact h
    · intro h
      by_cases hc : M.connectedComponentMk u = M.connectedComponentMk v
      · exact Or.inr ⟨hc, h⟩
      · exact Or.inl hc
  subst hGM
  ext u v
  rw [metamourGraph_adj, isMetamour_iff, compl_adj]
  constructor
  · rintro ⟨hne, hn, -⟩
    simpa [hne] using hn
  · intro hm
    refine ⟨M.ne_of_adj hm, fun h => h.2 hm, ?_⟩
    -- a common neighbour in another component
    obtain ⟨c₁, c₂, hne⟩ := ht
    obtain ⟨c, hc⟩ : ∃ c, c ≠ M.connectedComponentMk u := by
      by_cases h : c₁ = M.connectedComponentMk u
      · exact ⟨c₂, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨c₁, h⟩
    obtain ⟨w, rfl⟩ := c.exists_rep
    have huv := ConnectedComponent.connectedComponentMk_eq_of_adj hm
    have hnu : ∀ x, M.connectedComponentMk x = M.connectedComponentMk u →
        (Mᶜ).Adj x w ∧ (Mᶜ).Adj w x := by
      intro x hx
      have hxw : x ≠ w := by rintro rfl; exact hc hx
      have hn : ¬ M.Adj x w := fun h' =>
        hc ((ConnectedComponent.connectedComponentMk_eq_of_adj h').symm.trans hx)
      exact ⟨⟨hxw, hn⟩, ⟨hxw.symm, fun h' => hn h'.symm⟩⟩
    exact ⟨w, (hnu u rfl).1, (hnu v huv.symm).2⟩

/-- **Proposition 3.19**, second part: if `M` is `k`-regular, then `G` is
`k`-metamour-regular. -/
theorem prop319_regular (M : SimpleGraph V) (ht : ∃ c₁ c₂ : M.ConnectedComponent, c₁ ≠ c₂)
    (hG : G.IsJoinOf M.connectedComponentMk Mᶜ) {k : ℕ}
    (hk : ∀ v, (M.neighborSet v).ncard = k) : G.IsMetamourRegular k := by
  rw [obs28, prop319 M ht hG]
  exact hk

/-! ### Corollary 3.21 -/

/-- **Corollary 3.21.** Let `G` be a connected graph whose metamour graph `M` has at least three
connected components. Then `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)` (equivalently,
`Gᶜ = M`). (No bound on the metamour-degrees is needed.) -/
theorem corollary321 (hG : G.Connected) {c₁ c₂ c₃ : G.metamourGraph.ConnectedComponent}
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    Gᶜ = G.metamourGraph ∧
      G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ := by
  suffices h : Gᶜ = G.metamourGraph from ⟨h, isJoinOf_of_compl_eq h⟩
  by_contra hc
  obtain ⟨x, rfl⟩ := c₁.exists_rep
  obtain ⟨y, rfl⟩ := c₂.exists_rep
  obtain ⟨z, rfl⟩ := c₃.exists_rep
  rcases theorem320c hG hc (fun h => h₁₂ (ConnectedComponent.sound h)) z with h | h
  · exact h₁₃ (ConnectedComponent.sound h)
  · exact h₂₃ (ConnectedComponent.sound h)

end SimpleGraph
