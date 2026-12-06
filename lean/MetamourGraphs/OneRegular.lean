module

public import MetamourGraphs.Theorem320
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fin.VecNotation

/-!
# 1-metamour-regular graphs

* Proposition 3.4: `SimpleGraph.prop34a`, `SimpleGraph.prop34b`
* Proposition 7.1: `SimpleGraph.prop71` (`P₄` is `1`-metamour-regular)
* Proposition 7.2: `SimpleGraph.prop72`, Proposition 7.3: `SimpleGraph.prop73`
* Theorem 3.5: `SimpleGraph.theorem35`
* Corollary 3.6: `SimpleGraph.corollary36`
* The counterexample to Theorem 3.20(c) as stated in the paper:
  `SimpleGraph.theorem320c_counterexample`

`K_n − μ` for a matching `μ` of `K_n` is modelled as `(⊤ : SimpleGraph V).deleteEdges μ.edgeSet`
with `μ : (⊤ : SimpleGraph V).Subgraph`, and `P₄` is Mathlib's `pathGraph 4`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Small combinatorial helpers -/

/-- In a graph with at least three vertices, for any two vertices there is a third one. -/
theorem exists_ne_ne_of_three_le [Fintype V] (h : 3 ≤ Fintype.card V) (v w : V) :
    ∃ u, u ≠ v ∧ u ≠ w := by
  classical
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset V) ⊆ {v, w} := by
    intro u _
    by_cases huv : u = v
    · simp [huv]
    · simp [hc u huv]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_univ] at this
  omega

/-- The map `![a, b, c, d]` is injective for pairwise distinct `a, b, c, d`. -/
theorem injective_fin_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-! ### Proposition 3.4 -/

/-- The edges of the metamour graph as a subgraph of `K_n`, with the vertices having a metamour
as its vertices. -/
def metamourSubgraph (G : SimpleGraph V) : (⊤ : SimpleGraph V).Subgraph where
  verts := {v | ∃ w, G.IsMetamour v w}
  Adj := G.IsMetamour
  adj_sub h := (top_adj _ _).mpr h.ne
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h => h.symm⟩

/-- **Proposition 3.4(a).** If every vertex has at most one metamour, then the edges of the
metamour graph form a matching. -/
theorem prop34a [Finite V] (h : ∀ v, G.metamourDegree v ≤ 1) : G.metamourSubgraph.IsMatching := by
  rintro v ⟨w, hw⟩
  refine ⟨w, hw, fun x hx => ?_⟩
  exact (Set.ncard_le_one (s := {w | G.IsMetamour v w})).mp (h v) x hx w hw

/-- **Proposition 3.4(b).** If `G` is `1`-metamour-regular, then the number of vertices is even
and the edges of the metamour graph form a perfect matching. -/
theorem prop34b [Fintype V] (h : G.IsMetamourRegular 1) :
    Even (Fintype.card V) ∧ G.metamourSubgraph.IsPerfectMatching := by
  have hpm : G.metamourSubgraph.IsPerfectMatching :=
    Subgraph.isPerfectMatching_iff.mpr (isMetamourRegular_one_iff.mp h)
  exact ⟨hpm.even_card, hpm⟩

/-- If every vertex has exactly one metamour, then the connected component of `v` in the metamour
graph consists of `v` and its metamour `w`. -/
theorem eq_or_eq_of_reachable_metamourGraph (h₁ : ∀ v, ∃! w, G.IsMetamour v w) {v w x : V}
    (hw : G.IsMetamour v w) (hx : G.metamourGraph.Reachable v x) : x = v ∨ x = w := by
  refine Reachable.propagate (S := fun y => y = v ∨ y = w) ?_ hx (Or.inl rfl)
  rintro y z hyz (rfl | rfl)
  · exact Or.inr ((h₁ y).unique hyz hw)
  · exact Or.inl ((h₁ y).unique hyz hw.symm)

/-! ### Propositions 7.1–7.3 -/

/-- **Proposition 7.1.** The path graph `P₄` is `1`-metamour-regular. -/
theorem prop71 : (pathGraph 4).IsMetamourRegular 1 := by
  rw [isMetamourRegular_one_iff]
  intro v
  fin_cases v
  · refine ⟨2, ?_, ?_⟩ <;> simp only [isMetamour_iff, pathGraph_adj] <;> decide
  · refine ⟨3, ?_, ?_⟩ <;> simp only [isMetamour_iff, pathGraph_adj] <;> decide
  · refine ⟨0, ?_, ?_⟩ <;> simp only [isMetamour_iff, pathGraph_adj] <;> decide
  · refine ⟨1, ?_, ?_⟩ <;> simp only [isMetamour_iff, pathGraph_adj] <;> decide

section Matching

variable (μ : (⊤ : SimpleGraph V).Subgraph)

theorem deleteEdges_top_adj {v w : V} :
    ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet).Adj v w ↔ v ≠ w ∧ ¬ μ.Adj v w := by
  rw [deleteEdges_adj, top_adj, Subgraph.mem_edgeSet]

/-- The key step in the proof of Proposition 7.2: in `K_n − μ` with `n ≥ 3` and a matching `μ`,
two vertices are metamours if and only if they form an edge of `μ`. -/
theorem isMetamour_deleteEdges_top_iff [Fintype V] (h3 : 3 ≤ Fintype.card V)
    (hμ : μ.IsMatching) {v w : V} :
    ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet).IsMetamour v w ↔ μ.Adj v w := by
  simp only [isMetamour_iff, deleteEdges_top_adj]
  constructor
  · rintro ⟨hne, hnadj, -⟩
    by_contra h
    exact hnadj ⟨hne, h⟩
  · intro h
    have hne : v ≠ w := (top_adj v w).mp (μ.adj_sub h)
    refine ⟨hne, fun h' => h'.2 h, ?_⟩
    -- A third vertex is a common neighbour.
    obtain ⟨u, huv, huw⟩ := exists_ne_ne_of_three_le h3 v w
    refine ⟨u, ⟨huv.symm, fun hvu => huw ?_⟩, ⟨huw, fun huw' => huv ?_⟩⟩
    · exact (hμ (μ.edge_vert h)).unique hvu h
    · exact (hμ (μ.edge_vert h.symm)).unique huw'.symm h.symm

/-- **Proposition 7.2.** Let `n ≥ 3`. In `K_n − μ` with a matching `μ` of `K_n`, every vertex has
at most one metamour. -/
theorem prop72 [Fintype V] (h3 : 3 ≤ Fintype.card V) (hμ : μ.IsMatching) (v : V) :
    ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet).metamourDegree v ≤ 1 := by
  rw [metamourDegree, Set.ncard_le_one]
  intro a ha b hb
  rw [Set.mem_ofPred_eq, isMetamour_deleteEdges_top_iff μ h3 hμ] at ha hb
  exact (hμ (μ.edge_vert ha)).unique ha hb

/-- **Proposition 7.3.** Let `n ≥ 4` be even. The graph `K_n − μ` with a perfect matching `μ`
of `K_n` is `1`-metamour-regular. (Only `n ≥ 3` is needed.) -/
theorem prop73 [Fintype V] (h3 : 3 ≤ Fintype.card V) (hμ : μ.IsPerfectMatching) :
    ((⊤ : SimpleGraph V).deleteEdges μ.edgeSet).IsMetamourRegular 1 := by
  rw [isMetamourRegular_one_iff]
  intro v
  obtain ⟨w, hw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hμ v
  refine ⟨w, (isMetamour_deleteEdges_top_iff μ h3 hμ.1).mpr hw, fun x hx => huniq x ?_⟩
  exact (isMetamour_deleteEdges_top_iff μ h3 hμ.1).mp hx

end Matching

/-! ### The case of four vertices in the proof of Theorem 3.5 -/

/-- A graph on four vertices `a, c, b, d` whose edges are exactly `ac`, `cb`, `bd` is `P₄`. -/
theorem nonempty_iso_pathGraph_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcover : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d)
    (eac : G.Adj a c) (ecb : G.Adj c b) (ebd : G.Adj b d)
    (nab : ¬ G.Adj a b) (ncd : ¬ G.Adj c d) (nad : ¬ G.Adj a d) :
    Nonempty (G ≃g pathGraph 4) := by
  have hinj : Function.Injective ![a, c, b, d] :=
    injective_fin_four hac hab had hbc.symm hcd hbd
  have hsurj : Function.Surjective ![a, c, b, d] := by
    intro z
    rcases hcover z with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  let e : Fin 4 ≃ V := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have nba : ¬ G.Adj b a := fun h => nab h.symm
  have ndc : ¬ G.Adj d c := fun h => ncd h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  refine ⟨Iso.symm ⟨e, ?_⟩⟩
  intro i j
  change G.Adj (![a, c, b, d] i) (![a, c, b, d] j) ↔ _
  fin_cases i <;> fin_cases j <;>
    simp [pathGraph_adj, eac, eac.symm, ecb, ecb.symm, ebd, ebd.symm, nab, nba, ncd, ndc,
      nad, nda]

/-- The case analysis "`G = P₄` or `G = C₄`" in the proof of Theorem 3.5, in the case where the
non-edge `ad` is missing: if `a, b` and `c, d` are pairs of metamours covering all four vertices
and `a` and `d` are not adjacent, then `G = P₄`. -/
theorem nonempty_iso_pathGraph_four_of_metamours {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcover : ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d)
    (hmab : G.IsMetamour a b) (hmcd : G.IsMetamour c d) (nad : ¬ G.Adj a d) :
    Nonempty (G ≃g pathGraph 4) := by
  obtain ⟨-, nab, u, hau, hub⟩ := isMetamour_iff.mp hmab
  obtain ⟨-, ncd, u', hcu', hu'd⟩ := isMetamour_iff.mp hmcd
  -- The common neighbour of `a` and `b` must be `c`.
  have eac : G.Adj a c ∧ G.Adj c b := by
    rcases hcover u with rfl | rfl | rfl | rfl
    · exact absurd hau (G.irrefl)
    · exact absurd hau nab
    · exact ⟨hau, hub⟩
    · exact absurd hau nad
  -- The common neighbour of `c` and `d` must be `b`.
  have ebd : G.Adj b d := by
    rcases hcover u' with rfl | rfl | rfl | rfl
    · exact absurd hu'd nad
    · exact hu'd
    · exact absurd hcu' (G.irrefl)
    · exact absurd hu'd (G.irrefl)
  exact nonempty_iso_pathGraph_four hab hac had hbc hbd hcd hcover eac.1 eac.2 ebd nab ncd nad

/-! ### Theorem 3.5 -/

/-- If the metamour graph is not connected and every vertex has exactly one metamour, then there
are four distinct vertices `x, x', y, y'` with metamour pairs `x, x'` and `y, y'` in different
connected components of the metamour graph. -/
theorem exists_four_of_not_connected [Nonempty V] (h₁ : ∀ v, ∃! w, G.IsMetamour v w)
    (hM : ¬ G.metamourGraph.Connected) :
    ∃ x x' y y', G.IsMetamour x x' ∧ G.IsMetamour y y' ∧ ¬ G.metamourGraph.Reachable x y ∧
      x ≠ x' ∧ x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' ∧ y ≠ y' := by
  obtain ⟨x, y, hxy⟩ := exists_not_reachable_of_not_connected hM
  obtain ⟨x', hx, -⟩ := h₁ x
  obtain ⟨y', hy, -⟩ := h₁ y
  have rx : G.metamourGraph.Reachable x x' := Adj.reachable (G := G.metamourGraph) hx
  have ry : G.metamourGraph.Reachable y y' := Adj.reachable (G := G.metamourGraph) hy
  refine ⟨x, x', y, y', hx, hy, hxy, hx.ne, ?_, ?_, ?_, ?_, hy.ne⟩
  · rintro rfl; exact hxy (Reachable.refl _)
  · rintro rfl; exact hxy ry.symm
  · rintro rfl; exact hxy rx
  · rintro rfl; exact hxy (rx.trans ry.symm)

/-- **Theorem 3.5.** Let `G` be a connected graph with `n` vertices. Then `G` is
`1`-metamour-regular if and only if `n ≥ 4` is even and either
* (a) `G = P₄`, or
* (b) `G = K_n − μ` for some perfect matching `μ` of `K_n`. -/
theorem theorem35 [Fintype V] (hG : G.Connected) :
    G.IsMetamourRegular 1 ↔ 4 ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
      (Nonempty (G ≃g pathGraph 4) ∨
        ∃ μ : (⊤ : SimpleGraph V).Subgraph, μ.IsPerfectMatching ∧
          G = (⊤ : SimpleGraph V).deleteEdges μ.edgeSet) := by
  have : Nonempty V := hG.nonempty
  constructor
  swap
  · -- The graphs in the theorem are `1`-metamour-regular by Propositions 7.1 and 7.3.
    rintro ⟨h4, -, he | ⟨μ, hμ, rfl⟩⟩
    · obtain ⟨e⟩ := he
      exact e.isMetamourRegular_iff.mp prop71
    · exact prop73 μ (by omega) hμ
  intro h
  have h₁ := isMetamourRegular_one_iff.mp h
  -- By Proposition 3.4(b), `n` is even and the metamour graph is a perfect matching.
  obtain ⟨heven, hpm⟩ := prop34b h
  rcases theorem320 hG with hM | ⟨hM, hc⟩ | ⟨hM, hc, -⟩
  · -- If the metamour graph is connected, then it consists of two vertices `v, w` only;
    -- but then the common neighbour of `v` and `w` cannot exist.
    exfalso
    obtain ⟨v⟩ := this
    obtain ⟨w, hw, -⟩ := h₁ v
    obtain ⟨-, -, u, hvu, huw⟩ := isMetamour_iff.mp hw
    rcases eq_or_eq_of_reachable_metamourGraph h₁ hw (hM.preconnected v u) with rfl | rfl
    · exact G.irrefl hvu
    · exact G.irrefl huw
  all_goals
    obtain ⟨x, x', y, y', hx, hy, hxy, h1, h2, h3, h4, h5, h6⟩ :=
      exists_four_of_not_connected h₁ hM
  · -- Case (b′) of Theorem 3.20: `Gᶜ = M`, hence `G = K_n − μ` with `μ` the metamour matching.
    refine ⟨?_, heven, Or.inr ⟨G.metamourSubgraph, hpm, ?_⟩⟩
    · simpa using Fintype.card_le_of_injective _ (injective_fin_four h1 h2 h3 h4 h5 h6)
    · ext v w
      rw [deleteEdges_top_adj]
      have key : Gᶜ.Adj v w ↔ G.metamourGraph.Adj v w := by rw [hc]
      rw [compl_adj] at key
      constructor
      · intro hvw
        exact ⟨G.ne_of_adj hvw, fun hm => (hm : G.IsMetamour v w).not_adj hvw⟩
      · rintro ⟨hne, hnm⟩
        by_contra hna
        exact hnm (key.mp ⟨hne, hna⟩)
  · -- Case (c′) of Theorem 3.20: the metamour graph has exactly two components, so `n = 4`.
    have hcover : ∀ z, z = x ∨ z = x' ∨ z = y ∨ z = y' := by
      intro z
      rcases theorem320c hG hc hxy z with hz | hz
      · rcases eq_or_eq_of_reachable_metamourGraph h₁ hx hz with rfl | rfl <;> simp
      · rcases eq_or_eq_of_reachable_metamourGraph h₁ hy hz with rfl | rfl <;> simp
    have hcard : Fintype.card V = 4 := by
      apply le_antisymm
      · have hsurj : Function.Surjective ![x, x', y, y'] := by
          intro z
          rcases hcover z with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        simpa using Fintype.card_le_of_surjective _ hsurj
      · simpa using Fintype.card_le_of_injective _ (injective_fin_four h1 h2 h3 h4 h5 h6)
    refine ⟨hcard.ge, heven, Or.inl ?_⟩
    -- Not all four edges between the two metamour pairs exist, as otherwise `Gᶜ = M`.
    by_cases e1 : G.Adj x y'
    · by_cases e2 : G.Adj x y
      · by_cases e3 : G.Adj x' y'
        · by_cases e4 : G.Adj x' y
          · exfalso
            apply hc
            have hreach : ∀ z, G.metamourGraph.Reachable x z → z = x ∨ z = x' :=
              fun z hz => eq_or_eq_of_reachable_metamourGraph h₁ hx hz
            refine compl_eq_metamourGraph_of_join (P := fun z => G.metamourGraph.Reachable x z)
              (Reachable.refl x) hxy ?_
            intro u v hu hv
            have hv' : v = y ∨ v = y' := by
              rcases hcover v with rfl | rfl | rfl | rfl
              · exact absurd (Reachable.refl _) hv
              · exact absurd (Adj.reachable (G := G.metamourGraph) hx) hv
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hreach u hu with rfl | rfl <;> rcases hv' with rfl | rfl <;> assumption
          · exact nonempty_iso_pathGraph_four_of_metamours h1.symm h5 h4 h3 h2 h6.symm
              (fun z => by rcases hcover z with rfl | rfl | rfl | rfl <;> simp)
              hx.symm hy.symm e4
        · exact nonempty_iso_pathGraph_four_of_metamours h1.symm h4 h5 h2 h3 h6
            (fun z => by rcases hcover z with rfl | rfl | rfl | rfl <;> simp)
            hx.symm hy e3
      · exact nonempty_iso_pathGraph_four_of_metamours h1 h3 h2 h5 h4 h6.symm
          (fun z => by rcases hcover z with rfl | rfl | rfl | rfl <;> simp)
          hx hy.symm e2
    · exact nonempty_iso_pathGraph_four_of_metamours h1 h2 h3 h4 h5 h6 hcover hx hy e1

/-! ### Corollary 3.6 -/

/-- **Corollary 3.6.** A connected graph with `n ≥ 5` vertices is `1`-metamour-regular if and only
if its complement equals its metamour graph and this graph is `1`-regular. -/
theorem corollary36 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : G.Connected)
    (h5 : 5 ≤ Fintype.card V) :
    G.IsMetamourRegular 1 ↔ Gᶜ = G.metamourGraph ∧ Gᶜ.IsRegularOfDegree 1 := by
  constructor
  · intro h
    rcases ((theorem35 hG).mp h).2.2 with he | ⟨μ, hμ, hGμ⟩
    · obtain ⟨e⟩ := he
      have := Fintype.card_congr e.toEquiv
      simp at this
      omega
    · -- `G = K_n − μ`, so the complement of `G` is the graph of `μ`, which is `1`-regular
      -- and equals the metamour graph.
      have hcompl : ∀ v w, Gᶜ.Adj v w ↔ μ.Adj v w := by
        intro v w
        rw [compl_adj, hGμ, deleteEdges_top_adj]
        constructor
        · rintro ⟨hne, h'⟩
          by_contra hμvw
          exact h' ⟨hne, hμvw⟩
        · intro hvw
          exact ⟨(top_adj v w).mp (μ.adj_sub hvw), fun h' => h'.2 hvw⟩
      have hmet : ∀ v w, G.IsMetamour v w ↔ μ.Adj v w := by
        intro v w
        rw [hGμ]
        exact isMetamour_deleteEdges_top_iff μ (by omega) hμ.1
      refine ⟨?_, fun v => ?_⟩
      · ext v w
        rw [hcompl, metamourGraph_adj, hmet]
      · rw [degree_eq_one_iff_existsUnique_adj]
        obtain ⟨w, hw, hu⟩ := Subgraph.isPerfectMatching_iff.mp hμ v
        exact ⟨w, (hcompl v w).mpr hw, fun x hx => hu x ((hcompl v x).mp hx)⟩
  · rintro ⟨hc, hreg⟩
    rw [isMetamourRegular_one_iff]
    intro v
    have := hreg v
    rw [degree_eq_one_iff_existsUnique_adj] at this
    obtain ⟨w, hw, hu⟩ := this
    have key : ∀ x, Gᶜ.Adj v x ↔ G.IsMetamour v x := fun x => by rw [hc, metamourGraph_adj]
    exact ⟨w, (key w).mp hw, fun x hx => hu x ((key x).mpr hx)⟩

/-! ### Cocktail party graphs and the counterexample to Theorem 3.20(c) -/

/-- The *cocktail party graph* on `R × Bool`: two vertices are adjacent iff their first
coordinates differ. For finite `R` with `|R| = m`, this is `K_{2m} − μ` for a perfect matching
`μ`, i.e. `K_{2,…,2}`. -/
def cocktailParty (R : Type*) : SimpleGraph (R × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

variable {R : Type*}

@[simp]
theorem cocktailParty_adj {p q : R × Bool} : (cocktailParty R).Adj p q ↔ p.1 ≠ q.1 :=
  Iff.rfl

/-- In a cocktail party graph with at least two "couples", the metamours of `p` are the vertices
with the same first coordinate. -/
theorem cocktailParty_isMetamour_iff (hR : ∀ i : R, ∃ j, j ≠ i) {p q : R × Bool} :
    (cocktailParty R).IsMetamour p q ↔ p.1 = q.1 ∧ p ≠ q := by
  rw [isMetamour_iff]
  simp only [cocktailParty_adj, not_not]
  constructor
  · rintro ⟨hne, heq, -⟩
    exact ⟨heq, hne⟩
  · rintro ⟨heq, hne⟩
    obtain ⟨j, hj⟩ := hR p.1
    exact ⟨hne, heq, (j, false), Ne.symm hj, heq ▸ hj⟩

theorem cocktailParty_connected [Nonempty R] (hR : ∀ i : R, ∃ j, j ≠ i) :
    (cocktailParty R).Connected := by
  have : Nonempty (R × Bool) := ⟨(Classical.arbitrary R, false)⟩
  refine ⟨fun p q => ?_⟩
  by_cases h : p.1 = q.1
  · obtain ⟨j, hj⟩ := hR p.1
    have h₁ : (cocktailParty R).Adj p (j, false) := Ne.symm hj
    have h₂ : (cocktailParty R).Adj (j, false) q := by
      show j ≠ q.1
      rw [← h]
      exact hj
    exact h₁.reachable.trans h₂.reachable
  · exact Adj.reachable (G := cocktailParty R) h

theorem cocktailParty_isMetamourRegular_one [Finite R] (hR : ∀ i : R, ∃ j, j ≠ i) :
    (cocktailParty R).IsMetamourRegular 1 := by
  rw [isMetamourRegular_one_iff]
  rintro ⟨i, b⟩
  refine ⟨(i, !b), (cocktailParty_isMetamour_iff hR).mpr ⟨rfl, by simp⟩, ?_⟩
  rintro ⟨j, c⟩ h
  obtain ⟨h₁, h₂⟩ := (cocktailParty_isMetamour_iff hR).mp h
  simp only at h₁
  subst h₁
  cases b <;> cases c <;> simp_all

/-- In a cocktail party graph, vertices reachable from each other in the metamour graph have the
same first coordinate. -/
theorem cocktailParty_reachable_metamourGraph (hR : ∀ i : R, ∃ j, j ≠ i) {p q : R × Bool}
    (h : (cocktailParty R).metamourGraph.Reachable p q) : p.1 = q.1 :=
  Reachable.propagate (S := fun r => p.1 = r.1)
    (fun _ _ hxy hx => hx.trans ((cocktailParty_isMetamour_iff hR).mp hxy).1) h rfl

/-- A vertex `u` reachable from a different vertex `v` has a neighbour. -/
theorem exists_adj_of_reachable {H : SimpleGraph V} {u v : V} (h : H.Reachable u v)
    (hne : u ≠ v) : ∃ w, H.Adj u w := by
  have := Reachable.propagate (S := fun x => x = u ∨ ∃ w, H.Adj u w)
    (fun x y hxy hx => by
      rcases hx with rfl | hx
      · exact Or.inr ⟨y, hxy⟩
      · exact Or.inr hx) h (Or.inl rfl)
  rcases this with rfl | h'
  · exact absurd rfl hne
  · exact h'

/-- **Theorem 3.20(c) as stated in the paper is false.** The octahedron `K₂,₂,₂` (the cocktail
party graph on `Fin 3 × Bool`) is connected and `1`-metamour-regular (so it has maximum
metamour-degree `1`); its metamour graph `M` is not connected, and no induced subgraph `G[V(Mᵢ)]`
is connected. Nevertheless, `M` does **not** have exactly two connected components. -/
theorem theorem320c_counterexample :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.Connected ∧ G.IsMetamourRegular 1 ∧
      ¬ G.metamourGraph.Connected ∧
      (∀ c, ¬ (G.induce {v | G.metamourGraph.connectedComponentMk v = c}).Connected) ∧
      ¬ ∃ c₁ c₂ : G.metamourGraph.ConnectedComponent, c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂ := by
  have hR : ∀ i : Fin 3, ∃ j, j ≠ i := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  set G := cocktailParty (Fin 3)
  have hreach := @cocktailParty_reachable_metamourGraph (Fin 3) hR
  refine ⟨Fin 3 × Bool, G, inferInstance, cocktailParty_connected hR,
    cocktailParty_isMetamourRegular_one hR, ?_, ?_, ?_⟩
  · intro hM
    have := hreach (hM.preconnected (0, false) (1, false))
    simp at this
  · intro c hc
    induction c using ConnectedComponent.ind with
    | h p =>
      have hp : p ∈ {v | G.metamourGraph.connectedComponentMk v =
          G.metamourGraph.connectedComponentMk p} := rfl
      have hp' : (p.1, !p.2) ∈ {v | G.metamourGraph.connectedComponentMk v =
          G.metamourGraph.connectedComponentMk p} := by
        refine (ConnectedComponent.connectedComponentMk_eq_of_adj (G := G.metamourGraph) ?_).symm
        refine (cocktailParty_isMetamour_iff hR).mpr ⟨rfl, fun h => ?_⟩
        have := congrArg Prod.snd h
        simp at this
      obtain ⟨⟨w, hw⟩, hpw⟩ := exists_adj_of_reachable (hc.preconnected ⟨p, hp⟩ ⟨_, hp'⟩)
        (fun h => by
          have := congrArg (fun x => x.1.2) h
          simp at this)
      have h₁ : p.1 = w.1 := hreach (ConnectedComponent.exact hw).symm
      exact (hpw : G.Adj p w) h₁
  · rintro ⟨c₁, c₂, hne, hc⟩
    let mk := G.metamourGraph.connectedComponentMk
    have hd : ∀ i j : Fin 3, i ≠ j → mk (i, false) ≠ mk (j, false) := fun i j hij h =>
      hij (hreach (ConnectedComponent.exact h))
    rcases hc (mk (0, false)) with h0 | h0 <;> rcases hc (mk (1, false)) with h1 | h1 <;>
      rcases hc (mk (2, false)) with h2 | h2
    all_goals first
      | exact hd 0 1 (by decide) (h0.trans h1.symm)
      | exact hd 0 2 (by decide) (h0.trans h2.symm)
      | exact hd 1 2 (by decide) (h1.trans h2.symm)

end SimpleGraph
