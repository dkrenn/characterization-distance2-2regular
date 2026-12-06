module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# 0-metamour-regular graphs

Formalisation of Theorem 3.1 (together with its proof and all auxiliary results it relies on) of

  E. Gaar, D. Krenn, *A characterization of graphs with regular distance-2 graphs*.

## Contents

* Definition 2.4: `SimpleGraph.IsMetamour`, `SimpleGraph.metamourGraph`
* Reformulation after Definition 2.4: `SimpleGraph.isMetamour_iff`
  (distance 2 ⟺ distinct, non-adjacent, with a common neighbour)
* Definition 2.7: `SimpleGraph.metamourDegree`, `SimpleGraph.IsMetamourRegular`
* Lemma 6.1: `SimpleGraph.adj_of_forall_not_isMetamour`
* Observation 2.5: `SimpleGraph.metamourGraph_le_compl`
* Theorem 3.1: `SimpleGraph.isMetamourRegular_zero_iff_eq_top` (literal form `G = ⊤` on the
  vertex type of `G`) and `SimpleGraph.isMetamourRegular_zero_iff_iso_completeGraph`
  (form `G ≅ K_n` with `n = |V(G)|`, matching Convention 2.1 "isomorphic means equal").
* Corollary 3.2: `SimpleGraph.isMetamourRegular_zero_iff_compl_eq_metamourGraph_eq_bot`
* Invariance of metamours, metamour-degrees and metamour-regularity under isomorphisms.

## Modelling decisions

* Graphs are Mathlib's `SimpleGraph V`. The paper's convention "every graph has at least one vertex"
  is built into Mathlib's `SimpleGraph.Connected`, which includes `Nonempty V`.
* Distance is Mathlib's `SimpleGraph.dist`, which is `0` for unreachable pairs; this never equals `2`,
  so it does not interfere with the definition of metamours.
* The metamour-degree is the cardinality (`Set.ncard`) of the set of metamours. For finite vertex
  types, which is the setting of the paper, this is the usual number of metamours.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-! ### Definition 2.4: metamours and the metamour graph -/

/-- **Definition 2.4 (first bullet).** A vertex `v` is a *metamour* of `w` if the distance of `v`
and `w` in `G` equals `2`. -/
def IsMetamour (v w : V) : Prop :=
  G.dist v w = 2

variable {G}

/-- **Reformulation after Definition 2.4.** `v` is a metamour of `w` if and only if `v ≠ w`, the
vertices `v` and `w` are not adjacent, and they have a common neighbour `u`. -/
theorem isMetamour_iff {v w : V} :
    G.IsMetamour v w ↔ v ≠ w ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w := by
  unfold IsMetamour
  rw [dist, ENat.toNat_eq_iff two_ne_zero, Nat.cast_ofNat, edist_eq_two_iff]
  simp only [Set.Nonempty, mem_commonNeighbors]
  constructor
  · rintro ⟨h₁, h₂, u, hu₁, hu₂⟩
    exact ⟨h₁, h₂, u, hu₁, hu₂.symm⟩
  · rintro ⟨h₁, h₂, u, hu₁, hu₂⟩
    exact ⟨h₁, h₂, u, hu₁, hu₂.symm⟩

/-- Being metamours is a symmetric relation. -/
theorem IsMetamour.symm {v w : V} (h : G.IsMetamour v w) : G.IsMetamour w v := by
  unfold IsMetamour at *
  rwa [dist_comm]

/-- No vertex is a metamour of itself. -/
theorem not_isMetamour_self (v : V) : ¬ G.IsMetamour v v := by
  simp [IsMetamour]

variable (G)

/-- **Definition 2.4 (second bullet).** The *metamour graph* of `G` has the same vertices as `G`
and an edge between `v` and `w` whenever `v` is a metamour of `w` in `G`. -/
def metamourGraph : SimpleGraph V where
  Adj v w := G.IsMetamour v w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => not_isMetamour_self v h⟩

@[simp]
theorem metamourGraph_adj {v w : V} : G.metamourGraph.Adj v w ↔ G.IsMetamour v w :=
  Iff.rfl

variable {G}

/-- Metamours are never adjacent. -/
theorem IsMetamour.not_adj {v w : V} (h : G.IsMetamour v w) : ¬ G.Adj v w :=
  (isMetamour_iff.mp h).2.1

/-- Metamours are distinct. -/
theorem IsMetamour.ne {v w : V} (h : G.IsMetamour v w) : v ≠ w :=
  (isMetamour_iff.mp h).1

variable (G)

/-- **Observation 2.5.** The metamour graph of `G` is a subgraph of the complement of `G`. -/
theorem metamourGraph_le_compl : G.metamourGraph ≤ Gᶜ := fun _ _ h =>
  (compl_adj G _ _).mpr ⟨h.ne, h.not_adj⟩

/-! ### Definition 2.7: metamour-degree and metamour-regularity -/

/-- **Definition 2.7 (first bullet).** The *metamour-degree* of a vertex `v` is the number of
metamours of `v`. -/
noncomputable def metamourDegree (v : V) : ℕ :=
  {w | G.IsMetamour v w}.ncard

/-- The metamour-degree of `v` is the number of neighbours of `v` in the metamour graph. -/
theorem metamourDegree_eq_ncard_neighborSet (v : V) :
    G.metamourDegree v = (G.metamourGraph.neighborSet v).ncard :=
  rfl

/-- **Definition 2.7 (third bullet).** For `k ≥ 0`, the graph `G` is *`k`-metamour-regular* if
every vertex of `G` has metamour-degree `k`, i.e., has exactly `k` metamours. -/
def IsMetamourRegular (k : ℕ) : Prop :=
  ∀ v, G.metamourDegree v = k

variable {G}

/-- In a finite graph, a vertex has metamour-degree `0` if and only if it has no metamour. -/
theorem metamourDegree_eq_zero_iff [Finite V] {v : V} :
    G.metamourDegree v = 0 ↔ ∀ w, ¬ G.IsMetamour v w := by
  rw [metamourDegree, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rfl

/-- In a finite graph, a vertex has metamour-degree `1` if and only if it has exactly one
metamour. -/
theorem metamourDegree_eq_one_iff [Finite V] {v : V} :
    G.metamourDegree v = 1 ↔ ∃! w, G.IsMetamour v w := by
  rw [metamourDegree, Set.ncard_eq_one]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, fun x hx => ?_⟩
    · have : w ∈ {w | G.IsMetamour v w} := hw ▸ rfl
      exact this
    · have : x ∈ {w | G.IsMetamour v w} := hx
      rw [hw] at this
      exact this
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, Set.ext fun x => ⟨fun hx => huniq x hx, ?_⟩⟩
    rintro rfl
    exact hw

/-- A finite graph is `1`-metamour-regular if and only if every vertex has exactly one metamour. -/
theorem isMetamourRegular_one_iff [Finite V] :
    G.IsMetamourRegular 1 ↔ ∀ v, ∃! w, G.IsMetamour v w :=
  forall_congr' fun _ => metamourDegree_eq_one_iff

/-! ### Invariance under isomorphisms (Convention 2.1) -/

section Iso

variable {W : Type*} {G' : SimpleGraph W}

/-- Isomorphisms preserve metamours. -/
theorem Iso.isMetamour_iff (e : G ≃g G') {v w : V} :
    G'.IsMetamour (e v) (e w) ↔ G.IsMetamour v w := by
  simp only [SimpleGraph.isMetamour_iff, e.injective.ne_iff, e.map_adj_iff]
  constructor
  · rintro ⟨h₁, h₂, u, hu₁, hu₂⟩
    refine ⟨h₁, h₂, e.symm u, ?_, ?_⟩
    · rw [← e.map_adj_iff, e.apply_symm_apply]; exact hu₁
    · rw [← e.map_adj_iff, e.apply_symm_apply]; exact hu₂
  · rintro ⟨h₁, h₂, u, hu₁, hu₂⟩
    exact ⟨h₁, h₂, e u, e.map_adj_iff.mpr hu₁, e.map_adj_iff.mpr hu₂⟩

/-- Isomorphisms preserve metamour-degrees. -/
theorem Iso.metamourDegree_eq (e : G ≃g G') (v : V) :
    G'.metamourDegree (e v) = G.metamourDegree v := by
  unfold metamourDegree
  have : {w | G'.IsMetamour (e v) w} = e '' {w | G.IsMetamour v w} := by
    ext w
    constructor
    · intro h
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have h' := (e.isMetamour_iff (v := v) (w := e.symm w)).mp
      rw [e.apply_symm_apply] at h'
      exact h' h
    · rintro ⟨u, hu, rfl⟩
      exact e.isMetamour_iff.mpr hu
  rw [this, Set.ncard_image_of_injective _ e.injective]

/-- Isomorphisms preserve `k`-metamour-regularity. -/
theorem Iso.isMetamourRegular_iff (e : G ≃g G') {k : ℕ} :
    G'.IsMetamourRegular k ↔ G.IsMetamourRegular k := by
  constructor
  · intro h v
    rw [← e.metamourDegree_eq v]
    exact h _
  · intro h v'
    rw [← e.apply_symm_apply v', e.metamourDegree_eq]
    exact h _

end Iso

/-! ### Lemma 6.1 -/

/-- Auxiliary statement used in the proof of Lemma 6.1 (the "induction along a path" step):
a property of vertices that is passed on along every edge is passed on along every walk. -/
theorem Walk.propagate {S : V → Prop} (hS : ∀ x y, G.Adj x y → S x → S y) :
    ∀ {x y : V} (_ : G.Walk x y), S x → S y
  | _, _, .nil, h => h
  | _, _, .cons hadj p, h => Walk.propagate hS p (hS _ _ hadj h)

/-- **Lemma 6.1.** Let `G` be a connected graph. If a vertex `v` has no metamour, then it is
adjacent to all other vertices of `G`.

The proof follows the paper: along a path `v = u₁, u₂, …, u_r = w` one shows inductively that
`v` is adjacent to every `u_i` (`i ≥ 2`); if `v ∼ u_i`, `u_i ∼ u_{i+1}`, and `v ≁ u_{i+1}` with
`u_{i+1} ≠ v`, then `v` and `u_{i+1}` would be metamours (common neighbour `u_i`). Instead of the
path in a spanning tree we may use any walk from `v` to `w`, which exists by connectedness. -/
theorem adj_of_forall_not_isMetamour (hG : G.Connected) {v : V}
    (hv : ∀ w, ¬ G.IsMetamour v w) {w : V} (hw : w ≠ v) : G.Adj v w := by
  -- The invariant along the walk: the current vertex is `v` or adjacent to `v`.
  let S : V → Prop := fun x => x = v ∨ G.Adj v x
  have hS : ∀ x y, G.Adj x y → S x → S y := by
    rintro x y hxy (rfl | hvx)
    · exact Or.inr hxy
    · by_cases hyv : y = v
      · exact Or.inl hyv
      · by_cases hvy : G.Adj v y
        · exact Or.inr hvy
        · -- `v` and `y` are distinct, non-adjacent, and have the common neighbour `x`.
          exact absurd (isMetamour_iff.mpr ⟨Ne.symm hyv, hvy, x, hvx, hxy⟩) (hv y)
  obtain ⟨p⟩ := hG.preconnected v w
  rcases Walk.propagate hS p (Or.inl rfl) with h | h
  · exact absurd h hw
  · exact h

/-! ### Theorem 3.1 -/

/-- The complete graph is `0`-metamour-regular (the "if" direction of Theorem 3.1; this
direction does not need connectedness). -/
theorem isMetamourRegular_zero_top [Finite V] : (⊤ : SimpleGraph V).IsMetamourRegular 0 := by
  intro v
  rw [metamourDegree_eq_zero_iff]
  intro w h
  obtain ⟨hvw, hnadj, -⟩ := isMetamour_iff.mp h
  exact hnadj ((top_adj v w).mpr hvw)

/-- **Theorem 3.1** (literal form). Let `G` be a connected finite graph. Then `G` is
`0`-metamour-regular if and only if `G` is the complete graph on its vertex set. -/
theorem isMetamourRegular_zero_iff_eq_top [Finite V] (hG : G.Connected) :
    G.IsMetamourRegular 0 ↔ G = ⊤ := by
  constructor
  · -- If `G` is 0-metamour-regular, then every vertex has no metamour, hence `G = K_n`
    -- by Lemma 6.1.
    intro h
    ext v w
    rw [top_adj]
    constructor
    · intro hvw
      exact hvw.ne
    · intro hvw
      exact adj_of_forall_not_isMetamour hG (metamourDegree_eq_zero_iff.mp (h v)) (Ne.symm hvw)
  · -- `K_n` is 0-metamour-regular as every vertex is adjacent to all other vertices.
    rintro rfl
    exact isMetamourRegular_zero_top

/-- A graph on `V` equals the complete graph `⊤` if and only if it is isomorphic to `K_n` with
`n = |V|`. This translates between the two formulations of Theorem 3.1. -/
theorem eq_top_iff_nonempty_iso_completeGraph [Fintype V] :
    G = ⊤ ↔ Nonempty (G ≃g completeGraph (Fin (Fintype.card V))) := by
  constructor
  · rintro rfl
    exact ⟨Iso.completeGraph (Fintype.equivFin V)⟩
  · rintro ⟨e⟩
    ext v w
    rw [top_adj, ← e.map_adj_iff]
    simp only [completeGraph, top_adj]
    exact e.injective.ne_iff

/-- **Theorem 3.1.** Let `G` be a connected graph with `n` vertices. Then `G` is
`0`-metamour-regular if and only if `G = K_n` (up to isomorphism, cf. Convention 2.1). -/
theorem isMetamourRegular_zero_iff_iso_completeGraph [Fintype V] (hG : G.Connected) :
    G.IsMetamourRegular 0 ↔ Nonempty (G ≃g completeGraph (Fin (Fintype.card V))) := by
  rw [isMetamourRegular_zero_iff_eq_top hG, eq_top_iff_nonempty_iso_completeGraph]

/-! ### Corollary 3.2 -/

/-- The metamour graph of a complete graph has no edges. -/
theorem metamourGraph_top : (⊤ : SimpleGraph V).metamourGraph = ⊥ := by
  ext v w
  simp only [metamourGraph_adj, bot_adj, iff_false]
  intro h
  exact h.not_adj ((top_adj v w).mpr h.ne)

/-- **Corollary 3.2.** A connected graph is `0`-metamour-regular if and only if its complement
equals its metamour graph and this graph has no edges. -/
theorem isMetamourRegular_zero_iff_compl_eq_metamourGraph_eq_bot [Finite V] (hG : G.Connected) :
    G.IsMetamourRegular 0 ↔ Gᶜ = G.metamourGraph ∧ Gᶜ = ⊥ := by
  rw [isMetamourRegular_zero_iff_eq_top hG]
  constructor
  · rintro rfl
    exact ⟨by rw [compl_top, metamourGraph_top], compl_top⟩
  · rintro ⟨-, h⟩
    exact compl_eq_bot.mp h

end SimpleGraph
