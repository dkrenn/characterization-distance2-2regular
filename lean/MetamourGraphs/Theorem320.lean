module

public import MetamourGraphs.Basic

/-!
# Theorem 3.20 (corrected, the parts used for Theorem 3.5)

Let `G` be a connected graph and `M` its metamour graph. Theorem 3.20 of the paper states a
trichotomy. As stated in the paper, part (c) is **false**: the octahedron `K₂,₂,₂` is connected and
`1`-metamour-regular, its metamour graph is a perfect matching with *three* components, and no
`G[V(Mᵢ)]` is connected; see `SimpleGraph.theorem320c_counterexample` below. The gap is in the
proof of Claim D ("As `G'` is not connected"), which is used in Claim F for a split in which `G'`
may well be connected.

What is true (and what the proof of Theorem 3.5 needs) is the following corrected trichotomy,
proved here along the lines of the paper (Claims A, B, D, F and Proposition 2.12):

* (a) `M` is connected, or
* (b') `M` is not connected and `Gᶜ = M` (equivalently, `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`, Proposition 2.12), or
* (c') `M` is not connected, `Gᶜ ≠ M`, and `M` has exactly two connected components.

Moreover, the original hypothesis of (b) (some `G[V(Mᵢ)]` is connected) implies (b').

None of these statements needs the hypothesis "maximum metamour-degree `k`"; that hypothesis is
only used for parts (c)(i), (c)(vi) of the paper, which are not needed here.

## Set-up

A *split* is a predicate `P : V → Prop` (the side `V'`; its negation is `V*`) that is constant along
metamour edges (hypothesis `hP`), i.e. respects the connected components of `M`. Instead of the two
induced subgraphs `G' = G[V']` and `G* = G[V*]` we work with the single graph `G.sideGraph P`, which
keeps exactly the edges of `G` with both ends on the same side; its connected components are those
of `G'` together with those of `G*`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- The graph obtained from `G` by deleting all edges between the two sides of the split `P`. -/
def sideGraph (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (P u ↔ P v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

variable {G : SimpleGraph V} {P : V → Prop}

theorem sideGraph_adj {u v : V} : (G.sideGraph P).Adj u v ↔ G.Adj u v ∧ (P u ↔ P v) :=
  Iff.rfl

/-- A property propagating along edges propagates along reachability. -/
theorem Reachable.propagate {H : SimpleGraph V} {S : V → Prop}
    (hS : ∀ x y, H.Adj x y → S x → S y) {x y : V} (h : H.Reachable x y) (hx : S x) : S y := by
  obtain ⟨p⟩ := h
  exact Walk.propagate hS p hx

/-- Vertices that are reachable in the side graph lie on the same side. -/
theorem sideGraph_reachable_side {u v : V} (h : (G.sideGraph P).Reachable u v) : P u ↔ P v :=
  Reachable.propagate (H := G.sideGraph P) (S := fun w => P u ↔ P w)
    (fun _ _ hxy hx => hx.trans hxy.2) h Iff.rfl

/-- Adjacent vertices on the same side are reachable in the side graph. -/
theorem sideGraph_reachable_of_adj {u v : V} (h : G.Adj u v) (huv : P u ↔ P v) :
    (G.sideGraph P).Reachable u v :=
  Adj.reachable (G := G.sideGraph P) ⟨h, huv⟩

/-- Hypothesis "the split respects the metamour graph": metamours lie on the same side. -/
def RespectsMetamours (G : SimpleGraph V) (P : V → Prop) : Prop :=
  ∀ u v, G.IsMetamour u v → (P u ↔ P v)

/-- The inductive step of Claim A. -/
theorem adj_step (hP : RespectsMetamours G P) {a b c : V} (hab' : ¬ (P a ↔ P b))
    (hab : G.Adj a b) (hbc : (G.sideGraph P).Adj b c) : G.Adj a c := by
  by_contra hac
  have hne : a ≠ c := by
    rintro rfl
    exact hab' hbc.2.symm
  have hm : G.IsMetamour a c := isMetamour_iff.mpr ⟨hne, hac, b, hab, hbc.1⟩
  exact hab' ((hP a c hm).trans hbc.2.symm)

/-- **Claim A.** If a connected component of `G'` is adjacent in `G` to a connected component
of `G*`, then they are completely adjacent in `G`. (Formulated via reachability in the side
graph: `a₀ ∼ a` and `b₀ ∼ b` within their sides, `a₀`, `b₀` on different sides and adjacent.) -/
theorem claimA (hP : RespectsMetamours G P) {a₀ a b₀ b : V}
    (ha : (G.sideGraph P).Reachable a₀ a) (hb : (G.sideGraph P).Reachable b₀ b)
    (hside : ¬ (P a₀ ↔ P b₀)) (h : G.Adj a₀ b₀) : G.Adj a b := by
  -- First induction: along the path from `b₀` to `b`.
  have h₁ : G.Adj a₀ b := by
    have := Reachable.propagate (S := fun x => G.Adj a₀ x ∧ (P x ↔ P b₀))
      (fun x y hxy ⟨hx, hxs⟩ =>
        ⟨adj_step hP (fun h' => hside (h'.trans hxs)) hx hxy, hxy.2.symm.trans hxs⟩)
      hb ⟨h, Iff.rfl⟩
    exact this.1
  -- Second induction: along the path from `a₀` to `a`.
  have hside' : ¬ (P a₀ ↔ P b) := fun h' => hside (h'.trans (sideGraph_reachable_side hb).symm)
  have := Reachable.propagate (S := fun x => G.Adj x b ∧ (P x ↔ P a₀))
    (fun x y hxy ⟨hx, hxs⟩ =>
      ⟨(adj_step hP (fun h' => hside' (hxs.symm.trans h'.symm)) hx.symm hxy).symm,
        hxy.2.symm.trans hxs⟩)
    ha ⟨h₁, Iff.rfl⟩
  exact this.1

/-- Along a walk between the two sides, there is an edge between the sides whose first vertex
is reachable from the start in the side graph. -/
theorem exists_crossing_edge :
    ∀ {v w : V} (_ : G.Walk v w), ¬ (P v ↔ P w) →
      ∃ x y, (G.sideGraph P).Reachable v x ∧ G.Adj x y ∧ ¬ (P x ↔ P y)
  | _, _, .nil, h => absurd Iff.rfl h
  | v, w, .cons (v := u) hvu p, h => by
    by_cases hs : P v ↔ P u
    · obtain ⟨x, y, hx, hxy, hxy'⟩ := exists_crossing_edge p (fun h' => h (hs.trans h'))
      exact ⟨x, y, (sideGraph_reachable_of_adj hvu hs).trans hx, hxy, hxy'⟩
    · exact ⟨v, u, Reachable.refl v, hvu, hs⟩

/-- **Proposition 2.12, (c) ⇒ (a)** (in the form needed here). If both sides of a split are
nonempty and completely adjacent to each other (i.e. `G = G[V'] ∇ G[V*]`), then the metamour
graph of `G` equals the complement of `G`. -/
theorem compl_eq_metamourGraph_of_join {a b : V} (ha : P a) (hb : ¬ P b)
    (hjoin : ∀ u v, P u → ¬ P v → G.Adj u v) : Gᶜ = G.metamourGraph := by
  ext u v
  rw [compl_adj, metamourGraph_adj]
  constructor
  · rintro ⟨hne, hnadj⟩
    by_cases hu : P u <;> by_cases hv : P v
    · exact isMetamour_iff.mpr ⟨hne, hnadj, b, hjoin u b hu hb, (hjoin v b hv hb).symm⟩
    · exact absurd (hjoin u v hu hv) hnadj
    · exact absurd (hjoin v u hv hu).symm hnadj
    · exact isMetamour_iff.mpr ⟨hne, hnadj, a, (hjoin a u ha hu).symm, hjoin a v ha hv⟩
  · intro h
    exact ⟨h.ne, h.not_adj⟩

/-- **Claim B.** If `G` is connected and `G'` (the side `P`) is connected, then all edges between
`G'` and `G*` exist, i.e. `G = G' ∇ G*`. -/
theorem claimB (hG : G.Connected) (hP : RespectsMetamours G P)
    (hconn : ∀ u v, P u → P v → (G.sideGraph P).Reachable u v) :
    ∀ u v, P u → ¬ P v → G.Adj u v := by
  intro u v hu hv
  obtain ⟨p⟩ := hG.preconnected v u
  obtain ⟨x, y, hvx, hxy, hxy'⟩ := exists_crossing_edge p (fun h => hv (h.mpr hu))
  have hx : ¬ P x := fun h => hv ((sideGraph_reachable_side hvx).mpr h)
  have hy : P y := by
    by_contra hy
    exact hxy' ⟨fun h => absurd h hx, fun h => absurd h hy⟩
  exact claimA hP (hconn y u hy hu) hvx.symm (fun h => hx (h.mp hy)) hxy.symm

/-- Two vertices on side `P` lying in different components of `G'` and having a common neighbour
are metamours. -/
theorem isMetamour_of_not_reachable {a b c : V} (ha : P a) (hc : P c)
    (hac : ¬ (G.sideGraph P).Reachable a c) (hab : G.Adj a b) (hbc : G.Adj b c) :
    G.IsMetamour a c := by
  refine isMetamour_iff.mpr ⟨?_, ?_, b, hab, hbc⟩
  · rintro rfl
    exact hac (Reachable.refl a)
  · intro h
    exact hac (sideGraph_reachable_of_adj h ⟨fun _ => hc, fun _ => ha⟩)

/-- **Claims C and D** (core). If `G'` (the side `P`) is not connected, then for every connected
component `G'₁` of `G'` there is a vertex `z` of `G'` outside `G'₁` that is a metamour of every
vertex of `G'₁`. -/
theorem claimD_witness (hG : G.Connected) (hP : RespectsMetamours G P)
    (hnconn : ¬ ∀ u v, P u → P v → (G.sideGraph P).Reachable u v) {x : V} (hx : P x) :
    ∃ z, P z ∧ ¬ (G.sideGraph P).Reachable x z ∧
      ∀ x', (G.sideGraph P).Reachable x x' → G.IsMetamour x' z := by
  set H := G.sideGraph P
  -- There is a vertex `z` of `G'` that is not in the component of `x`.
  obtain ⟨z, hz, hxz⟩ : ∃ z, P z ∧ ¬ H.Reachable x z := by
    by_contra hcon
    push Not at hcon
    apply hnconn
    intro u v hu hv
    exact (hcon u hu).symm.trans (hcon v hv)
  -- The configuration of the paper: components `G'₁ ∋ x`, `G'₂ ∋ z₁` and `G*₁ ∋ y₁, y₂`
  -- with `G'₁` and `G'₂` both adjacent to `G*₁`.
  let G₀ : Prop := ∃ x₁ y₁ y₂ z₁, H.Reachable x x₁ ∧ G.Adj x₁ y₁ ∧ ¬ P y₁ ∧ H.Reachable y₁ y₂ ∧
    G.Adj y₂ z₁ ∧ P z₁ ∧ ¬ H.Reachable x z₁
  have hconf : G₀ := by
    obtain ⟨p⟩ := hG.preconnected x z
    let T : V → Prop := fun w => G₀ ∨ (P w ∧ H.Reachable x w) ∨
      (¬ P w ∧ ∃ x₁ y, H.Reachable x x₁ ∧ G.Adj x₁ y ∧ H.Reachable y w)
    have hT : ∀ w w', G.Adj w w' → T w → T w' := by
      rintro w w' hww' (h | ⟨hw, hxw⟩ | ⟨hw, x₁, y, hxx₁, hx₁y, hyw⟩)
      · exact Or.inl h
      · by_cases hw' : P w'
        · exact Or.inr (Or.inl ⟨hw', hxw.trans (sideGraph_reachable_of_adj hww'
            ⟨fun _ => hw', fun _ => hw⟩)⟩)
        · exact Or.inr (Or.inr ⟨hw', w, w', hxw, hww', Reachable.refl _⟩)
      · by_cases hw' : P w'
        · by_cases hxw' : H.Reachable x w'
          · exact Or.inr (Or.inl ⟨hw', hxw'⟩)
          · have hy : ¬ P y := fun h => hw ((sideGraph_reachable_side hyw).mp h)
            exact Or.inl ⟨x₁, y, w, w', hxx₁, hx₁y, hy, hyw, hww', hw', hxw'⟩
        · exact Or.inr (Or.inr ⟨hw', x₁, y, hxx₁, hx₁y, hyw.trans
            (sideGraph_reachable_of_adj hww' ⟨fun h => absurd h hw, fun h => absurd h hw'⟩)⟩)
    rcases Walk.propagate hT p (Or.inr (Or.inl ⟨hx, Reachable.refl x⟩)) with
      h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hxz
    · exact absurd hz h
  obtain ⟨x₁, y₁, y₂, z₁, hxx₁, hx₁y₁, hy₁, hy₁y₂, hy₂z₁, hz₁, hxz₁⟩ := hconf
  have hx₁ : P x₁ := (sideGraph_reachable_side hxx₁).mp hx
  have hy₂ : ¬ P y₂ := fun h => hy₁ ((sideGraph_reachable_side hy₁y₂).mpr h)
  -- By Claim A, `y₁` is a common neighbour of every vertex of `G'₁` and of `z₁`.
  have hz₁y₁ : G.Adj z₁ y₁ :=
    claimA hP (Reachable.refl z₁) hy₁y₂.symm (fun h => hy₂ (h.mp hz₁)) hy₂z₁.symm
  have hcomm : ∀ x'', H.Reachable x x'' → G.metamourGraph.Adj x'' z₁ := by
    intro x'' hxx''
    have hx'' : P x'' := (sideGraph_reachable_side hxx'').mp hx
    have hx''y₁ : G.Adj x'' y₁ :=
      claimA hP (hxx₁.symm.trans hxx'') (Reachable.refl y₁) (fun h => hy₁ (h.mp hx₁)) hx₁y₁
    -- Claim C: hence `x''` and `z₁` are metamours.
    exact isMetamour_of_not_reachable hx'' hz₁ (fun h => hxz₁ (hxx''.trans h)) hx''y₁ hz₁y₁.symm
  exact ⟨z₁, hz₁, hxz₁, hcomm⟩

/-- **Claim D** (second part). If `G'` (the side `P`) is not connected, then every connected
component of `G'` lies inside one connected component of the metamour graph. (Formulated via
reachability: vertices in the same component of `G'` are reachable in `M`.) -/
theorem claimD (hG : G.Connected) (hP : RespectsMetamours G P)
    (hnconn : ¬ ∀ u v, P u → P v → (G.sideGraph P).Reachable u v) {x x' : V} (hx : P x)
    (hxx' : (G.sideGraph P).Reachable x x') : G.metamourGraph.Reachable x x' := by
  obtain ⟨z, -, -, hcomm⟩ := claimD_witness hG hP hnconn hx
  exact (Adj.reachable (G := G.metamourGraph) (hcomm x (Reachable.refl x))).trans
    (Adj.reachable (G := G.metamourGraph) (hcomm x' hxx')).symm

/-- **Claims E and F, core argument.** If every connected component of `G'` lies inside one
connected component of `M` (Claim D), then all vertices of `G'` lie in one connected component
of `M`.

The paper uses a shortest path between the two vertices and shows that it alternates between `G'`
and `G*` (Claim E). We argue along an arbitrary walk instead: consecutive visits of `G'` are either
in the same component of `G'` (then Claim D applies) or they have a common neighbour in `G*`
and are therefore metamours. -/
theorem metamour_reachable_of_claimD (hG : G.Connected) (hP : RespectsMetamours G P)
    (hD : ∀ x x', P x → (G.sideGraph P).Reachable x x' → G.metamourGraph.Reachable x x')
    {x z : V} (hx : P x) (hz : P z) : G.metamourGraph.Reachable x z := by
  set H := G.sideGraph P
  set M := G.metamourGraph
  obtain ⟨p⟩ := hG.preconnected x z
  let S : V → Prop := fun w => (P w ∧ M.Reachable x w) ∨
    (¬ P w ∧ ∃ x₁ y, P x₁ ∧ M.Reachable x x₁ ∧ G.Adj x₁ y ∧ H.Reachable y w)
  have hS : ∀ w w', G.Adj w w' → S w → S w' := by
    rintro w w' hww' (⟨hw, hxw⟩ | ⟨hw, x₁, y, hx₁, hxx₁, hx₁y, hyw⟩)
    · by_cases hw' : P w'
      · exact Or.inl ⟨hw', hxw.trans (hD w w' hw (sideGraph_reachable_of_adj hww'
          ⟨fun _ => hw', fun _ => hw⟩))⟩
      · exact Or.inr ⟨hw', w, w', hw, hxw, hww', Reachable.refl _⟩
    · by_cases hw' : P w'
      · have hy : ¬ P y := fun h => hw ((sideGraph_reachable_side hyw).mp h)
        have hx₁w : G.Adj x₁ w := claimA hP (Reachable.refl x₁) hyw
          (fun h => hy (h.mp hx₁)) hx₁y
        refine Or.inl ⟨hw', hxx₁.trans ?_⟩
        by_cases hr : H.Reachable x₁ w'
        · exact hD x₁ w' hx₁ hr
        · exact Adj.reachable (G := M) (isMetamour_of_not_reachable hx₁ hw' hr hx₁w hww')
      · exact Or.inr ⟨hw', x₁, y, hx₁, hxx₁, hx₁y, hyw.trans
          (sideGraph_reachable_of_adj hww' ⟨fun h => absurd h hw, fun h => absurd h hw'⟩)⟩
  rcases Walk.propagate hS p (Or.inl ⟨hx, Reachable.refl x⟩) with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hz h

/-- Being metamours means being reachable in the metamour graph, so splits defined via
reachability in the metamour graph respect metamours. -/
theorem respectsMetamours_reachable (x : V) :
    RespectsMetamours G (fun w => G.metamourGraph.Reachable x w) := fun _ _ h =>
  ⟨fun hu => hu.trans (Adj.reachable (G := G.metamourGraph) h),
    fun hv => hv.trans (Adj.reachable (G := G.metamourGraph) h.symm)⟩

/-- If `M` is not connected (and `V` is nonempty), there are two vertices that are not reachable
from each other in `M`. -/
theorem exists_not_reachable_of_not_connected [Nonempty V] {H : SimpleGraph V}
    (h : ¬ H.Connected) : ∃ x y, ¬ H.Reachable x y := by
  by_contra hcon
  push Not at hcon
  exact h ⟨hcon⟩

/-- **Theorem 3.20(b)**, conclusion as in the paper (in the form of Proposition 2.12(a)).
Let `G` be connected with disconnected metamour graph `M`. If `G[V(Mᵢ)]` is connected for some
connected component `Mᵢ` of `M`, then `Gᶜ = M`, i.e. `G = M̄₁ ∇ ⋯ ∇ M̄ₜ`. -/
theorem theorem320b (hG : G.Connected) (hM : ¬ G.metamourGraph.Connected)
    (c : G.metamourGraph.ConnectedComponent)
    (hc : (G.induce {v | G.metamourGraph.connectedComponentMk v = c}).Connected) :
    Gᶜ = G.metamourGraph := by
  have : Nonempty V := hG.nonempty
  let M := G.metamourGraph
  let P : V → Prop := fun v => M.connectedComponentMk v = c
  have hP : RespectsMetamours G P := fun u v h => by
    simp only [P, ConnectedComponent.connectedComponentMk_eq_of_adj (G := M) h]
  have hconn : ∀ u v, P u → P v → (G.sideGraph P).Reachable u v := by
    intro u v hu hv
    have hr := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    let φ : G.induce {v | M.connectedComponentMk v = c} →g G.sideGraph P :=
      ⟨Subtype.val, fun {a b} h => ⟨h, by
        have ha : P a.1 := a.2
        have hb : P b.1 := b.2
        exact ⟨fun _ => hb, fun _ => ha⟩⟩⟩
    exact hr.map φ
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  obtain ⟨b, hb⟩ : ∃ b, ¬ P b := by
    obtain ⟨x, y, hxy⟩ := exists_not_reachable_of_not_connected hM
    by_contra hcon
    push Not at hcon
    apply hxy
    exact ConnectedComponent.exact ((hcon x).trans (hcon y).symm)
  exact compl_eq_metamourGraph_of_join ha hb (claimB hG hP hconn)

/-- **Theorem 3.20(c′), corrected (Claim F).** Let `G` be connected with disconnected metamour
graph `M` such that `Gᶜ ≠ M`. Then `M` has at most two connected components: if `x` and `y` are
not reachable from each other in `M`, then every vertex is reachable from `x` or from `y`. -/
theorem theorem320c (hG : G.Connected) (hc : Gᶜ ≠ G.metamourGraph) {x y : V}
    (hxy : ¬ G.metamourGraph.Reachable x y) (z : V) :
    G.metamourGraph.Reachable x z ∨ G.metamourGraph.Reachable y z := by
  set M := G.metamourGraph
  by_contra hz
  push Not at hz
  let P : V → Prop := fun w => M.Reachable x w ∨ M.Reachable y w
  have hP : RespectsMetamours G P := fun u v h =>
    or_congr (respectsMetamours_reachable x u v h) (respectsMetamours_reachable y u v h)
  have hxP : P x := Or.inl (Reachable.refl x)
  have hyP : P y := Or.inr (Reachable.refl y)
  have hzP : ¬ P z := fun h => h.elim hz.1 hz.2
  -- `G'` is not connected, as otherwise `G` is a join by Claim B and `Gᶜ = M`.
  have hnconn : ¬ ∀ u v, P u → P v → (G.sideGraph P).Reachable u v := fun hconn =>
    hc (compl_eq_metamourGraph_of_join hxP hzP (claimB hG hP hconn))
  exact hxy (metamour_reachable_of_claimD hG hP (fun _ _ => claimD hG hP hnconn) hxP hyP)

/-- **Theorem 3.20, corrected trichotomy.** Let `G` be a connected graph and `M` its metamour
graph. Then exactly one of the following holds:
* (a) `M` is connected;
* (b′) `M` is not connected and `Gᶜ = M` (i.e. `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `t ≥ 2`);
* (c′) `M` is not connected, `Gᶜ ≠ M`, and `M` has exactly two connected components.

(Exclusivity is immediate from the shape of the statements.) -/
theorem theorem320 (hG : G.Connected) :
    G.metamourGraph.Connected ∨
    (¬ G.metamourGraph.Connected ∧ Gᶜ = G.metamourGraph) ∨
    (¬ G.metamourGraph.Connected ∧ Gᶜ ≠ G.metamourGraph ∧
      ∃ c₁ c₂ : G.metamourGraph.ConnectedComponent, c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂) := by
  have : Nonempty V := hG.nonempty
  by_cases hM : G.metamourGraph.Connected
  · exact Or.inl hM
  by_cases hc : Gᶜ = G.metamourGraph
  · exact Or.inr (Or.inl ⟨hM, hc⟩)
  refine Or.inr (Or.inr ⟨hM, hc, ?_⟩)
  obtain ⟨x, y, hxy⟩ := exists_not_reachable_of_not_connected hM
  refine ⟨G.metamourGraph.connectedComponentMk x, G.metamourGraph.connectedComponentMk y,
    fun h => hxy (ConnectedComponent.exact h), fun c => ?_⟩
  induction c using ConnectedComponent.ind with
  | h z =>
    rcases theorem320c hG hc hxy z with h | h
    · exact Or.inl (ConnectedComponent.sound h).symm
    · exact Or.inr (ConnectedComponent.sound h).symm

end SimpleGraph
