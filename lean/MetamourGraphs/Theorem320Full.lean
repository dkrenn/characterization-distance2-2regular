module

public import MetamourGraphs.Foundations

/-!
# Theorem 3.20: the full (corrected) statement

`MetamourGraphs.Theorem320` contains the corrected trichotomy. Here we add

* `theorem320_exactlyOne`: the three cases (a), (b), (c) of the paper (formulated via the induced
  subgraphs `G[V(Mᵢ)]`) are exhaustive and mutually exclusive;
* `theorem320b_full`: in case (b), `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `t ≥ 2`, plus all statements of
  Proposition 2.12;
* the statements (c)(i)–(vi) for the corrected case (c′): `M` is disconnected and `Gᶜ ≠ M`
  (this case is contained in case (c) of the paper; in case (c) with `Gᶜ = M` the conclusions
  of the paper fail, see `theorem320c_counterexample` (the octahedron)).

Moreover, statement (c)(v) of the paper is **only true for components on the same side**, i.e.
lying in the same connected component of `M` (this is what Claim C of the proof shows). For two
components on different sides it fails: `theorem320cv_counterexample` (the graph `H₄,₄ᵃ`).

`GM` (the graph `G` after deleting all edges between different components of `M`) is
`SimpleGraph.splitGraph G`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `G_M = G[V(M₁)] ∪ ⋯ ∪ G[V(Mₜ)]`: `G` without the edges between different connected
components of its metamour graph. -/
def splitGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.metamourGraph.Reachable u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

theorem splitGraph_adj {u v : V} :
    G.splitGraph.Adj u v ↔ G.Adj u v ∧ G.metamourGraph.Reachable u v := Iff.rfl

theorem splitGraph_reachable_metamour {u v : V} (h : G.splitGraph.Reachable u v) :
    G.metamourGraph.Reachable u v :=
  Reachable.propagate (H := G.splitGraph) (S := fun x => G.metamourGraph.Reachable u x)
    (fun _ _ hxy hx => hx.trans hxy.2) h (Reachable.refl u)

/-- **Theorem 3.20, exhaustiveness and exclusivity** of the cases as formulated in the paper. -/
theorem theorem320_exactlyOne :
    let a := G.metamourGraph.Connected
    let b := ¬ G.metamourGraph.Connected ∧
      ∃ c : G.metamourGraph.ConnectedComponent, (G.induce c.supp).Connected
    let c := ¬ G.metamourGraph.Connected ∧
      ∀ c : G.metamourGraph.ConnectedComponent, ¬ (G.induce c.supp).Connected
    (a ∨ b ∨ c) ∧ ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (b ∧ c) := by
  intro a b c
  refine ⟨?_, fun h => h.2.1 h.1, fun h => h.2.1 h.1, fun h => ?_⟩
  · by_cases ha : G.metamourGraph.Connected
    · exact Or.inl ha
    · by_cases hb : ∃ c : G.metamourGraph.ConnectedComponent, (G.induce c.supp).Connected
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · push Not at hb
        exact Or.inr (Or.inr ⟨ha, hb⟩)
  · obtain ⟨c, hc⟩ := h.1.2
    exact h.2.2 c hc

/-- **Theorem 3.20(b).** In case (b), `G = M̄₁ ∇ ⋯ ∇ M̄ₜ` with `{M₁, …, Mₜ} = C(M)` and `t ≥ 2`
(and hence all statements of Proposition 2.12 hold). -/
theorem theorem320b_full (hG : G.Connected) (hM : ¬ G.metamourGraph.Connected)
    (c : G.metamourGraph.ConnectedComponent) (hc : (G.induce c.supp).Connected) :
    Gᶜ = G.metamourGraph ∧
      G.IsJoinOf G.metamourGraph.connectedComponentMk G.metamourGraphᶜ ∧
      ∃ c₁ c₂ : G.metamourGraph.ConnectedComponent, c₁ ≠ c₂ := by
  have h := theorem320b hG hM c hc
  have := hG.nonempty
  obtain ⟨x, y, hxy⟩ := exists_not_reachable_of_not_connected hM
  exact ⟨h, isJoinOf_of_compl_eq h, _, _, fun h' => hxy (ConnectedComponent.exact h')⟩

/-- The corrected case (c′) (`M` disconnected and `Gᶜ ≠ M`) is contained in case (c) of the
paper. -/
theorem caseC_of_compl_ne (hG : G.Connected) (hM : ¬ G.metamourGraph.Connected)
    (hc : Gᶜ ≠ G.metamourGraph) :
    ∀ c : G.metamourGraph.ConnectedComponent, ¬ (G.induce c.supp).Connected :=
  fun c h => hc (theorem320b hG hM c h)

/-! ### The set-up of the corrected case (c′) -/

section CaseC

variable (hG : G.Connected) (hM : ¬ G.metamourGraph.Connected) (hc : Gᶜ ≠ G.metamourGraph)
include hG hM hc

omit hG hc in
/-- There is a vertex in the other component of `M`. -/
theorem exists_not_reachable_metamour (x : V) : ∃ y, ¬ G.metamourGraph.Reachable x y := by
  by_contra h
  push Not at h
  have : Nonempty V := ⟨x⟩
  exact hM ⟨fun u v => (h u).symm.trans (h v)⟩

/-- With `P` the component of `x` in `M`, `G_M` is the side graph of the split `P`. -/
theorem splitGraph_eq_sideGraph (x : V) :
    G.splitGraph = G.sideGraph fun w => G.metamourGraph.Reachable x w := by
  obtain ⟨y, hxy⟩ := exists_not_reachable_metamour hM x
  ext u v
  rw [splitGraph_adj, sideGraph_adj]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun hu => hu.trans h, fun hv => hv.trans h.symm⟩,
    fun h => ?_⟩
  by_cases hu : G.metamourGraph.Reachable x u
  · exact hu.symm.trans (h.mp hu)
  · have hv : ¬ G.metamourGraph.Reachable x v := fun hv => hu (h.mpr hv)
    rcases theorem320c hG hc hxy u with h₁ | h₁
    · exact absurd h₁ hu
    rcases theorem320c hG hc hxy v with h₂ | h₂
    · exact absurd h₂ hv
    exact h₁.symm.trans h₂

/-- The side `P` (the component of `x` in `M`) is not connected in `G[V(P)]`. -/
theorem not_side_connected (x : V) :
    ¬ ∀ u v, G.metamourGraph.Reachable x u → G.metamourGraph.Reachable x v →
      (G.sideGraph fun w => G.metamourGraph.Reachable x w).Reachable u v := by
  intro hconn
  obtain ⟨y, hxy⟩ := exists_not_reachable_metamour hM x
  exact hc (compl_eq_metamourGraph_of_join (Reachable.refl x) hxy
    (claimB hG (respectsMetamours_reachable x) hconn))

/-- Every component of `G_M` is completely adjacent to some vertex of the other side. -/
theorem exists_completely_adj (x : V) :
    ∃ y, ¬ G.metamourGraph.Reachable x y ∧ ∀ x', G.splitGraph.Reachable x x' → G.Adj x' y := by
  rw [splitGraph_eq_sideGraph hG hM hc x]
  obtain ⟨z, hxz⟩ := exists_not_reachable_metamour hM x
  obtain ⟨p⟩ := hG.preconnected x z
  obtain ⟨a, b, hxa, hab, hab'⟩ := exists_crossing_edge (P := fun w => G.metamourGraph.Reachable x w)
    p (fun h => hxz (h.mp (Reachable.refl x)))
  have ha : G.metamourGraph.Reachable x a := (sideGraph_reachable_side hxa).mp (Reachable.refl x)
  have hb : ¬ G.metamourGraph.Reachable x b := fun hb => hab' ⟨fun _ => hb, fun _ => ha⟩
  exact ⟨b, hb, fun x' hxx' => claimA (respectsMetamours_reachable x) (hxa.symm.trans hxx')
    (Reachable.refl b) hab' hab⟩

/-- **Theorem 3.20(c)(i)** (corrected case). If every vertex has at most `k` metamours, then every
connected component of `G_M` has at most `k` vertices. -/
theorem theorem320c_i [Finite V] {k : ℕ} (hk : ∀ v, G.metamourDegree v ≤ k)
    (C : G.splitGraph.ConnectedComponent) : C.supp.ncard ≤ k := by
  obtain ⟨x, rfl⟩ := C.exists_rep
  have hP := respectsMetamours_reachable (G := G) x
  obtain ⟨z, -, -, hz⟩ := claimD_witness hG hP (not_side_connected hG hM hc x) (Reachable.refl x)
  have hsub : (G.splitGraph.connectedComponentMk x).supp ⊆ {w | G.IsMetamour z w} := by
    intro w hw
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw
    rw [splitGraph_eq_sideGraph hG hM hc x] at hw
    exact (hz w hw.symm).symm
  exact (Set.ncard_le_ncard hsub).trans (hk z)

/-- **Theorem 3.20(c)(iii)** (corrected case). Every connected component `Gᵢ` of `G_M` satisfies
`Ḡᵢ = M[V(Gᵢ)]`: two distinct vertices of `Gᵢ` are metamours if and only if they are not
adjacent. -/
theorem theorem320c_iii (C : G.splitGraph.ConnectedComponent) {v w : V} (hv : v ∈ C.supp)
    (hw : w ∈ C.supp) (hvw : v ≠ w) : ¬ G.Adj v w ↔ G.IsMetamour v w := by
  refine ⟨fun hn => ?_, fun h => h.not_adj⟩
  obtain ⟨y, -, hy⟩ := exists_completely_adj hG hM hc v
  have hr : G.splitGraph.Reachable v w := by
    rw [ConnectedComponent.mem_supp_iff] at hv hw
    exact ConnectedComponent.exact (hv.trans hw.symm)
  exact isMetamour_iff.mpr ⟨hvw, hn, y, hy v (Reachable.refl v), (hy w hr).symm⟩

/-- **Theorem 3.20(c)(iv)** (corrected case). If two different connected components of `G_M` are
adjacent in `G`, then they are completely adjacent in `G`. -/
theorem theorem320c_iv {C₁ C₂ : G.splitGraph.ConnectedComponent} (hne : C₁ ≠ C₂)
    (hadj : G.SetAdj C₁.supp C₂.supp) : G.SetCompletelyAdj C₁.supp C₂.supp := by
  obtain ⟨a, ha, b, hb, hab⟩ := hadj
  rw [ConnectedComponent.mem_supp_iff] at ha hb
  subst ha hb
  have hnr : ¬ G.metamourGraph.Reachable a b := fun h =>
    hne (ConnectedComponent.sound (Adj.reachable (G := G.splitGraph) ⟨hab, h⟩))
  intro a' ha' b' hb'
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at ha' hb'
  rw [splitGraph_eq_sideGraph hG hM hc a] at ha' hb'
  exact claimA (respectsMetamours_reachable a) ha'.symm hb'.symm
    (fun h => hnr (h.mp (Reachable.refl a))) hab

/-- **Theorem 3.20(c)(v)** (corrected case; **only for components on the same side**, i.e. in
the same component of `M`). If two vertices of different connected components `Gᵢ` and `Gⱼ` of
`G_M` that lie in the same component of `M` have a common neighbour in `G`, then every vertex of
`Gᵢ` is a metamour of every vertex of `Gⱼ`. -/
theorem theorem320c_v {C₁ C₂ : G.splitGraph.ConnectedComponent} (hne : C₁ ≠ C₂) {v w u : V}
    (hv : v ∈ C₁.supp) (hw : w ∈ C₂.supp) (hvw : G.metamourGraph.Reachable v w)
    (hvu : G.Adj v u) (huw : G.Adj u w) :
    ∀ v' ∈ C₁.supp, ∀ w' ∈ C₂.supp, G.IsMetamour v' w' := by
  rw [ConnectedComponent.mem_supp_iff] at hv hw
  subst hv hw
  have hP := respectsMetamours_reachable (G := G) v
  have hS := splitGraph_eq_sideGraph hG hM hc v
  -- the common neighbour is on the other side
  have hu : ¬ G.metamourGraph.Reachable v u := by
    intro hu
    apply hne
    refine ConnectedComponent.sound ?_
    exact (Adj.reachable (G := G.splitGraph) ⟨hvu, hu⟩).trans
      (Adj.reachable (G := G.splitGraph) ⟨huw, hu.symm.trans hvw⟩)
  intro v' hv' w' hw'
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hv' hw'
  have hv'' := hv'
  have hw'' := hw'
  rw [hS] at hv'' hw''
  have hv'u : G.Adj v' u := claimA hP hv''.symm (Reachable.refl u)
    (fun h => hu (h.mp (Reachable.refl v))) hvu
  have hw'u : G.Adj w' u := claimA hP hw''.symm (Reachable.refl u)
    (fun h => hu (h.mp hvw)) huw.symm
  have hmv' := splitGraph_reachable_metamour hv'
  have hmw' := splitGraph_reachable_metamour hw'
  refine isMetamour_iff.mpr ⟨?_, ?_, u, hv'u, hw'u.symm⟩
  · rintro rfl
    exact hne (ConnectedComponent.sound (hv'.symm.trans hw'))
  · intro h
    apply hne
    exact ConnectedComponent.sound (hv'.symm.trans ((Adj.reachable (G := G.splitGraph)
      ⟨h, hmv'.trans (hvw.trans hmw'.symm)⟩).trans hw'))

/-- **Theorem 3.20(c)(ii)** (corrected case). If `G` is `k`-metamour-regular, then every connected
component of `G_M` is a regular graph. -/
theorem theorem320c_ii [Finite V] {k : ℕ} (hk : G.IsMetamourRegular k)
    (C : G.splitGraph.ConnectedComponent) :
    ∃ r, ∀ v ∈ C.supp, (G.splitGraph.neighborSet v).ncard = r := by
  obtain ⟨v₀, rfl⟩ := C.exists_rep
  set S := (G.splitGraph.connectedComponentMk v₀).supp
  have hmemS : ∀ {x}, x ∈ S ↔ G.splitGraph.Reachable v₀ x := by
    intro x
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  let Out := {w | w ∉ S ∧ G.IsMetamour v₀ w}
  -- metamours outside `S` are the same for all vertices of `S`
  have hout : ∀ v ∈ S, ∀ w, w ∉ S → G.IsMetamour v w → ∀ v' ∈ S, G.IsMetamour v' w := by
    intro v hv w hw hvw v' hv'
    obtain ⟨u, hvu, huw⟩ := (isMetamour_iff.mp hvw).2.2
    have hmvw : G.metamourGraph.Reachable v w := Adj.reachable (G := G.metamourGraph) hvw
    have hu : ¬ G.metamourGraph.Reachable v u := by
      intro hu
      apply hw
      refine hmemS.mpr ((hmemS.mp hv).trans ((Adj.reachable (G := G.splitGraph) ⟨hvu, hu⟩).trans
        (Adj.reachable (G := G.splitGraph) ⟨huw, hu.symm.trans hmvw⟩)))
    have hS := splitGraph_eq_sideGraph hG hM hc v
    have hvv' : G.splitGraph.Reachable v v' := (hmemS.mp hv).symm.trans (hmemS.mp hv')
    have hvv'' := hvv'
    rw [hS] at hvv''
    have hv'u : G.Adj v' u := claimA (respectsMetamours_reachable v) hvv'' (Reachable.refl u)
      (fun h => hu (h.mp (Reachable.refl v))) hvu
    refine isMetamour_iff.mpr ⟨?_, ?_, u, hv'u, huw⟩
    · rintro rfl
      exact hw hv'
    · intro h
      apply hw
      exact hmemS.mpr ((hmemS.mp hv').trans (Adj.reachable (G := G.splitGraph)
        ⟨h, (splitGraph_reachable_metamour hvv').symm.trans hmvw⟩))
  have hOut : ∀ v ∈ S, {w | w ∉ S ∧ G.IsMetamour v w} = Out := by
    intro v hv
    ext w
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, hout v hv w hw h v₀ (hmemS.mpr (Reachable.refl _))⟩,
      fun ⟨hw, h⟩ => ⟨hw, hout v₀ (hmemS.mpr (Reachable.refl _)) w hw h v hv⟩⟩
  refine ⟨S.ncard - 1 + Out.ncard - k, fun v hv => ?_⟩
  have hv : v ∈ S := hv
  -- the neighbours of `v` in `G_M` lie in `S`
  have hNS : G.splitGraph.neighborSet v ⊆ S := fun w hw =>
    hmemS.mpr ((hmemS.mp hv).trans (Adj.reachable (G := G.splitGraph) hw))
  have hvN : v ∉ G.splitGraph.neighborSet v := fun h => G.splitGraph.loopless.irrefl v h
  -- metamours of `v` inside `S`
  have hin : {w | w ∈ S ∧ G.IsMetamour v w} = S \ insert v (G.splitGraph.neighborSet v) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, mem_neighborSet, not_or]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun e => h.ne e.symm, fun h' => h.not_adj h'.1⟩
    · rintro ⟨hw, hne, hn⟩
      refine ⟨hw, (theorem320c_iii hG hM hc _ hv hw (Ne.symm hne)).mp fun h => hn ⟨h, ?_⟩⟩
      exact splitGraph_reachable_metamour ((hmemS.mp hv).symm.trans (hmemS.mp hw))
  have hsplit : {w | G.IsMetamour v w} =
      {w | w ∈ S ∧ G.IsMetamour v w} ∪ {w | w ∉ S ∧ G.IsMetamour v w} := by
    ext w
    by_cases hw : w ∈ S <;> simp [hw]
  have hdisj : Disjoint {w | w ∈ S ∧ G.IsMetamour v w} {w | w ∉ S ∧ G.IsMetamour v w} :=
    Set.disjoint_left.mpr fun w h₁ h₂ => h₂.1 h₁.1
  have hkv := hk v
  rw [metamourDegree, hsplit, Set.ncard_union_eq hdisj, hin, hOut v hv,
    Set.ncard_sdiff (Set.insert_subset hv hNS), Set.ncard_insert_of_notMem hvN] at hkv
  have hle : (G.splitGraph.neighborSet v).ncard + 1 ≤ S.ncard := by
    rw [← Set.ncard_insert_of_notMem hvN]
    exact Set.ncard_le_ncard (Set.insert_subset hv hNS)
  omega

/-- **Theorem 3.20(c)(vi)** (corrected case). Let every vertex have at most `k` metamours. If a
connected component `Gᵢ` of `G_M` is adjacent in `G` to another connected component `Gⱼ`
consisting of `k − d` vertices, then the vertices of `Gᵢ` have neighbours in at most `d + 2`
components of `G_M` other than `Gᵢ` (including `Gⱼ`). Formulated as
`#{components adjacent to Gᵢ} + |Gⱼ| ≤ k + 2`. -/
theorem theorem320c_vi [Finite V] {k : ℕ} (hk : ∀ v, G.metamourDegree v ≤ k)
    {C Cj : G.splitGraph.ConnectedComponent} (hCj : Cj ≠ C) (hadj : G.SetAdj C.supp Cj.supp) :
    {C' | C' ≠ C ∧ G.SetAdj C.supp C'.supp}.ncard + Cj.supp.ncard ≤ k + 2 := by
  classical
  have : Finite G.splitGraph.ConnectedComponent :=
    Finite.of_surjective G.splitGraph.connectedComponentMk fun C => C.exists_rep
  set A := {C' | C' ≠ C ∧ G.SetAdj C.supp C'.supp}
  have hCjA : Cj ∈ A := ⟨hCj, hadj⟩
  by_contra hlt
  push Not at hlt
  have hCjk := theorem320c_i hG hM hc hk Cj
  -- a second component `C₂ ∈ A`
  obtain ⟨C₂, hC₂A, hC₂j⟩ : ∃ C₂ ∈ A, C₂ ≠ Cj := by
    by_contra h
    push Not at h
    have : A ⊆ {Cj} := fun C' hC' => h C' hC'
    have := Set.ncard_le_ncard this
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨vs, hvs⟩ := C₂.exists_rep
  have hvs' : vs ∈ C₂.supp := hvs
  -- the components in `A` all lie on the side opposite to `C`
  obtain ⟨x, hxC⟩ := C.exists_rep
  have hxmem : x ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hxC
  have hopp : ∀ C' ∈ A, ∀ w ∈ C'.supp, ¬ G.metamourGraph.Reachable x w := by
    rintro C' ⟨hne, a, ha, b, hb, hab⟩ w hw hxw
    have ha' := (ConnectedComponent.mem_supp_iff _ _).mp ha
    have hb' := (ConnectedComponent.mem_supp_iff _ _).mp hb
    have hw' := (ConnectedComponent.mem_supp_iff _ _).mp hw
    have hxa : G.splitGraph.Reachable x a := ConnectedComponent.exact (hxC.trans ha'.symm)
    have hbw : G.splitGraph.Reachable b w := ConnectedComponent.exact (hb'.trans hw'.symm)
    have hab' : G.metamourGraph.Reachable a b := (splitGraph_reachable_metamour hxa).symm.trans
      (hxw.trans (splitGraph_reachable_metamour hbw).symm)
    apply hne
    rw [← hb', ← ha']
    exact ConnectedComponent.sound (Adj.reachable (G := G.splitGraph) ⟨hab, hab'⟩).symm
  -- every vertex of a component in `A` other than `C₂` is a metamour of `vs`
  have hmet : ∀ C' ∈ A, C' ≠ C₂ → ∀ w ∈ C'.supp, G.IsMetamour vs w := by
    intro C' hC'A hC'2 w hw
    -- `x` is a common neighbour of `vs` and `w`
    have hxvs : G.Adj x vs := theorem320c_iv hG hM hc hC₂A.1.symm hC₂A.2 x hxmem vs hvs'
    have hxw : G.Adj x w := theorem320c_iv hG hM hc hC'A.1.symm hC'A.2 x hxmem w hw
    have hsame : G.metamourGraph.Reachable vs w := by
      obtain ⟨z, hz⟩ := exists_not_reachable_metamour hM x
      rcases theorem320c hG hc hz vs with h | h
      · exact absurd h (hopp C₂ hC₂A vs hvs')
      rcases theorem320c hG hc hz w with h' | h'
      · exact absurd h' (hopp C' hC'A w hw)
      exact h.symm.trans h'
    exact theorem320c_v hG hM hc (Ne.symm hC'2) hvs' hw hsame hxvs.symm hxw vs hvs' w hw
  -- count: `Cj` and one representative of each other component of `A \ {C₂, Cj}`
  let rep : G.splitGraph.ConnectedComponent → V := fun C' => C'.exists_rep.choose
  have hrep : ∀ C', G.splitGraph.connectedComponentMk (rep C') = C' :=
    fun C' => C'.exists_rep.choose_spec
  let T := rep '' (A \ {C₂, Cj})
  have hTcard : T.ncard = A.ncard - 2 := by
    rw [Set.ncard_image_of_injective _ (fun a b h => by rw [← hrep a, ← hrep b, h]),
      Set.ncard_sdiff (by
        intro C' hC'
        rcases hC' with rfl | rfl
        · exact hC₂A
        · exact hCjA), Set.ncard_pair hC₂j]
  have hdisj : Disjoint Cj.supp T := by
    rw [Set.disjoint_left]
    rintro w hw ⟨C', ⟨-, hC'⟩, rfl⟩
    apply hC'
    rw [ConnectedComponent.mem_supp_iff, hrep] at hw
    exact Or.inr hw
  have hsub : Cj.supp ∪ T ⊆ {w | G.IsMetamour vs w} := by
    rintro w (hw | ⟨C', ⟨hC'A, hC'⟩, rfl⟩)
    · exact hmet Cj hCjA (Ne.symm hC₂j) w hw
    · exact hmet C' hC'A (fun h => hC' (Or.inl h)) _ (hrep C')
  have := (Set.ncard_le_ncard hsub).trans (hk vs)
  rw [Set.ncard_union_eq hdisj, hTcard] at this
  omega

end CaseC

/-! ### Statement (c)(v) of the paper fails for components on different sides -/

/-- **Theorem 3.20(c)(v) as stated in the paper is false.** In `H₄,₄ᵃ` (which is in case (c′),
i.e. connected, `2`-metamour-regular, with disconnected metamour graph and `Gᶜ ≠ M`), the vertices
`0` and `2` lie in different components of `M` (hence of `G_M`) and have the common neighbour `1`,
but they are adjacent and hence not metamours. -/
theorem theorem320cv_counterexample :
    H44a.Connected ∧ H44a.IsMetamourRegular 2 ∧ ¬ H44a.metamourGraph.Connected ∧
      H44aᶜ ≠ H44a.metamourGraph ∧
      H44a.splitGraph.connectedComponentMk 0 ≠ H44a.splitGraph.connectedComponentMk 2 ∧
      H44a.Adj 0 1 ∧ H44a.Adj 1 2 ∧ ¬ H44a.IsMetamour 0 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := H44a_props
  -- the set `{0, 1, 6, 7}` is closed under the metamour relation
  let S : Fin 8 → Prop := fun v => v = 0 ∨ v = 1 ∨ v = 6 ∨ v = 7
  have hS : ∀ v w, H44a.IsMetamour v w → (S v → S w) := by
    intro v w h
    rw [isMetamour_iff] at h
    revert v w
    decide
  have hnr : ¬ H44a.metamourGraph.Reachable 0 2 := by
    intro h
    have := Reachable.propagate (S := S) (fun x y hxy hx => hS x y hxy hx) h (Or.inl rfl)
    revert this
    decide
  have h02 : H44a.Adj 0 2 := by decide
  refine ⟨h₁, h₂, fun hc => hnr (hc.preconnected 0 2), h₃, fun h => hnr ?_, by decide, by decide,
    fun h => h.not_adj h02⟩
  exact splitGraph_reachable_metamour (ConnectedComponent.exact h)

end SimpleGraph
