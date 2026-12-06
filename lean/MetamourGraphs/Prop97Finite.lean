module

public import MetamourGraphs.Decide
public import MetamourGraphs.Prop97Sides

/-!
# Proposition 9.7, Claims C, D, E, G, H, I: the finite cases

In each case both sides have explicitly known vertices and internal edges, and the edges between
the sides are determined by the adjacency of side components (Claim A). The resulting graph is
transferred to a graph `sigGraph` on `Fin n`, and the classification of all (at most `512`)
possibilities is done by `decide` (the isomorphism witnesses were computed externally; the kernel
only checks them).

This replaces the paper's case analysis (with its "without loss of generality" renumberings) by
an exhaustive kernel computation.
-/

@[expose] public section

namespace SimpleGraph

/-- A bijection `f : Fin n → V` that matches `G` with a Boolean adjacency function yields an
isomorphism. -/
theorem nonempty_iso_ofBool {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : Fin n → V)
    (hf : Function.Bijective f) (A : Fin n → Fin n → Bool)
    (hA : ∀ i j, i ≠ j → (A i j = true ↔ G.Adj (f i) (f j))) : Nonempty (G ≃g ofBool A) := by
  let e := Equiv.ofBijective f hf
  refine ⟨Iso.symm ⟨e, fun {i j} => ?_⟩⟩
  change G.Adj (f i) (f j) ↔ i ≠ j ∧ (A i j || A j i) = true
  constructor
  · intro h
    have hij : i ≠ j := fun h' => G.irrefl (h' ▸ h)
    exact ⟨hij, by rw [Bool.or_eq_true, hA i j hij]; exact Or.inl h⟩
  · rintro ⟨hij, h⟩
    rw [Bool.or_eq_true, hA i j hij, hA j i (Ne.symm hij)] at h
    exact h.elim id (fun h' => h'.symm)

/-- Claim A as an equivalence: adjacency between the sides only depends on the side
components. -/
theorem cross_iff {V : Type*} {G : SimpleGraph V} {P : V → Prop} (hP : RespectsMetamours G P)
    {a a' b b' : V} (ha : (G.sideGraph P).Reachable a a') (hb : (G.sideGraph P).Reachable b b')
    (hab : ¬ (P a ↔ P b)) : G.Adj a b ↔ G.Adj a' b' := by
  refine ⟨fun h => claimA hP ha hb hab h, fun h => claimA hP ha.symm hb.symm ?_ h⟩
  rw [← sideGraph_reachable_side ha, ← sideGraph_reachable_side hb]
  exact hab


/-- Vertex labels (side, component) for signatures `22` / `22`. -/
def sig_22_22 : List (Bool × ℕ) := [(false, 0), (false, 0), (false, 1), (false, 1), (true, 0), (true, 0), (true, 1), (true, 1)]

/-- Isomorphism witnesses for signatures `22` / `22` (computed externally, checked by `decide`). -/
def wit_22_22 : List (List (Fin 8)) :=
  [[], [], [], [], [], [], [], [0, 1, 6, 7, 3, 4, 2, 5], [], [], [], [0, 1, 6, 7, 2, 5, 3, 4], [], [2, 5, 3, 4, 0, 1, 6, 7], [2, 5, 3, 4, 6, 7, 0, 1], []]

set_option maxRecDepth 100000 in
theorem check_22_22 : ∀ b0 b1 b2 b3 : Bool,
    let H := sigGraph 8 sig_22_22 [[b0, b1], [b2, b3]]
    let σ : Fin 8 → Fin 8 := fun i => (wit_22_22.getD (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat) []).getD i 0
    TwoMMRProp H → NonGenericProp H →
      IsoWitness H (H44a) σ := by
  decide


/-- Vertex labels (side, component) for signatures `22` / `211`. -/
def sig_22_211 : List (Bool × ℕ) := [(false, 0), (false, 0), (false, 1), (false, 1), (true, 0), (true, 0), (true, 1), (true, 2)]

/-- Isomorphism witnesses for signatures `22` / `211` (computed externally, checked by `decide`). -/
def wit_22_211 : List (List (Fin 8)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 5, 6, 2, 3, 7, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 5, 6, 2, 3, 4, 7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

set_option maxRecDepth 100000 in
theorem check_22_211 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let H := sigGraph 8 sig_22_211 [[b0, b1, b2], [b3, b4, b5]]
    let σ : Fin 8 → Fin 8 := fun i => (wit_22_211.getD (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat) []).getD i 0
    TwoMMRProp H → NonGenericProp H →
      IsoWitness H (H44b) σ := by
  decide


/-- Vertex labels (side, component) for signatures `211` / `211`. -/
def sig_211_211 : List (Bool × ℕ) := [(false, 0), (false, 0), (false, 1), (false, 2), (true, 0), (true, 0), (true, 1), (true, 2)]

/-- Isomorphism witnesses for signatures `211` / `211` (computed externally, checked by `decide`). -/
def wit_211_211 : List (List (Fin 8)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 6, 3, 4, 5, 0, 7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 4, 5, 7, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 6, 3, 4, 5, 7, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 4, 5, 0, 7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

set_option maxRecDepth 100000 in
theorem check_211_211 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    let H := sigGraph 8 sig_211_211 [[b0, b1, b2], [b3, b4, b5], [b6, b7, b8]]
    let σ : Fin 8 → Fin 8 := fun i => (wit_211_211.getD (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat) []).getD i 0
    TwoMMRProp H → NonGenericProp H →
      IsoWitness H (H44c) σ := by
  decide


/-- Vertex labels (side, component) for signatures `22` / `111`. -/
def sig_22_111 : List (Bool × ℕ) := [(false, 0), (false, 0), (false, 1), (false, 1), (true, 0), (true, 1), (true, 2)]

/-- Isomorphism witnesses for signatures `22` / `111` (computed externally, checked by `decide`). -/
def wit_22_111 : List (List (Fin 7)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 1, 5, 6, 2, 3, 4], [], [], [], [], [], [], [], [0, 1, 5, 6, 3, 2, 4], [], [], [], [], [], [], [], [0, 1, 5, 6, 2, 3, 4], [], [], [], [], [], [], [], [0, 1, 5, 6, 3, 4, 2], [], [], [], [], [], [], [], [0, 1, 5, 6, 2, 4, 3], [], [], [], [], [], [], [], [0, 1, 5, 6, 4, 2, 3], [], [5, 6, 0, 1, 2, 3, 4], [5, 6, 0, 1, 3, 2, 4], [5, 6, 0, 1, 2, 3, 4], [5, 6, 0, 1, 3, 4, 2], [5, 6, 0, 1, 2, 4, 3], [5, 6, 0, 1, 4, 2, 3], []]

set_option maxRecDepth 100000 in
theorem check_22_111 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let H := sigGraph 7 sig_22_111 [[b0, b1, b2], [b3, b4, b5]]
    let σ : Fin 7 → Fin 7 := fun i => (wit_22_111.getD (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat) []).getD i 0
    TwoMMRProp H → NonGenericProp H →
      IsoWitness H (H43a) σ ∨ IsoWitness H (H43b) σ := by
  decide


/-- Vertex labels (side, component) for signatures `211` / `111`. -/
def sig_211_111 : List (Bool × ℕ) := [(false, 0), (false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]

/-- Isomorphism witnesses for signatures `211` / `111` (computed externally, checked by `decide`). -/
def wit_211_111 : List (List (Fin 7)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 4, 0, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 4, 5, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 6, 3, 0, 4, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 0, 4, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 5, 4, 0], [], [], [], [], [], [], [], [1, 2, 6, 3, 4, 0, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 4, 5, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 0, 5, 4], [], [], [], [], [], [], [], [1, 2, 3, 6, 5, 0, 4], [], [], [], [], [], [], [], [1, 2, 6, 3, 4, 5, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 4, 0, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 2, 3, 6, 0, 4, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

set_option maxRecDepth 100000 in
theorem check_211_111 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    let H := sigGraph 7 sig_211_111 [[b0, b1, b2], [b3, b4, b5], [b6, b7, b8]]
    let σ : Fin 7 → Fin 7 := fun i => (wit_211_111.getD (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat) []).getD i 0
    TwoMMRProp H → NonGenericProp H →
      IsoWitness H (H43c) σ ∨ IsoWitness H (H43d) σ := by
  decide


/-- Vertex labels (side, component) for signatures `111` / `111`. -/
def sig_111_111 : List (Bool × ℕ) := [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)]

/-- Isomorphism witnesses for signatures `111` / `111` (computed externally, checked by `decide`). -/
def wit_111_111 : List (List (Fin 6)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 4, 5, 1, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 4, 5, 1, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 4, 5, 1, 3, 2], [], [], [], [], [], [], [], [], [], [2, 1, 3, 0, 4, 5], [], [2, 1, 3, 0, 4, 5], [], [2, 1, 3, 0, 5, 4], [], [0, 4, 5, 1, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 4, 5, 2, 1, 3], [], [], [], [], [], [], [], [0, 4, 5, 2, 1, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 4, 5, 3, 1, 2], [], [], [2, 1, 3, 4, 0, 5], [2, 1, 3, 4, 0, 5], [], [], [2, 1, 3, 5, 0, 4], [0, 4, 5, 2, 1, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 5, 4, 1, 2, 3], [], [], [], [], [], [], [], [0, 5, 4, 2, 1, 3], [], [], [], [], [], [], [], [1, 2, 3, 0, 4, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 2, 4, 3, 5, 1], [0, 4, 5, 1, 2, 3], [], [], [], [], [], [0, 2, 4, 5, 3, 1], [], [0, 4, 5, 2, 1, 3], [], [3, 1, 2, 0, 4, 5], [3, 1, 2, 4, 0, 5], [2, 1, 3, 0, 4, 5], [], [2, 1, 3, 0, 4, 5], [2, 1, 3, 4, 0, 5], [0, 4, 5, 1, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 4, 5, 2, 3, 1], [], [], [], [], [], [], [], [0, 4, 5, 2, 3, 1], [], [], [], [], [], [], [], [0, 4, 5, 3, 2, 1], [], [], [], [], [2, 1, 3, 4, 5, 0], [2, 1, 3, 4, 5, 0], [2, 1, 3, 5, 4, 0], [0, 4, 5, 2, 3, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 5, 4, 1, 3, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 2, 4, 3, 1, 5], [0, 4, 5, 1, 3, 2], [], [], [], [], [], [], [], [0, 5, 4, 2, 3, 1], [], [], [], [], [], [], [], [1, 2, 3, 0, 5, 4], [], [], [], [0, 2, 4, 5, 1, 3], [], [], [], [0, 4, 5, 2, 3, 1], [], [3, 1, 2, 0, 5, 4], [], [2, 1, 3, 0, 5, 4], [3, 1, 2, 4, 5, 0], [2, 1, 3, 0, 5, 4], [2, 1, 3, 4, 5, 0], [0, 4, 5, 1, 3, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 5, 4, 3, 1, 2], [], [], [], [], [], [0, 2, 4, 1, 3, 5], [], [0, 4, 5, 3, 1, 2], [], [], [], [], [], [], [], [0, 5, 4, 3, 2, 1], [], [], [], [0, 2, 4, 1, 5, 3], [], [], [], [0, 4, 5, 3, 2, 1], [], [], [], [], [], [], [], [1, 2, 3, 5, 0, 4], [], [], [3, 1, 2, 5, 0, 4], [2, 1, 3, 5, 0, 4], [3, 1, 2, 5, 4, 0], [2, 1, 3, 5, 4, 0], [2, 1, 3, 5, 0, 4], [0, 4, 5, 3, 1, 2], [], [], [], [], [], [], [], [], [], [2, 3, 1, 0, 4, 5], [], [2, 3, 1, 0, 4, 5], [], [2, 3, 1, 0, 5, 4], [], [0, 5, 4, 1, 2, 3], [], [], [2, 3, 1, 4, 0, 5], [2, 3, 1, 4, 0, 5], [], [], [2, 3, 1, 5, 0, 4], [0, 5, 4, 2, 1, 3], [], [3, 2, 1, 0, 4, 5], [3, 2, 1, 4, 0, 5], [2, 3, 1, 0, 4, 5], [], [2, 3, 1, 0, 4, 5], [2, 3, 1, 4, 0, 5], [0, 5, 4, 1, 2, 3], [], [], [], [], [2, 3, 1, 4, 5, 0], [2, 3, 1, 4, 5, 0], [2, 3, 1, 5, 4, 0], [0, 5, 4, 2, 3, 1], [], [3, 2, 1, 0, 5, 4], [], [2, 3, 1, 0, 5, 4], [3, 2, 1, 4, 5, 0], [2, 3, 1, 0, 5, 4], [2, 3, 1, 4, 5, 0], [0, 5, 4, 1, 3, 2], [], [], [3, 2, 1, 5, 0, 4], [2, 3, 1, 5, 0, 4], [3, 2, 1, 5, 4, 0], [2, 3, 1, 5, 4, 0], [2, 3, 1, 5, 0, 4], [0, 5, 4, 3, 1, 2], [], [5, 0, 4, 1, 2, 3], [5, 0, 4, 2, 1, 3], [3, 1, 2, 0, 4, 5], [5, 0, 4, 2, 3, 1], [3, 1, 2, 0, 5, 4], [3, 1, 2, 5, 0, 4], []]

set_option maxRecDepth 100000 in
theorem check_111_111 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    let H := sigGraph 6 sig_111_111 [[b0, b1, b2], [b3, b4, b5], [b6, b7, b8]]
    let σ : Fin 6 → Fin 6 := fun i => (wit_111_111.getD (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat) []).getD i 0
    TwoMMRProp H → NonGenericProp H →
      IsoWitness H (cycleGraph 6) σ ∨ IsoWitness H (H33a) σ ∨ IsoWitness H (H33b) σ ∨ IsoWitness H (H33c) σ ∨ IsoWitness H (H33d) σ ∨ IsoWitness H (H33e) σ := by
  decide

theorem case_22_22 {V : Type*} {G : SimpleGraph V} (h₂ : G.IsMetamourRegular 2)
    {P : V → Prop} (hP : RespectsMetamours G P) (hc : Gᶜ ≠ G.metamourGraph)
    {a0 a1 a2 a3 : V} (hA : SideType22 G P a0 a1 a2 a3)
    {c0 c1 c2 c3 : V} (hC : SideType22 G (fun w => ¬ P w) c0 c1 c2 c3) :
    G.IsOneOf [H44a] := by
  classical
  obtain ⟨hcova, da01, da02, da03, da12, da13, da23, ea01, ea23, na02, na03, na12, na13⟩ := hA
  obtain ⟨hcovc, dc01, dc02, dc03, dc12, dc13, dc23, ec01, ec23, nc02, nc03, nc12, nc13⟩ := hC
  have hPa0 : P a0 := (hcova a0).mpr (by simp)
  have hPa1 : P a1 := (hcova a1).mpr (by simp)
  have hPa2 : P a2 := (hcova a2).mpr (by simp)
  have hPa3 : P a3 := (hcova a3).mpr (by simp)
  have hPc0 : ¬ P c0 := (hcovc c0).mpr (by simp)
  have hPc1 : ¬ P c1 := (hcovc c1).mpr (by simp)
  have hPc2 : ¬ P c2 := (hcovc c2).mpr (by simp)
  have hPc3 : ¬ P c3 := (hcovc c3).mpr (by simp)
  let f : Fin 8 → V := ![a0, a1, a2, a3, c0, c1, c2, c3]
  have x0_4 : a0 ≠ c0 := fun h => hPc0 (h ▸ hPa0)
  have x0_5 : a0 ≠ c1 := fun h => hPc1 (h ▸ hPa0)
  have x0_6 : a0 ≠ c2 := fun h => hPc2 (h ▸ hPa0)
  have x0_7 : a0 ≠ c3 := fun h => hPc3 (h ▸ hPa0)
  have x1_4 : a1 ≠ c0 := fun h => hPc0 (h ▸ hPa1)
  have x1_5 : a1 ≠ c1 := fun h => hPc1 (h ▸ hPa1)
  have x1_6 : a1 ≠ c2 := fun h => hPc2 (h ▸ hPa1)
  have x1_7 : a1 ≠ c3 := fun h => hPc3 (h ▸ hPa1)
  have x2_4 : a2 ≠ c0 := fun h => hPc0 (h ▸ hPa2)
  have x2_5 : a2 ≠ c1 := fun h => hPc1 (h ▸ hPa2)
  have x2_6 : a2 ≠ c2 := fun h => hPc2 (h ▸ hPa2)
  have x2_7 : a2 ≠ c3 := fun h => hPc3 (h ▸ hPa2)
  have x3_4 : a3 ≠ c0 := fun h => hPc0 (h ▸ hPa3)
  have x3_5 : a3 ≠ c1 := fun h => hPc1 (h ▸ hPa3)
  have x3_6 : a3 ≠ c2 := fun h => hPc2 (h ▸ hPa3)
  have x3_7 : a3 ≠ c3 := fun h => hPc3 (h ▸ hPa3)
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h da01
    · exact absurd h da02
    · exact absurd h da03
    · exact absurd h x0_4
    · exact absurd h x0_5
    · exact absurd h x0_6
    · exact absurd h x0_7
    · exact absurd h.symm da01
    · rfl
    · exact absurd h da12
    · exact absurd h da13
    · exact absurd h x1_4
    · exact absurd h x1_5
    · exact absurd h x1_6
    · exact absurd h x1_7
    · exact absurd h.symm da02
    · exact absurd h.symm da12
    · rfl
    · exact absurd h da23
    · exact absurd h x2_4
    · exact absurd h x2_5
    · exact absurd h x2_6
    · exact absurd h x2_7
    · exact absurd h.symm da03
    · exact absurd h.symm da13
    · exact absurd h.symm da23
    · rfl
    · exact absurd h x3_4
    · exact absurd h x3_5
    · exact absurd h x3_6
    · exact absurd h x3_7
    · exact absurd h.symm x0_4
    · exact absurd h.symm x1_4
    · exact absurd h.symm x2_4
    · exact absurd h.symm x3_4
    · rfl
    · exact absurd h dc01
    · exact absurd h dc02
    · exact absurd h dc03
    · exact absurd h.symm x0_5
    · exact absurd h.symm x1_5
    · exact absurd h.symm x2_5
    · exact absurd h.symm x3_5
    · exact absurd h.symm dc01
    · rfl
    · exact absurd h dc12
    · exact absurd h dc13
    · exact absurd h.symm x0_6
    · exact absurd h.symm x1_6
    · exact absurd h.symm x2_6
    · exact absurd h.symm x3_6
    · exact absurd h.symm dc02
    · exact absurd h.symm dc12
    · rfl
    · exact absurd h dc23
    · exact absurd h.symm x0_7
    · exact absurd h.symm x1_7
    · exact absurd h.symm x2_7
    · exact absurd h.symm x3_7
    · exact absurd h.symm dc03
    · exact absurd h.symm dc13
    · exact absurd h.symm dc23
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : P w
    · rcases (hcova w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases (hcovc w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  have hA : ∀ i j : Fin 8, i ≠ j → (sigAdj sig_22_22 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2)]] i j = true ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact iff_of_true rfl ea01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_true rfl ea01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na13
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a1 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a1 c3
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_true rfl ea23
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa2)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na13 h.symm)
    · exact iff_of_true rfl ea23.symm
    · exact absurd rfl hij
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a3 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a3 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a3 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a3 c3
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact absurd rfl hij
    · exact iff_of_true rfl ec01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c1 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c1 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c1 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c1 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_true rfl ec01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc13
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_true rfl ec23
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c3 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c3 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c3 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c3 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (sideGraph_reachable_of_adj ec23 ⟨fun h => absurd h hPc2, fun h => absurd h hPc3⟩) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc13 h.symm)
    · exact iff_of_true rfl ec23.symm
    · exact absurd rfl hij
  obtain ⟨e⟩ := nonempty_iso_ofBool f ⟨hinj, hsurj⟩ (fun i j => sigAdj sig_22_22 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2)]] i j) hA
  have h2' : TwoMMRProp (sigGraph 8 sig_22_22 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2)]]) :=
    (twoMMRProp_iff _).mpr (e.isMetamourRegular_iff.mpr h₂)
  have hc' : NonGenericProp (sigGraph 8 sig_22_22 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2)]]) :=
    (nonGenericProp_iff _).mpr (fun h => hc (e.compl_eq_metamourGraph_iff.mp h))
  have := check_22_22 (decide (G.Adj a0 c0)) (decide (G.Adj a0 c2)) (decide (G.Adj a2 c0)) (decide (G.Adj a2 c2)) h2' hc'
  exact ⟨_, List.mem_singleton_self _, ⟨e.trans this.nonempty_iso.some⟩⟩

theorem case_22_211 {V : Type*} {G : SimpleGraph V} (h₂ : G.IsMetamourRegular 2)
    {P : V → Prop} (hP : RespectsMetamours G P) (hc : Gᶜ ≠ G.metamourGraph)
    {a0 a1 a2 a3 : V} (hA : SideType22 G P a0 a1 a2 a3)
    {c0 c1 c2 c3 : V} (hC : SideType211 G (fun w => ¬ P w) c0 c1 c2 c3) :
    G.IsOneOf [H44b] := by
  classical
  obtain ⟨hcova, da01, da02, da03, da12, da13, da23, ea01, ea23, na02, na03, na12, na13⟩ := hA
  obtain ⟨hcovc, dc01, dc02, dc03, dc12, dc13, dc23, ec01, nc02, nc03, nc12, nc13, nc23⟩ := hC
  have hPa0 : P a0 := (hcova a0).mpr (by simp)
  have hPa1 : P a1 := (hcova a1).mpr (by simp)
  have hPa2 : P a2 := (hcova a2).mpr (by simp)
  have hPa3 : P a3 := (hcova a3).mpr (by simp)
  have hPc0 : ¬ P c0 := (hcovc c0).mpr (by simp)
  have hPc1 : ¬ P c1 := (hcovc c1).mpr (by simp)
  have hPc2 : ¬ P c2 := (hcovc c2).mpr (by simp)
  have hPc3 : ¬ P c3 := (hcovc c3).mpr (by simp)
  let f : Fin 8 → V := ![a0, a1, a2, a3, c0, c1, c2, c3]
  have x0_4 : a0 ≠ c0 := fun h => hPc0 (h ▸ hPa0)
  have x0_5 : a0 ≠ c1 := fun h => hPc1 (h ▸ hPa0)
  have x0_6 : a0 ≠ c2 := fun h => hPc2 (h ▸ hPa0)
  have x0_7 : a0 ≠ c3 := fun h => hPc3 (h ▸ hPa0)
  have x1_4 : a1 ≠ c0 := fun h => hPc0 (h ▸ hPa1)
  have x1_5 : a1 ≠ c1 := fun h => hPc1 (h ▸ hPa1)
  have x1_6 : a1 ≠ c2 := fun h => hPc2 (h ▸ hPa1)
  have x1_7 : a1 ≠ c3 := fun h => hPc3 (h ▸ hPa1)
  have x2_4 : a2 ≠ c0 := fun h => hPc0 (h ▸ hPa2)
  have x2_5 : a2 ≠ c1 := fun h => hPc1 (h ▸ hPa2)
  have x2_6 : a2 ≠ c2 := fun h => hPc2 (h ▸ hPa2)
  have x2_7 : a2 ≠ c3 := fun h => hPc3 (h ▸ hPa2)
  have x3_4 : a3 ≠ c0 := fun h => hPc0 (h ▸ hPa3)
  have x3_5 : a3 ≠ c1 := fun h => hPc1 (h ▸ hPa3)
  have x3_6 : a3 ≠ c2 := fun h => hPc2 (h ▸ hPa3)
  have x3_7 : a3 ≠ c3 := fun h => hPc3 (h ▸ hPa3)
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h da01
    · exact absurd h da02
    · exact absurd h da03
    · exact absurd h x0_4
    · exact absurd h x0_5
    · exact absurd h x0_6
    · exact absurd h x0_7
    · exact absurd h.symm da01
    · rfl
    · exact absurd h da12
    · exact absurd h da13
    · exact absurd h x1_4
    · exact absurd h x1_5
    · exact absurd h x1_6
    · exact absurd h x1_7
    · exact absurd h.symm da02
    · exact absurd h.symm da12
    · rfl
    · exact absurd h da23
    · exact absurd h x2_4
    · exact absurd h x2_5
    · exact absurd h x2_6
    · exact absurd h x2_7
    · exact absurd h.symm da03
    · exact absurd h.symm da13
    · exact absurd h.symm da23
    · rfl
    · exact absurd h x3_4
    · exact absurd h x3_5
    · exact absurd h x3_6
    · exact absurd h x3_7
    · exact absurd h.symm x0_4
    · exact absurd h.symm x1_4
    · exact absurd h.symm x2_4
    · exact absurd h.symm x3_4
    · rfl
    · exact absurd h dc01
    · exact absurd h dc02
    · exact absurd h dc03
    · exact absurd h.symm x0_5
    · exact absurd h.symm x1_5
    · exact absurd h.symm x2_5
    · exact absurd h.symm x3_5
    · exact absurd h.symm dc01
    · rfl
    · exact absurd h dc12
    · exact absurd h dc13
    · exact absurd h.symm x0_6
    · exact absurd h.symm x1_6
    · exact absurd h.symm x2_6
    · exact absurd h.symm x3_6
    · exact absurd h.symm dc02
    · exact absurd h.symm dc12
    · rfl
    · exact absurd h dc23
    · exact absurd h.symm x0_7
    · exact absurd h.symm x1_7
    · exact absurd h.symm x2_7
    · exact absurd h.symm x3_7
    · exact absurd h.symm dc03
    · exact absurd h.symm dc13
    · exact absurd h.symm dc23
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : P w
    · rcases (hcova w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases (hcovc w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  have hA : ∀ i j : Fin 8, i ≠ j → (sigAdj sig_22_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)]] i j = true ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact iff_of_true rfl ea01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · show decide (G.Adj a0 c3) = true ↔ G.Adj a0 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0)))
    · exact iff_of_true rfl ea01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na13
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a1 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · show decide (G.Adj a0 c3) = true ↔ G.Adj a1 c3
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_true rfl ea23
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a2 c3) = true ↔ G.Adj a2 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa2)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na13 h.symm)
    · exact iff_of_true rfl ea23.symm
    · exact absurd rfl hij
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a3 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a3 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a3 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a2 c3) = true ↔ G.Adj a3 c3
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc3 (h.mp hPa2)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact absurd rfl hij
    · exact iff_of_true rfl ec01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c1 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c1 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c1 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c1 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_true rfl ec01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc13
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc23
    · show decide (G.Adj a0 c3) = true ↔ G.Adj c3 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c3) = true ↔ G.Adj c3 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c3) = true ↔ G.Adj c3 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c3) = true ↔ G.Adj c3 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc3 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc13 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc23 h.symm)
    · exact absurd rfl hij
  obtain ⟨e⟩ := nonempty_iso_ofBool f ⟨hinj, hsurj⟩ (fun i j => sigAdj sig_22_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)]] i j) hA
  have h2' : TwoMMRProp (sigGraph 8 sig_22_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)]]) :=
    (twoMMRProp_iff _).mpr (e.isMetamourRegular_iff.mpr h₂)
  have hc' : NonGenericProp (sigGraph 8 sig_22_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)]]) :=
    (nonGenericProp_iff _).mpr (fun h => hc (e.compl_eq_metamourGraph_iff.mp h))
  have := check_22_211 (decide (G.Adj a0 c0)) (decide (G.Adj a0 c2)) (decide (G.Adj a0 c3)) (decide (G.Adj a2 c0)) (decide (G.Adj a2 c2)) (decide (G.Adj a2 c3)) h2' hc'
  exact ⟨_, List.mem_singleton_self _, ⟨e.trans this.nonempty_iso.some⟩⟩

theorem case_211_211 {V : Type*} {G : SimpleGraph V} (h₂ : G.IsMetamourRegular 2)
    {P : V → Prop} (hP : RespectsMetamours G P) (hc : Gᶜ ≠ G.metamourGraph)
    {a0 a1 a2 a3 : V} (hA : SideType211 G P a0 a1 a2 a3)
    {c0 c1 c2 c3 : V} (hC : SideType211 G (fun w => ¬ P w) c0 c1 c2 c3) :
    G.IsOneOf [H44c] := by
  classical
  obtain ⟨hcova, da01, da02, da03, da12, da13, da23, ea01, na02, na03, na12, na13, na23⟩ := hA
  obtain ⟨hcovc, dc01, dc02, dc03, dc12, dc13, dc23, ec01, nc02, nc03, nc12, nc13, nc23⟩ := hC
  have hPa0 : P a0 := (hcova a0).mpr (by simp)
  have hPa1 : P a1 := (hcova a1).mpr (by simp)
  have hPa2 : P a2 := (hcova a2).mpr (by simp)
  have hPa3 : P a3 := (hcova a3).mpr (by simp)
  have hPc0 : ¬ P c0 := (hcovc c0).mpr (by simp)
  have hPc1 : ¬ P c1 := (hcovc c1).mpr (by simp)
  have hPc2 : ¬ P c2 := (hcovc c2).mpr (by simp)
  have hPc3 : ¬ P c3 := (hcovc c3).mpr (by simp)
  let f : Fin 8 → V := ![a0, a1, a2, a3, c0, c1, c2, c3]
  have x0_4 : a0 ≠ c0 := fun h => hPc0 (h ▸ hPa0)
  have x0_5 : a0 ≠ c1 := fun h => hPc1 (h ▸ hPa0)
  have x0_6 : a0 ≠ c2 := fun h => hPc2 (h ▸ hPa0)
  have x0_7 : a0 ≠ c3 := fun h => hPc3 (h ▸ hPa0)
  have x1_4 : a1 ≠ c0 := fun h => hPc0 (h ▸ hPa1)
  have x1_5 : a1 ≠ c1 := fun h => hPc1 (h ▸ hPa1)
  have x1_6 : a1 ≠ c2 := fun h => hPc2 (h ▸ hPa1)
  have x1_7 : a1 ≠ c3 := fun h => hPc3 (h ▸ hPa1)
  have x2_4 : a2 ≠ c0 := fun h => hPc0 (h ▸ hPa2)
  have x2_5 : a2 ≠ c1 := fun h => hPc1 (h ▸ hPa2)
  have x2_6 : a2 ≠ c2 := fun h => hPc2 (h ▸ hPa2)
  have x2_7 : a2 ≠ c3 := fun h => hPc3 (h ▸ hPa2)
  have x3_4 : a3 ≠ c0 := fun h => hPc0 (h ▸ hPa3)
  have x3_5 : a3 ≠ c1 := fun h => hPc1 (h ▸ hPa3)
  have x3_6 : a3 ≠ c2 := fun h => hPc2 (h ▸ hPa3)
  have x3_7 : a3 ≠ c3 := fun h => hPc3 (h ▸ hPa3)
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h da01
    · exact absurd h da02
    · exact absurd h da03
    · exact absurd h x0_4
    · exact absurd h x0_5
    · exact absurd h x0_6
    · exact absurd h x0_7
    · exact absurd h.symm da01
    · rfl
    · exact absurd h da12
    · exact absurd h da13
    · exact absurd h x1_4
    · exact absurd h x1_5
    · exact absurd h x1_6
    · exact absurd h x1_7
    · exact absurd h.symm da02
    · exact absurd h.symm da12
    · rfl
    · exact absurd h da23
    · exact absurd h x2_4
    · exact absurd h x2_5
    · exact absurd h x2_6
    · exact absurd h x2_7
    · exact absurd h.symm da03
    · exact absurd h.symm da13
    · exact absurd h.symm da23
    · rfl
    · exact absurd h x3_4
    · exact absurd h x3_5
    · exact absurd h x3_6
    · exact absurd h x3_7
    · exact absurd h.symm x0_4
    · exact absurd h.symm x1_4
    · exact absurd h.symm x2_4
    · exact absurd h.symm x3_4
    · rfl
    · exact absurd h dc01
    · exact absurd h dc02
    · exact absurd h dc03
    · exact absurd h.symm x0_5
    · exact absurd h.symm x1_5
    · exact absurd h.symm x2_5
    · exact absurd h.symm x3_5
    · exact absurd h.symm dc01
    · rfl
    · exact absurd h dc12
    · exact absurd h dc13
    · exact absurd h.symm x0_6
    · exact absurd h.symm x1_6
    · exact absurd h.symm x2_6
    · exact absurd h.symm x3_6
    · exact absurd h.symm dc02
    · exact absurd h.symm dc12
    · rfl
    · exact absurd h dc23
    · exact absurd h.symm x0_7
    · exact absurd h.symm x1_7
    · exact absurd h.symm x2_7
    · exact absurd h.symm x3_7
    · exact absurd h.symm dc03
    · exact absurd h.symm dc13
    · exact absurd h.symm dc23
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : P w
    · rcases (hcova w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases (hcovc w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  have hA : ∀ i j : Fin 8, i ≠ j → (sigAdj sig_211_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)], [decide (G.Adj a3 c0), decide (G.Adj a3 c2), decide (G.Adj a3 c3)]] i j = true ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact iff_of_true rfl ea01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · show decide (G.Adj a0 c3) = true ↔ G.Adj a0 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0)))
    · exact iff_of_true rfl ea01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na13
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a1 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · show decide (G.Adj a0 c3) = true ↔ G.Adj a1 c3
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na23
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a2 c3) = true ↔ G.Adj a2 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa2)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na13 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na23 h.symm)
    · exact absurd rfl hij
    · show decide (G.Adj a3 c0) = true ↔ G.Adj a3 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa3)))
    · show decide (G.Adj a3 c0) = true ↔ G.Adj a3 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa3)))
    · show decide (G.Adj a3 c2) = true ↔ G.Adj a3 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa3)))
    · show decide (G.Adj a3 c3) = true ↔ G.Adj a3 c3
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa3)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c0) = true ↔ G.Adj c0 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact absurd rfl hij
    · exact iff_of_true rfl ec01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c1 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c1 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c1 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c0) = true ↔ G.Adj c1 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (sideGraph_reachable_of_adj ec01 ⟨fun h => absurd h hPc0, fun h => absurd h hPc1⟩) (fun h => hPc0 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact iff_of_true rfl ec01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc13
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c2) = true ↔ G.Adj c2 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc23
    · show decide (G.Adj a0 c3) = true ↔ G.Adj c3 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c3) = true ↔ G.Adj c3 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc3 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c3) = true ↔ G.Adj c3 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c3) = true ↔ G.Adj c3 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc3 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc13 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc23 h.symm)
    · exact absurd rfl hij
  obtain ⟨e⟩ := nonempty_iso_ofBool f ⟨hinj, hsurj⟩ (fun i j => sigAdj sig_211_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)], [decide (G.Adj a3 c0), decide (G.Adj a3 c2), decide (G.Adj a3 c3)]] i j) hA
  have h2' : TwoMMRProp (sigGraph 8 sig_211_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)], [decide (G.Adj a3 c0), decide (G.Adj a3 c2), decide (G.Adj a3 c3)]]) :=
    (twoMMRProp_iff _).mpr (e.isMetamourRegular_iff.mpr h₂)
  have hc' : NonGenericProp (sigGraph 8 sig_211_211 [[decide (G.Adj a0 c0), decide (G.Adj a0 c2), decide (G.Adj a0 c3)], [decide (G.Adj a2 c0), decide (G.Adj a2 c2), decide (G.Adj a2 c3)], [decide (G.Adj a3 c0), decide (G.Adj a3 c2), decide (G.Adj a3 c3)]]) :=
    (nonGenericProp_iff _).mpr (fun h => hc (e.compl_eq_metamourGraph_iff.mp h))
  have := check_211_211 (decide (G.Adj a0 c0)) (decide (G.Adj a0 c2)) (decide (G.Adj a0 c3)) (decide (G.Adj a2 c0)) (decide (G.Adj a2 c2)) (decide (G.Adj a2 c3)) (decide (G.Adj a3 c0)) (decide (G.Adj a3 c2)) (decide (G.Adj a3 c3)) h2' hc'
  exact ⟨_, List.mem_singleton_self _, ⟨e.trans this.nonempty_iso.some⟩⟩

theorem case_22_111 {V : Type*} {G : SimpleGraph V} (h₂ : G.IsMetamourRegular 2)
    {P : V → Prop} (hP : RespectsMetamours G P) (hc : Gᶜ ≠ G.metamourGraph)
    {a0 a1 a2 a3 : V} (hA : SideType22 G P a0 a1 a2 a3)
    {c0 c1 c2 : V} (hC : SideType111 G (fun w => ¬ P w) c0 c1 c2) :
    G.IsOneOf [H43a, H43b] := by
  classical
  obtain ⟨hcova, da01, da02, da03, da12, da13, da23, ea01, ea23, na02, na03, na12, na13⟩ := hA
  obtain ⟨hcovc, dc01, dc02, dc12, nc01, nc02, nc12⟩ := hC
  have hPa0 : P a0 := (hcova a0).mpr (by simp)
  have hPa1 : P a1 := (hcova a1).mpr (by simp)
  have hPa2 : P a2 := (hcova a2).mpr (by simp)
  have hPa3 : P a3 := (hcova a3).mpr (by simp)
  have hPc0 : ¬ P c0 := (hcovc c0).mpr (by simp)
  have hPc1 : ¬ P c1 := (hcovc c1).mpr (by simp)
  have hPc2 : ¬ P c2 := (hcovc c2).mpr (by simp)
  let f : Fin 7 → V := ![a0, a1, a2, a3, c0, c1, c2]
  have x0_4 : a0 ≠ c0 := fun h => hPc0 (h ▸ hPa0)
  have x0_5 : a0 ≠ c1 := fun h => hPc1 (h ▸ hPa0)
  have x0_6 : a0 ≠ c2 := fun h => hPc2 (h ▸ hPa0)
  have x1_4 : a1 ≠ c0 := fun h => hPc0 (h ▸ hPa1)
  have x1_5 : a1 ≠ c1 := fun h => hPc1 (h ▸ hPa1)
  have x1_6 : a1 ≠ c2 := fun h => hPc2 (h ▸ hPa1)
  have x2_4 : a2 ≠ c0 := fun h => hPc0 (h ▸ hPa2)
  have x2_5 : a2 ≠ c1 := fun h => hPc1 (h ▸ hPa2)
  have x2_6 : a2 ≠ c2 := fun h => hPc2 (h ▸ hPa2)
  have x3_4 : a3 ≠ c0 := fun h => hPc0 (h ▸ hPa3)
  have x3_5 : a3 ≠ c1 := fun h => hPc1 (h ▸ hPa3)
  have x3_6 : a3 ≠ c2 := fun h => hPc2 (h ▸ hPa3)
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h da01
    · exact absurd h da02
    · exact absurd h da03
    · exact absurd h x0_4
    · exact absurd h x0_5
    · exact absurd h x0_6
    · exact absurd h.symm da01
    · rfl
    · exact absurd h da12
    · exact absurd h da13
    · exact absurd h x1_4
    · exact absurd h x1_5
    · exact absurd h x1_6
    · exact absurd h.symm da02
    · exact absurd h.symm da12
    · rfl
    · exact absurd h da23
    · exact absurd h x2_4
    · exact absurd h x2_5
    · exact absurd h x2_6
    · exact absurd h.symm da03
    · exact absurd h.symm da13
    · exact absurd h.symm da23
    · rfl
    · exact absurd h x3_4
    · exact absurd h x3_5
    · exact absurd h x3_6
    · exact absurd h.symm x0_4
    · exact absurd h.symm x1_4
    · exact absurd h.symm x2_4
    · exact absurd h.symm x3_4
    · rfl
    · exact absurd h dc01
    · exact absurd h dc02
    · exact absurd h.symm x0_5
    · exact absurd h.symm x1_5
    · exact absurd h.symm x2_5
    · exact absurd h.symm x3_5
    · exact absurd h.symm dc01
    · rfl
    · exact absurd h dc12
    · exact absurd h.symm x0_6
    · exact absurd h.symm x1_6
    · exact absurd h.symm x2_6
    · exact absurd h.symm x3_6
    · exact absurd h.symm dc02
    · exact absurd h.symm dc12
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : P w
    · rcases (hcova w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases (hcovc w).mp hw with rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
  have hA : ∀ i j : Fin 7, i ≠ j → (sigAdj sig_22_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]] i j = true ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact iff_of_true rfl ea01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj a0 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_true rfl ea01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na13
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj a1 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a1 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_true rfl ea23
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj a2 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na13 h.symm)
    · exact iff_of_true rfl ea23.symm
    · exact absurd rfl hij
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a3 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj a3 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a3 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc02
    · show decide (G.Adj a0 c1) = true ↔ G.Adj c1 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj c1 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj c1 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj c1 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc01 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc12
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea23 ⟨fun _ => hPa3, fun _ => hPa2⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc12 h.symm)
    · exact absurd rfl hij
  obtain ⟨e⟩ := nonempty_iso_ofBool f ⟨hinj, hsurj⟩ (fun i j => sigAdj sig_22_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]] i j) hA
  have h2' : TwoMMRProp (sigGraph 7 sig_22_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]]) :=
    (twoMMRProp_iff _).mpr (e.isMetamourRegular_iff.mpr h₂)
  have hc' : NonGenericProp (sigGraph 7 sig_22_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]]) :=
    (nonGenericProp_iff _).mpr (fun h => hc (e.compl_eq_metamourGraph_iff.mp h))
  have := check_22_111 (decide (G.Adj a0 c0)) (decide (G.Adj a0 c1)) (decide (G.Adj a0 c2)) (decide (G.Adj a2 c0)) (decide (G.Adj a2 c1)) (decide (G.Adj a2 c2)) h2' hc'
  rcases this with h0 | h1
  · exact ⟨_, by simp, ⟨e.trans h0.nonempty_iso.some⟩⟩
  · exact ⟨_, by simp, ⟨e.trans h1.nonempty_iso.some⟩⟩

theorem case_211_111 {V : Type*} {G : SimpleGraph V} (h₂ : G.IsMetamourRegular 2)
    {P : V → Prop} (hP : RespectsMetamours G P) (hc : Gᶜ ≠ G.metamourGraph)
    {a0 a1 a2 a3 : V} (hA : SideType211 G P a0 a1 a2 a3)
    {c0 c1 c2 : V} (hC : SideType111 G (fun w => ¬ P w) c0 c1 c2) :
    G.IsOneOf [H43c, H43d] := by
  classical
  obtain ⟨hcova, da01, da02, da03, da12, da13, da23, ea01, na02, na03, na12, na13, na23⟩ := hA
  obtain ⟨hcovc, dc01, dc02, dc12, nc01, nc02, nc12⟩ := hC
  have hPa0 : P a0 := (hcova a0).mpr (by simp)
  have hPa1 : P a1 := (hcova a1).mpr (by simp)
  have hPa2 : P a2 := (hcova a2).mpr (by simp)
  have hPa3 : P a3 := (hcova a3).mpr (by simp)
  have hPc0 : ¬ P c0 := (hcovc c0).mpr (by simp)
  have hPc1 : ¬ P c1 := (hcovc c1).mpr (by simp)
  have hPc2 : ¬ P c2 := (hcovc c2).mpr (by simp)
  let f : Fin 7 → V := ![a0, a1, a2, a3, c0, c1, c2]
  have x0_4 : a0 ≠ c0 := fun h => hPc0 (h ▸ hPa0)
  have x0_5 : a0 ≠ c1 := fun h => hPc1 (h ▸ hPa0)
  have x0_6 : a0 ≠ c2 := fun h => hPc2 (h ▸ hPa0)
  have x1_4 : a1 ≠ c0 := fun h => hPc0 (h ▸ hPa1)
  have x1_5 : a1 ≠ c1 := fun h => hPc1 (h ▸ hPa1)
  have x1_6 : a1 ≠ c2 := fun h => hPc2 (h ▸ hPa1)
  have x2_4 : a2 ≠ c0 := fun h => hPc0 (h ▸ hPa2)
  have x2_5 : a2 ≠ c1 := fun h => hPc1 (h ▸ hPa2)
  have x2_6 : a2 ≠ c2 := fun h => hPc2 (h ▸ hPa2)
  have x3_4 : a3 ≠ c0 := fun h => hPc0 (h ▸ hPa3)
  have x3_5 : a3 ≠ c1 := fun h => hPc1 (h ▸ hPa3)
  have x3_6 : a3 ≠ c2 := fun h => hPc2 (h ▸ hPa3)
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h da01
    · exact absurd h da02
    · exact absurd h da03
    · exact absurd h x0_4
    · exact absurd h x0_5
    · exact absurd h x0_6
    · exact absurd h.symm da01
    · rfl
    · exact absurd h da12
    · exact absurd h da13
    · exact absurd h x1_4
    · exact absurd h x1_5
    · exact absurd h x1_6
    · exact absurd h.symm da02
    · exact absurd h.symm da12
    · rfl
    · exact absurd h da23
    · exact absurd h x2_4
    · exact absurd h x2_5
    · exact absurd h x2_6
    · exact absurd h.symm da03
    · exact absurd h.symm da13
    · exact absurd h.symm da23
    · rfl
    · exact absurd h x3_4
    · exact absurd h x3_5
    · exact absurd h x3_6
    · exact absurd h.symm x0_4
    · exact absurd h.symm x1_4
    · exact absurd h.symm x2_4
    · exact absurd h.symm x3_4
    · rfl
    · exact absurd h dc01
    · exact absurd h dc02
    · exact absurd h.symm x0_5
    · exact absurd h.symm x1_5
    · exact absurd h.symm x2_5
    · exact absurd h.symm x3_5
    · exact absurd h.symm dc01
    · rfl
    · exact absurd h dc12
    · exact absurd h.symm x0_6
    · exact absurd h.symm x1_6
    · exact absurd h.symm x2_6
    · exact absurd h.symm x3_6
    · exact absurd h.symm dc02
    · exact absurd h.symm dc12
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : P w
    · rcases (hcova w).mp hw with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases (hcovc w).mp hw with rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
  have hA : ∀ i j : Fin 7, i ≠ j → (sigAdj sig_211_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)], [decide (G.Adj a3 c0), decide (G.Adj a3 c1), decide (G.Adj a3 c2)]] i j = true ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact iff_of_true rfl ea01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na02
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na03
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj a0 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_true rfl ea01.symm
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na12
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na13
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a1 c0
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj a1 c1
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a1 c2
      exact decide_eq_true_iff.trans (cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na12 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na23
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj a2 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na03 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na13 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na23 h.symm)
    · exact absurd rfl hij
    · show decide (G.Adj a3 c0) = true ↔ G.Adj a3 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa3)))
    · show decide (G.Adj a3 c1) = true ↔ G.Adj a3 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa3)))
    · show decide (G.Adj a3 c2) = true ↔ G.Adj a3 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa3)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c0) = true ↔ G.Adj c0 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc02
    · show decide (G.Adj a0 c1) = true ↔ G.Adj c1 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj c1 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj c1 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c1) = true ↔ G.Adj c1 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc01 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc12
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (sideGraph_reachable_of_adj ea01 ⟨fun _ => hPa1, fun _ => hPa0⟩) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · show decide (G.Adj a3 c2) = true ↔ G.Adj c2 a3
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa3))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc12 h.symm)
    · exact absurd rfl hij
  obtain ⟨e⟩ := nonempty_iso_ofBool f ⟨hinj, hsurj⟩ (fun i j => sigAdj sig_211_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)], [decide (G.Adj a3 c0), decide (G.Adj a3 c1), decide (G.Adj a3 c2)]] i j) hA
  have h2' : TwoMMRProp (sigGraph 7 sig_211_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)], [decide (G.Adj a3 c0), decide (G.Adj a3 c1), decide (G.Adj a3 c2)]]) :=
    (twoMMRProp_iff _).mpr (e.isMetamourRegular_iff.mpr h₂)
  have hc' : NonGenericProp (sigGraph 7 sig_211_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)], [decide (G.Adj a3 c0), decide (G.Adj a3 c1), decide (G.Adj a3 c2)]]) :=
    (nonGenericProp_iff _).mpr (fun h => hc (e.compl_eq_metamourGraph_iff.mp h))
  have := check_211_111 (decide (G.Adj a0 c0)) (decide (G.Adj a0 c1)) (decide (G.Adj a0 c2)) (decide (G.Adj a2 c0)) (decide (G.Adj a2 c1)) (decide (G.Adj a2 c2)) (decide (G.Adj a3 c0)) (decide (G.Adj a3 c1)) (decide (G.Adj a3 c2)) h2' hc'
  rcases this with h0 | h1
  · exact ⟨_, by simp, ⟨e.trans h0.nonempty_iso.some⟩⟩
  · exact ⟨_, by simp, ⟨e.trans h1.nonempty_iso.some⟩⟩

theorem case_111_111 {V : Type*} {G : SimpleGraph V} (h₂ : G.IsMetamourRegular 2)
    {P : V → Prop} (hP : RespectsMetamours G P) (hc : Gᶜ ≠ G.metamourGraph)
    {a0 a1 a2 : V} (hA : SideType111 G P a0 a1 a2)
    {c0 c1 c2 : V} (hC : SideType111 G (fun w => ¬ P w) c0 c1 c2) :
    Nonempty (G ≃g cycleGraph 6) ∨ G.IsOneOf [H33a, H33b, H33c, H33d, H33e] := by
  classical
  obtain ⟨hcova, da01, da02, da12, na01, na02, na12⟩ := hA
  obtain ⟨hcovc, dc01, dc02, dc12, nc01, nc02, nc12⟩ := hC
  have hPa0 : P a0 := (hcova a0).mpr (by simp)
  have hPa1 : P a1 := (hcova a1).mpr (by simp)
  have hPa2 : P a2 := (hcova a2).mpr (by simp)
  have hPc0 : ¬ P c0 := (hcovc c0).mpr (by simp)
  have hPc1 : ¬ P c1 := (hcovc c1).mpr (by simp)
  have hPc2 : ¬ P c2 := (hcovc c2).mpr (by simp)
  let f : Fin 6 → V := ![a0, a1, a2, c0, c1, c2]
  have x0_3 : a0 ≠ c0 := fun h => hPc0 (h ▸ hPa0)
  have x0_4 : a0 ≠ c1 := fun h => hPc1 (h ▸ hPa0)
  have x0_5 : a0 ≠ c2 := fun h => hPc2 (h ▸ hPa0)
  have x1_3 : a1 ≠ c0 := fun h => hPc0 (h ▸ hPa1)
  have x1_4 : a1 ≠ c1 := fun h => hPc1 (h ▸ hPa1)
  have x1_5 : a1 ≠ c2 := fun h => hPc2 (h ▸ hPa1)
  have x2_3 : a2 ≠ c0 := fun h => hPc0 (h ▸ hPa2)
  have x2_4 : a2 ≠ c1 := fun h => hPc1 (h ▸ hPa2)
  have x2_5 : a2 ≠ c2 := fun h => hPc2 (h ▸ hPa2)
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h da01
    · exact absurd h da02
    · exact absurd h x0_3
    · exact absurd h x0_4
    · exact absurd h x0_5
    · exact absurd h.symm da01
    · rfl
    · exact absurd h da12
    · exact absurd h x1_3
    · exact absurd h x1_4
    · exact absurd h x1_5
    · exact absurd h.symm da02
    · exact absurd h.symm da12
    · rfl
    · exact absurd h x2_3
    · exact absurd h x2_4
    · exact absurd h x2_5
    · exact absurd h.symm x0_3
    · exact absurd h.symm x1_3
    · exact absurd h.symm x2_3
    · rfl
    · exact absurd h dc01
    · exact absurd h dc02
    · exact absurd h.symm x0_4
    · exact absurd h.symm x1_4
    · exact absurd h.symm x2_4
    · exact absurd h.symm dc01
    · rfl
    · exact absurd h dc12
    · exact absurd h.symm x0_5
    · exact absurd h.symm x1_5
    · exact absurd h.symm x2_5
    · exact absurd h.symm dc02
    · exact absurd h.symm dc12
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : P w
    · rcases (hcova w).mp hw with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rcases (hcovc w).mp hw with rfl | rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hA : ∀ i j : Fin 6, i ≠ j → (sigAdj sig_111_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a1 c0), decide (G.Adj a1 c1), decide (G.Adj a1 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]] i j = true ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na02
    · show decide (G.Adj a0 c0) = true ↔ G.Adj a0 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0)))
    · show decide (G.Adj a0 c1) = true ↔ G.Adj a0 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0)))
    · show decide (G.Adj a0 c2) = true ↔ G.Adj a0 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na01 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) na12
    · show decide (G.Adj a1 c0) = true ↔ G.Adj a1 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa1)))
    · show decide (G.Adj a1 c1) = true ↔ G.Adj a1 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa1)))
    · show decide (G.Adj a1 c2) = true ↔ G.Adj a1 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa1)))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => na12 h.symm)
    · exact absurd rfl hij
    · show decide (G.Adj a2 c0) = true ↔ G.Adj a2 c0
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2)))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj a2 c1
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2)))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj a2 c2
      exact decide_eq_true_iff.trans (cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2)))
    · show decide (G.Adj a0 c0) = true ↔ G.Adj c0 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a1 c0) = true ↔ G.Adj c0 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa1))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c0) = true ↔ G.Adj c0 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc0 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc01
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc02
    · show decide (G.Adj a0 c1) = true ↔ G.Adj c1 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a1 c1) = true ↔ G.Adj c1 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa1))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c1) = true ↔ G.Adj c1 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc1 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc01 h.symm)
    · exact absurd rfl hij
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) nc12
    · show decide (G.Adj a0 c2) = true ↔ G.Adj c2 a0
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa0))).trans (G.adj_comm _ _))
    · show decide (G.Adj a1 c2) = true ↔ G.Adj c2 a1
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa1))).trans (G.adj_comm _ _))
    · show decide (G.Adj a2 c2) = true ↔ G.Adj c2 a2
      exact decide_eq_true_iff.trans ((cross_iff hP (Reachable.refl _) (Reachable.refl _) (fun h => hPc2 (h.mp hPa2))).trans (G.adj_comm _ _))
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc02 h.symm)
    · exact iff_of_false (by show ¬ (false = true); exact Bool.false_ne_true) (fun h => nc12 h.symm)
    · exact absurd rfl hij
  obtain ⟨e⟩ := nonempty_iso_ofBool f ⟨hinj, hsurj⟩ (fun i j => sigAdj sig_111_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a1 c0), decide (G.Adj a1 c1), decide (G.Adj a1 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]] i j) hA
  have h2' : TwoMMRProp (sigGraph 6 sig_111_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a1 c0), decide (G.Adj a1 c1), decide (G.Adj a1 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]]) :=
    (twoMMRProp_iff _).mpr (e.isMetamourRegular_iff.mpr h₂)
  have hc' : NonGenericProp (sigGraph 6 sig_111_111 [[decide (G.Adj a0 c0), decide (G.Adj a0 c1), decide (G.Adj a0 c2)], [decide (G.Adj a1 c0), decide (G.Adj a1 c1), decide (G.Adj a1 c2)], [decide (G.Adj a2 c0), decide (G.Adj a2 c1), decide (G.Adj a2 c2)]]) :=
    (nonGenericProp_iff _).mpr (fun h => hc (e.compl_eq_metamourGraph_iff.mp h))
  have := check_111_111 (decide (G.Adj a0 c0)) (decide (G.Adj a0 c1)) (decide (G.Adj a0 c2)) (decide (G.Adj a1 c0)) (decide (G.Adj a1 c1)) (decide (G.Adj a1 c2)) (decide (G.Adj a2 c0)) (decide (G.Adj a2 c1)) (decide (G.Adj a2 c2)) h2' hc'
  rcases this with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl ⟨e.trans h0.nonempty_iso.some⟩
  · exact Or.inr ⟨_, by simp, ⟨e.trans h1.nonempty_iso.some⟩⟩
  · exact Or.inr ⟨_, by simp, ⟨e.trans h2.nonempty_iso.some⟩⟩
  · exact Or.inr ⟨_, by simp, ⟨e.trans h3.nonempty_iso.some⟩⟩
  · exact Or.inr ⟨_, by simp, ⟨e.trans h4.nonempty_iso.some⟩⟩
  · exact Or.inr ⟨_, by simp, ⟨e.trans h5.nonempty_iso.some⟩⟩

end SimpleGraph
