module

public import MetamourGraphs.Decide

/-!
# Proposition 9.6: exhaustive checks for small orders

Graphs on `Fin n` (`n ≤ 7`, and `n = 8` with vertex `0` adjacent to all vertices but `±1`) whose
metamour graph contains the cycle `0, 1, …, n − 1`: all `2`-metamour-regular ones that are not
generic are isomorphic to `C₇`, `H₆ᵃ`, `H₆ᵇ`, `H₆ᶜ`, `H₇ᵃ` or `H₇ᵇ`. Checked by `decide`; the
isomorphism witnesses were computed externally.
-/

@[expose] public section

namespace SimpleGraph

/-- Adjacency given by a list of fixed edges and a list of free pairs with bits. -/
def pairAdj (fixed free : List (ℕ × ℕ)) (bits : List Bool) (i j : ℕ) : Bool :=
  if (i, j) ∈ fixed ∨ (j, i) ∈ fixed then true
  else match free.idxOf? (i, j), free.idxOf? (j, i) with
    | some k, _ => bits.getD k false
    | none, some k => bits.getD k false
    | none, none => false

def pairGraph (n : ℕ) (fixed free : List (ℕ × ℕ)) (bits : List Bool) : SimpleGraph (Fin n) :=
  ofBool fun i j => pairAdj fixed free bits i j

instance (n : ℕ) (fixed free : List (ℕ × ℕ)) (bits : List Bool) :
    DecidableRel (pairGraph n fixed free bits).Adj :=
  inferInstanceAs (DecidableRel (ofBool _).Adj)

/-- Consecutive vertices `i`, `i + 1` have a common neighbour. -/
def CycMetProp {n : ℕ} [NeZero n] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Prop :=
  ∀ i : Fin n, ∃ u, H.Adj i u ∧ H.Adj u (i + 1)

instance {n : ℕ} [NeZero n] (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    Decidable (CycMetProp H) :=
  inferInstanceAs (Decidable (∀ _, _))

def fixed96_3 : List (ℕ × ℕ) := []
def free96_3 : List (ℕ × ℕ) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_3 : let H := pairGraph 3 fixed96_3 free96_3 []
    CycMetProp H → TwoMMRProp H → ¬ NonGenericProp H := by
  decide +kernel

def fixed96_4 : List (ℕ × ℕ) := []
def free96_4 : List (ℕ × ℕ) := [(0, 2), (1, 3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_4 : ∀ b0 b1 : Bool,
    let H := pairGraph 4 fixed96_4 free96_4 [b0, b1]
    CycMetProp H → TwoMMRProp H → ¬ NonGenericProp H := by
  decide +kernel

def fixed96_5 : List (ℕ × ℕ) := []
def free96_5 : List (ℕ × ℕ) := [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_5 : ∀ b0 b1 b2 b3 b4 : Bool,
    let H := pairGraph 5 fixed96_5 free96_5 [b0, b1, b2, b3, b4]
    CycMetProp H → TwoMMRProp H → ¬ NonGenericProp H := by
  decide +kernel

def fixed96_6 : List (ℕ × ℕ) := []
def free96_6 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)]
def wit96_6 : List (ℕ × List (Fin 6)) :=
  [(215, [0, 4, 2, 3, 1, 5]), (223, [1, 5, 0, 4, 2, 3]), (247, [0, 4, 2, 3, 1, 5]), (383, [0, 4, 3, 2, 1, 5]), (442, [3, 1, 5, 0, 4, 2]), (443, [4, 0, 5, 1, 3, 2]), (446, [4, 2, 3, 1, 5, 0]), (471, [1, 3, 2, 4, 0, 5]), (495, [0, 5, 1, 2, 3, 4]), (506, [3, 1, 5, 0, 4, 2]), (509, [3, 2, 1, 5, 0, 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_6 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    let H := pairGraph 6 fixed96_6 free96_6 [b0, b1, b2, b3, b4, b5, b6, b7, b8]
    let σ : Fin 6 → Fin 6 := fun i => ((wit96_6.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (H6a) σ ∨ IsoWitness H (H6b) σ ∨ IsoWitness H (H6c) σ := by
  decide +kernel

def fixed96_7 : List (ℕ × ℕ) := []
def free96_7 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)]
def wit96_7 : List (ℕ × List (Fin 7)) :=
  [(3707, [2, 4, 0, 5, 6, 1, 3]), (5734, [0, 2, 4, 6, 1, 3, 5]), (6959, [1, 3, 2, 4, 0, 5, 6]), (7135, [0, 5, 1, 2, 4, 3, 6]), (7390, [0, 5, 6, 1, 3, 2, 4]), (9703, [0, 4, 2, 3, 1, 6, 5]), (12127, [3, 4, 2, 1, 5, 0, 6]), (12207, [0, 6, 3, 4, 2, 1, 5]), (14157, [2, 3, 1, 6, 5, 0, 4]), (14258, [3, 2, 4, 0, 5, 6, 1]), (14269, [1, 5, 0, 6, 3, 4, 2]), (15092, [3, 1, 6, 5, 0, 4, 2]), (15099, [1, 2, 4, 3, 6, 0, 5]), (15861, [4, 2, 1, 5, 0, 6, 3]), (15866, [4, 3, 6, 0, 5, 1, 2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c0 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, false, false, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * false.toNat + 4096 * false.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c1 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, false, false, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * false.toNat + 4096 * false.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c2 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, false, true, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * false.toNat + 4096 * true.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c3 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, false, true, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * false.toNat + 4096 * true.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c4 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, true, false, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * true.toNat + 4096 * false.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c5 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, true, false, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * true.toNat + 4096 * false.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c6 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, true, true, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * true.toNat + 4096 * true.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c7 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, true, true, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * false.toNat + 2048 * true.toNat + 4096 * true.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, false, false, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * false.toNat + 4096 * false.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c9 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, false, false, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * false.toNat + 4096 * false.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c10 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, false, true, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * false.toNat + 4096 * true.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c11 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, false, true, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * false.toNat + 4096 * true.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c12 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, true, false, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * true.toNat + 4096 * false.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c13 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, true, false, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * true.toNat + 4096 * false.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c14 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, true, true, false]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * true.toNat + 4096 * true.toNat + 8192 * false.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_7_c15 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, true, true, true]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * true.toNat + 2048 * true.toNat + 4096 * true.toNat + 8192 * true.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  decide +kernel

theorem check96_7 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool,
    let H := pairGraph 7 fixed96_7 free96_7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
    let σ : Fin 7 → Fin 7 := fun i => ((wit96_7.lookup (1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat + 512 * b9.toNat + 1024 * b10.toNat + 2048 * b11.toNat + 4096 * b12.toNat + 8192 * b13.toNat)).getD []).getD i 0
    CycMetProp H → TwoMMRProp H → NonGenericProp H → IsoWitness H (cycleGraph 7) σ ∨ IsoWitness H (H7a) σ ∨ IsoWitness H (H7b) σ := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  cases b10 <;> cases b11 <;> cases b12 <;> cases b13
  · exact check96_7_c0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c5 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c8 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c14 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  · exact check96_7_c15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

def fixed96_8r : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)]
def free96_8r : List (ℕ × ℕ) := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 7), (3, 7), (4, 7), (5, 7), (1, 7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check96_8r : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    let H := pairGraph 8 fixed96_8r free96_8r [b0, b1, b2, b3, b4, b5, b6, b7, b8]
    CycMetProp H → TwoMMRProp H → ¬ NonGenericProp H := by
  decide +kernel

end SimpleGraph
