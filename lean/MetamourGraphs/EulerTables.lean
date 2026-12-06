module

public import MetamourGraphs.EulerGraphs
public import Mathlib.Tactic.IntervalCases

/-!
# The tables of not necessarily connected graphs (remarks in Section 3)

Via the Euler transform (`numAll_eq_euler`) and the counts of connected graphs
(Corollaries 3.7, 3.11 and 3.18):

* `table_m'_eq_one`: `m'₌₁(2n)` for `n = 1, …, 18`;
* `table_m'_le_one`: `m'≤₁(n)` for `n = 1, …, 13`;
* `table_m'_eq_two`: `m'₌₂(n)` for `n = 1, …, 18`.
-/

@[expose] public section

namespace SimpleGraph

/-- `m'₌₁(n)`: unlabeled, not necessarily connected `1`-metamour-regular graphs. -/
noncomputable def numOneMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.IsMetamourRegular 1)

/-- `m'≤₁(n)`: unlabeled, not necessarily connected graphs with maximum metamour-degree `≤ 1`. -/
noncomputable def numMaxOne (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => ∀ v, G.metamourDegree v ≤ 1)

/-- `m'₌₂(n)`: unlabeled, not necessarily connected `2`-metamour-regular graphs. -/
noncomputable def numTwoMetamourRegular (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraphs n fun G => G.IsMetamourRegular 2)

/-- The numbers `m₌₁(k)` (Corollary 3.7), computably. -/
def cOne (k : ℕ) : ℕ := if k = 4 then 2 else if k % 2 = 0 ∧ 6 ≤ k then 1 else 0

/-- The numbers `m≤₁(k)` (Corollary 3.11), computably. -/
def cMaxOne (k : ℕ) : ℕ := if k ≤ 2 then 1 else k / 2 + 1 + if k = 4 then 1 else 0

/-- The numbers `m₌₂(k)` for `k ≤ 20` (Corollary 3.18). -/
def cTwo (k : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 1, 11, 9, 7, 5, 6, 7, 10, 11, 14, 18, 22, 26, 34, 40, 50].getD k 0

theorem numOneMetamourRegular_eq_euler (n : ℕ) : numOneMetamourRegular n = Nat.euler cOne n := by
  rw [show numOneMetamourRegular n = numAll (· = 1) n from rfl, numAll_eq_euler]
  refine Nat.euler_congr fun k _ _ => ?_
  rw [show numConn (· = 1) k = numConnectedOneMetamourRegular k from rfl, corollary37, cOne]
  simp only [Nat.even_iff]

theorem numMaxOne_eq_euler (n : ℕ) : numMaxOne n = Nat.euler cMaxOne n := by
  rw [show numMaxOne n = numAll (· ≤ 1) n from rfl, numAll_eq_euler]
  refine Nat.euler_congr fun k hk _ => ?_
  rw [show numConn (· ≤ 1) k = numConnectedMaxOne k from rfl, cMaxOne]
  by_cases h : k ≤ 2
  · simp only [h, ↓reduceIte]
    exact numConnectedMaxOne_of_le_two hk h
  · simp only [h, ↓reduceIte]
    exact numConnectedMaxOne_eq (by omega)

theorem numTwoMetamourRegular_eq_euler {n : ℕ} (hn : n ≤ 20) :
    numTwoMetamourRegular n = Nat.euler cTwo n := by
  rw [show numTwoMetamourRegular n = numAll (· = 2) n from rfl, numAll_eq_euler]
  refine Nat.euler_congr fun k hk1 hk => ?_
  rw [show numConn (· = 2) k = numConnectedTwoMetamourRegular k from rfl]
  have h := corollary318_table
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, Nat.reduceAdd] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, -⟩ := h
  have hk' : k ≤ 20 := by omega
  interval_cases k
  all_goals first
    | exact h1
    | exact h2
    | exact h3
    | exact h4
    | exact h5
    | exact h6
    | exact h7
    | exact h8
    | exact h9
    | exact h10
    | exact h11
    | exact h12
    | exact h13
    | exact h14
    | exact h15
    | exact h16
    | exact h17
    | exact h18
    | exact h19
    | exact h20

/-- **Remark after Corollary 3.7.** `m'₌₁(2n)` for `n = 1, …, 18`. -/
theorem table_m'_eq_one :
    (List.range' 1 18).map (fun n => numOneMetamourRegular (2 * n)) =
      [0, 2, 1, 4, 3, 8, 7, 15, 15, 27, 29, 48, 53, 82, 94, 137, 160, 225] := by
  simp only [numOneMetamourRegular_eq_euler, Nat.euler_eq_eulerFast]
  decide +kernel

/-- **Remark after Corollary 3.11.** `m'≤₁(n)` for `n = 1, …, 13`. -/
theorem table_m'_le_one :
    (List.range' 1 13).map numMaxOne = [1, 2, 4, 9, 14, 26, 43, 76, 122, 203, 322, 523, 814] := by
  rw [show numMaxOne = fun n => Nat.eulerFast cMaxOne n n from
    funext fun n => (numMaxOne_eq_euler n).trans (Nat.euler_eq_eulerFast _ _)]
  decide +kernel

/-- **Remark after Corollary 3.18.** `m'₌₂(n)` for `n = 1, …, 18`. -/
theorem table_m'_eq_two :
    (List.range' 1 18).map numTwoMetamourRegular =
      [0, 0, 0, 0, 1, 11, 9, 7, 5, 7, 18, 85, 117, 141, 143, 179, 277, 667] := by
  rw [List.map_congr_left (g := fun n => Nat.eulerFast cTwo n n) fun n hn => by
    rw [List.mem_range'_1] at hn
    exact (numTwoMetamourRegular_eq_euler (by omega)).trans (Nat.euler_eq_eulerFast _ _)]
  decide +kernel

end SimpleGraph
