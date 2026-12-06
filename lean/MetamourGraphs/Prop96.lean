module

public import MetamourGraphs.Prop96Small

/-!
# Proposition 9.6: 2-metamour-regular graphs with connected metamour graph

The proof differs from the paper's (Lemmas 9.1–9.5): after labelling the vertices along the
metamour cycle (`SimpleGraph.CycMet`), we distinguish

* all degrees `≤ 2`: then `G` is a cycle (`CycMet.ndeg_eq_two`), of odd length since its
  metamour graph is connected;
* a vertex `z` of maximum degree `≥ 3` with a vertex at distance `≥ 3`: impossible
  (`CycMet.false_of_far`);
* a vertex `z` of maximum degree `≥ 3` adjacent to all vertices but `z ± 1`: then `Gᶜ` is the
  metamour graph for `N ≥ 9` (`CycMet.compl_eq_metamourGraph_of_full`), and by an exhaustive
  check also for `N = 8`;

and the orders `N ≤ 7` are classified exhaustively (`MetamourGraphs.Prop96Small`).
-/

@[expose] public section

namespace SimpleGraph

open scoped Fin.CommRing

theorem cycleGraph_adj_iff' {N : ℕ} [NeZero N] (hN : 2 ≤ N) {v w : Fin N} :
    (cycleGraph N).Adj v w ↔ w = v - 1 ∨ w = v + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact cycleGraph_adj_iff

section Fin

variable {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)}

/-- Proposition 9.6 for `N ≥ 8`, for graphs labelled along their metamour cycle. -/
theorem CycMet.eight_le (hC : CycMet G) (hN : 8 ≤ N) (hG : G.Connected) :
    (Odd N ∧ Nonempty (G ≃g cycleGraph N)) ∨ Gᶜ = G.metamourGraph := by
  by_cases hΔ : ∀ v, G.ndeg v ≤ 2
  · -- `G` is a cycle
    left
    obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hG (hC.ndeg_eq_two hΔ)
    rw [Fintype.card_fin] at e
    refine ⟨?_, ⟨e⟩⟩
    have hMc : G.metamourGraph.Connected := by
      have : G.metamourGraph = cycleGraph N := by
        ext i j
        rw [metamourGraph_adj, hC, cycleGraph_adj_iff' (by omega), or_comm]
      rw [this]
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      exact connected_cycleGraph_add_one
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
    exact cycleGraph_metamourGraph_connected_iff.mp (e.metamourGraph.connected_iff.mp hMc)
  · push Not at hΔ
    obtain ⟨v₀, hv₀⟩ := hΔ
    obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ G.ndeg ⟨v₀, Finset.mem_univ _⟩
    have hzmax : ∀ v, G.ndeg v ≤ G.ndeg z := fun v => hz v (Finset.mem_univ _)
    have h3 : 3 ≤ G.ndeg z := by
      have := hzmax v₀
      omega
    right
    by_cases hfar : ∃ v, v ≠ z ∧ ¬ G.Adj z v ∧ v ≠ z + 1 ∧ v ≠ z - 1
    · obtain ⟨v, h₁, h₂, h₃, h₄⟩ := hfar
      exact (hC.false_of_far (by omega) hG hzmax h3 h₁ h₂ h₃ h₄).elim
    have hfull : ∀ v, v ≠ z → v ≠ z + 1 → v ≠ z - 1 → G.Adj z v := by
      intro v h₁ h₂ h₃
      by_contra h
      exact hfar ⟨v, h₁, h, h₂, h₃⟩
    rcases hN.eq_or_lt with h8 | h9
    · subst h8
      rw [(Iso.comap (Equiv.addRight z) G).compl_eq_metamourGraph_iff]
      refine compl_eq_of_cycMet_8r _ (hC.comap_addRight z) fun v h0 h1 h2 => ?_
      change G.Adj (0 + z) (v + z)
      rw [zero_add]
      exact hfull _ (fun e => h0 (by linear_combination e)) (fun e => h1 (by linear_combination e))
        (fun e => h2 (by linear_combination e))
    · exact hC.compl_eq_metamourGraph_of_full h9 hfull

/-- Proposition 9.6 for graphs labelled along their metamour cycle. -/
theorem CycMet.prop96 (hC : CycMet G) (hG : G.Connected) :
    5 ≤ N ∧
      ((Odd N ∧ Nonempty (G ≃g cycleGraph N)) ∨ Gᶜ = G.metamourGraph ∨
        G.IsOneOf [H6a, H6b, H6c] ∨ G.IsOneOf [H7a, H7b]) := by
  have hN3 := hC.three_le
  rcases (by omega : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ 8 ≤ N) with
    rfl | rfl | rfl | rfl | rfl | hN
  · exact (false_of_cycMet_3 G hC).elim
  · exact (false_of_cycMet_4 G hC).elim
  · exact ⟨le_rfl, Or.inr (Or.inl (compl_eq_of_cycMet_5 G hC))⟩
  · refine ⟨by norm_num, ?_⟩
    rcases classify_cycMet_6 G hC with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · refine ⟨by norm_num, ?_⟩
    rcases classify_cycMet_7 G hC with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨by decide, h⟩
    · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨by omega, ?_⟩
    rcases hC.eight_le hN hG with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end Fin

variable {V : Type*} {G : SimpleGraph V}

/-- **Proposition 9.6.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices whose
metamour graph is `C_n` (i.e. connected). Then `n ≥ 5` and one of
* (a) `G = C_n` and `n` is odd,
* (b) `G = C̄_n` (formalised as: `G` is the complement of its metamour graph `C_n`),
* (c) `G ∈ {H₆ᵃ, H₆ᵇ, H₆ᶜ, H₇ᵃ, H₇ᵇ}`
holds. -/
theorem prop96 [Fintype V] (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hM : G.metamourGraph.Connected) :
    5 ≤ Fintype.card V ∧
      ((Odd (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        Gᶜ = G.metamourGraph ∨
        G.IsOneOf [H6a, H6b, H6c] ∨ G.IsOneOf [H7a, H7b]) := by
  have := hG.nonempty
  have h3 : 3 ≤ Fintype.card V := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, y, hwy, hs⟩ := Set.ncard_eq_two.mp (h₂ v)
    have hw : G.IsMetamour v w := by
      have : w ∈ ({w, y} : Set V) := by simp
      rw [← hs] at this
      exact this
    have hy : G.IsMetamour v y := by
      have : y ∈ ({w, y} : Set V) := by simp
      rw [← hs] at this
      exact this
    exact three_le_card_of_ne hw.ne hy.ne hwy
  -- the metamour graph is a cycle
  have hreg : ∀ v, (G.metamourGraph.neighborSet v).ncard = 2 := fun v => h₂ v
  obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hM hreg
  generalize hN : Fintype.card V = N at e h3 ⊢
  have : NeZero N := ⟨by omega⟩
  -- label the vertices along the metamour cycle
  let f : Fin N ≃ V := e.toEquiv.symm
  have hC : CycMet (G.comap f) := by
    intro i j
    rw [← (Iso.comap f G).isMetamour_iff]
    change G.metamourGraph.Adj (e.symm i) (e.symm j) ↔ _
    rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply, cycleGraph_adj_iff' (by omega),
      or_comm]
  obtain ⟨h5, hcases⟩ := hC.prop96 ((Iso.comap f G).connected_iff.mpr hG)
  refine ⟨h5, ?_⟩
  rcases hcases with ⟨hodd, ⟨e'⟩⟩ | h | ⟨H, hH, ⟨e'⟩⟩ | ⟨H, hH, ⟨e'⟩⟩
  · exact Or.inl ⟨hodd, ⟨(Iso.comap f G).symm.trans e'⟩⟩
  · exact Or.inr (Or.inl ((Iso.comap f G).compl_eq_metamourGraph_iff.mpr h))
  · exact Or.inr (Or.inr (Or.inl ⟨H, hH, ⟨(Iso.comap f G).symm.trans e'⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨H, hH, ⟨(Iso.comap f G).symm.trans e'⟩⟩))

end SimpleGraph
