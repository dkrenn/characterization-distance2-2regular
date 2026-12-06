module

public import MetamourGraphs.Corollaries
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Lemmas 9.1–9.5

The paper uses Lemmas 9.1–9.5 to prove Proposition 9.6. Our proof of Proposition 9.6 does not
need them; here we derive them from Proposition 9.6 (`prop96`). For this we need:

* `SimpleGraph.ContainsCycle G n`: `G` contains a cycle of length `n` (an injective homomorphism
  `C_n → G`);
* a cycle through all vertices forces minimum degree `≥ 2` (`two_le_ncard_of_containsCycle`);
* `C̄_n` contains a cycle of length `n` for `n ≥ 5` (`compl_cycleGraph_containsCycle`);
* explicit cycles of length `n` in `H₆ᶜ` and `H₇ᵇ`.

In all lemmas, "the metamour graph equals `C_n`" is the hypothesis
`Nonempty (G.metamourGraph ≃g cycleGraph n)`.
-/

@[expose] public section

namespace SimpleGraph

open scoped Fin.CommRing

variable {V W : Type*} {G : SimpleGraph V}

/-- `G` contains a cycle of length `n` (as a subgraph, not necessarily induced). -/
def ContainsCycle (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : cycleGraph n →g G, Function.Injective f

theorem ContainsCycle.of_iso {H : SimpleGraph W} {n : ℕ} (e : G ≃g H) (h : G.ContainsCycle n) :
    H.ContainsCycle n := by
  obtain ⟨f, hf⟩ := h
  exact ⟨e.toEmbedding.toHom.comp f, fun a b hab => hf (e.injective hab)⟩

theorem containsCycle_cycleGraph (n : ℕ) : (cycleGraph n).ContainsCycle n :=
  ⟨Hom.id, Function.injective_id⟩

/-- A cycle through all vertices forces every vertex to have at least two neighbours. -/
theorem two_le_ncard_of_containsCycle [Fintype V] (h3 : 3 ≤ Fintype.card V)
    (h : G.ContainsCycle (Fintype.card V)) (v : V) : 2 ≤ (G.neighborSet v).ncard := by
  obtain ⟨f, hf⟩ := h
  generalize hN : Fintype.card V = N at f hf h3
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [hN]⟩
  obtain ⟨i, rfl⟩ := hbij.2 v
  have h1 : (cycleGraph (m + 3)).Adj i (i + 1) := cycleGraph_adj_iff.mpr (Or.inr rfl)
  have h2 : (cycleGraph (m + 3)).Adj i (i - 1) := cycleGraph_adj_iff.mpr (Or.inl rfl)
  have hne : f (i + 1) ≠ f (i - 1) := by
    intro h
    have := hf h
    have h' : (2 : Fin (m + 3)) = 0 := by linear_combination this
    exact fin_ofNat_ne_zero 2 (by decide) (by omega) h'
  exact le_ndeg_two (f.map_adj h1) (f.map_adj h2) hne

/-! ### A cycle of length `n` in `C̄_n` -/

/-- Position of the `i`-th vertex of a Hamiltonian cycle of `C̄_n` (`n ≥ 5`). For odd `n` this is
`2i mod n`; for even `n = 2m` it is `0, 2, …, 2m − 2, 1, 2m − 1, 2m − 3, …, 3`. -/
def hamVal (n i : ℕ) : ℕ :=
  if n % 2 = 1 then (if 2 * i < n then 2 * i else 2 * i - n)
  else (if 2 * i < n then 2 * i else if 2 * i = n then 1 else 2 * n + 1 - 2 * i)

theorem hamVal_lt {n i : ℕ} (h5 : 5 ≤ n) (hi : i < n) : hamVal n i < n := by
  unfold hamVal
  split_ifs <;> omega

theorem hamVal_injective {n i k : ℕ} (hi : i < n) (hk : k < n) (h : hamVal n i = hamVal n k) :
    i = k := by
  unfold hamVal at h
  split_ifs at h <;> omega

/-- `succ` on `{0, …, n − 1}`. -/
def cycSucc (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

theorem hamVal_far {n i : ℕ} (h5 : 5 ≤ n) (hi : i < n) :
    hamVal n (cycSucc n i) ≠ hamVal n i ∧
      hamVal n (cycSucc n i) ≠ cycSucc n (hamVal n i) ∧
      hamVal n i ≠ cycSucc n (hamVal n (cycSucc n i)) := by
  have := hamVal_lt h5 hi
  unfold cycSucc
  by_cases hin : i + 1 = n
  · simp only [hin, ite_true]
    unfold hamVal
    split_ifs <;> omega
  · simp only [hin, ite_false]
    unfold hamVal
    split_ifs <;> omega

theorem fin_eq_add_one_iff_val {N : ℕ} [NeZero N] {a b : Fin N} :
    b = a + 1 ↔ b.val = cycSucc N a.val := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  rw [Fin.ext_iff, Fin.val_add_one, cycSucc]
  by_cases h : a = Fin.last m
  · subst h; simp
  · have : a.val ≠ m := fun h' => h (Fin.ext h')
    simp [h, this]

/-- **`C̄_n` contains a cycle of length `n`** for `n ≥ 5`. -/
theorem compl_cycleGraph_containsCycle {n : ℕ} (h5 : 5 ≤ n) :
    (cycleGraph n)ᶜ.ContainsCycle n := by
  have : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin n := fun i => ⟨hamVal n i.val, hamVal_lt h5 i.isLt⟩
  have hf : Function.Injective f := fun i k h =>
    Fin.ext (hamVal_injective i.isLt k.isLt (congrArg Fin.val h))
  -- adjacency along the cycle
  have key : ∀ a b : Fin n, b = a + 1 → (cycleGraph n)ᶜ.Adj (f a) (f b) := by
    intro a b hb
    rw [fin_eq_add_one_iff_val] at hb
    obtain ⟨h₁, h₂, h₃⟩ := hamVal_far h5 a.isLt
    rw [← hb] at h₁ h₂ h₃
    refine ⟨fun h => h₁ (congrArg Fin.val h).symm, fun hadj => ?_⟩
    rcases (cycleGraph_adj_iff' (by omega)).mp hadj with h | h
    · rw [eq_sub_iff_add_eq, eq_comm, fin_eq_add_one_iff_val] at h
      exact h₃ h
    · rw [fin_eq_add_one_iff_val] at h
      exact h₂ h
  refine ⟨⟨f, fun {a b} hab => ?_⟩, hf⟩
  rcases (cycleGraph_adj_iff' (by omega)).mp hab with h | h
  · rw [eq_sub_iff_add_eq, eq_comm] at h
    exact (key b a h).symm
  · exact key a b h

/-! ### Facts about the exceptional graphs -/

theorem ncard_neighborSet_eq_fdeg {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (v : Fin n) : (H.neighborSet v).ncard = fdeg H v := by
  rw [Set.ncard_eq_toFinset_card']
  unfold fdeg
  congr 1
  ext w
  simp

theorem H6c_containsCycle : H6c.ContainsCycle 6 := by
  have hf : ∀ a b, (cycleGraph 6).Adj a b →
      H6c.Adj ((![0, 2, 5, 4, 1, 3] : Fin 6 → Fin 6) a) ((![0, 2, 5, 4, 1, 3] : Fin 6 → Fin 6) b) := by decide
  have hi : Function.Injective (![0, 2, 5, 4, 1, 3] : Fin 6 → Fin 6) := by decide
  exact ⟨⟨_, fun {a b} h => hf a b h⟩, hi⟩

theorem H7b_containsCycle : H7b.ContainsCycle 7 := by
  have hf : ∀ a b, (cycleGraph 7).Adj a b →
      H7b.Adj ((![0, 2, 6, 5, 3, 1, 4] : Fin 7 → Fin 7) a) ((![0, 2, 6, 5, 3, 1, 4] : Fin 7 → Fin 7) b) := by decide
  have hi : Function.Injective (![0, 2, 6, 5, 3, 1, 4] : Fin 7 → Fin 7) := by decide
  exact ⟨⟨_, fun {a b} h => hf a b h⟩, hi⟩

theorem H6a_deg : (H6a.neighborSet 3).ncard = 1 := by
  rw [ncard_neighborSet_eq_fdeg]; decide
theorem H6b_deg : (H6b.neighborSet 3).ncard = 1 := by
  rw [ncard_neighborSet_eq_fdeg]; decide
theorem H7a_deg : (H7a.neighborSet 3).ncard = 1 := by
  rw [ncard_neighborSet_eq_fdeg]; decide
theorem H7b_deg : (H7b.neighborSet 1).ncard = 3 := by
  rw [ncard_neighborSet_eq_fdeg]; decide
theorem H6c_deg : ∀ v, (H6c.neighborSet v).ncard = 2 ∨ (H6c.neighborSet v).ncard = 3 := by
  intro v
  rw [ncard_neighborSet_eq_fdeg]
  revert v
  decide

/-! ### Common set-up -/

section Setup

variable [Fintype V]

theorem card_eq_of_iso {n : ℕ} {H : SimpleGraph (Fin n)} (e : G ≃g H) : Fintype.card V = n := by
  simpa using Fintype.card_congr e.toEquiv

/-- The case analysis of Proposition 9.6 with the graphs normalised. -/
theorem prop96_cases (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V))) :
    5 ≤ Fintype.card V ∧
      ((Odd (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        Nonempty (G ≃g (cycleGraph (Fintype.card V))ᶜ) ∨
        Nonempty (G ≃g H6a) ∨ Nonempty (G ≃g H6b) ∨ Nonempty (G ≃g H6c) ∨
        Nonempty (G ≃g H7a) ∨ Nonempty (G ≃g H7b)) := by
  obtain ⟨e⟩ := hMC
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hMconn : G.metamourGraph.Connected := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
    rw [hm] at e
    exact e.connected_iff.mpr connected_cycleGraph_add_one
  obtain ⟨h5, h | h | ⟨H, hH, he⟩ | ⟨H, hH, he⟩⟩ := prop96 hG h₂ hMconn
  · exact ⟨h5, Or.inl h⟩
  · refine ⟨h5, Or.inr (Or.inl ⟨?_⟩)⟩
    have hG' : G = G.metamourGraphᶜ := by rw [← h, compl_compl]
    rw [hG']
    exact e.complIso
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · exact ⟨h5, Or.inr (Or.inr (Or.inl he))⟩
    · exact ⟨h5, Or.inr (Or.inr (Or.inr (Or.inl he)))⟩
    · exact ⟨h5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · exact ⟨h5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))⟩
    · exact ⟨h5, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))⟩

omit [Fintype V] in
/-- Degrees in `C_n` are `2`. -/
theorem deg_of_iso_cycle {N : ℕ} (h3 : 3 ≤ N) (e : G ≃g cycleGraph N) (v : V) :
    (G.neighborSet v).ncard = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  rw [← Iso.ncard_neighborSet e v]
  exact cycleGraph_ncard_neighborSet _

omit [Fintype V] in
/-- Degrees in `C̄_n` are `n − 3`. -/
theorem deg_of_iso_compl_cycle {N : ℕ} (h5 : 5 ≤ N) (e : G ≃g (cycleGraph N)ᶜ) (v : V) :
    (G.neighborSet v).ncard = N - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
  rw [← Iso.ncard_neighborSet e v]
  have h₁ := ncard_neighborSet_add_compl (G := cycleGraph (m + 5)) (e v)
  have h₂ : ((cycleGraph (m + 5)).neighborSet (e v)).ncard = 2 :=
    cycleGraph_ncard_neighborSet (n := m + 2) _
  simp only [Fintype.card_fin] at h₁
  omega

end Setup

/-! ### The lemmas -/

variable [Fintype V]

/-- **Lemma 9.1.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices whose
metamour graph equals `C_n`, that is not a tree and that does not contain a cycle of length `n`.
Then `G ∈ {H₆ᵃ, H₆ᵇ, H₇ᵃ}`. (The hypothesis "not a tree" is not needed.) -/
theorem lemma91 (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V))) (_hT : ¬ G.IsTree)
    (hC : ¬ G.ContainsCycle (Fintype.card V)) :
    G.IsOneOf [H6a, H6b] ∨ G.IsOneOf [H7a] := by
  obtain ⟨h5, hcases⟩ := prop96_cases hG h₂ hMC
  rcases hcases with ⟨-, he⟩ | he | he | he | he | he | he <;> obtain ⟨e⟩ := he
  · exact absurd ((containsCycle_cycleGraph _).of_iso e.symm) hC
  · exact absurd ((compl_cycleGraph_containsCycle h5).of_iso e.symm) hC
  · exact Or.inl ⟨H6a, by simp, ⟨e⟩⟩
  · exact Or.inl ⟨H6b, by simp, ⟨e⟩⟩
  · rw [card_eq_of_iso e] at hC
    exact absurd (H6c_containsCycle.of_iso e.symm) hC
  · exact Or.inr ⟨H7a, by simp, ⟨e⟩⟩
  · rw [card_eq_of_iso e] at hC
    exact absurd (H7b_containsCycle.of_iso e.symm) hC

/-- **Lemma 9.2.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices whose
metamour graph equals `C_n`, that contains a cycle of length `n`, and that has a vertex of degree
larger than `2` and smaller than `n − 3`. Then `G = H₇ᵇ`. -/
theorem lemma92 (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (hC : G.ContainsCycle (Fintype.card V))
    (hv : ∃ v, 2 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard < Fintype.card V - 3) :
    Nonempty (G ≃g H7b) := by
  obtain ⟨v, hv₁, hv₂⟩ := hv
  obtain ⟨h5, hcases⟩ := prop96_cases hG h₂ hMC
  rcases hcases with ⟨-, he⟩ | he | he | he | he | he | he <;> obtain ⟨e⟩ := he
  · have := deg_of_iso_cycle (by omega) e v; omega
  · have := deg_of_iso_compl_cycle h5 e v; omega
  · have := card_eq_of_iso e; omega
  · have := card_eq_of_iso e; omega
  · have := card_eq_of_iso e; omega
  · have := two_le_ncard_of_containsCycle (by omega) hC (e.symm 3)
    rw [Iso.ncard_neighborSet, H7a_deg] at this
    omega
  · exact ⟨e⟩

/-- **Lemma 9.3.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices whose
metamour graph equals `C_n`, that contains a cycle of length `n`, and in which every vertex has
degree `n − 3`. Then `G = C̄_n`. (The cycle of length `n` is not needed.) -/
theorem lemma93 (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (_hC : G.ContainsCycle (Fintype.card V))
    (hd : ∀ v, (G.neighborSet v).ncard = Fintype.card V - 3) :
    Gᶜ = G.metamourGraph ∧ Nonempty (G ≃g (cycleGraph (Fintype.card V))ᶜ) := by
  have h : Gᶜ = G.metamourGraph := ((prop213 h₂).out 1 4).mpr fun v => by rw [hd v]; omega
  obtain ⟨e⟩ := hMC
  refine ⟨h, ⟨?_⟩⟩
  have hG' : G = G.metamourGraphᶜ := by rw [← h, compl_compl]
  rw [hG']
  exact e.complIso

/-- **Lemma 9.4.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices whose
metamour graph equals `C_n`, that contains a cycle of length `n`, and in which every vertex has
degree `2`. Then `G = C_n` and `n` is odd. (The cycle of length `n` is not needed.) -/
theorem lemma94 (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (_hC : G.ContainsCycle (Fintype.card V)) (hd : ∀ v, (G.neighborSet v).ncard = 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) ∧ Odd (Fintype.card V) := by
  obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_regular_two hG hd
  obtain ⟨eM⟩ := hMC
  have h5 := (prop96_cases hG h₂ ⟨eM⟩).1
  refine ⟨⟨e⟩, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 5 := ⟨_, (Nat.sub_add_cancel h5).symm⟩
  rw [hm] at e eM ⊢
  have hMconn : G.metamourGraph.Connected := eM.connected_iff.mpr connected_cycleGraph_add_one
  exact cycleGraph_metamourGraph_connected_iff.mp (e.metamourGraph.connected_iff.mp hMconn)

/-- **Lemma 9.5.** Let `G` be a connected `2`-metamour-regular graph with `n` vertices whose
metamour graph equals `C_n`, that contains a cycle of length `n`, in which every vertex has degree
`2` or `n − 3`, and that has a vertex of degree `2` and a vertex of degree `n − 3`. Then
`G ∈ {C₅, H₆ᶜ}`. -/
theorem lemma95 (hG : G.Connected) (h₂ : G.IsMetamourRegular 2)
    (hMC : Nonempty (G.metamourGraph ≃g cycleGraph (Fintype.card V)))
    (_hC : G.ContainsCycle (Fintype.card V))
    (hd : ∀ v, (G.neighborSet v).ncard = 2 ∨ (G.neighborSet v).ncard = Fintype.card V - 3)
    (h2 : ∃ v, (G.neighborSet v).ncard = 2)
    (hn3 : ∃ v, (G.neighborSet v).ncard = Fintype.card V - 3) :
    Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g H6c) := by
  obtain ⟨v₂, hv₂⟩ := h2
  obtain ⟨v₃, hv₃⟩ := hn3
  obtain ⟨h5, hcases⟩ := prop96_cases hG h₂ hMC
  rcases hcases with ⟨-, he⟩ | he | he | he | he | he | he <;> obtain ⟨e⟩ := he
  · have := deg_of_iso_cycle (by omega) e v₃
    have h5' : Fintype.card V = 5 := by omega
    rw [h5'] at e
    exact Or.inl ⟨e⟩
  · have := deg_of_iso_compl_cycle h5 e v₂
    have h5' : Fintype.card V = 5 := by omega
    rw [h5'] at e
    obtain ⟨f⟩ := compl_cycleGraph_five
    exact Or.inl ⟨e.trans f⟩
  · have hc := card_eq_of_iso e
    have := hd (e.symm 3)
    rw [Iso.ncard_neighborSet, H6a_deg] at this
    omega
  · have hc := card_eq_of_iso e
    have := hd (e.symm 3)
    rw [Iso.ncard_neighborSet, H6b_deg] at this
    omega
  · exact Or.inr ⟨e⟩
  · have hc := card_eq_of_iso e
    have := hd (e.symm 3)
    rw [Iso.ncard_neighborSet, H7a_deg] at this
    omega
  · have hc := card_eq_of_iso e
    have := hd (e.symm 1)
    rw [Iso.ncard_neighborSet, H7b_deg] at this
    omega

end SimpleGraph
