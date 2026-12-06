module

public import MetamourGraphs.TwoRegular

/-!
# Connected 2-regular graphs are cycles

* `SimpleGraph.nonempty_iso_cycleGraph_of_regular_two`: a finite connected `2`-regular graph with
  `n` vertices is isomorphic to `C_n`.
* `SimpleGraph.cycleGraph_metamourGraph_connected_iff`: for `n ≥ 5`, the metamour graph of `C_n` is
  connected if and only if `n` is odd.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- An isomorphism induces an isomorphism of metamour graphs. -/
def Iso.metamourGraph {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    G.metamourGraph ≃g H.metamourGraph :=
  ⟨e.toEquiv, fun {_ _} => e.isMetamour_iff⟩

/-- Isomorphisms preserve degrees (as `Set.ncard`). -/
theorem Iso.ncard_neighborSet {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro h
      exact ⟨e.symm w, by rw [← e.map_adj_iff, e.apply_symm_apply]; exact h,
        e.apply_symm_apply w⟩
    · rintro ⟨u, hu, rfl⟩
      exact e.map_adj_iff.mpr hu
  rw [this, Set.ncard_image_of_injective _ e.injective]

open scoped Fin.CommRing

/-- A finite connected `2`-regular graph with `n` vertices is the cycle `C_n`. -/
theorem nonempty_iso_cycleGraph_of_regular_two [Fintype V] (hG : G.Connected)
    (h : ∀ v, (G.neighborSet v).ncard = 2) : Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hcyc : G.IsCycles := fun v _ => h v
  obtain ⟨v₀⟩ := hG.nonempty
  have hn : (G.neighborSet v₀).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [h v₀]; norm_num)
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (c := G.connectedComponentMk v₀)
      rfl hn
  have hsupp : ∀ w, w ∈ p.support := by
    intro w
    rw [← Walk.mem_verts_toSubgraph, hverts]
    exact ConnectedComponent.sound (hG.preconnected v₀ w).symm
  have h3 := hp.three_le_length
  set L := p.length with hL
  obtain ⟨m, hm⟩ : ∃ m, L = m + 3 := ⟨L - 3, by omega⟩
  -- The vertices of the cycle, indexed by `Fin (m + 3)`.
  let f : Fin (m + 3) → V := fun i => p.getVert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    have := hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
    exact Fin.ext this
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨k, hk, hkL⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupp w)
    by_cases hkL' : k = L
    · refine ⟨0, ?_⟩
      simp only [f, Fin.val_zero, Walk.getVert_zero]
      rw [← hk, hkL', hL, Walk.getVert_length]
    · exact ⟨⟨k, by omega⟩, hk⟩
  have hcard : Fintype.card V = m + 3 := by
    rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_fin]
  -- Consecutive vertices are adjacent.
  have hsucc : ∀ i : Fin (m + 3), G.Adj (f i) (f (i + 1)) := by
    intro i
    have hadj := p.adj_getVert_succ (i := i.val) (by omega)
    by_cases hi : i.val = m + 2
    · have : (i + 1 : Fin (m + 3)) = 0 := by
        ext; rw [Fin.val_add, hi]; simp
      simp only [f, this, Fin.val_zero, Walk.getVert_zero]
      rw [show i.val + 1 = L by omega, hL, Walk.getVert_length] at hadj
      exact hadj
    · have : (i + 1 : Fin (m + 3)).val = i.val + 1 := by
        rw [Fin.val_add]; simp; omega
      simp only [f, this]
      exact hadj
  have hpred : ∀ i : Fin (m + 3), G.Adj (f i) (f (i - 1)) := by
    intro i
    have := hsucc (i - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  -- The neighbours of `f i` are exactly `f (i - 1)` and `f (i + 1)`.
  have hnb : ∀ i j, G.Adj (f i) (f j) ↔ j = i - 1 ∨ j = i + 1 := by
    intro i j
    have hne : f (i - 1) ≠ f (i + 1) := by
      intro he
      have := hinj he
      have h2 : (2 : Fin (m + 3)) = 0 := by linear_combination -this
      exact fin_ofNat_ne_zero 2 (by decide) (by omega) h2
    have hN : G.neighborSet (f i) = {f (i - 1), f (i + 1)} := by
      obtain ⟨a, ha⟩ := exists_eq_pair_of_mem (h (f i)) (show f (i - 1) ∈ G.neighborSet (f i)
        from hpred i)
      have : f (i + 1) ∈ G.neighborSet (f i) := hsucc i
      rw [ha] at this ⊢
      rcases this with h' | h'
      · exact absurd h'.symm hne
      · simp only [Set.mem_singleton_iff] at h'; rw [h']
    constructor
    · intro hij
      have : f j ∈ G.neighborSet (f i) := hij
      rw [hN] at this
      rcases this with h' | h'
      · exact Or.inl (hinj h')
      · simp only [Set.mem_singleton_iff] at h'; exact Or.inr (hinj h')
    · rintro (rfl | rfl)
      · exact hpred i
      · exact hsucc i
  let e : Fin (m + 3) ≃ V := Equiv.ofBijective f ⟨hinj, hsurj⟩
  rw [hcard]
  refine ⟨Iso.symm ⟨e, fun {i j} => ?_⟩⟩
  change G.Adj (f i) (f j) ↔ _
  rw [hnb]
  exact (cycleGraph_adj_iff (n := m + 1)).symm

/-! ### The metamour graph of a cycle -/

/-- In `C_n` with `n ≥ 5`, vertices reachable in the metamour graph from `0` are exactly the
even multiples `2k`. -/
theorem cycleGraph_metamourGraph_reachable_two_mul {n : ℕ} (k : ℕ) :
    (cycleGraph (n + 5)).metamourGraph.Reachable 0 (2 * (k : Fin (n + 5))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans (Adj.reachable ?_)
    rw [metamourGraph_adj, cycleGraph_isMetamour_iff]
    left; push_cast; ring

/-- For `n ≥ 5`, the metamour graph of `C_n` is connected if and only if `n` is odd. -/
theorem cycleGraph_metamourGraph_connected_iff {n : ℕ} :
    (cycleGraph (n + 5)).metamourGraph.Connected ↔ Odd (n + 5) := by
  constructor
  · intro hc
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    -- For even `n`, the parity of a vertex is invariant along metamour edges.
    have h2val : ((2 : Fin (n + 5)) : ℕ) = 2 := by
      show 2 % (n + 5) = 2; exact Nat.mod_eq_of_lt (by omega)
    have hadd : ∀ v : Fin (n + 5), (v + 2).val % 2 = v.val % 2 := by
      intro v
      obtain ⟨r, hr⟩ := heven
      have hv := v.isLt
      rw [Fin.val_add, h2val]
      rcases Nat.lt_or_ge (v.val + 2) (n + 5) with h' | h'
      · rw [Nat.mod_eq_of_lt h']; omega
      · have : (v.val + 2) % (n + 5) = v.val + 2 - (n + 5) := by
          rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
        rw [this]; omega
    have hpar : ∀ v w : Fin (n + 5), (cycleGraph (n + 5)).metamourGraph.Adj v w →
        (v.val % 2 = w.val % 2) := by
      intro v w hvw
      rw [metamourGraph_adj, cycleGraph_isMetamour_iff] at hvw
      rcases hvw with rfl | rfl
      · exact (hadd v).symm
      · have := hadd (v - 2)
        rw [sub_add_cancel] at this
        exact this
    have := Reachable.propagate (S := fun w : Fin (n + 5) => (0 : Fin (n + 5)).val % 2 = w.val % 2)
      (fun x y hxy hx => hx.trans (hpar x y hxy)) (hc.preconnected 0 1) rfl
    simp at this
  · intro hodd
    obtain ⟨r, hr⟩ := hodd
    refine ⟨fun v w => ?_⟩
    suffices h : ∀ u : Fin (n + 5), (cycleGraph (n + 5)).metamourGraph.Reachable 0 u from
      (h v).symm.trans (h w)
    intro u
    -- `u = 2k` with `k = u` or `k = u + r + ...`; we use `k = (u + n + 5) / 2` or `u / 2`.
    have h2 : ((2 : Fin (n + 5)) : ℕ) = 2 := by
      show 2 % (n + 5) = 2; exact Nat.mod_eq_of_lt (by omega)
    have hu := u.isLt
    rcases Nat.even_or_odd u.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : k < n + 5 := by omega
      have : 2 * ((k : ℕ) : Fin (n + 5)) = u := by
        ext
        rw [Fin.val_mul, h2, Fin.val_natCast, Nat.mod_eq_of_lt hk',
          Nat.mod_eq_of_lt (by omega : 2 * k < n + 5)]
        omega
      rw [← this]
      exact cycleGraph_metamourGraph_reachable_two_mul k
    · have hK : k + r + 1 < n + 5 := by omega
      have : 2 * ((k + r + 1 : ℕ) : Fin (n + 5)) = u := by
        ext
        rw [Fin.val_mul, h2, Fin.val_natCast, Nat.mod_eq_of_lt hK,
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [← this]
      exact cycleGraph_metamourGraph_reachable_two_mul (k + r + 1)

end SimpleGraph
