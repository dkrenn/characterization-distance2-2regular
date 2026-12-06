module

public import Mathlib.Data.Sym.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Basic.Finite.Sigma

/-!
# Counting multisets in a graded set (the Euler transform)

Let `X` be a type with a size function `size : X → ℕ` such that there are only finitely many
elements of each size, `c k` of size `k`. The number of multisets of elements of `X` of positive
sizes `≤ K` with total size `n` is `eulerAux c K n`, where `eulerAux c 0 n = [n = 0]` and

`eulerAux c (K+1) n = ∑_{j ≤ n/(K+1)} multichoose (c (K+1)) j · eulerAux c K (n − (K+1)j)`.

`euler c n = eulerAux c n n` is the Euler transform of the sequence `c` (Sloane–Plouffe), which
the paper uses in the remarks of Section 3 to count graphs that are not necessarily connected.
-/

@[expose] public section

namespace Nat

/-- The Euler transform, restricted to parts of size at most `K`. -/
def eulerAux (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | K + 1, n => ∑ j ∈ Finset.range (n / (K + 1) + 1),
      Nat.multichoose (c (K + 1)) j * eulerAux c K (n - (K + 1) * j)

/-- The Euler transform of the sequence `c`. -/
def euler (c : ℕ → ℕ) (n : ℕ) : ℕ := eulerAux c n n

theorem eulerAux_congr {c c' : ℕ → ℕ} : ∀ {K : ℕ}, (∀ k, 1 ≤ k → k ≤ K → c k = c' k) →
    ∀ n, eulerAux c K n = eulerAux c' K n
  | 0, _, _ => rfl
  | K + 1, h, n => by
    unfold eulerAux
    rw [h (K + 1) (by omega) le_rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eulerAux_congr (K := K) (fun k hk hk' => h k hk (by omega))]

theorem euler_congr {c c' : ℕ → ℕ} {n : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → c k = c' k) :
    euler c n = euler c' n :=
  eulerAux_congr h n

/-- `multichoose` via the descending factorial (fast to evaluate). -/
def mchFast (n k : ℕ) : ℕ := (n + k - 1).descFactorial k / k.factorial

theorem multichoose_eq_mchFast (n k : ℕ) : Nat.multichoose n k = mchFast n k := by
  rw [Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial, mchFast]

/-- `eulerAux` with `mchFast` (fast to evaluate). -/
def eulerFast (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | K + 1, n => ∑ j ∈ Finset.range (n / (K + 1) + 1),
      if mchFast (c (K + 1)) j = 0 then 0 else
        mchFast (c (K + 1)) j * eulerFast c K (n - (K + 1) * j)

theorem eulerAux_eq_eulerFast (c : ℕ → ℕ) : ∀ K n, eulerAux c K n = eulerFast c K n
  | 0, _ => rfl
  | K + 1, n => by
    unfold eulerAux eulerFast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [multichoose_eq_mchFast, eulerAux_eq_eulerFast c K]
    split_ifs with h
    · rw [h, zero_mul]
    · rfl

theorem euler_eq_eulerFast (c : ℕ → ℕ) (n : ℕ) : euler c n = eulerFast c n n :=
  eulerAux_eq_eulerFast c n n

end Nat

namespace Multiset

variable {X : Type*} (size : X → ℕ)

/-- Multisets of elements of sizes in `[1, K]` with total size `n`. -/
def Graded (K n : ℕ) : Type _ :=
  {s : Multiset X // (∀ x ∈ s, 1 ≤ size x ∧ size x ≤ K) ∧ (s.map size).sum = n}

/-- The elements of size `k`. -/
def hiPart (k : ℕ) (s : Multiset X) : Multiset X := s.filter fun x => size x = k

/-- The elements of size `≠ k`. -/
def loPart (k : ℕ) (s : Multiset X) : Multiset X := s.filter fun x => ¬ size x = k

theorem mem_hiPart {k : ℕ} {s : Multiset X} {x : X} :
    x ∈ hiPart size k s ↔ x ∈ s ∧ size x = k := Multiset.mem_filter

theorem sum_map_size_of_forall {t : Multiset X} {k : ℕ} (h : ∀ x ∈ t, size x = k) :
    (t.map size).sum = k * Multiset.card t := by
  rw [Multiset.map_congr rfl h, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    mul_comm]

theorem sum_split (k : ℕ) (s : Multiset X) :
    (s.map size).sum = ((loPart size k s).map size).sum + k * Multiset.card (hiPart size k s) := by
  conv_lhs => rw [← Multiset.filter_add_not (fun x => size x = k) s]
  rw [Multiset.map_add, Multiset.sum_add, add_comm,
    sum_map_size_of_forall size (fun x hx => (Multiset.mem_filter.mp hx).2)]
  rfl

theorem card_hiPart_lt {K n : ℕ} (s : Graded size (K + 1) n) :
    Multiset.card (hiPart size (K + 1) s.1) < n / (K + 1) + 1 := by
  have h := sum_split size (K + 1) s.1
  rw [s.2.2] at h
  have : Multiset.card (hiPart size (K + 1) s.1) * (K + 1) ≤ n := by rw [mul_comm]; omega
  have := (Nat.le_div_iff_mul_le (by omega)).mpr this
  omega

/-- The number of parts of size `K + 1`. -/
def hiIdx {K n : ℕ} (s : Graded size (K + 1) n) : Fin (n / (K + 1) + 1) :=
  ⟨Multiset.card (hiPart size (K + 1) s.1), card_hiPart_lt size s⟩

/-- Splitting a graded multiset with `j` parts of size `K + 1`. -/
def gradedEquiv (K n : ℕ) (j : Fin (n / (K + 1) + 1)) :
    {s : Graded size (K + 1) n // hiIdx size s = j} ≃
      Sym {x // size x = K + 1} j.val × Graded size K (n - (K + 1) * j.val) where
  toFun s := by
    refine (⟨(hiPart size (K + 1) s.1.1).attach.map fun x => ⟨x.1, ((mem_hiPart size).mp x.2).2⟩,
      ?_⟩, ⟨loPart size (K + 1) s.1.1, fun x hx => ?_, ?_⟩)
    · rw [Multiset.card_map, Multiset.card_attach]
      exact congrArg Fin.val s.2
    · obtain ⟨hxs, hx⟩ := Multiset.mem_filter.mp hx
      have := s.1.2.1 x hxs
      omega
    · have h := sum_split size (K + 1) s.1.1
      rw [s.1.2.2] at h
      have hj : Multiset.card (hiPart size (K + 1) s.1.1) = j.val := congrArg Fin.val s.2
      rw [hj] at h
      omega
  invFun p := by
    refine ⟨⟨p.2.1 + p.1.1.map Subtype.val, fun x hx => ?_, ?_⟩, ?_⟩
    · rcases Multiset.mem_add.mp hx with hx | hx
      · have := p.2.2.1 x hx
        omega
      · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
        rw [y.2]
        omega
    · have hj := j.isLt
      have hle : (K + 1) * j.val ≤ n := by
        have := Nat.div_mul_le_self n (K + 1)
        have : j.val ≤ n / (K + 1) := by omega
        calc (K + 1) * j.val ≤ (K + 1) * (n / (K + 1)) := Nat.mul_le_mul_left _ this
          _ ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self n (K + 1)
      rw [Multiset.map_add, Multiset.sum_add, p.2.2.2,
        sum_map_size_of_forall size (t := p.1.1.map Subtype.val) (k := K + 1)
          (fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact y.2),
        Multiset.card_map, p.1.2]
      omega
    · apply Fin.ext
      change Multiset.card (hiPart size (K + 1) (p.2.1 + p.1.1.map Subtype.val)) = j.val
      rw [hiPart, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx => by
          have := p.2.2.1 x hx; omega),
        Multiset.filter_eq_self.mpr (fun x hx => by
          obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact y.2),
        zero_add, Multiset.card_map, p.1.2]
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    change loPart size (K + 1) s.1.1 + ((hiPart size (K + 1) s.1.1).attach.map
      fun x => (⟨x.1, ((mem_hiPart size).mp x.2).2⟩ : {x // size x = K + 1})).map Subtype.val = _
    rw [Multiset.map_map]
    change loPart size (K + 1) s.1.1 + (hiPart size (K + 1) s.1.1).attach.map Subtype.val = _
    rw [Multiset.attach_map_val, add_comm]
    exact Multiset.filter_add_not _ _
  right_inv p := by
    have hhi : hiPart size (K + 1) (p.2.1 + p.1.1.map Subtype.val) = p.1.1.map Subtype.val := by
      rw [hiPart, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx => by
          have := p.2.2.1 x hx; omega),
        Multiset.filter_eq_self.mpr (fun x hx => by
          obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact y.2), zero_add]
    have hlo : loPart size (K + 1) (p.2.1 + p.1.1.map Subtype.val) = p.2.1 := by
      rw [loPart, Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx => by
          have := p.2.2.1 x hx; omega),
        Multiset.filter_eq_nil.mpr (fun x hx => by
          obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact not_not.mpr y.2), add_zero]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hlo)
    apply Multiset.map_injective Subtype.val_injective
    change ((hiPart size (K + 1) (p.2.1 + p.1.1.map Subtype.val)).attach.map
      fun x => (⟨x.1, ((mem_hiPart size).mp x.2).2⟩ : {x // size x = K + 1})).map Subtype.val = _
    rw [Multiset.map_map]
    change (hiPart size (K + 1) (p.2.1 + p.1.1.map Subtype.val)).attach.map Subtype.val = _
    rw [Multiset.attach_map_val, hhi]

/-- **Counting graded multisets.** -/
theorem graded_finite_card (hfin : ∀ k, Finite {x // size x = k}) :
    ∀ K n, Finite (Graded size K n) ∧
      Nat.card (Graded size K n) = Nat.eulerAux (fun k => Nat.card {x // size x = k}) K n
  | 0, n => by
    have h0 : ∀ s : Graded size 0 n, s.1 = 0 := fun s =>
      Multiset.eq_zero_of_forall_notMem fun x hx => by have := s.2.1 x hx; omega
    by_cases hn : n = 0
    · subst hn
      have : Unique (Graded size 0 0) :=
        { default := ⟨0, by simp, by simp⟩
          uniq := fun s => Subtype.ext (h0 s) }
      exact ⟨inferInstance, by rw [Nat.card_unique]; rfl⟩
    · have : IsEmpty (Graded size 0 n) := ⟨fun s => hn (by rw [← s.2.2, h0 s]; simp)⟩
      exact ⟨inferInstance, by rw [Nat.card_of_isEmpty, Nat.eulerAux]; simp [hn]⟩
  | K + 1, n => by
    classical
    have IH := fun m => graded_finite_card hfin K m
    have := hfin (K + 1)
    let _ : Fintype {x // size x = K + 1} := Fintype.ofFinite _
    let e : Graded size (K + 1) n ≃ Σ j : Fin (n / (K + 1) + 1),
        Sym {x // size x = K + 1} j.val × Graded size K (n - (K + 1) * j.val) :=
      (Equiv.sigmaFiberEquiv (hiIdx size)).symm.trans
        (Equiv.sigmaCongrRight fun j => gradedEquiv size K n j)
    have hfinS : ∀ j : Fin (n / (K + 1) + 1),
        Finite (Sym {x // size x = K + 1} j.val × Graded size K (n - (K + 1) * j.val)) :=
      fun j => by have := (IH (n - (K + 1) * j.val)).1; infer_instance
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma]
    unfold Nat.eulerAux
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (IH (n - (K + 1) * j.val)).1
    rw [Nat.card_prod, (IH _).2, Nat.card_eq_fintype_card (α := Sym _ _),
      Sym.card_sym_eq_multichoose, Nat.card_eq_fintype_card (α := {x // size x = K + 1})]

/-- **The Euler transform counts multisets.** If all sizes are positive and there are finitely
many elements of each size, then the number of multisets of total size `n` is the Euler
transform of the numbers of elements of each size. -/
theorem card_eq_euler (hfin : ∀ k, Finite {x // size x = k}) (hpos : ∀ x, 1 ≤ size x) (n : ℕ) :
    Nat.card {s : Multiset X // (s.map size).sum = n} =
      Nat.euler (fun k => Nat.card {x // size x = k}) n := by
  rw [Nat.euler, ← (graded_finite_card size hfin n n).2]
  refine Nat.card_congr
    { toFun := fun s => ⟨s.1, fun x hx => ⟨hpos x, ?_⟩, s.2⟩
      invFun := fun s => ⟨s.1, s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← s.2]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem size hx)

end Multiset
