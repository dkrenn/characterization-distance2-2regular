module

public import MetamourGraphs.Exceptional

/-!
# Kernel-checked enumeration helpers

Graphs on `Fin n` given by a Boolean adjacency function, and decidable versions of
`2`-metamour-regularity, non-genericity (`Gᶜ ≠ M`) and isomorphism witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-- The graph on `Fin n` with adjacency given by a (symmetrised) Boolean function. -/
def ofBool {n : ℕ} (A : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (A i j || A j i) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [Bool.or_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (A : Fin n → Fin n → Bool) : DecidableRel (ofBool A).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Adjacency for a graph given by vertex labels `(side, component)` and a matrix of cross bits:
vertices on the same side are adjacent iff they are in the same component; vertices on different
sides are adjacent iff the bit of their components is set. -/
def sigAdj (L : List (Bool × ℕ)) (B : List (List Bool)) (i j : ℕ) : Bool :=
  let a := L.getD i (false, 0)
  let b := L.getD j (false, 0)
  if a.1 = b.1 then a.2 == b.2
  else if a.1 = false then (B.getD a.2 []).getD b.2 false
  else (B.getD b.2 []).getD a.2 false

def sigGraph (n : ℕ) (L : List (Bool × ℕ)) (B : List (List Bool)) : SimpleGraph (Fin n) :=
  ofBool fun i j => sigAdj L B i j

instance (n : ℕ) (L : List (Bool × ℕ)) (B : List (List Bool)) : DecidableRel (sigGraph n L B).Adj :=
  inferInstanceAs (DecidableRel (ofBool _).Adj)

/-- Decidable form of `2`-metamour-regularity. -/
def TwoMMRProp {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Prop :=
  ∀ v, (Finset.univ.filter fun w => v ≠ w ∧ ¬ H.Adj v w ∧ ∃ u, H.Adj v u ∧ H.Adj u w).card = 2

/-- Decidable form of `Hᶜ ≠ M`. -/
def NonGenericProp {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Prop :=
  ∃ v w, v ≠ w ∧ ¬ H.Adj v w ∧ ¬ ∃ u, H.Adj v u ∧ H.Adj u w

/-- `σ` is an isomorphism from `H` to `T`. -/
def IsoWitness {n : ℕ} (H T : SimpleGraph (Fin n)) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (σ : Fin n → Fin n) : Prop :=
  (∀ i j, σ i = σ j → i = j) ∧ ∀ i j, H.Adj i j ↔ T.Adj (σ i) (σ j)

instance {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Decidable (TwoMMRProp H) :=
  inferInstanceAs (Decidable (∀ _, _))
instance {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Decidable (NonGenericProp H) :=
  inferInstanceAs (Decidable (∃ _, _))
instance {n : ℕ} (H T : SimpleGraph (Fin n)) [DecidableRel H.Adj] [DecidableRel T.Adj]
    (σ : Fin n → Fin n) : Decidable (IsoWitness H T σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem IsoWitness.nonempty_iso {n : ℕ} {H T : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    [DecidableRel T.Adj] {σ : Fin n → Fin n} (h : IsoWitness H T σ) : Nonempty (H ≃g T) := by
  have hinj : Function.Injective σ := fun i j hij => h.1 i j hij
  exact ⟨⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),
    fun {i j} => (h.2 i j).symm⟩⟩

theorem twoMMRProp_iff {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    TwoMMRProp H ↔ H.IsMetamourRegular 2 := by
  rw [isMetamourRegular_iff_card]
  unfold TwoMMRProp
  constructor <;> intro h v <;> convert h v

theorem nonGenericProp_iff {V : Type*} (H : SimpleGraph V) :
    (∃ v w, v ≠ w ∧ ¬ H.Adj v w ∧ ¬ ∃ u, H.Adj v u ∧ H.Adj u w) ↔ Hᶜ ≠ H.metamourGraph := by
  constructor
  · rintro ⟨v, w, h₁, h₂, h₃⟩
    exact compl_ne_metamourGraph_of h₁ h₂ h₃
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    ext v w
    rw [compl_adj, metamourGraph_adj]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨u, hu₁, hu₂⟩ := hcon v w h₁ h₂
      exact isMetamour_iff.mpr ⟨h₁, h₂, u, hu₁, hu₂⟩
    · intro hm
      exact ⟨hm.ne, hm.not_adj⟩

end SimpleGraph
