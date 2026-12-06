module

public import MetamourGraphs.CompSizes
public import MetamourGraphs.Unlabeled

/-!
# Helpers for counting unlabeled graphs

* finiteness of `UnlabeledGraphs n P`, splitting the count along an isomorphism-invariant
  property;
* isomorphisms of complements;
* a simple isomorphism invariant (`fingerprint`: the number of vertices of each degree and whether
  there is a triangle) to show that explicitly given small graphs are pairwise non-isomorphic by
  `decide`.
-/

@[expose] public section

namespace SimpleGraph

instance {n : ℕ} {P : SimpleGraph (Fin n) → Prop} : Finite (UnlabeledGraphs n P) :=
  Quotient.finite _

theorem card_eq_card_add_card {X : Type*} [Finite X] (Q : X → Prop) :
    Nat.card X = Nat.card {x // Q x} + Nat.card {x // ¬ Q x} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl Q).symm

/-- An isomorphism-invariant property of graphs, as a property of unlabeled graphs. -/
def UnlabeledGraphs.liftProp {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (Q : SimpleGraph (Fin n) → Prop) (hQ : ∀ G H, Nonempty (G ≃g H) → (Q G ↔ Q H)) :
    UnlabeledGraphs n P → Prop :=
  Quotient.lift (fun G => Q G.1) fun G H ⟨e⟩ => propext (hQ G.1 H.1 ⟨e⟩)

theorem UnlabeledGraphs.liftProp_mk {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    {Q : SimpleGraph (Fin n) → Prop} {hQ : ∀ G H, Nonempty (G ≃g H) → (Q G ↔ Q H)}
    (G : SimpleGraph (Fin n)) (hG : P G) :
    UnlabeledGraphs.liftProp Q hQ (UnlabeledGraphs.mk G hG) ↔ Q G := Iff.rfl

/-- An isomorphism induces an isomorphism of the complements. -/
def Iso.complIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ :=
  ⟨e.toEquiv, fun {a b} => by
    change Hᶜ.Adj (e a) (e b) ↔ Gᶜ.Adj a b
    rw [compl_adj, compl_adj, e.map_adj_iff, e.injective.ne_iff]⟩

theorem nonempty_iso_compl_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    Nonempty (Gᶜ ≃g Hᶜ) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨e⟩ => ⟨by simpa using e.complIso⟩, fun ⟨e⟩ => ⟨e.complIso⟩⟩

/-! ### A fingerprint -/

section Fingerprint

variable {n : ℕ}

/-- Degree as a `Finset` cardinality (computable). -/
def fdeg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

/-- The number of vertices of each degree `0, …, n − 1`, and whether there is a triangle. -/
def fingerprint (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ × Bool :=
  ((List.range n).map fun d => (Finset.univ.filter fun v => fdeg G v = d).card,
    decide (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))

theorem fingerprint_eq_of_iso {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : fingerprint G = fingerprint H := by
  have hdeg : ∀ v, fdeg H (e v) = fdeg G v := by
    intro v
    unfold fdeg
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.toEquiv.subtypeEquiv (p := fun w => G.Adj v w)
      (q := fun w => H.Adj (e v) w) fun w => e.map_adj_iff.symm).symm
  unfold fingerprint
  congr 1
  · congr 1
    funext d
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.toEquiv.subtypeEquiv fun v => by
      change fdeg G v = d ↔ fdeg H (e v) = d
      rw [hdeg])
  · apply decide_eq_decide.mpr
    constructor
    · rintro ⟨a, b, c, h₁, h₂, h₃⟩
      exact ⟨e a, e b, e c, e.map_adj_iff.mpr h₁, e.map_adj_iff.mpr h₂, e.map_adj_iff.mpr h₃⟩
    · rintro ⟨a, b, c, h₁, h₂, h₃⟩
      refine ⟨e.symm a, e.symm b, e.symm c, ?_, ?_, ?_⟩ <;>
        rw [← e.map_adj_iff] <;> simpa

end Fingerprint

end SimpleGraph
