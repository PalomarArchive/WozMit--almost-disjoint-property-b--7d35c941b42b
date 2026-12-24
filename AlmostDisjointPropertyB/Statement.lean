module

public import Mathlib.Data.Set.Countable

public section

namespace AlmostDisjointPropertyB

universe u v

/-- The assertion of Theorem 1.1 for an indexed family of sets. -/
@[expose] def propertyBStatement {X : Type u} {I : Type v} (A : I → Set X) : Prop :=
  (∀ i, (A i).Countable) →
  (∀ i, ∃ x ∈ A i, ∃ y ∈ A i, x ≠ y) →
  (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
  (∀ i j, i ≠ j → ∀ x : X, A i ∩ A j ≠ {x}) →
  ∃ c : X → Bool, ∀ i, ∃ x ∈ A i, ∃ y ∈ A i, c x ≠ c y

end AlmostDisjointPropertyB
