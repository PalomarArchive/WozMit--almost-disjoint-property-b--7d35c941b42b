module

public import AlmostDisjointPropertyB

public section
namespace AlmostDisjointPropertyB

/-- Let X and I be arbitrary sets. Consider a family of countable
subsets of X indexed by I, each containing at least two elements.
Suppose that for any two distinct indices in I, the corresponding sets
have a finite intersection that is not a singleton. Then there exists
a 2-colouring of the elements of X such that no set in the family is
monochromatic. -/
theorem main_result {X I : Type*} (A : I → Set X)
    (countable : ∀ i, (A i).Countable)
    (two_points : ∀ i, ∃ x ∈ A i, ∃ y ∈ A i, x ≠ y)
    (finite : ∀ i j, i ≠ j → (A i ∩ A j).Finite)
    (nonsingleton : ∀ i j, i ≠ j → ∀ x : X, A i ∩ A j ≠ {x}) :
    ∃ c : X → Bool, ∀ i, ∃ x ∈ A i, ∃ y ∈ A i, c x ≠ c y := by
  exact propertyB A countable two_points finite nonsingleton

end AlmostDisjointPropertyB
