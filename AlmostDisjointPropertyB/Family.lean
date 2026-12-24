module

public import Mathlib.Data.Set.Countable

public section

namespace AlmostDisjointPropertyB

universe u v

variable {X : Type u} {I : Type v}

/-- The four hypotheses of Theorem 1.1 on the indexed family. -/
structure FamilyHypotheses (A : I → Set X) : Prop where
  countable : ∀ i, (A i).Countable
  two_points : ∀ i, ∃ x ∈ A i, ∃ y ∈ A i, x ≠ y
  inter_finite : ∀ i j, i ≠ j → (A i ∩ A j).Finite
  inter_ne_singleton : ∀ i j, i ≠ j → ∀ x : X, A i ∩ A j ≠ {x}

theorem FamilyHypotheses.exists_other_mem_inter {A : I → Set X} (h : FamilyHypotheses A)
    {i j : I} (hij : i ≠ j) {x : X} (hx : x ∈ A i ∩ A j) :
    ∃ y ∈ A i ∩ A j, y ≠ x := by
  by_contra hn
  apply h.inter_ne_singleton i j hij x
  apply Set.Subset.antisymm
  · intro y hy
    exact Set.mem_singleton_iff.mpr (by
      by_contra hne
      exact hn ⟨y, hy, hne⟩)
  · exact Set.singleton_subset_iff.mpr hx

end AlmostDisjointPropertyB
