module

public import AlmostDisjointPropertyB.MaximalColouring
public import AlmostDisjointPropertyB.Statement

public section
namespace AlmostDisjointPropertyB

namespace PartialColouring

noncomputable def totalise {X : Type*} (f : PartialColouring X) (x : X) : Bool := by
  classical
  exact decide (x ∈ f.colourClass true)

theorem totalise_agrees {X : Type*} {f : PartialColouring X} {x : X} {c : Bool}
    (hx : x ∈ f.colourClass c) : f.totalise x = c := by
  classical
  cases c with
  | false => simp [totalise, Set.disjoint_left.mp f.disjoint hx]
  | true => simp [totalise, hx]

theorem Split.totalise_witnesses {X : Type*} {f : PartialColouring X} {s : Set X}
    (hs : f.Split s) : ∃ x ∈ s, ∃ y ∈ s, f.totalise x ≠ f.totalise y := by
  obtain ⟨x, hx, red⟩ := hs false
  obtain ⟨y, hy, blue⟩ := hs true
  exact ⟨x, hx, y, hy, by rw [totalise_agrees red, totalise_agrees blue]; decide⟩

end PartialColouring

/-- Theorem 1.1 of Jared León's manuscript. -/
theorem propertyB {X I : Type*} (A : I → Set X) : propertyBStatement A := by
  intro countable two_points finite nonsingleton
  obtain ⟨f, _, split⟩ := PartialColouring.exists_good_splitting_all
    (A := A) ⟨countable, two_points, finite, nonsingleton⟩
  exact ⟨f.totalise, fun i => (split i).totalise_witnesses⟩

end AlmostDisjointPropertyB
