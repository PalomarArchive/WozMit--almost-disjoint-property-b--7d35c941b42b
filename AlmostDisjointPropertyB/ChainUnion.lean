module

public import AlmostDisjointPropertyB.PartialColouring
public import Mathlib.Order.Preorder.Chain

@[expose] public section

namespace AlmostDisjointPropertyB.PartialColouring

variable {X : Type*} {C : Set (PartialColouring X)}

def chainUnion (hC : IsChain (· ≤ ·) C) : PartialColouring X where
  colourClass c := {x | ∃ f ∈ C, x ∈ f.colourClass c}
  disjoint := by
    apply Set.disjoint_left.mpr
    rintro x ⟨f, hf, hred⟩ ⟨g, hg, hblue⟩
    rcases hC.total hf hg with h | h
    · exact Set.disjoint_left.mp g.disjoint (h false hred) hblue
    · exact Set.disjoint_left.mp f.disjoint hred (h true hblue)

theorem le_chainUnion (hC : IsChain (· ≤ ·) C) {f} (hf : f ∈ C) : f ≤ chainUnion hC :=
  fun _ _ hx => ⟨f, hf, hx⟩

theorem mem_domain_chainUnion (hC : IsChain (· ≤ ·) C) {x : X} :
    x ∈ (chainUnion hC).domain ↔ ∃ f ∈ C, x ∈ f.domain := by
  constructor
  · rintro ⟨c, f, hf, hx⟩
    exact ⟨f, hf, c, hx⟩
  · rintro ⟨f, hf, hx⟩
    exact domain_mono (le_chainUnion hC hf) hx

@[simp] theorem chainUnion_empty (h : IsChain (· ≤ ·) (∅ : Set (PartialColouring X))) :
    chainUnion h = empty := by
  ext c x
  simp [chainUnion, empty]

end AlmostDisjointPropertyB.PartialColouring
