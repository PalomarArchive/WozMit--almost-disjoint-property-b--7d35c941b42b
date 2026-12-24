module

public import Mathlib.Data.Set.Disjoint

@[expose] public section

namespace AlmostDisjointPropertyB

@[ext] structure PartialColouring (X : Type*) where
  colourClass : Bool → Set X
  disjoint : Disjoint (colourClass false) (colourClass true)

namespace PartialColouring

variable {X : Type*} {x : X} {c d : Bool}

def domain (f : PartialColouring X) : Set X := {x | ∃ c, x ∈ f.colourClass c}

def newPoints (g f : PartialColouring X) : Set X := g.domain \ f.domain

theorem colour_unique {f : PartialColouring X} (hc : x ∈ f.colourClass c)
    (hd : x ∈ f.colourClass d) : c = d := by
  cases c <;> cases d
  · rfl
  · exact (Set.disjoint_left.mp f.disjoint hc hd).elim
  · exact (Set.disjoint_left.mp f.disjoint hd hc).elim
  · rfl

theorem eq_or_eq_opposite (d c : Bool) : d = c ∨ d = !c := by
  cases c <;> cases d <;> decide

instance : PartialOrder (PartialColouring X) where
  le f g := ∀ c, f.colourClass c ⊆ g.colourClass c
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ c := (h₁ c).trans (h₂ c)
  le_antisymm f g h₁ h₂ :=
    PartialColouring.ext (funext fun c => Set.Subset.antisymm (h₁ c) (h₂ c))

theorem colourClass_mono {f g : PartialColouring X} (h : f ≤ g) (c : Bool) :
    f.colourClass c ⊆ g.colourClass c := h c

theorem domain_mono {f g : PartialColouring X} (h : f ≤ g) : f.domain ⊆ g.domain := by
  rintro x ⟨c, hc⟩
  exact ⟨c, h c hc⟩

def empty : PartialColouring X where
  colourClass _ := ∅
  disjoint := by simp

end PartialColouring
end AlmostDisjointPropertyB
