module

public import AlmostDisjointPropertyB.PartialColouring

@[expose] public section

namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*}

def Split (f : PartialColouring X) (s : Set X) : Prop :=
  ∀ c, ∃ x ∈ s, x ∈ f.colourClass c

def Settled (f : PartialColouring X) (A : I → Set X) (x : X) : Prop :=
  ∀ i, x ∈ A i → f.Split (A i)

def Good (f : PartialColouring X) (A : I → Set X) : Prop :=
  ∀ x ∈ f.domain, f.Settled A x

variable {f g : PartialColouring X} {s : Set X} {A : I → Set X} {x y : X} {c : Bool}

theorem split_of_opposite (hx : x ∈ s) (hc : x ∈ f.colourClass c)
    (hy : y ∈ s) (hd : y ∈ f.colourClass (!c)) : f.Split s := by
  intro d
  rcases eq_or_eq_opposite d c with rfl | rfl
  · exact ⟨x, hx, hc⟩
  · exact ⟨y, hy, hd⟩

theorem Split.mono (hs : f.Split s) (h : f ≤ g) : g.Split s := by
  intro c
  obtain ⟨x, hx, hc⟩ := hs c
  exact ⟨x, hx, h c hc⟩

theorem Settled.mono (hs : f.Settled A x) (h : f ≤ g) : g.Settled A x :=
  fun i hi => (hs i hi).mono h

theorem empty_good (A : I → Set X) : (empty : PartialColouring X).Good A := by
  rintro x ⟨c, hc⟩
  exact hc.elim

theorem Good.disjoint_domain_of_not_split (hf : f.Good A) {i : I} (hi : ¬ f.Split (A i)) :
    Disjoint (A i) f.domain :=
  Set.disjoint_left.mpr fun x hx hd => hi (hf x hd i hx)

theorem disjoint_opposite_of_not_split (hs : ¬ f.Split s) (hx : x ∈ s)
    (hc : x ∈ f.colourClass c) : Disjoint s (f.colourClass (!c)) :=
  Set.disjoint_left.mpr fun _ hy hd => hs (split_of_opposite hx hc hy hd)

end AlmostDisjointPropertyB.PartialColouring
