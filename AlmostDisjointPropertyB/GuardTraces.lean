module

public import AlmostDisjointPropertyB.Guards
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X} {f g : PartialColouring X}
  {ℓ : I → Bool} {x : X} {c : Bool} {G : Set I}

theorem settling_cases (ad : Admissible A f g ℓ) (hx : x ∈ g.newPoints f) :
    (Admissible A f g ℓ ∧ g ≤ g ∧ g.Settled A x) ∨
      (¬ g.Settled A x ∧ ∃ c G, Guard A g ℓ x c G) := by
  by_cases hs : g.Settled A x
  · exact Or.inl ⟨ad, le_rfl, hs⟩
  · obtain ⟨c, hc⟩ := hx.1
    exact Or.inr ⟨hs, c, ad.guarded x hx c hc⟩

def guardPool (A : I → Set X) (g : PartialColouring X) (G : Set I) :=
  (⋃ k ∈ G, A k) \ g.domain

def obligations (A : I → Set X) (g : PartialColouring X) (x : X) : Set I :=
  {i | x ∈ A i ∧ ¬ g.Split (A i)}

def trace (A : I → Set X) (g : PartialColouring X) (G : Set I) (i : I) :=
  A i ∩ guardPool A g G

theorem Guard.pool_countable (h : Guard A g ℓ x c G) (ha : FamilyHypotheses A) :
    (guardPool A g G).Countable :=
  (h.finite.countable.biUnion fun i _ => ha.countable i).mono Set.sdiff_subset

theorem Guard.trace_nonempty (h : Guard A g ℓ x c G) {i : I}
    (hi : i ∈ obligations A g x) : (trace A g G i).Nonempty := by
  obtain ⟨k, hk, w, hw, fresh⟩ := h.covers i hi.1 hi.2
  exact ⟨w, hw.1, Set.mem_iUnion₂.mpr ⟨k, hk, hw.2⟩, fresh⟩

theorem Guard.trace_finite (h : Guard A g ℓ x c G) (ha : FamilyHypotheses A) {i : I}
    (hi : i ∈ obligations A g x) : (trace A g G i).Finite := by
  have bound : (⋃ k ∈ G, A i ∩ A k).Finite := h.finite.biUnion fun k hk =>
    ha.inter_finite i k fun e => hi.2 (e ▸ (h.members k hk).1)
  apply bound.subset
  intro w hw
  obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.mp hw.2.1
  exact Set.mem_iUnion₂.mpr ⟨k, hk, hw.1, hwk⟩

end AlmostDisjointPropertyB.PartialColouring
