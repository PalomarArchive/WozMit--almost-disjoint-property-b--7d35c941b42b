module

public import AlmostDisjointPropertyB.GoodColouring
public import AlmostDisjointPropertyB.Family

@[expose] public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X} {g f : PartialColouring X} {ℓ : I → Bool}
  {x : X} {c : Bool} {G B : Set I}

structure Guard (A : I → Set X) (g : PartialColouring X) (ℓ : I → Bool)
    (x : X) (c : Bool) (G : Set I) : Prop where
  coloured : x ∈ g.colourClass c
  finite : G.Finite
  members : ∀ k ∈ G, g.Split (A k) ∧ ℓ k = c
  covers : ∀ i, x ∈ A i → ¬ g.Split (A i) →
    ∃ k ∈ G, ∃ w ∈ A i ∩ A k, w ∉ g.domain

theorem empty_guard_iff (hx : x ∈ g.colourClass c) :
    Guard A g ℓ x c ∅ ↔ g.Settled A x := by
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨_, hk, _⟩ := h.covers i hi hn
    exact hk
  · intro h
    exact ⟨hx, Set.finite_empty, by simp, fun i hi hn => (hn (h i hi)).elim⟩

theorem Guard.enlarge (h : Guard A g ℓ x c G) (sub : G ⊆ B) (hb : B.Finite)
    (added : ∀ k ∈ B, k ∉ G → g.Split (A k) ∧ ℓ k = c) : Guard A g ℓ x c B := by
  refine ⟨h.coloured, hb, ?_, ?_⟩
  · intro k hk
    by_cases hg : k ∈ G
    · exact h.members k hg
    · exact added k hk hg
  · intro i hi hn
    obtain ⟨k, hk, hw⟩ := h.covers i hi hn
    exact ⟨k, sub hk, hw⟩

theorem singleton_guard (ha : FamilyHypotheses A) {k : I} (sk : g.Split (A k))
    (lab : ℓ k = c) (hx : x ∈ A k) (hc : x ∈ g.colourClass c)
    (unique : ∀ w ∈ A k, w ∈ g.colourClass c → w = x) : Guard A g ℓ x c {k} := by
  refine ⟨hc, Set.finite_singleton _, by simpa using And.intro sk lab, ?_⟩
  intro i hi hn
  have hik : i ≠ k := fun e => hn (e ▸ sk)
  obtain ⟨w, hw, hne⟩ := ha.exists_other_mem_inter hik (show x ∈ A i ∩ A k from ⟨hi,hx⟩)
  refine ⟨k, rfl, w, hw, ?_⟩
  rintro ⟨d, hd⟩
  rcases eq_or_eq_opposite d c with rfl | rfl
  · exact hne (unique w hw.2 hd)
  · exact hn (split_of_opposite hi hc hw.1 hd)

structure Admissible (A : I → Set X) (f g : PartialColouring X) (ℓ : I → Bool) : Prop where
  extends_base : f ≤ g
  countable : (g.newPoints f).Countable
  guarded : ∀ x ∈ g.newPoints f, ∀ c, x ∈ g.colourClass c → ∃ G, Guard A g ℓ x c G

end AlmostDisjointPropertyB.PartialColouring
