module

public import AlmostDisjointPropertyB.SplitExtension
public import Mathlib.Order.Zorn

public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X}

theorem exists_maximal_good (A : I → Set X) :
    ∃ m : PartialColouring X, Maximal (fun g => g.Good A) m := by
  apply zorn_le₀ {g : PartialColouring X | g.Good A}
  intro C good chain
  exact ⟨chainUnion chain, good_chainUnion chain (fun _ hg => good hg),
    fun _ hg => le_chainUnion chain hg⟩

theorem maximal_good_splits (ha : FamilyHypotheses A) {m : PartialColouring X}
    (hm : Maximal (fun g => g.Good A) m) (i : I) : m.Split (A i) := by
  by_contra hi
  obtain ⟨g, hlt, good, _⟩ := extend_to_split ha hm.1 hi
  exact hlt.not_ge (hm.2 good hlt.le)

theorem exists_good_splitting_all (ha : FamilyHypotheses A) :
    ∃ m : PartialColouring X, m.Good A ∧ ∀ i, m.Split (A i) := by
  obtain ⟨m, hm⟩ := exists_maximal_good A
  exact ⟨m, hm.1, maximal_good_splits ha hm⟩

end AlmostDisjointPropertyB.PartialColouring
