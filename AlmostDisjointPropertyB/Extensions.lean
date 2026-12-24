module

public import AlmostDisjointPropertyB.ChainUnion
public import AlmostDisjointPropertyB.GoodColouring

@[expose] public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X}

theorem good_chainUnion {C : Set (PartialColouring X)} (hc : IsChain (· ≤ ·) C)
    (hg : ∀ f ∈ C, f.Good A) : (chainUnion hc).Good A := by
  intro x hx
  obtain ⟨f, hf, h⟩ := (mem_domain_chainUnion hc).mp hx
  exact (hg f hf x h).mono (le_chainUnion hc hf)

theorem settled_sequenceUnion {s : ℕ → PartialColouring X} (hs : Monotone s)
    {n : ℕ} {x : X} (hx : (s n).Settled A x) :
    (chainUnion hs.isChain_range).Settled A x :=
  hx.mono (le_chainUnion _ ⟨n, rfl⟩)

variable (g : PartialColouring X) (J : Set X) (d : Bool) (fresh : Disjoint J g.domain)

def paint : PartialColouring X where
  colourClass c := if c = d then g.colourClass c ∪ J else g.colourClass c
  disjoint := by
    apply Set.disjoint_left.mpr
    intro x
    cases d <;> simp only [↓reduceIte, Set.mem_union]
    · rintro (hr | hj) hb
      · exact Set.disjoint_left.mp g.disjoint hr hb
      · exact Set.disjoint_left.mp fresh hj ⟨true, hb⟩
    · rintro hr (hb | hj)
      · exact Set.disjoint_left.mp g.disjoint hr hb
      · exact Set.disjoint_left.mp fresh hj ⟨false, hr⟩

@[simp] theorem paint_class : (paint g J d fresh).colourClass d = g.colourClass d ∪ J := by
  simp [paint]

@[simp] theorem paint_opposite : (paint g J d fresh).colourClass (!d) = g.colourClass (!d) := by
  cases d <;> simp [paint]

theorem le_paint : g ≤ paint g J d fresh := by
  intro c
  rcases eq_or_eq_opposite c d with rfl | rfl <;> simp

theorem paint_domain : (paint g J d fresh).domain = g.domain ∪ J := by
  ext x
  constructor
  · rintro ⟨c, hc⟩
    rcases eq_or_eq_opposite c d with rfl | rfl
    · rw [paint_class] at hc
      exact hc.elim (fun h => Or.inl ⟨_, h⟩) Or.inr
    · rw [paint_opposite] at hc
      exact Or.inl ⟨_, hc⟩
  · rintro (hx | hx)
    · exact domain_mono (le_paint g J d fresh) hx
    · exact ⟨d, by rw [paint_class]; exact Or.inr hx⟩

theorem paint_outside {x : X} (hx : x ∉ J) (c : Bool) :
    x ∈ (paint g J d fresh).colourClass c ↔ x ∈ g.colourClass c := by
  rcases eq_or_eq_opposite c d with rfl | rfl <;> simp [hx]

theorem paint_pair {x y : X} (hx : x ∉ g.domain) (hy : y ∉ g.domain) (hne : y ≠ x) :
    ∃ h ≥ g, x ∈ h.colourClass d ∧ y ∈ h.colourClass (!d) ∧ h.domain = g.domain ∪ {x,y} := by
  have fx : Disjoint {x} g.domain := Set.disjoint_singleton_left.mpr hx
  let k := paint g {x} d fx
  have hk : k.domain = g.domain ∪ {x} := paint_domain ..
  have fy : Disjoint {y} k.domain := Set.disjoint_singleton_left.mpr (by simp [hk, hy, hne])
  refine ⟨paint k {y} (!d) fy, le_trans (le_paint g {x} d fx) (le_paint k {y} (!d) fy), ?_, ?_, ?_⟩
  · apply colourClass_mono (le_paint k {y} (!d) fy) d
    change x ∈ (paint g {x} d fx).colourClass d
    simp
  · simp
  · rw [paint_domain, hk, Set.union_assoc]
    simp [Set.insert_comm]

end AlmostDisjointPropertyB.PartialColouring
