module

public import AlmostDisjointPropertyB.Schedule

public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X} {f : PartialColouring X} {i j : I}

theorem seed_intersecting (ha : FamilyHypotheses A) (hf : f.Good A) (hi : ¬ f.Split (A i))
    (hj : ¬ f.Split (A j)) (hne : i ≠ j) (meet : (A i ∩ A j).Nonempty) :
    ∃ g ℓ, Admissible A f g ℓ ∧ g.Split (A i) ∧ g.Split (A j) := by
  classical
  obtain ⟨x,hx⟩ := meet
  obtain ⟨y,hy,ne⟩ := ha.exists_other_mem_inter hne hx
  have freshI := Set.disjoint_left.mp (hf.disjoint_domain_of_not_split hi)
  have freshJ := Set.disjoint_left.mp (hf.disjoint_domain_of_not_split hj)
  obtain ⟨g,fg,red,blue,dom⟩ := paint_pair f false (freshI hx.1) (freshI hy.1) ne
  have si := split_of_opposite hx.1 red hy.1 blue
  have sj := split_of_opposite hx.2 red hy.2 blue
  let ℓ (k : I) := if k = i then false else true
  have pair {w : X} (hw : w ∈ g.domain) (fresh : w ∉ f.domain) : w = x ∨ w = y :=
    (dom ▸ hw : w ∈ f.domain ∪ {x,y}).resolve_left fresh
  have gx : Guard A g ℓ x false {i} := by
    apply singleton_guard ha si (by simp [ℓ]) hx.1 red
    intro w hw hc
    rcases pair ⟨false,hc⟩ (freshI hw) with e | rfl
    · exact e
    · cases colour_unique hc blue
  have gy : Guard A g ℓ y true {j} := by
    apply singleton_guard ha sj (by simp [ℓ, Ne.symm hne]) hy.2 blue
    intro w hw hc
    rcases pair ⟨true,hc⟩ (freshJ hw) with rfl | e
    · cases colour_unique red hc
    · exact e
  have delta : g.newPoints f = {x,y} := by
    ext w
    constructor
    · intro h
      exact pair h.1 h.2
    · rintro (rfl | e)
      · exact ⟨⟨false, red⟩, freshI hx.1⟩
      · have eq : w = y := e
        subst w
        exact ⟨⟨true, blue⟩, freshI hy.1⟩
  refine ⟨g, ℓ, ⟨fg, by rw [delta]; simp, ?_⟩, si, sj⟩
  intro z hz c hc
  rcases pair hz.1 hz.2 with rfl | rfl
  · exact colour_unique red hc ▸ ⟨_, gx⟩
  · exact colour_unique blue hc ▸ ⟨_, gy⟩

theorem split_isolated (ha : FamilyHypotheses A) (hf : f.Good A) (hi : ¬ f.Split (A i))
    (isolated : ∀ j, i ≠ j → (A i ∩ A j).Nonempty → f.Split (A j)) :
    ∃ g ≥ f, g.Good A ∧ g.Split (A i) := by
  obtain ⟨x,hx,y,hy,ne⟩ := ha.two_points i
  have fresh := Set.disjoint_left.mp (hf.disjoint_domain_of_not_split hi)
  obtain ⟨g,fg,red,blue,dom⟩ := paint_pair f false (fresh hx) (fresh hy) ne.symm
  have si := split_of_opposite hx red hy blue
  have settled {z} (hz : z ∈ A i) : g.Settled A z := by
    intro j hj
    by_cases eq : i = j
    · exact eq ▸ si
    · exact (isolated j eq ⟨z,hz,hj⟩).mono fg
  refine ⟨g, fg, ?_, si⟩
  intro z hz
  rw [dom] at hz
  rcases hz with old | rfl | e
  · exact (hf z old).mono fg
  · exact settled hx
  · exact settled ((Set.mem_singleton_iff.mp e).symm ▸ hy)

theorem extend_to_split (ha : FamilyHypotheses A) (hf : f.Good A) (hi : ¬ f.Split (A i)) :
    ∃ g > f, g.Good A ∧ g.Split (A i) := by
  classical
  suffices ∃ g ≥ f, g.Good A ∧ g.Split (A i) by
    obtain ⟨g,hfg,hg,hs⟩ := this
    exact ⟨g, lt_of_le_of_ne hfg (fun eq => hi (eq ▸ hs)), hg, hs⟩
  by_cases meet : ∃ j, i ≠ j ∧ ¬ f.Split (A j) ∧ (A i ∩ A j).Nonempty
  · obtain ⟨j,hij,hj,hm⟩ := meet
    obtain ⟨g,ℓ,ad,si,_⟩ := seed_intersecting ha hf hi hj hij hm
    obtain ⟨h,gh,good⟩ := good_extension ha hf ad
    exact ⟨h, ad.extends_base.trans gh, good, si.mono gh⟩
  · apply split_isolated ha hf hi
    intro j hij hm
    by_contra hj
    exact meet ⟨j,hij,hj,hm⟩

end AlmostDisjointPropertyB.PartialColouring
