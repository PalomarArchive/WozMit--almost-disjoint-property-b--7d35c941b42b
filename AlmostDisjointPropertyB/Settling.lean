module

public import AlmostDisjointPropertyB.GuardTraces
public import AlmostDisjointPropertyB.Extensions
public import AlmostDisjointPropertyB.Transversal

@[expose] public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X} {f g : PartialColouring X}
  {ℓ : I → Bool} {x : X} {c : Bool} {G : Set I} {J : Set X}

structure PrivateIndices (A : I → Set X) (g : PartialColouring X) (x : X)
    (G : Set I) (J : Set X) (q : J → I) : Prop where
  in_pool : J ⊆ guardPool A g G
  countable : J.Countable
  fresh : Disjoint J g.domain
  hits : ∀ i ∈ obligations A g x, ∃ y ∈ J, y ∈ A i
  obligation : ∀ y, q y ∈ obligations A g x
  private_inter : ∀ y, J ∩ A (q y) = {y.val}

theorem Guard.exists_private_indices (h : Guard A g ℓ x c G) (ha : FamilyHypotheses A) :
    ∃ J : Set X, ∃ q : J → I, PrivateIndices A g x G J q := by
  let H := obligations A g x
  let T (i : H) := trace A g G i.val
  obtain ⟨J, ⟨sub, hit⟩, _, priv⟩ := Transversal.exists_minimal (h.pool_countable ha)
    (T := T) (fun _ => Set.inter_subset_right) (fun i => h.trace_nonempty i.property)
    (fun i => h.trace_finite ha i.property)
  have privateTrace (y : J) : ∃ i : H, J ∩ T i = {y.val} := priv y y.property
  choose q hq using privateTrace
  refine ⟨J, fun y => (q y).val, sub, (h.pool_countable ha).mono sub,
    Set.disjoint_left.mpr (fun _ hy => (sub hy).2), ?_, fun y => (q y).property, ?_⟩
  · intro i hi
    obtain ⟨y, hy, ht⟩ := hit ⟨i, hi⟩
    exact ⟨y, hy, ht.1⟩
  · intro y
    rw [← hq y]
    ext w
    exact ⟨fun hw => ⟨hw.1, hw.2, sub hw.1⟩, fun hw => ⟨hw.1, hw.2.1⟩⟩

variable {q : J → I}

theorem PrivateIndices.settles (p : PrivateIndices A g x G J q) (hc : x ∈ g.colourClass c) :
    (paint g J (!c) p.fresh).Settled A x := by
  intro i hx
  have extn := le_paint g J (!c) p.fresh
  by_cases hs : g.Split (A i)
  · exact hs.mono extn
  · obtain ⟨y, hy, hi⟩ := p.hits i ⟨hx, hs⟩
    apply split_of_opposite hx (extn c hc) hi
    rw [paint_class]
    exact Or.inr hy

theorem PrivateIndices.newPoints_eq (p : PrivateIndices A g x G J q) (base : f ≤ g) (d : Bool) :
    (paint g J d p.fresh).newPoints f = g.newPoints f ∪ J := by
  unfold newPoints
  rw [paint_domain]
  ext y
  constructor
  · rintro ⟨hy | hy, hf⟩
    · exact Or.inl ⟨hy,hf⟩
    · exact Or.inr hy
  · rintro (⟨hg,hf⟩ | hy)
    · exact ⟨Or.inl hg,hf⟩
    · exact ⟨Or.inr hy, fun hf => Set.disjoint_left.mp p.fresh hy (domain_mono base hf)⟩

theorem PrivateIndices.newPoints_countable (p : PrivateIndices A g x G J q)
    (ad : Admissible A f g ℓ) (d : Bool) : ((paint g J d p.fresh).newPoints f).Countable := by
  rw [p.newPoints_eq ad.extends_base]
  exact ad.countable.union p.countable

noncomputable def relabel (A : I → Set X) (g : PartialColouring X) (ℓ : I → Bool) (d : Bool)
    (i : I) : Bool := by
  classical
  exact if g.Split (A i) then ℓ i else d

theorem Guard.relabel_mem (h : Guard A g ℓ x c G) (d : Bool) {k : I} (hk : k ∈ G) :
    relabel A g ℓ d k = c := by simp [relabel, (h.members k hk).1, (h.members k hk).2]

theorem PrivateIndices.relabel_private (p : PrivateIndices A g x G J q) (d : Bool) (y : J) :
    relabel A g ℓ d (q y) = d := by simp [relabel, (p.obligation y).2]

theorem PrivateIndices.singleton_guard (p : PrivateIndices A g x G J q)
    (ha : FamilyHypotheses A) (hc : x ∈ g.colourClass c) (y : J) :
    Guard A (paint g J (!c) p.fresh) (relabel A g ℓ (!c)) y.val (!c) {q y} := by
  have ho := p.obligation y
  have mem : y.val ∈ J ∩ A (q y) := by rw [p.private_inter]; rfl
  apply PartialColouring.singleton_guard ha (p.settles hc (q y) ho.1)
    (p.relabel_private (!c) y) mem.2
  · rw [paint_class]
    exact Or.inr y.property
  · intro w hw hd
    rw [paint_class] at hd
    rcases hd with old | new
    · exact (ho.2 (split_of_opposite ho.1 hc hw old)).elim
    · have hw' : w ∈ J ∩ A (q y) := ⟨new, hw⟩
      rwa [p.private_inter] at hw'

end AlmostDisjointPropertyB.PartialColouring
