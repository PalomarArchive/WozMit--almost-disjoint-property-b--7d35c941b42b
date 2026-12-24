module

public import AlmostDisjointPropertyB.Settling

@[expose] public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X} {f g : PartialColouring X} {ℓ : I → Bool}
  {G B : Set I} {J : Set X} {q : J → I} {x z : X} {c : Bool}

theorem Guard.keep (b : Guard A g ℓ z c B) (p : PrivateIndices A g x G J q) :
    Guard A (paint g J (!c) p.fresh) (relabel A g ℓ (!c)) z c B := by
  have extn := le_paint g J (!c) p.fresh
  refine ⟨extn c b.coloured, b.finite, fun k hk =>
    ⟨(b.members k hk).1.mono extn, b.relabel_mem _ hk⟩, ?_⟩
  intro i hz hi
  obtain ⟨k, hk, w, hw, fresh⟩ := b.covers i hz (fun hs => hi (hs.mono extn))
  refine ⟨k, hk, w, hw, ?_⟩
  rw [paint_domain]
  rintro (old | new)
  · exact fresh old
  · exact hi (split_of_opposite hz (extn c b.coloured) hw.1
      (by rw [paint_class]; exact Or.inr new))

def repairPoints (A : I → Set X) (J : Set X) (B : Set I) : Set J :=
  {y | y.val ∈ ⋃ k ∈ B, A k}

theorem repairPoints_finite (ha : FamilyHypotheses A) (h : Guard A g ℓ x c G)
    (b : Guard A g ℓ z (!c) B) (p : PrivateIndices A g x G J q) :
    (repairPoints A J B).Finite := by
  have bound : (⋃ j ∈ B, ⋃ k ∈ G, A j ∩ A k).Finite :=
    b.finite.biUnion fun j hj => h.finite.biUnion fun k hk =>
      ha.inter_finite j k (by
        rintro rfl
        have eq := (b.members j hj).2.symm.trans (h.members j hk).2
        cases c <;> contradiction)
  apply (bound.preimage (f := fun y : J => y.val) Subtype.val_injective.injOn).subset
  intro y hy
  obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp (p.in_pool y.property).1
  exact Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_iUnion₂.mpr ⟨k, hk, hyj, hyk⟩⟩

theorem Guard.repair (b : Guard A g ℓ z (!c) B) (ha : FamilyHypotheses A)
    (h : Guard A g ℓ x c G) (p : PrivateIndices A g x G J q) :
    Guard A (paint g J (!c) p.fresh) (relabel A g ℓ (!c)) z (!c)
      (B ∪ q '' repairPoints A J B) := by
  have extn := le_paint g J (!c) p.fresh
  refine ⟨extn _ b.coloured, b.finite.union ((repairPoints_finite ha h b p).image q), ?_, ?_⟩
  · rintro k (hk | ⟨y, _, rfl⟩)
    · exact ⟨(b.members k hk).1.mono extn, b.relabel_mem _ hk⟩
    · exact (p.singleton_guard (ℓ := ℓ) ha h.coloured y).members _ rfl
  · intro i hz hi
    obtain ⟨k, hk, w, hw, fresh⟩ := b.covers i hz (fun hs => hi (hs.mono extn))
    by_cases hj : w ∈ J
    · let y : J := ⟨w,hj⟩
      obtain ⟨j, hj', cov⟩ := (p.singleton_guard (ℓ := ℓ) ha h.coloured y).covers i hw.1 hi
      have eq : j = q y := hj'
      subst j
      exact ⟨q y, Or.inr ⟨y, Set.mem_iUnion₂.mpr ⟨k,hk,hw.2⟩, rfl⟩, cov⟩
    · exact ⟨k, Or.inl hk, w, hw, by rw [paint_domain]; exact fun e => e.elim fresh hj⟩

theorem settle_one (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ)
    (hx : x ∈ g.newPoints f) :
    ∃ g' ℓ', g ≤ g' ∧ Admissible A f g' ℓ' ∧ g'.Settled A x := by
  rcases settling_cases ad hx with ⟨_, _, hs⟩ | ⟨_, c, G, h⟩
  · exact ⟨g, ℓ, le_rfl, ad, hs⟩
  obtain ⟨J, q, p⟩ := h.exists_private_indices ha
  have extn := le_paint g J (!c) p.fresh
  refine ⟨_, relabel A g ℓ (!c), extn, ⟨ad.extends_base.trans extn, p.newPoints_countable ad _, ?_⟩,
    p.settles h.coloured⟩
  intro z hz d hd
  rw [p.newPoints_eq ad.extends_base] at hz
  rcases hz with old | new
  · obtain ⟨e, he⟩ := old.1
    obtain rfl := colour_unique (extn e he) hd
    obtain ⟨B, b⟩ := ad.guarded z old e he
    rcases eq_or_eq_opposite e c with rfl | rfl
    · exact ⟨_, b.keep p⟩
    · exact ⟨_, b.repair ha h p⟩
  · have sg := p.singleton_guard (ℓ := ℓ) ha h.coloured ⟨z,new⟩
    exact colour_unique sg.coloured hd ▸ ⟨_, sg⟩

theorem settle_list (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ) (xs : List X)
    (valid : ∀ x ∈ xs, x ∈ g.newPoints f) :
    ∃ h l, g ≤ h ∧ Admissible A f h l ∧ ∀ x ∈ xs, h.Settled A x := by
  induction xs generalizing g ℓ with
  | nil => exact ⟨g, ℓ, le_rfl, ad, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, l, extn, ak, sx⟩ := settle_one ha ad (valid x (by simp))
    obtain ⟨h, l', kh, ah, rest⟩ := ih ak (fun y hy => by
      have old := valid y (List.mem_cons_of_mem _ hy)
      exact ⟨domain_mono extn old.1, old.2⟩)
    exact ⟨h, l', extn.trans kh, ah, fun y hy =>
      (List.mem_cons.mp hy).elim (fun e => e ▸ sx.mono kh) (rest y)⟩

end AlmostDisjointPropertyB.PartialColouring
