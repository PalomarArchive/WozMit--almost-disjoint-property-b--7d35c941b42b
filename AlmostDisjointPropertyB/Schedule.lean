module

public import AlmostDisjointPropertyB.Repair

@[expose] public section
namespace AlmostDisjointPropertyB.PartialColouring

variable {X I : Type*} {A : I → Set X} {f g : PartialColouring X} {ℓ : I → Bool}

/-- Decode one slot of a countable layer, forgetting the membership certificate. -/
noncomputable def layerRow {S : Set X} (hs : S.Countable) (j : ℕ) : Option X :=
  (Transversal.enumeration hs j).map Subtype.val

theorem layerRow_range {S : Set X} (hs : S.Countable) (x : X) :
    (∃ j, layerRow hs j = some x) ↔ x ∈ S := by
  constructor
  · rintro ⟨j,h⟩
    unfold layerRow at h
    cases e : Transversal.enumeration hs j with
    | none => simp [e] at h
    | some y =>
      simp [e] at h
      exact h ▸ y.property
  · intro hx
    obtain ⟨j,h⟩ := Transversal.enumeration_covers hs ⟨x,hx⟩
    exact ⟨j, by simp [layerRow,h]⟩

structure Round (A : I → Set X) (f : PartialColouring X) where
  colouring : PartialColouring X
  label : I → Bool
  admissible : Admissible A f colouring label
  row : ℕ → ℕ → Option X
  valid : ∀ i j x, row i j = some x → x ∈ colouring.newPoints f

namespace Round

noncomputable def initial (ad : Admissible A f g ℓ) : Round A f where
  colouring := g
  label := ℓ
  admissible := ad
  row i := if i = 0 then layerRow ad.countable else fun _ => none
  valid i j x h := by
    split at h
    · exact (layerRow_range _ _).mp ⟨j,h⟩
    · contradiction

variable (r : Round A f) (n : ℕ)

def requests := (List.range (n+1)).filterMap fun i => r.row i (n-i)

theorem requests_valid : ∀ x ∈ r.requests n, x ∈ r.colouring.newPoints f := by
  intro x hx
  obtain ⟨i, _, h⟩ := List.mem_filterMap.mp hx
  exact r.valid _ _ _ h

theorem layer_subset {k : PartialColouring X} :
    k.newPoints r.colouring ⊆ k.newPoints f :=
  fun _ h => ⟨h.1, fun hf => h.2 (domain_mono r.admissible.extends_base hf)⟩

structure Successor (s : Round A f) : Prop where
  extends_old : r.colouring ≤ s.colouring
  old_rows : ∀ i ≤ n, s.row i = r.row i
  new_row : ∀ x, (∃ j, s.row (n+1) j = some x) ↔ x ∈ s.colouring.newPoints r.colouring
  settled : ∀ x ∈ r.requests n, s.colouring.Settled A x

theorem exists_successor (ha : FamilyHypotheses A) : ∃ s, r.Successor n s := by
  classical
  obtain ⟨k, l, extn, ad, done⟩ := settle_list ha r.admissible (r.requests n) (r.requests_valid n)
  have hc := ad.countable.mono (r.layer_subset (k := k))
  let s : Round A f := {
    colouring := k, label := l, admissible := ad
    row := fun i => if i = n+1 then layerRow hc else r.row i
    valid := by
      intro i j x h
      split at h
      · exact r.layer_subset ((layerRow_range hc _).mp ⟨j,h⟩)
      · have old := r.valid _ _ _ h
        exact ⟨domain_mono extn old.1, old.2⟩ }
  exact ⟨s, extn, fun i hi => by simp [s, Nat.ne_of_lt (Nat.lt_succ_of_le hi)],
    fun x => by simpa [s] using layerRow_range hc x, done⟩

end Round

noncomputable def rounds (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ) :
    ℕ → Round A f
  | 0 => Round.initial ad
  | n+1 => ((rounds ha ad n).exists_successor n ha).choose

theorem rounds_step (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ) (n : ℕ) :
    (rounds ha ad n).Successor n (rounds ha ad (n+1)) :=
  ((rounds ha ad n).exists_successor n ha).choose_spec

theorem rounds_mono (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ) :
    Monotone (fun n => (rounds ha ad n).colouring) :=
  monotone_nat_of_le_succ fun n => (rounds_step ha ad n).extends_old

theorem saved_row (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ) {i n : ℕ} (hin : i ≤ n) :
    (rounds ha ad n).row i = (rounds ha ad i).row i := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((rounds_step ha ad n).old_rows i hn).trans ih

theorem diagonal_settled (ha : FamilyHypotheses A) (ad : Admissible A f g ℓ) {i j : ℕ} {x : X}
    (slot : (rounds ha ad i).row i j = some x) :
    (rounds ha ad (i+j+1)).colouring.Settled A x := by
  apply (rounds_step ha ad (i+j)).settled
  apply List.mem_filterMap.mpr
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  rw [saved_row ha ad (Nat.le_add_right i j)]
  simpa using slot

theorem good_extension (ha : FamilyHypotheses A) (hf : f.Good A) (ad : Admissible A f g ℓ) :
    ∃ h ≥ g, h.Good A := by
  classical
  let s n := (rounds ha ad n).colouring
  have mono : Monotone s := rounds_mono ha ad
  let h := chainUnion mono.isChain_range
  have stage_le (n : ℕ) : s n ≤ h := le_chainUnion _ ⟨n,rfl⟩
  refine ⟨h, stage_le 0, ?_⟩
  intro x hx
  by_cases base : x ∈ f.domain
  · exact (hf x base).mono (ad.extends_base.trans (stage_le 0))
  obtain ⟨_, ⟨n,rfl⟩, hn⟩ := (mem_domain_chainUnion _).mp hx
  have appears : ∃ k, x ∈ (s k).domain := ⟨n,hn⟩
  let i := Nat.find appears
  have first : x ∈ (s i).domain := Nat.find_spec appears
  have slot : ∃ j, (rounds ha ad i).row i j = some x := by
    cases hi : i with
    | zero =>
      have birth : x ∈ g.newPoints f := ⟨by simpa [hi, s, rounds, Round.initial] using first, base⟩
      simpa [rounds, Round.initial] using (layerRow_range ad.countable x).mpr birth
    | succ k =>
      apply ((rounds_step ha ad k).new_row x).mpr
      refine ⟨hi ▸ first, ?_⟩
      exact Nat.find_min appears (show k < i by omega)
  obtain ⟨j,hj⟩ := slot
  exact (diagonal_settled ha ad hj).mono (stage_le (i+j+1))

end AlmostDisjointPropertyB.PartialColouring
