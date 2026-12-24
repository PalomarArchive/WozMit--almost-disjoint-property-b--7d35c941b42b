module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Fintype.Order

@[expose] public section
namespace AlmostDisjointPropertyB.Transversal

variable {X I : Type*} {T : I → Set X} {U J : Set X}

def Hits (T : I → Set X) (J : Set X) := ∀ i, ∃ x ∈ J, x ∈ T i

def IsTransversal (U : Set X) (T : I → Set X) (J : Set X) := J ⊆ U ∧ Hits T J

def IsMinimal (T : I → Set X) (J : Set X) := ∀ K ⊆ J, Hits T K → J ⊆ K

private theorem private_of_failed_delete (hit : Hits T J) {x : X}
    (fail : ¬ Hits T (J \ {x})) : ∃ i, J ∩ T i = {x} := by
  classical
  change ¬ ∀ i, ∃ z ∈ J \ {x}, z ∈ T i at fail
  obtain ⟨i, hi⟩ := Classical.not_forall.mp fail
  have only : ∀ z ∈ J ∩ T i, z = x := by
    intro z hz
    by_contra ne
    exact hi ⟨z, ⟨hz.1, ne⟩, hz.2⟩
  obtain ⟨w, hw, ht⟩ := hit i
  have hw' : w ∈ J ∩ T i := ⟨hw, ht⟩
  exact ⟨i, Set.Subset.antisymm (fun z hz => only z hz)
    (Set.singleton_subset_iff.mpr (only w hw' ▸ hw'))⟩

theorem minimal_iff_private (hit : Hits T J) :
    IsMinimal T J ↔ ∀ x ∈ J, ∃ i, J ∩ T i = {x} := by
  constructor
  · intro h x hx
    apply private_of_failed_delete hit
    intro hd
    exact (h _ Set.sdiff_subset hd hx).2 rfl
  · intro h K sub hk x hx
    obtain ⟨i, hi⟩ := h x hx
    obtain ⟨y, hy, ht⟩ := hk i
    have e : y ∈ J ∩ T i := ⟨sub hy, ht⟩
    rw [hi] at e
    exact (Set.mem_singleton_iff.mp e) ▸ hy

noncomputable def enumeration (h : U.Countable) : ℕ → Option U :=
  letI := h.toEncodable
  Encodable.decode₂ U

theorem enumeration_covers (h : U.Countable) (x : U) : ∃ n, enumeration h n = some x := by
  let := h.toEncodable
  exact ⟨Encodable.encode x, Encodable.decode₂_encode x⟩

noncomputable def deletion (T : I → Set X) (K : Set X) (slot : Option U) : Set X := by
  classical
  exact match slot with
  | none => K
  | some y => if Hits T (K \ {y.val}) then K \ {y.val} else K

private theorem deletion_spec (h : Hits T J) (s : Option U) :
    deletion T J s ⊆ J ∧ Hits T (deletion T J s) := by
  classical
  cases s with
  | none => exact ⟨Set.Subset.rfl, h⟩
  | some y =>
    by_cases hd : Hits T (J \ {y.val})
    · simp [deletion, hd]
    · simpa [deletion, hd] using h

noncomputable def stages (T : I → Set X) (h : U.Countable) : ℕ → Set X
  | 0 => U
  | n+1 => deletion T (stages T h n) (enumeration h n)

theorem stages_hit (h : U.Countable) (base : Hits T U) (n : ℕ) : Hits T (stages T h n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact (deletion_spec ih _).2

theorem stages_antitone (h : U.Countable) (base : Hits T U) : Antitone (stages T h) :=
  antitone_nat_of_succ_le fun n => (deletion_spec (stages_hit h base n) _).1

theorem finite_limit_hits {S : ℕ → Set X} (anti : Antitone S)
    (fin : ∀ i, (T i).Finite) (hit : ∀ n, Hits T (S n)) : Hits T (⋂ n, S n) := by
  classical
  intro i
  by_contra hn
  have gone (x : T i) : ∃ n, x.val ∉ S n := by
    by_contra! h
    exact hn ⟨x.val, Set.mem_iInter.mpr h, x.property⟩
  choose stage lost using gone
  let := (fin i).fintype
  obtain ⟨N, bound⟩ := Finite.exists_le stage
  obtain ⟨w, hw, ht⟩ := hit N i
  exact lost ⟨w, ht⟩ (anti (bound ⟨w, ht⟩) hw)

theorem exists_minimal (h : U.Countable) (contained : ∀ i, T i ⊆ U)
    (nonempty : ∀ i, (T i).Nonempty) (fin : ∀ i, (T i).Finite) :
    ∃ J, IsTransversal U T J ∧ IsMinimal T J ∧ ∀ x ∈ J, ∃ i, J ∩ T i = {x} := by
  classical
  have base : Hits T U := fun i => (nonempty i).elim fun x hx => ⟨x, contained i hx, hx⟩
  let S := stages T h
  let J := ⋂ n, S n
  have sub (n : ℕ) : J ⊆ S n := Set.iInter_subset _ n
  have hit := finite_limit_hits (stages_antitone h base) fin (stages_hit h base)
  have priv (x : X) (hx : x ∈ J) : ∃ i, J ∩ T i = {x} := by
    obtain ⟨n, slot⟩ := enumeration_covers h ⟨x, sub 0 hx⟩
    have survive := sub (n+1) hx
    change x ∈ deletion T (S n) (enumeration h n) at survive
    have fail : ¬ Hits T (S n \ {x}) := by
      intro ok
      simp [slot, deletion, ok] at survive
    obtain ⟨i, hi⟩ := private_of_failed_delete (stages_hit h base n) fail
    have narrow : J ∩ T i ⊆ {x} := hi ▸ Set.inter_subset_inter_left _ (sub n)
    obtain ⟨w, hw, ht⟩ := hit i
    have eq : w = x := narrow ⟨hw, ht⟩
    exact ⟨i, Set.Subset.antisymm narrow (Set.singleton_subset_iff.mpr ⟨hx, eq ▸ ht⟩)⟩
  exact ⟨J, ⟨sub 0, hit⟩, (minimal_iff_private hit).mpr priv, priv⟩

end AlmostDisjointPropertyB.Transversal
