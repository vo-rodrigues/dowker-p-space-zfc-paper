module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Countable

public section

/-!
# C-sequences on the countable ordinals

Each nonzero countable ordinal has a cofinal set whose proper initial segments
are finite. These sets prescribe the steps of the minimal walks.
-/

open Set Order
open scoped Ordinal

namespace Dowker

/-- The ladders used in minimal walks below the first uncountable ordinal. -/
structure CSequence where
  ladder : Ordinal.{0} → Set Ordinal.{0}
  lt_ladder : ∀ β, ladder β ⊆ Iio β
  cofinal : ∀ ⦃α β⦄, α < β → β < ω₁ → ∃ γ ∈ ladder β, α ≤ γ
  finite_below : ∀ ⦃α β⦄, α < β → (ladder β ∩ Iio α).Finite

private noncomputable def increasingLadder {β : Ordinal.{0}} (hβ : IsSuccLimit β)
    (e : ℕ → Ordinal.{0}) : ℕ → Iio β
  | 0 => ⟨0, hβ.bot_lt⟩
  | n + 1 =>
      let a := (increasingLadder hβ e n).val
      let b := if e n < β then e n else 0
      ⟨succ (max a b), hβ.succ_lt (max_lt (increasingLadder hβ e n).prop (by
        dsimp [b]
        split
        · assumption
        · exact hβ.bot_lt))⟩

private theorem exists_ladder (β : Ordinal.{0}) :
    ∃ s : Set Ordinal.{0}, s ⊆ Iio β ∧
      (∀ α < β, (s ∩ Iio α).Finite) ∧
      (β < ω₁ → ∀ α < β, ∃ γ ∈ s, α ≤ γ) := by
  classical
  by_cases hβ : β < ω₁
  · rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hlim
    · exact ⟨∅, empty_subset _, by simp⟩
    · refine ⟨{δ}, ?_, fun _ _ ↦ (finite_singleton _).inter_of_left _, ?_⟩
      · simp
      · intro _ α hα
        exact ⟨δ, mem_singleton _, Order.le_of_lt_succ hα⟩
    · obtain ⟨e, he⟩ := countable_iff_exists_subset_range.mp
        (Cardinal.countable_Iio_of_lt_omega_one hβ)
      let f (n : ℕ) : Ordinal.{0} := (increasingLadder hlim e n).val
      have hf : StrictMono f := by
        apply strictMono_nat_of_lt_succ
        intro n
        change f n < (increasingLadder hlim e (n + 1)).val
        rw [increasingLadder]
        exact (le_max_left _ _).trans_lt (lt_succ _)
      let s := range f
      have hcofinal (α : Ordinal.{0}) (hα : α < β) : ∃ i : ℕ, α ≤ f i := by
        obtain ⟨n, rfl⟩ := he (mem_Iio.mpr hα)
        refine ⟨n + 1, ?_⟩
        change e n ≤ (increasingLadder hlim e (n + 1)).val
        rw [increasingLadder]
        change e n ≤ succ (max (f n) (if e n < β then e n else 0))
        rw [ite_eq_left hα]
        exact (le_max_right _ _).trans (le_succ _)
      refine ⟨s, ?_, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact (increasingLadder hlim e i).prop
      · intro α hα
        obtain ⟨i, hi⟩ := hcofinal α hα
        refine ((finite_lt_nat i).image f).subset ?_
        rintro _ ⟨⟨j, rfl⟩, hj⟩
        exact ⟨j, hf.lt_iff_lt.mp (lt_of_lt_of_le hj hi), rfl⟩
      · intro _ α hα
        obtain ⟨i, hi⟩ := hcofinal α hα
        exact ⟨f i, mem_range_self i, hi⟩
  · exact ⟨∅, empty_subset _, by simp, fun h ↦ (hβ h).elim⟩

/-- Choose a fundamental sequence at each countable limit ordinal and the
predecessor singleton at each countable successor ordinal. -/
noncomputable def CSequence.standard : CSequence where
  ladder β := (exists_ladder β).choose
  lt_ladder β := (exists_ladder β).choose_spec.1
  cofinal := fun {α β} hα hβ ↦ (exists_ladder β).choose_spec.2.2 hβ α hα
  finite_below := fun {α β} h ↦ (exists_ladder β).choose_spec.2.1 α h

end Dowker
