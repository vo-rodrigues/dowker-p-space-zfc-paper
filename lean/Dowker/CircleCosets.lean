module

public import Dowker.OmegaOne
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Instances.AddCircle.Real

public section

open Set

namespace Dowker

theorem not_countable_circle : ¬ (univ : Set UnitAddCircle).Countable := by
  intro hc
  let f : ℝ → UnitAddCircle := fun x ↦ (x : UnitAddCircle)
  have hf : Set.InjOn f (Ico 0 1) := by
    intro a ha b hb hab
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := (0 : ℝ)) (p := (1 : ℝ)) (by simpa using ha) (by simpa using hb)).mp hab
  have hI : (Ico (0 : ℝ) 1).Countable :=
    countable_of_injective_of_countable_image hf (hc.mono (subset_univ _))
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr hI
  rw [Cardinal.mk_Ico_real zero_lt_one] at hcard
  exact Cardinal.aleph0_lt_continuum.not_ge hcard

/-- At each countable stage, the previously chosen translates of the integer
orbit exclude only countably many points of the circle. -/
theorem exists_circle_coset_representatives (t : UnitAddCircle) :
    ∃ x : OmegaOne → UnitAddCircle, ∀ ⦃a b⦄, a < b →
      x b - x a ∉ range (fun k : ℤ ↦ k • t) := by
  classical
  have hstep (b : OmegaOne) (prev : ∀ a < b, UnitAddCircle) :
      ∃ x, ∀ a (ha : a < b), x - prev a ha ∉ range (fun k : ℤ ↦ k • t) := by
    have : Countable (Iio b) := countable_Iio_omegaOne b
    let forbidden := ⋃ a : Iio b, range (fun k : ℤ ↦ k • t + prev a.val a.property)
    have hf : forbidden.Countable := countable_iUnion fun _ ↦ countable_range _
    obtain ⟨x, hx⟩ := not_subset.mp (fun h : (univ : Set UnitAddCircle) ⊆ forbidden ↦
      not_countable_circle (hf.mono h))
    refine ⟨x, fun a ha hmem ↦ hx.2 (mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩)⟩
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, (eq_sub_iff_add_eq.mp hk)⟩
  let x : OmegaOne → UnitAddCircle := WellFoundedLT.fix fun b prev ↦ (hstep b prev).choose
  refine ⟨x, fun a b hab ↦ ?_⟩
  have hfix : x b = (hstep b (fun c _ ↦ x c)).choose := WellFoundedLT.fix_eq _ b
  rw [hfix]
  exact (hstep b (fun c _ ↦ x c)).choose_spec a hab

end Dowker
