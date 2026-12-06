module

public import Dowker.CircleRotation
public import Dowker.MooreOscillation
public import Dowker.OmegaLower
public import Dowker.OscillationColumns
public import Dowker.Weight

public section

/-!
# Oscillation columns below the first uncountable ordinal

Minimal walks and their maximal weights supply all the hypotheses of
the singleton oscillation theorem.
-/

open Set Order

namespace Dowker

private theorem omegaWeight_coherent (C : CSequence) :
    CoherentColumns (fun a x : OmegaOne ↦ C.rho x.val a.val) := by
  intro a b hab
  exact (C.rho_coherent hab b.property).preimage Subtype.val_injective.injOn

/-- Minimal walks on a countable-ordinal C-sequence give oscillation data. -/
noncomputable def CSequence.oscillationData (C : CSequence) : OscillationData OmegaOne where
  e a x := C.rho x.val a.val
  L := C.omegaLower
  traceBelow := C.omegaLower_lt
  traceNonempty := C.omegaLower_nonempty
  traceConcat := by
    intro a d b ha had hdb hsep
    have h := C.omegaLower_concat ha had hdb hsep
    ext x
    rw [h]
    simp only [Finset.mem_union]
  traceTail := C.omegaLower_tail
  eFinite b n := (C.rho_finite b.property n).preimage Subtype.val_injective.injOn
  eCoherent := by
    intro d b c hdb hdc
    refine ((omegaWeight_coherent C hdb).union (omegaWeight_coherent C hdc)).subset ?_
    intro x hx
    by_cases hxb : C.rho x.val d.val = C.rho x.val b.val
    · exact Or.inr ⟨hx.1, fun hxc ↦ hx.2 (hxb.symm.trans hxc)⟩
    · exact Or.inl ⟨hx.1, hxb⟩
  eCountable d := by
    apply (countable_coherent_restrictions _ (omegaWeight_coherent C) d
      (countable_Iio_omegaOne d)).mono
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩

/-- There exist finite-to-one coherent functions and circle-valued oscillation
columns satisfying the countability, difference, and density properties
used to construct the almost-disjoint guessing family. -/
theorem exists_omegaOne_oscillation_columns :
    ∃ (t : UnitAddCircle) (e : OmegaOne → OmegaOne → ℕ) (p : OmegaOne → OmegaOne → UnitAddCircle),
      (∀ a n, {x | x < a ∧ e a x = n}.Finite) ∧
      (∀ ⦃l a b : OmegaOne⦄, IsSuccLimit l → l ≤ a → a < b →
        ∃ S : Set UnitAddCircle, S.Finite ∧ S ⊆ range (fun k : ℤ ↦ k • t) ∧
          ∃ η < l, ∀ x, η < x → x < l → p b x - p a x ∈ S) ∧
      (∀ γ, (range fun a : Ici γ ↦
        (fun x : Iio γ ↦ e a.val x.val, fun x : Iio γ ↦ p a.val x.val)).Countable) ∧
      ∀ B : Set OmegaOne, ¬ B.Countable → ∃ γ, ∀ a, γ ≤ a → Dense (p a '' (B ∩ Iio γ)) := by
  let D := CSequence.standard.oscillationData
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨t, _, ht⟩ := exists_dense_circle_rotation
  refine ⟨t, D.e, oscillationColumn D t, ?_, ?_, ?_, ?_⟩
  · exact fun a n ↦ (D.eFinite a n).subset fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  · intro l a b hl hla hab
    exact oscillationColumn_finite_differences D t hl hla hab
  · intro γ
    exact countable_oscillation_restrictions D t γ
      (D.countable_lower_restrictions countable_Iio_omegaOne γ)
  · intro B hB
    apply dense_columns_of_rectangle (oscillationColumn_rectangle ?_ ht)
      countable_Iic_omegaOne (fun _ ↦ bddAbove_of_countable_omegaOne) hB
    exact D.exists_finite_runs cof_omegaOne_ne_aleph0 countable_Iio_omegaOne

end Dowker
