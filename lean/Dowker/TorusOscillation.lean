module

public import Dowker.OmegaOscillation
public import Dowker.TorusRotation

public section

open Set Order

namespace Dowker

/-- Late oscillation columns have jointly dense coordinates. At each point
of a sufficiently late tail, both differences use one common integer
drawn from a finite set. -/
theorem exists_omegaOne_torus_oscillation_columns :
    ∃ (s t : UnitAddCircle) (e : OmegaOne → OmegaOne → ℕ)
      (p q : OmegaOne → OmegaOne → UnitAddCircle),
      (∀ a n, {x | x < a ∧ e a x = n}.Finite) ∧
      (∀ ⦃a b : OmegaOne⦄, IsSuccLimit a → a < b →
        ∃ S : Finset ℤ, ∃ η < a, ∀ x, η < x → x < a →
          ∃ k ∈ S, p b x - p a x = k • s ∧ q b x - q a x = k • t) ∧
      (∀ γ, (range fun a : Ici γ ↦
        (fun x : Iio γ ↦ e a.val x.val, fun x : Iio γ ↦ p a.val x.val,
          fun x : Iio γ ↦ q a.val x.val)).Countable) ∧
      ∀ B : Set OmegaOne, ¬ B.Countable → ∃ γ, ∀ a, γ ≤ a →
        Dense ((fun x ↦ (p a x, q a x)) '' (B ∩ Iio γ)) := by
  classical
  let D := CSequence.standard.oscillationData
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨v, hv⟩ := exists_dense_torus_rotation
  let c := oscillationColumn D v
  refine ⟨v.1, v.2, D.e, fun a x ↦ (c a x).1, fun a x ↦ (c a x).2, ?_, ?_, ?_, ?_⟩
  · exact fun a n ↦ (D.eFinite a n).subset fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  · intro a b ha hab
    obtain ⟨S, hS, hSsub, η, hη, hdiff⟩ :=
      oscillationColumn_finite_differences D v ha le_rfl hab
    let k : S → ℤ := fun z ↦ (hSsub z.property).choose
    have := hS.fintype
    refine ⟨Finset.univ.image k, η, hη, fun x hηx hxa ↦ ?_⟩
    let z : S := ⟨c b x - c a x, hdiff x hηx hxa⟩
    have hz : k z • v = c b x - c a x := (hSsub z.property).choose_spec
    exact ⟨k z, Finset.mem_image_of_mem k (Finset.mem_univ z),
      (congrArg Prod.fst hz).symm, (congrArg Prod.snd hz).symm⟩
  · intro γ
    let split (ef : (Iio γ → ℕ) × (Iio γ → UnitAddCircle × UnitAddCircle)) :=
      (ef.1, fun x : Iio γ ↦ (ef.2 x).1, fun x : Iio γ ↦ (ef.2 x).2)
    refine ((countable_oscillation_restrictions D v γ
      (D.countable_lower_restrictions countable_Iio_omegaOne γ)).image split).mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨(fun x : Iio γ ↦ D.e a.val x.val, fun x : Iio γ ↦ c a.val x.val), ⟨a, rfl⟩, rfl⟩
  · intro B hB
    exact dense_columns_of_rectangle
      (oscillationColumn_rectangle
        (D.exists_finite_runs cof_omegaOne_ne_aleph0 countable_Iio_omegaOne) hv)
      countable_Iic_omegaOne (fun _ ↦ bddAbove_of_countable_omegaOne) hB

end Dowker
