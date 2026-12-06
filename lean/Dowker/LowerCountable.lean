module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.WellFounded

public section

/-!
# Countable levels of the lower-trace tree

The gluing argument of Moore's Proposition 7.13 expresses each restricted
column by a shorter restriction and a single value at the new endpoint.
-/

open Set

namespace Dowker

private theorem countable_finsets_below {X : Type*} [LinearOrder X] {δ : X}
    (hδ : (Iio δ).Countable) : {s : Finset X | ∀ ξ ∈ s, ξ < δ}.Countable := by
  apply countable_of_injective_of_countable_image Finset.coe_injective.injOn
  apply (countable_ofPred_finite_subset hδ).mono
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s.finite_toSet, hs⟩

open Classical in
private theorem countable_lowerTrace_closed_levels {X : Type*} [LinearOrder X] [WellFoundedLT X]
    (L : X → X → Finset X) (hcountable : ∀ γ : X, (Iio γ).Countable)
    (hbelow : ∀ ⦃ξ β x⦄, ξ ≤ β → x ∈ L ξ β → x < ξ)
    (hlocal : ∀ ⦃γ β⦄, (Iio γ).Nonempty → γ < β →
      ∃ η < γ, ∀ ξ, η < ξ → ξ < γ → L ξ β = L γ β ∪ L ξ γ)
    (γ : X) : (range fun β : Ici γ => fun ξ : Iic γ => L ξ.1 β.1).Countable := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    let F : Set (Finset X) := {s | ∀ ξ ∈ s, ξ < γ}
    have : Countable F := (countable_finsets_below (hcountable γ)).to_subtype
    by_cases hmin : ¬ (Iio γ).Nonempty
    · refine (countable_range (fun s : F => fun _ : Iic γ => s.1)).mono ?_
      rintro _ ⟨β, rfl⟩
      refine ⟨⟨L γ β.1, fun _ hx => hbelow β.2 hx⟩, ?_⟩
      funext ξ
      have : ξ.1 = γ := le_antisymm ξ.2 (le_of_not_gt fun hlt => hmin ⟨ξ.1, hlt⟩)
      simp [this]
    let short (η : Iio γ) : Set (Iic η.1 → Finset X) :=
      range fun β : Ici η.1 => fun ξ : Iic η.1 => L ξ.1 β.1
    let glue (η : Iio γ) (w : short η × F) (ξ : Iic γ) : Finset X :=
      if h : ξ.1 ≤ η.1 then w.1.1 ⟨ξ.1, h⟩
      else if ξ.1 = γ then w.2.1 else w.2.1 ∪ L ξ.1 γ
    have hcount : (⋃ η : Iio γ, range (glue η)).Countable := by
      have : Countable (Iio γ) := (hcountable γ).to_subtype
      apply countable_iUnion
      intro η
      have : Countable (short η) := (ih η.1 (mem_Iio.mp η.2)).to_subtype
      apply countable_range
    refine (hcount.insert (fun ξ : Iic γ => L ξ.1 γ)).mono ?_
    rintro _ ⟨β, rfl⟩
    rcases eq_or_lt_of_le β.2 with heq | hlt
    · exact Or.inl (by simp [heq])
    obtain ⟨η, hηγ, htail⟩ := hlocal (not_not.mp hmin) hlt
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨⟨η, hηγ⟩, ?_⟩
    refine ⟨⟨⟨(fun ξ : Iic η => L ξ.1 β.1), ⟨⟨β.1, hηγ.le.trans β.2⟩, rfl⟩⟩,
      ⟨L γ β.1, fun _ hx => hbelow β.2 hx⟩⟩, ?_⟩
    funext ξ
    by_cases hξ : ξ.1 ≤ η
    · simp [glue, hξ]
    rcases eq_or_lt_of_le ξ.2 with heq | hξγ
    · simp [glue, heq]
    · simp [glue, hξ, ne_of_lt hξγ, htail ξ.1 (lt_of_not_ge hξ) hξγ]

open Classical in
/-- Lower-trace restrictions form countable levels when traces eventually concatenate. -/
theorem countable_lowerTrace_restrictions {X : Type*} [LinearOrder X] [WellFoundedLT X]
    (L : X → X → Finset X) (hcountable : ∀ γ : X, (Iio γ).Countable)
    (hbelow : ∀ ⦃ξ β x⦄, ξ ≤ β → x ∈ L ξ β → x < ξ)
    (hlocal : ∀ ⦃γ β⦄, (Iio γ).Nonempty → γ < β →
      ∃ η < γ, ∀ ξ, η < ξ → ξ < γ → L ξ β = L γ β ∪ L ξ γ)
    (γ : X) : (range fun β : Ici γ => fun ξ : Iio γ => L ξ.1 β.1).Countable := by
  let restrict : (Iic γ → Finset X) → (Iio γ → Finset X) :=
    fun f ξ => f ⟨ξ.1, le_of_lt ξ.2⟩
  apply ((countable_lowerTrace_closed_levels L hcountable hbelow hlocal γ).image restrict).mono
  rintro _ ⟨β, rfl⟩
  exact ⟨_, mem_range_self β, rfl⟩

end Dowker
