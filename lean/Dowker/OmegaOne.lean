module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

public section

open Cardinal Order Set
open scoped Ordinal

namespace Dowker

/-- The well-order of all countable ordinals. -/
noncomputable abbrev OmegaOne := Set.Iio (ω₁ : Ordinal.{0})

instance : Nonempty OmegaOne :=
  ⟨⟨0, (Cardinal.isSuccLimit_omega 1).bot_lt⟩⟩

noncomputable instance : OrderBot OmegaOne :=
  WellFoundedLT.toOrderBot _

noncomputable instance : ConditionallyCompleteLinearOrderBot OmegaOne :=
  WellFoundedLT.conditionallyCompleteLinearOrderBot _

instance : NoMaxOrder OmegaOne where
  exists_gt x := by
    refine ⟨⟨Order.succ x.val, (Cardinal.isSuccLimit_omega 1).succ_lt x.property⟩, ?_⟩
    change x.val < Order.succ x.val
    exact Order.lt_succ _

theorem cardinalMk_omegaOne : #OmegaOne = ℵ₁ := by
  rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_one]

theorem cof_omegaOne : Order.cof OmegaOne = ℵ₁ := by
  rw [Ordinal.cof_Iio, Ordinal.lift_omega, Ordinal.lift_one, Cardinal.cof_omega_one]

instance : IsRegularCardinalOrder OmegaOne where
  type_lt_le_ord_cof := by
    change typeLT (Iio (ω₁ : Ordinal.{0})) ≤ (Order.cof OmegaOne).ord
    rw [cof_omegaOne, Cardinal.ord_aleph]
    rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal, Ordinal.lift_omega, Ordinal.lift_one]

theorem cof_omegaOne_ne_aleph0 : Order.cof OmegaOne ≠ ℵ₀ := by
  rw [cof_omegaOne]
  exact aleph0_lt_aleph_one.ne'

theorem countable_Iio_omegaOne (x : OmegaOne) : (Iio x).Countable :=
  (countable_Iio_of_lt_omega_one x.property).preimage Subtype.val_injective

theorem countable_Iic_omegaOne (x : OmegaOne) : (Iic x).Countable := by
  obtain ⟨y, hxy⟩ := exists_gt x
  exact (countable_Iio_omegaOne y).mono fun _ hz ↦ hz.trans_lt hxy

theorem bddAbove_of_countable_omegaOne {s : Set OmegaOne} (hs : s.Countable) : BddAbove s := by
  apply BddAbove.of_not_isCofinal
  intro hc
  have h := Order.cof_le hc
  rw [cof_omegaOne] at h
  exact aleph0_lt_aleph_one.not_ge (h.trans (le_aleph0_iff_set_countable.mpr hs))

theorem not_countable_omegaOne : ¬ (univ : Set OmegaOne).Countable := by
  intro h
  obtain ⟨x, hx⟩ := bddAbove_of_countable_omegaOne h
  obtain ⟨y, hy⟩ := exists_gt x
  exact hy.not_ge (hx (mem_univ y))

theorem isCofinal_iff_not_countable_omegaOne {s : Set OmegaOne} :
    IsCofinal s ↔ ¬ s.Countable := by
  rw [← not_bddAbove_iff_isCofinal]
  exact not_congr ⟨fun ⟨x, hx⟩ ↦ (countable_Iic_omegaOne x).mono hx,
    bddAbove_of_countable_omegaOne⟩

theorem exists_isLUB_omegaOne {s : Set OmegaOne} (hne : s.Nonempty) (hbd : BddAbove s) :
    ∃ l, IsLUB s l :=
  ⟨sSup s, isLUB_csSup hne hbd⟩

end Dowker
