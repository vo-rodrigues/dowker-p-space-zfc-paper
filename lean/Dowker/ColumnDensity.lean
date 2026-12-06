module

public import Mathlib.Topology.Bases
public import Mathlib.Order.WellFounded

public section

/-!
# Density from the rectangle property

A rectangle property for columns indexed by a well-order with countable
proper initial segments yields density on one fixed initial segment of
each uncountable set, uniformly in all sufficiently late columns.
-/

open Set

namespace Dowker

variable {ι Y : Type*} [LinearOrder ι] [TopologicalSpace Y]

/-- Every uncountable rectangle of row and column indices meets each nonempty open set. -/
@[expose] def ColumnRectangle (p : ι → ι → Y) : Prop :=
  ∀ (B H : Set ι), ¬ B.Countable → ¬ H.Countable →
    ∀ U : Set Y, IsOpen U → U.Nonempty →
      ∃ ξ ∈ B, ∃ α ∈ H, ξ < α ∧ p α ξ ∈ U

variable [WellFoundedLT ι]

/-- The rows in a fixed initial segment suffice to meet a prescribed open set. -/
theorem columns_meet_open_of_rectangle {p : ι → ι → Y} (hp : ColumnRectangle p)
    (hIic : ∀ a : ι, (Iic a).Countable)
    (hBounded : ∀ s : Set ι, s.Countable → BddAbove s)
    {B : Set ι} (hB : ¬ B.Countable) {U : Set Y} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ γ : ι, ∀ α : ι, γ ≤ α → ∃ ξ ∈ B ∩ Iio γ, p α ξ ∈ U := by
  classical
  have habove (a : ι) : ∃ ξ ∈ B, a < ξ := by
    by_contra! h
    exact hB ((hIic a).mono fun x hx ↦ h x hx)
  by_contra! hbad
  have hstep (ν : ι) (prev : Iio ν → ι × ι) :
      ∃ q : ι × ι, q.2 ∈ B ∧ q.1 < q.2 ∧
        ∀ μ : Iio ν, (prev μ).2 < q.1 ∧ ((prev μ).2 ∈ B → p q.1 (prev μ).2 ∉ U) := by
    have hcount : (Iio ν).Countable := (hIic ν).mono Iio_subset_Iic_self
    have := hcount.to_subtype
    obtain ⟨b, hb⟩ := hBounded _ (countable_range fun μ : Iio ν ↦ (prev μ).2)
    obtain ⟨θ, _, hbθ⟩ := habove b
    obtain ⟨α, hθα, hα⟩ := hbad θ
    obtain ⟨ξ, hξ, hαξ⟩ := habove α
    refine ⟨(α, ξ), hξ, hαξ, fun μ ↦ ?_⟩
    have hμ : (prev μ).2 < θ := lt_of_le_of_lt (hb (mem_range_self μ)) hbθ
    exact ⟨lt_of_lt_of_le hμ hθα, fun hμB ↦ hα _ ⟨hμB, hμ⟩⟩
  choose pick hpick using hstep
  let seq : ι → ι × ι := wellFounded_lt.fix fun ν prev ↦
    pick ν fun μ ↦ prev μ.1 μ.2
  have hseq (ν : ι) : (seq ν).2 ∈ B ∧ (seq ν).1 < (seq ν).2 ∧
      ∀ μ : Iio ν, (seq μ.1).2 < (seq ν).1 ∧
        ((seq μ.1).2 ∈ B → p (seq ν).1 (seq μ.1).2 ∉ U) := by
    have heq : seq ν = pick ν (fun μ ↦ seq μ.1) := WellFounded.fix_eq _ _ _
    rw [heq]
    exact hpick ν (fun μ ↦ seq μ.1)
  have hsep {μ ν : ι} (hμν : μ < ν) : (seq μ).2 < (seq ν).1 :=
    ((hseq ν).2.2 ⟨μ, hμν⟩).1
  have hα : StrictMono fun ν ↦ (seq ν).1 :=
    fun μ _ hμν ↦ (hseq μ).2.1.trans (hsep hμν)
  have hξ : StrictMono fun ν ↦ (seq ν).2 :=
    fun _ ν hμν ↦ (hsep hμν).trans (hseq ν).2.1
  have hrange {f : ι → ι} (hf : Function.Injective f) : ¬ (range f).Countable := by
    intro hc
    have hall : (univ : Set ι).Countable :=
      (mapsTo_range f univ).countable_of_injOn hf.injOn hc
    exact hB (hall.mono (subset_univ B))
  obtain ⟨_, ⟨μ, rfl⟩, _, ⟨ν, rfl⟩, hlt, hmem⟩ :=
    hp _ _ (hrange hξ.injective) (hrange hα.injective) U hU hne
  have hμν : μ < ν := by
    by_contra! hνμ
    exact (not_lt_of_ge ((hα.monotone hνμ).trans (hseq μ).2.1.le)) hlt
  exact ((hseq ν).2.2 ⟨μ, hμν⟩).2 (hseq μ).1 hmem

/-- The image of a fixed initial segment of uncountably many rows is dense
in every sufficiently late column. -/
theorem dense_columns_of_rectangle [SecondCountableTopology Y]
    {p : ι → ι → Y} (hp : ColumnRectangle p)
    (hIic : ∀ a : ι, (Iic a).Countable)
    (hBounded : ∀ s : Set ι, s.Countable → BddAbove s)
    {B : Set ι} (hB : ¬ B.Countable) :
    ∃ γ : ι, ∀ α : ι, γ ≤ α → Dense (p α '' (B ∩ Iio γ)) := by
  classical
  obtain ⟨basis, hbcount, hbempty, hbbasis⟩ := TopologicalSpace.exists_countable_basis Y
  have hhit (U : basis) := columns_meet_open_of_rectangle hp hIic hBounded hB
    (hbbasis.isOpen U.2) (nonempty_iff_ne_empty.mpr fun h ↦ hbempty (h ▸ U.2))
  choose start hstart using hhit
  have := hbcount.to_subtype
  obtain ⟨γ, hγ⟩ := hBounded _ (countable_range start)
  refine ⟨γ, fun α hγα ↦ hbbasis.dense_iff.mpr ?_⟩
  intro U hU _
  have hUγ : start ⟨U, hU⟩ ≤ γ := hγ (mem_range_self (f := start) ⟨U, hU⟩)
  obtain ⟨ξ, hξ, hpξ⟩ := hstart ⟨U, hU⟩ α (hUγ.trans hγα)
  exact ⟨p α ξ, hpξ, ⟨ξ, ⟨hξ.1, hξ.2.trans_le hUγ⟩, rfl⟩⟩

end Dowker
