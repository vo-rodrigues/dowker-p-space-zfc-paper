module

public import Dowker.OrdinalLocalFinite
public import Dowker.Traces
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max

public section

/-!
# Maximal weights of minimal walks

The largest cut along a minimal walk gives Moore's weight. Near a limit
ordinal the last part of the walk determines the weight, because the cut
at the limit grows beyond every weight of the preceding part of the walk.
-/

open Order Set
open scoped Ordinal

namespace Dowker.CSequence

variable (C : CSequence)

/-- The maximal size of a ladder cut along the walk from `β` down to `α`. -/
noncomputable def rho (α β : Ordinal.{0}) : ℕ :=
  ((C.walk α β).toFinset).sup fun η ↦ (C.cut α η).card

private theorem cut_card_le_rho {α β η : Ordinal.{0}} (h : η ∈ C.walk α β) :
    (C.cut α η).card ≤ C.rho α β := by
  classical
  exact Finset.le_sup (f := fun η ↦ (C.cut α η).card) (List.mem_toFinset.mpr h)

private theorem ladder_infinite_of_isSuccLimit {δ : Ordinal.{0}} (hδ : IsSuccLimit δ)
    (hω : δ < ω₁) : (C.ladder δ).Infinite := by
  intro h
  obtain ⟨η, hη, -⟩ := C.cofinal hδ.pos hω
  let L := h.toFinset
  have hL : L.Nonempty := ⟨η, h.mem_toFinset.mpr hη⟩
  have hmax : L.max' hL < δ :=
    C.lt_ladder δ (h.mem_toFinset.mp (L.max'_mem hL))
  obtain ⟨γ, hγ, hle⟩ := C.cofinal (hδ.succ_lt hmax) hω
  have hγmax : γ ≤ L.max' hL := L.le_max' γ (h.mem_toFinset.mpr hγ)
  exact not_lt_of_ge (hle.trans hγmax) (Order.lt_succ _)

private theorem eventually_gt_rho {δ : Ordinal.{0}} (hδ : IsSuccLimit δ) (hω : δ < ω₁)
    (n : ℕ) : ∃ ξ < δ, ∀ ⦃α⦄, ξ < α → α < δ → n < C.rho α δ := by
  obtain ⟨L, hL, hc⟩ := (C.ladder_infinite_of_isSuccLimit hδ hω).exists_subset_card_eq (n + 1)
  have hne : L.Nonempty := Finset.card_pos.mp (by rw [hc]; exact Nat.succ_pos n)
  refine ⟨L.max' hne, C.lt_ladder δ (hL (L.max'_mem hne)), ?_⟩
  intro α hα hαδ
  have hsub : L ⊆ C.cut α δ := fun η hη ↦
    (C.mem_cut hαδ).mpr ⟨hL hη, (L.le_max' η hη).trans_lt hα⟩
  have hwalk : δ ∈ C.walk α δ := by rw [C.walk_cons hαδ hω]; exact List.mem_cons_self
  apply Nat.lt_of_succ_le
  calc
    n + 1 = L.card := hc.symm
    _ ≤ (C.cut α δ).card := Finset.card_le_card hsub
    _ ≤ C.rho α δ := C.cut_card_le_rho hwalk

/-- Below a limit the maximal weight to it agrees eventually with the weight to any
larger fixed endpoint. -/
theorem rho_eventually_agrees {δ β : Ordinal.{0}} (hδ : IsSuccLimit δ) (hδβ : δ ≤ β)
    (hω : β < ω₁) : ∃ ξ < δ, ∀ ⦃α⦄, ξ < α → α < δ → C.rho α β = C.rho α δ := by
  classical
  obtain ⟨ξ, hξ, hwalk⟩ := C.walk_eventually_append hδ hδβ hω
  obtain ⟨ζ, hζ, hlarge⟩ := C.eventually_gt_rho hδ (hδβ.trans_lt hω) (C.rho δ β)
  refine ⟨max ξ ζ, max_lt hξ hζ, ?_⟩
  intro α hα hαδ
  have happ := hwalk ((le_max_left _ _).trans_lt hα) hαδ
  have hbig := hlarge ((le_max_right _ _).trans_lt hα) hαδ
  apply le_antisymm
  · apply Finset.sup_le
    intro η hη
    rw [List.mem_toFinset, happ, List.mem_append] at hη
    rcases hη with hη | hη
    · have hδη := (C.walk_mem hη).1
      have hsub : C.cut α η ⊆ C.cut δ η := by
        intro ε hε
        obtain ⟨hεL, hεα⟩ := (C.mem_cut (hαδ.trans hδη)).mp hε
        exact (C.mem_cut hδη).mpr ⟨hεL, hεα.trans hαδ⟩
      exact ((Finset.card_le_card hsub).trans (C.cut_card_le_rho hη)).trans hbig.le
    · exact C.cut_card_le_rho hη
  · apply Finset.sup_le
    intro η hη
    exact C.cut_card_le_rho (by rw [happ]; exact List.mem_append_right _ (List.mem_toFinset.mp hη))

/-- Every column of the weight has only finitely many points with value at most `n`. -/
theorem rho_finite {β : Ordinal.{0}} (hω : β < ω₁) (n : ℕ) :
    {α | α < β ∧ C.rho α β ≤ n}.Finite := by
  refine finite_of_bounded_below_limits (β := β) ?_ ?_
  · exact fun _ h ↦ h.1
  intro δ hδβ hδ
  obtain ⟨ξ, hξ, heq⟩ := C.rho_eventually_agrees hδ hδβ hω
  obtain ⟨ζ, hζ, hgt⟩ := C.eventually_gt_rho hδ (hδβ.trans_lt hω) n
  refine ⟨max ξ ζ, max_lt hξ hζ, ?_⟩
  intro α hα hαδ
  apply le_of_not_gt
  intro hlt
  have hle := hα.2
  rw [heq ((le_max_left _ _).trans_lt hlt) hαδ] at hle
  exact not_lt_of_ge hle (hgt ((le_max_right _ _).trans_lt hlt) hαδ)

/-- Two weight columns differ on only finitely many points in their common domain. -/
theorem rho_coherent {β β' : Ordinal.{0}} (hβ : β ≤ β') (hω : β' < ω₁) :
    {α | α < β ∧ C.rho α β ≠ C.rho α β'}.Finite := by
  refine finite_of_bounded_below_limits (β := β) ?_ ?_
  · exact fun _ h ↦ h.1
  intro δ hδβ hδ
  obtain ⟨ξ, hξ, heq⟩ := C.rho_eventually_agrees hδ hδβ (hβ.trans_lt hω)
  obtain ⟨ζ, hζ, heq'⟩ := C.rho_eventually_agrees hδ (hδβ.trans hβ) hω
  refine ⟨max ξ ζ, max_lt hξ hζ, ?_⟩
  intro α hα hαδ
  apply le_of_not_gt
  intro hlt
  exact hα.2 ((heq ((le_max_left _ _).trans_lt hlt) hαδ).trans
    (heq' ((le_max_right _ _).trans_lt hlt) hαδ).symm)

end Dowker.CSequence
