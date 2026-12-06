module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

public section

/-!
# Meagreness under the circle quotient

The quotient map is continuous and open. The preimage of the image of a real
set is its union of integer translates. Exhausting closed nowhere dense sets
by compact subsets lets us use this countable union to control the image.
-/

open Set

namespace Dowker

private abbrev circleQuotient : ℝ → UnitAddCircle := fun x ↦ ↑x

private theorem circleQuotient_open : IsOpenQuotientMap circleQuotient :=
  QuotientAddGroup.isOpenQuotientMap_mk

private theorem isMeagre_circle_preimage {s : Set UnitAddCircle} (hs : IsMeagre s) :
    IsMeagre (circleQuotient ⁻¹' s) := by
  obtain ⟨T, ho, hd, hc, hsub⟩ := mem_residual_iff.mp hs
  have : Countable T := hc
  have hmem : (⋂ t : T, circleQuotient ⁻¹' (t : Set UnitAddCircle)) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun t ↦
      residual_of_dense_open ((ho t t.property).preimage circleQuotient_open.continuous)
        (circleQuotient_open.dense_preimage_iff.mpr (hd t t.property))
  rw [← preimage_iInter, ← sInter_eq_iInter] at hmem
  exact Filter.mem_of_superset hmem fun _ hx ↦ hsub hx

private theorem isMeagre_circle_saturation {s : Set ℝ} (hs : IsMeagre s) :
    IsMeagre (circleQuotient ⁻¹' (circleQuotient '' s)) := by
  have htranslates : IsMeagre (⋃ k : ℤ, Homeomorph.addRight (k : ℝ) '' s) :=
    isMeagre_iUnion fun k ↦ (Homeomorph.addRight (k : ℝ)).isInducing.isMeagre_image hs
  apply htranslates.mono
  intro x hx
  obtain ⟨y, hy, hq⟩ : ∃ y ∈ s, circleQuotient y = circleQuotient x := hx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp hq.symm)
  have hxy : (k : ℝ) = x - y := by simpa [zsmul_eq_mul] using hk
  exact mem_iUnion.mpr ⟨k, y, hy, by simp [hxy]⟩

private theorem isNowhereDense_circle_image_of_compact {s : Set ℝ}
    (hc : IsCompact s) (hs : IsMeagre s) : IsNowhereDense (circleQuotient '' s) := by
  apply (hc.image circleQuotient_open.continuous).isClosed.isNowhereDense_iff.mpr
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨x, rfl⟩ := circleQuotient_open.surjective y
  exact not_isMeagre_of_isOpen (isOpen_interior.preimage circleQuotient_open.continuous)
    ⟨x, hy⟩ ((isMeagre_circle_saturation hs).mono (preimage_mono interior_subset))

/-- A set of reals is meagre exactly when its image in the circle is meagre. -/
theorem isMeagre_circle_image_iff (s : Set ℝ) :
    IsMeagre ((fun x : ℝ ↦ (x : UnitAddCircle)) '' s) ↔ IsMeagre s := by
  change IsMeagre (circleQuotient '' s) ↔ IsMeagre s
  refine ⟨fun h ↦ (isMeagre_circle_preimage h).mono (subset_preimage_image _ _), ?_⟩
  intro hs
  obtain ⟨T, hT, hc, hsT⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hs
  have : Countable T := hc
  let K (t : T) (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n ∩ closure (t : Set ℝ)
  have himages : IsMeagre (⋃ t : T, ⋃ n : ℕ, circleQuotient '' K t n) :=
    isMeagre_iUnion fun t ↦ isMeagre_iUnion fun n ↦
      (isNowhereDense_circle_image_of_compact (isCompact_Icc.inter_right isClosed_closure)
        ((hT t t.property).closure.isMeagre.mono inter_subset_right)).isMeagre
  apply himages.mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hsT hx)
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_iUnion.mpr ⟨n, x, ⟨abs_le.mp hn, subset_closure hxt⟩, rfl⟩⟩

end Dowker
