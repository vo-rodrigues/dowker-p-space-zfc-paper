module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Perfect

public section

open Set
open scoped Topology

namespace Dowker

variable {X Y : Type*} [MetricSpace Y]

/-- Suppose for each positive radius only finitely many arguments have images
at least that far from a nonempty closed set. The closure of the image then
adds no points outside the closed set. -/
theorem closure_image_subset_union_of_finite_infDist
    (f : X → Y) (s : Set X) (F : Set Y) (hF : IsClosed F) (hne : F.Nonempty)
    (hfin : ∀ ε : ℝ, 0 < ε → {x | x ∈ s ∧ ε ≤ Metric.infDist (f x) F}.Finite) :
    closure (f '' s) ⊆ F ∪ f '' s := by
  intro y hy
  by_contra h
  have hFy : y ∉ F := fun hyF ↦ h (Or.inl hyF)
  have hyImg : y ∉ f '' s := fun hys ↦ h (Or.inr hys)
  have hpos := (hF.notMem_iff_infDist_pos hne).mp hFy
  let ε := Metric.infDist y F / 2
  have hε : 0 < ε := half_pos hpos
  let U : Set Y := {z | ε < Metric.infDist z F}
  have hU : IsOpen U := isOpen_lt continuous_const (Metric.continuous_infDist_pt F)
  let D : Set Y := f '' {x | x ∈ s ∧ ε ≤ Metric.infDist (f x) F}
  have hD : IsClosed D := ((hfin ε hε).image f).isClosed
  have hyD : y ∉ D := fun ⟨x, hx, hxy⟩ ↦ hyImg ⟨x, hx.1, hxy⟩
  have hn : U ∩ Dᶜ ∈ 𝓝 y :=
    (hU.inter hD.isOpen_compl).mem_nhds ⟨half_lt_self hpos, hyD⟩
  obtain ⟨_, ⟨hU', hD'⟩, x, hx, rfl⟩ := mem_closure_iff_nhds.mp hy _ hn
  exact hD' ⟨x, ⟨hx, le_of_lt hU'⟩, rfl⟩

/-- In a Baire space without isolated points, a countable image approaching a
closed nowhere dense set outside finitely many exceptions is nowhere dense. -/
theorem isNowhereDense_image_of_finite_infDist [BaireSpace Y] [PerfectSpace Y]
    (f : X → Y) (s : Set X) (F : Set Y) (hF : IsClosed F) (hne : F.Nonempty)
    (hnd : IsNowhereDense F) (hs : s.Countable)
    (hfin : ∀ ε : ℝ, 0 < ε → {x | x ∈ s ∧ ε ≤ Metric.infDist (f x) F}.Finite) :
    IsNowhereDense (f '' s) := by
  have himg : IsMeagre (f '' s) := by
    have h : IsMeagre (⋃ y ∈ f '' s, {y}) :=
      isMeagre_biUnion (hs.image f) fun y _ ↦
        ((isClosed_singleton (x := y)).isNowhereDense_iff.mpr
          (interior_singleton y)).isMeagre
    refine h.mono ?_
    intro y hy
    exact mem_iUnion₂.mpr ⟨y, hy, mem_singleton y⟩
  have hclosure : IsMeagre (closure (f '' s)) :=
    (hnd.isMeagre.union himg).mono
      (closure_image_subset_union_of_finite_infDist f s F hF hne hfin)
  rw [IsNowhereDense]
  by_contra h
  exact not_isMeagre_of_isOpen isOpen_interior (nonempty_iff_ne_empty.mpr h)
    (hclosure.mono interior_subset)

end Dowker
