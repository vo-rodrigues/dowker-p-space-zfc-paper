module

public import Dowker.CTraceGuessing
public import Dowker.CircleCosets
public import Dowker.IdealGuessDensity
public import Dowker.MeagreAdditivity
public import Dowker.SmallIntersections
public import Dowker.TheoremA
public import Dowker.TorusOscillation
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# Theorem C

At add(ℳ) = ℵ₁, oscillation columns and a nonmeagre union of compact nowhere
dense sets yield trace guessing. From a trace-guessing family we obtain a weak
HFD matrix, to which Theorem A applies.
-/

open Cardinal Set

namespace Dowker

/-- The additivity of the meagre ideal supplies guessing modulo local
nowhere-density ideals on the first uncountable ordinal. -/
theorem exists_idealClubGuessing_of_meagerAdditivity_eq_aleph_one
    (hadd : meagerAdditivity = ℵ₁) : Nonempty IdealClubGuessing := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨s, t, e, p, q, hFinite, hDiff, hProfiles, hDense⟩ :=
    exists_omegaOne_torus_oscillation_columns
  obtain ⟨K, hK, hUnion⟩ := exists_compact_nowhereDense_family hadd
  obtain ⟨r, hr⟩ := TopologicalSpace.exists_dense_seq UnitAddCircle
  obtain ⟨S, hS, hMono, hCover⟩ := exists_compact_translate_exhaustion K r hK
  obtain ⟨x, hCoset⟩ := exists_circle_coset_representatives s
  refine idealClubGuessing_of_eventually_dense (idealGuessSet e p q S x) q
    (fun _ _ h ↦ h.1) ?_
    (eventually_dense_idealGuessSet e p q S x K r hr hUnion hCover hFinite hProfiles hDense)
  intro a b ha hab
  obtain ⟨R, η, hη, hR⟩ := hDiff ha hab
  exact ⟨η, hη, isNowhereDense_idealGuessSet_inter_tail e p q S x s t
    (fun a n ↦ (hS a n).2.2) (fun a n ↦ (hS a n).2.1) hMono
    (fun a n ↦ (hS a n).1) hFinite hCoset hab R hR⟩

/-- The additivity of the meagre ideal at ℵ₁ implies the existence of both a
weak HFD matrix and the Dowker space of Theorem A. -/
theorem theoremC : TheoremC := by
  intro hadd
  obtain ⟨G⟩ := exists_idealClubGuessing_of_meagerAdditivity_eq_aleph_one hadd
  have hF := exists_hfd_of_traceGuessing (traceGuessing_of_idealClubGuessing G)
  exact ⟨hF, theoremA hF⟩

end Dowker
