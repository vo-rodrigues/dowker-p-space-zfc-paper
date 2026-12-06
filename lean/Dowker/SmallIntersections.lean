module

public import Dowker.IdealGuessSet
public import Dowker.NearClosedSet
import Mathlib.Topology.Baire.LocallyCompactRegular

public section

/-!
# Intersections of guessed sets

Near a limit ordinal, two oscillation columns differ by only finitely many
simultaneous shifts. Separation of the first-coordinate centers then puts
the second-coordinate image of the intersection near a closed nowhere dense set.
-/

open Set

namespace Dowker

/-- On a tail with finitely many simultaneous shifts, the image of the
intersection in the earlier second-coordinate column is nowhere dense. -/
theorem isNowhereDense_idealGuessSet_inter_tail
    (e : OmegaOne → OmegaOne → ℕ) (p q : OmegaOne → OmegaOne → UnitAddCircle)
    (K : OmegaOne → ℕ → Set UnitAddCircle) (x : OmegaOne → UnitAddCircle)
    (s t : UnitAddCircle)
    (hKnd : ∀ a n, IsNowhereDense (K a n))
    (hKcompact : ∀ a n, IsCompact (K a n))
    (hKmono : ∀ a, Monotone (K a))
    (hKne : ∀ a n, (K a n).Nonempty)
    (hFinite : ∀ a n, {ξ | ξ < a ∧ e a ξ = n}.Finite)
    (hCoset : ∀ ⦃a b⦄, a < b → x b - x a ∉ range (fun k : ℤ ↦ k • s))
    {a b η : OmegaOne} (hab : a < b) (R : Finset ℤ)
    (hR : ∀ ξ, η < ξ → ξ < a → ∃ k ∈ R,
      p b ξ - p a ξ = k • s ∧ q b ξ - q a ξ = k • t) :
    IsNowhereDense
      (q a '' ((idealGuessSet e p q K x a ∩ idealGuessSet e p q K x b) \ Iic η)) := by
  classical
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let centers := (fun k : ℤ ↦ x a + k • s) '' (↑(insert 0 R) : Set ℤ)
  have hCentersFinite : centers.Finite := (insert 0 R).finite_toSet.image _
  have hCentersNe : centers.Nonempty := ⟨_, ⟨0, by simp, rfl⟩⟩
  have hCenter : x b ∉ centers := by
    rintro ⟨k, _, hk⟩
    apply hCoset hab
    refine ⟨k, ?_⟩
    change x a + k • s = x b at hk
    change k • s = x b - x a
    rw [← hk, add_comm, add_sub_cancel_right]
  let d := Metric.infDist (x b) centers
  have hd : 0 < d := (hCentersFinite.isClosed.notMem_iff_infDist_pos hCentersNe).mp hCenter
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hd) (show (1 / 2 : ℝ) < 1 by norm_num)
  let shift (k : ℤ) := Homeomorph.subRight (k • t)
  let F := K a N ∪ ⋃ k ∈ R, shift k '' K b N
  have hFclosed : IsClosed F := (hKcompact a N).isClosed.union
    (isClosed_biUnion_finset fun k _ ↦ (shift k).isClosed_image.mpr (hKcompact b N).isClosed)
  have hFnd : IsNowhereDense F := (hKnd a N).union
    (.biUnion fun k _ ↦ (shift k).isInducing.isNowhereDense_image (hKnd b N))
  have hFne : F.Nonempty := (hKne a N).mono subset_union_left
  let E := (idealGuessSet e p q K x a ∩ idealGuessSet e p q K x b) \ Iic η
  have hEcountable : E.Countable := (countable_Iio_omegaOne a).mono
    (fun _ hξ ↦ hξ.1.1.1)
  change IsNowhereDense (q a '' E)
  apply isNowhereDense_image_of_finite_infDist (q a) E F hFclosed hFne hFnd hEcountable
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ((finite_weight_sublevel hFinite a M).union (finite_weight_sublevel hFinite b M)).subset ?_
  intro ξ hξ
  obtain ⟨hξa, nA, hpA, yA, hyA, hNearA⟩ :=
    (mem_idealGuessSet_iff_exists (hKne a)).mp hξ.1.1.1
  obtain ⟨hξb, nB, hpB, yB, hyB, hNearB⟩ :=
    (mem_idealGuessSet_iff_exists (hKne b)).mp hξ.1.1.2
  obtain ⟨k, hk, hpShift, hqShift⟩ := hR ξ (lt_of_not_ge hξ.1.2) hξa
  have hNAorNB : nA < N ∨ nB < N := by
    by_contra! h
    have hdist : d ≤ dist (x b) (x a + k • s) :=
      Metric.infDist_le_dist_of_mem ⟨k, Finset.mem_insert_of_mem hk, rfl⟩
    have hpEq : p b ξ = p a ξ + k • s :=
      (eq_add_of_sub_eq hpShift).trans (add_comm _ _)
    have hpDist : dist (p b ξ) (x a + k • s) = dist (p a ξ) (x a) := by
      rw [hpEq, dist_add_right]
    have htriangle := dist_triangle (x b) (p b ξ) (x a + k • s)
    rw [dist_comm (x b) (p b ξ), hpDist] at htriangle
    have hpAN := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num) h.1
    have hpBN := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num) h.2
    linarith
  rcases hNAorNB with hNA | hNB
  · refine Or.inl ⟨hξa, ?_⟩
    by_contra! h
    have hyF : yA ∈ F := Or.inl (hKmono a hNA.le hyA)
    have hPow := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) h
    exact hξ.2.not_gt ((Metric.infDist_le_dist_of_mem hyF).trans_lt
      (hNearA.trans_le (hPow.trans hM.le)))
  · refine Or.inr ⟨hξb, ?_⟩
    by_contra! h
    have hyF : yB - k • t ∈ F :=
      Or.inr (mem_iUnion₂.mpr ⟨k, hk, ⟨yB, hKmono b hNB.le hyB, rfl⟩⟩)
    have hqEq : q b ξ - k • t = q a ξ := by
      rw [eq_add_of_sub_eq hqShift, add_comm, add_sub_cancel_right]
    have hNear' : dist (q a ξ) (yB - k • t) < (1 / 2 : ℝ) ^ e b ξ := by
      rwa [← hqEq, dist_sub_right]
    have hPow := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) h
    exact hξ.2.not_gt ((Metric.infDist_le_dist_of_mem hyF).trans_lt
      (hNear'.trans_le (hPow.trans hM.le)))

end Dowker
