module

public import Dowker.OmegaOne
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

public section

open Set

namespace Dowker

/-- The two-coordinate guessing sets. The first coordinate is close to a
coset representative and the second is close to a compact set. -/
@[expose] def idealGuessSet (e : OmegaOne → OmegaOne → ℕ)
    (p q : OmegaOne → OmegaOne → UnitAddCircle)
    (S : OmegaOne → ℕ → Set UnitAddCircle) (x : OmegaOne → UnitAddCircle)
    (a : OmegaOne) : Set OmegaOne :=
  {ξ | ξ < a ∧ ∃ n, dist (p a ξ) (x a) < (1 / 2 : ℝ) ^ n ∧
    Metric.infDist (q a ξ) (S a n) < (1 / 2 : ℝ) ^ e a ξ}

theorem mem_idealGuessSet_iff_exists {e : OmegaOne → OmegaOne → ℕ}
    {p q : OmegaOne → OmegaOne → UnitAddCircle}
    {S : OmegaOne → ℕ → Set UnitAddCircle} {x : OmegaOne → UnitAddCircle}
    {a ξ : OmegaOne} (hne : ∀ n, (S a n).Nonempty) :
    ξ ∈ idealGuessSet e p q S x a ↔ ξ < a ∧ ∃ n, dist (p a ξ) (x a) < (1 / 2 : ℝ) ^ n ∧
      ∃ z ∈ S a n, dist (q a ξ) z < (1 / 2 : ℝ) ^ e a ξ := by
  change (ξ < a ∧ ∃ n, _ ∧ _) ↔ _
  simp only [Metric.infDist_lt_iff (hne _)]

/-- Finite fibers below each column index give finite sublevel sets there. -/
theorem finite_weight_sublevel {X : Type*} [LT X] {e : X → X → ℕ}
    (hf : ∀ a n, {ξ | ξ < a ∧ e a ξ = n}.Finite) (a : X) (m : ℕ) :
    {ξ | ξ < a ∧ e a ξ < m}.Finite := by
  have hfin := (Finset.range m).finite_toSet.biUnion (fun n _ ↦ hf a n)
  exact hfin.subset fun ξ hξ ↦
    mem_iUnion₂.mpr ⟨e a ξ, Finset.mem_range.mpr hξ.2, hξ.1, rfl⟩

/-- Each countable family of earlier compact translates has an increasing
exhaustion by nonempty compact nowhere dense sets. -/
theorem exists_compact_translate_exhaustion
    (K : OmegaOne → Set UnitAddCircle) (r : ℕ → UnitAddCircle)
    (hK : ∀ a, (K a).Nonempty ∧ IsCompact (K a) ∧ IsNowhereDense (K a)) :
    ∃ S : OmegaOne → ℕ → Set UnitAddCircle,
      (∀ a n, (S a n).Nonempty ∧ IsCompact (S a n) ∧ IsNowhereDense (S a n)) ∧
      (∀ a, Monotone (S a)) ∧
      ∀ a i, i ≤ a → ∀ j, ∃ n, (fun z ↦ z + r j) '' K i ⊆ S a n := by
  classical
  have he (a : OmegaOne) : ∃ u : ℕ → Iic a × ℕ, Function.Surjective u := by
    have : Countable (Iic a) := countable_Iic_omegaOne a
    have : Nonempty (Iic a) := ⟨⟨a, mem_Iic.mpr le_rfl⟩⟩
    exact exists_surjective_nat _
  choose u hu using he
  let T (a : OmegaOne) (n : ℕ) : Set UnitAddCircle :=
    (fun z ↦ z + r (u a n).2) '' K (u a n).1.val
  let S (a : OmegaOne) (n : ℕ) : Set UnitAddCircle := ⋃ j ∈ Finset.range (n + 1), T a j
  have hsub (a : OmegaOne) {j n : ℕ} (hj : j ≤ n) : T a j ⊆ S a n := by
    intro z hz
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hz⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro a n
    refine ⟨((hK (u a 0).1.val).1.image _).mono (hsub a (Nat.zero_le n)), ?_, ?_⟩
    · exact (Finset.range (n + 1)).isCompact_biUnion fun j _ ↦
        (hK (u a j).1.val).2.1.image (continuous_add_const _)
    · exact IsNowhereDense.biUnion fun j _ ↦
        (Homeomorph.addRight (r (u a j).2)).isInducing.isNowhereDense_image
          (hK (u a j).1.val).2.2
  · intro a m n hmn z hz
    obtain ⟨j, hj, hzt⟩ := mem_iUnion₂.mp hz
    exact hsub a ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hmn) hzt
  · intro a i hi j
    obtain ⟨n, hn⟩ := hu a (⟨i, hi⟩, j)
    refine ⟨n, ?_⟩
    convert hsub a (j := n) (n := n) le_rfl using 1
    simp [T, hn]

end Dowker
