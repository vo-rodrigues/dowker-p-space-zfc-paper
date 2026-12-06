module

public import Dowker.IdealGuessSet
import Dowker.CircleCosets
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Perfect

public section

/-!
# Dense guessing modulo local ideals

One point from the nonmeagre union can be chosen to meet the requirements
of all restricted column profiles and all translates of the dense sequence.
-/

open Filter Set

namespace Dowker

variable {ι G : Type*} [MetricSpace G]

private noncomputable def guessingBalls (B : Set ι) (e : ι → ℕ) (p q : ι → G) (U : Set G)
    (m : ℕ) : Set G :=
  ⋃ ξ : {ξ // ξ ∈ B ∧ p ξ ∈ U ∧ m ≤ e ξ}, Metric.ball (q ξ.val) ((1 / 2 : ℝ) ^ e ξ.val)

private theorem isOpen_guessingBalls (B : Set ι) (e : ι → ℕ) (p q : ι → G)
    (U : Set G) (m : ℕ) : IsOpen (guessingBalls B e p q U m) :=
  isOpen_iUnion fun _ ↦ Metric.isOpen_ball

private theorem dense_guessingBalls [PerfectSpace (G × G)]
    (B : Set ι) (e : ι → ℕ) (p q : ι → G) (U : Set G) (m : ℕ)
    (hU : IsOpen U) (hne : U.Nonempty) (he : ∀ n, {ξ | e ξ = n}.Finite)
    (hdense : Dense ((fun ξ ↦ (p ξ, q ξ)) '' B)) :
    Dense (guessingBalls B e p q U m) := by
  let bad : Set ι := {ξ | e ξ < m}
  have hbad : bad.Finite := by
    have h := Set.finite_iUnion (f := fun n : Fin m ↦ {ξ | e ξ = n.val}) (fun n ↦ he n.val)
    exact h.subset fun ξ hξ ↦ mem_iUnion.mpr ⟨⟨e ξ, hξ⟩, rfl⟩
  have hgood := hdense.sdiff_finite (hbad.image (fun ξ ↦ (p ξ, q ξ)))
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  obtain ⟨_, hy, hygood⟩ :=
    hgood.inter_open_nonempty (U ×ˢ V) (hU.prod hV) (hne.prod hVne)
  obtain ⟨ξ, hξ, rfl⟩ := hygood.1
  have hme : m ≤ e ξ := le_of_not_gt fun h ↦ hygood.2 ⟨ξ, h, rfl⟩
  refine ⟨q ξ, hy.2, mem_iUnion.mpr ⟨⟨ξ, hξ, hy.1, hme⟩, ?_⟩⟩
  exact Metric.mem_ball_self (by positivity)

/-- The second-coordinate images of the guessed points are eventually dense. -/
theorem eventually_dense_idealGuessSet
    (e : OmegaOne → OmegaOne → ℕ) (p q : OmegaOne → OmegaOne → UnitAddCircle)
    (S : OmegaOne → ℕ → Set UnitAddCircle) (x : OmegaOne → UnitAddCircle)
    (K : OmegaOne → Set UnitAddCircle) (r : ℕ → UnitAddCircle)
    (hr : DenseRange r) (hK : ¬ IsMeagre (⋃ i, K i))
    (hcover : ∀ a i, i ≤ a → ∀ j, ∃ n, (fun z ↦ z + r j) '' K i ⊆ S a n)
    (hFinite : ∀ a n, {ξ | ξ < a ∧ e a ξ = n}.Finite)
    (hProfiles : ∀ γ, (range fun a : Ici γ ↦
      ((fun ξ : Iio γ ↦ e a.val ξ.val), (fun ξ : Iio γ ↦ p a.val ξ.val),
        (fun ξ : Iio γ ↦ q a.val ξ.val))).Countable)
    (hDense : ∀ B : Set OmegaOne, ¬ B.Countable → ∃ γ, ∀ a, γ ≤ a →
      Dense ((fun ξ ↦ (p a ξ, q a ξ)) '' (B ∩ Iio γ))) :
    ∀ B : Set OmegaOne, ¬ B.Countable → ∃ a₀, ∀ a, a₀ ≤ a →
      Dense (q a '' (idealGuessSet e p q S x a ∩ B)) := by
  classical
  have : Nontrivial UnitAddCircle := not_subsingleton_iff_nontrivial.mp fun hs ↦
    not_countable_circle (to_countable _)
  intro B hB
  obtain ⟨γ, hdense⟩ := hDense B hB
  obtain ⟨basis, hbcount, hbempty, hbbasis⟩ :=
    TopologicalSpace.exists_countable_basis UnitAddCircle
  have : Countable basis := hbcount
  let profile (a : Ici γ) :=
    ((fun ξ : Iio γ ↦ e a.val ξ.val), (fun ξ : Iio γ ↦ p a.val ξ.val),
      (fun ξ : Iio γ ↦ q a.val ξ.val))
  let C := range profile
  have : Countable C := hProfiles γ
  let T : Set (Iio γ) := Subtype.val ⁻¹' B
  let O (c : C) (U : basis) (m : ℕ) :=
    guessingBalls T c.val.1 c.val.2.1 c.val.2.2 U.val m
  have hOopen (c : C) (U : basis) (m : ℕ) : IsOpen (O c U m) :=
    isOpen_guessingBalls _ _ _ _ _ _
  have hOdense (c : C) (U : basis) (m : ℕ) : Dense (O c U m) := by
    obtain ⟨a, ha⟩ := c.property
    change Dense (guessingBalls T c.val.1 c.val.2.1 c.val.2.2 U.val m)
    rw [← ha]
    apply dense_guessingBalls _ _ _ _ _ _ (hbbasis.isOpen U.property)
      (nonempty_iff_ne_empty.mpr fun h ↦ hbempty (h ▸ U.property))
    · intro n
      apply ((hFinite a.val n).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
      intro ξ hξ
      exact ⟨ξ.property.trans_le a.property, hξ⟩
    · convert hdense a.val a.property using 1
      ext y
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨ξ.val, ⟨hξ, ξ.property⟩, rfl⟩
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨⟨ξ, hξ.2⟩, hξ.1, rfl⟩
  let G : Set UnitAddCircle := ⋂ c : C, ⋂ U : basis, ⋂ m : ℕ, ⋂ j : ℕ,
    (fun z ↦ z + r j) ⁻¹' O c U m
  have hG : G ∈ residual UnitAddCircle := by
    refine countable_iInter_mem.mpr fun c ↦ countable_iInter_mem.mpr fun U ↦
      countable_iInter_mem.mpr fun m ↦ countable_iInter_mem.mpr fun j ↦ ?_
    let h := Homeomorph.addRight (r j)
    exact residual_of_dense_open ((hOopen c U m).preimage h.continuous)
      ((hOdense c U m).preimage h.isOpenMap)
  have hpick : ∃ ν, ∃ z ∈ K ν, z ∈ G := by
    by_contra! h
    have hcompl : IsMeagre Gᶜ := by simpa [IsMeagre] using hG
    apply hK (hcompl.mono ?_)
    intro z hz
    obtain ⟨ν, hν⟩ := mem_iUnion.mp hz
    exact h ν z hν
  obtain ⟨ν, z, hzK, hzG⟩ := hpick
  refine ⟨max γ ν, fun a ha ↦ ?_⟩
  have hγa : γ ≤ a := (le_max_left γ ν).trans ha
  let ca : C := ⟨profile ⟨a, hγa⟩, mem_range_self (⟨a, hγa⟩ : Ici γ)⟩
  have htranslate : DenseRange fun j ↦ z + r j :=
    (Homeomorph.addLeft z).surjective.denseRange.comp hr (Homeomorph.addLeft z).continuous
  apply Dense.of_closure
  refine htranslate.mono ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨n, hn⟩ := hcover a ν ((le_max_right γ ν).trans ha) j
  have hzS : z + r j ∈ S a n := hn ⟨z, hzK, rfl⟩
  have hball : x a ∈ Metric.ball (x a) ((1 / 2 : ℝ) ^ n) :=
    Metric.mem_ball_self (by positivity)
  obtain ⟨U, hU, _, hUsub⟩ := hbbasis.exists_subset_of_mem_open hball Metric.isOpen_ball
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num)
  have hzm : z + r j ∈ O ca ⟨U, hU⟩ m :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hzG ca) ⟨U, hU⟩) m) j
  obtain ⟨ξ, hξ⟩ := mem_iUnion.mp hzm
  have hdist : dist (z + r j) (q a ξ.val.val) < (1 / 2 : ℝ) ^ e a ξ.val.val :=
    Metric.mem_ball.mp hξ
  have hξguess : ξ.val.val ∈ idealGuessSet e p q S x a := by
    refine ⟨ξ.val.property.trans_le hγa, n, hUsub ξ.property.2.1, ?_⟩
    exact (Metric.infDist_le_dist_of_mem hzS).trans_lt (by simpa only [dist_comm] using hdist)
  refine ⟨_, ⟨ξ.val.val, ⟨hξguess, ξ.property.1⟩, rfl⟩, hdist.trans ?_⟩
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) ξ.property.2.2).trans_lt hm

end Dowker
