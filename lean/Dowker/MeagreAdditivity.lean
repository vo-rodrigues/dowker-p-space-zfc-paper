module

public import Dowker.MeagreCircle
public import Dowker.MeagerIdeal
public import Dowker.OmegaOne
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

public section

open Cardinal Set

namespace Dowker

private theorem not_isMeagre_univ_real : ¬ IsMeagre (univ : Set ℝ) :=
  not_isMeagre_of_isOpen isOpen_univ univ_nonempty

private theorem isMeagre_singleton_real (x : ℝ) : IsMeagre ({x} : Set ℝ) :=
  IsNowhereDense.isMeagre (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x))

private theorem sUnion_singletons_real (s : Set ℝ) :
    ⋃₀ ((fun x : ℝ ↦ ({x} : Set ℝ)) '' s) = s := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    rwa [mem_singleton_iff.mp hxy]
  · intro hx
    exact ⟨{x}, ⟨x, hx, rfl⟩, mem_singleton x⟩

theorem exists_meagerAdditivity_family :
    ∃ S : Set (Set ℝ), #S = meagerAdditivity ∧ (∀ s ∈ S, IsMeagre s) ∧ ¬ IsMeagre (⋃₀ S) := by
  let sizes : Set Cardinal :=
    {c | ∃ S : Set (Set ℝ), #S = c ∧ (∀ s ∈ S, IsMeagre s) ∧ ¬ IsMeagre (⋃₀ S)}
  let S := (fun x : ℝ ↦ ({x} : Set ℝ)) '' univ
  have h : sizes.Nonempty := by
    refine ⟨#S, S, rfl, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact isMeagre_singleton_real x
    · rw [sUnion_singletons_real]
      exact not_isMeagre_univ_real
  exact csInf_mem h

private theorem exists_compact_nowhereDense_cover {s : Set UnitAddCircle}
    (hs : IsMeagre s) : ∃ F : ℕ → Set UnitAddCircle,
      (∀ n, IsCompact (F n) ∧ IsNowhereDense (F n)) ∧ s ⊆ ⋃ n, F n := by
  classical
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨S, hSrare, hScount, hScover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hs
  obtain ⟨f, hf⟩ := (hScount.insert ∅).exists_surjective (insert_nonempty ∅ S)
  refine ⟨fun n ↦ closure (f n).val, ?_, ?_⟩
  · intro n
    refine ⟨isClosed_closure.isCompact, IsNowhereDense.closure ?_⟩
    rcases mem_insert_iff.mp (f n).property with h | h
    · rw [h]
      exact isNowhereDense_empty
    · exact hSrare _ h
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (hScover hx)
    obtain ⟨n, hn⟩ := hf ⟨u, mem_insert_of_mem _ hu⟩
    exact mem_iUnion.mpr ⟨n, subset_closure (by simpa only [hn] using hxu)⟩

/-- At add(ℳ) = ℵ₁, countably many compact nowhere dense pieces per member of
a witnessing family can be reindexed by the countable ordinals. -/
theorem exists_compact_nowhereDense_family (h : meagerAdditivity = ℵ₁) :
    ∃ K : OmegaOne → Set UnitAddCircle,
      (∀ a, (K a).Nonempty ∧ IsCompact (K a) ∧ IsNowhereDense (K a)) ∧
      ¬ IsMeagre (⋃ a, K a) := by
  classical
  obtain ⟨S, hcard, hSmeagre, hSunion⟩ := exists_meagerAdditivity_family
  have hcard' : Cardinal.lift.{0} #OmegaOne = Cardinal.lift.{1} #S := by
    simp [hcard, h, Cardinal.lift_aleph]
  obtain ⟨enum⟩ := Cardinal.lift_mk_eq'.mp hcard'
  let π : ℝ → UnitAddCircle := fun x ↦ (x : UnitAddCircle)
  let s : OmegaOne → Set UnitAddCircle := fun a ↦ π '' (enum a : S).val
  have hs (a : OmegaOne) : IsMeagre (s a) :=
    (isMeagre_circle_image_iff _).mpr (hSmeagre _ (enum a).property)
  have hsUnion : ¬ IsMeagre (⋃ a, s a) := by
    intro hm
    apply hSunion
    apply (isMeagre_circle_image_iff (⋃₀ S)).mp
    apply hm.mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp hx
    obtain ⟨a, ha⟩ := enum.surjective ⟨u, hu⟩
    exact mem_iUnion.mpr ⟨a, ⟨x, by simpa only [ha] using hxu, rfl⟩⟩
  choose F hF hFcover using fun a ↦ exists_compact_nowhereDense_cover (hs a)
  have hFunion : ¬ IsMeagre (⋃ a, ⋃ n, F a n) := by
    intro hf
    exact hsUnion (hf.mono (iUnion_mono hFcover))
  obtain ⟨x, hx⟩ := nonempty_of_not_isMeagre hFunion
  obtain ⟨a₀, hx⟩ := mem_iUnion.mp hx
  obtain ⟨n₀, hx⟩ := mem_iUnion.mp hx
  have hprod : #OmegaOne = #(OmegaOne × ℕ) := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, 1},
      cardinalMk_omegaOne, Cardinal.aleph_mul_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  let K (a : OmegaOne) := F (e a).1 (e a).2 ∪ F a₀ n₀
  refine ⟨K, fun a ↦ ?_, ?_⟩
  · exact ⟨⟨x, Or.inr hx⟩, (hF _ _).1.union (hF a₀ n₀).1,
      (hF _ _).2.union (hF a₀ n₀).2⟩
  · intro hK
    apply hFunion (hK.mono ?_)
    intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp ha
    obtain ⟨b, hb⟩ := e.surjective (a, n)
    exact mem_iUnion.mpr ⟨b, Or.inl (by simpa only [hb] using hn)⟩

end Dowker
