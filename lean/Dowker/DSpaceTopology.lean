module

public import Dowker.Statements
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# The topology from walk lengths

The proofs in this file use the local factorization of walk lengths and the
cofinality of the initial segments at which the walk space is non-discrete.
-/

open Set Filter

namespace Dowker.Walks

/-- The input for the topology on the product of the index order with `ℤ`. -/
structure WalkTopologyData (I : Type) [LinearOrder I] where
  special : I → Prop
  length : I → I → ℕ
  length_self : ∀ a, length a a = 0
  length_pos : ∀ {a b}, a < b → 0 < length a b
  has_below : ∀ {a}, special a → ∃ c, c < a
  factor : ∀ {a b}, special a → a ≤ b → ∃ c < a,
    ∀ x, c < x → x ≤ a → length x b = length a b + length x a
  locally_bounded : ∀ {a}, special a → ∀ {ι : Type} [Countable ι] (f : ι → I),
    (∀ i, f i < a) → ∃ c < a, ∀ i, f i ≤ c

namespace WalkTopologyData

variable {I : Type} [LinearOrder I] (W : WalkTopologyData I)

/-- The basic neighbourhood consisting of a tail of the graph of the walk lengths. -/
def graph (b : I) (j : ℤ) (c : I) : Set (I × ℤ) :=
  {x | c < x.1 ∧ x.1 ≤ b ∧ x.2 = j + (W.length x.1 b : ℤ)}

/-- The initial segment of the walk space through the index `b`. -/
def slice (b : I) : Set (I × ℤ) := {x | x.1 ≤ b}

/-- Openness at a special point means containing all sufficiently late points on its graph. -/
def topology : TopologicalSpace (I × ℤ) where
  IsOpen U := ∀ x ∈ U, W.special x.1 → ∃ c < x.1,
    ∀ a, c < a → a < x.1 → (a, x.2 + (W.length a x.1 : ℤ)) ∈ U
  isOpen_univ x _ hx := by
    obtain ⟨c, hc⟩ := W.has_below hx
    exact ⟨c, hc, fun _ _ _ => mem_univ _⟩
  isOpen_inter U V hU hV x hx hs := by
    obtain ⟨c, hc, hUc⟩ := hU x hx.1 hs
    obtain ⟨d, hd, hVd⟩ := hV x hx.2 hs
    refine ⟨max c d, max_lt hc hd, fun a ha hab => ?_⟩
    exact ⟨hUc a ((le_max_left _ _).trans_lt ha) hab,
      hVd a ((le_max_right _ _).trans_lt ha) hab⟩
  isOpen_sUnion U hU x hx hs := by
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, hVc⟩ := hU V hV x hxV hs
    exact ⟨c, hc, fun a ha hab => mem_sUnion.mpr ⟨V, hV, hVc a ha hab⟩⟩

theorem isOpen_iff {U : Set (I × ℤ)} :
    @IsOpen _ W.topology U ↔ ∀ x ∈ U, W.special x.1 → ∃ c < x.1,
      ∀ a, c < a → a < x.1 → (a, x.2 + (W.length a x.1 : ℤ)) ∈ U := Iff.rfl

theorem mem_graph_self {b c : I} {j : ℤ} (hc : c < b) : (b, j) ∈ W.graph b j c :=
  ⟨hc, le_rfl, by simp [W.length_self]⟩

theorem graph_subset_slice (b : I) (j : ℤ) (c : I) : W.graph b j c ⊆ slice b :=
  fun _ hx => hx.2.1

theorem isClopen_graph (b : I) (j : ℤ) (c : I) :
    letI := W.topology
    IsClopen (W.graph b j c) := by
  letI := W.topology
  constructor
  · apply isOpen_compl_iff.mp
    apply W.isOpen_iff.mpr
    intro x hx hs
    by_cases hcx : c < x.1
    · by_cases hxb : x.1 ≤ b
      · have hheight : x.2 ≠ j + (W.length x.1 b : ℤ) :=
          fun h => hx ⟨hcx, hxb, h⟩
        obtain ⟨d, hd, hfactor⟩ := W.factor hs hxb
        refine ⟨d, hd, fun a ha hax hgraph => hheight ?_⟩
        have hh := hgraph.2.2
        change x.2 + (W.length a x.1 : ℤ) = j + (W.length a b : ℤ) at hh
        rw [hfactor a ha hax.le, Nat.cast_add, ← add_assoc] at hh
        exact add_right_cancel hh
      · refine ⟨b, lt_of_not_ge hxb, fun a ha _ hgraph => ?_⟩
        exact (not_le_of_gt ha) hgraph.2.1
    · obtain ⟨d, hd⟩ := W.has_below hs
      refine ⟨d, hd, fun a _ hax hgraph => ?_⟩
      exact hcx (hgraph.1.trans hax)
  · apply W.isOpen_iff.mpr
    intro x hx hs
    obtain ⟨d, hd, hfactor⟩ := W.factor hs hx.2.1
    refine ⟨max c d, max_lt hx.1 hd, fun a ha hax => ?_⟩
    refine ⟨(le_max_left _ _).trans_lt ha, hax.le.trans hx.2.1, ?_⟩
    change x.2 + (W.length a x.1 : ℤ) = j + (W.length a b : ℤ)
    rw [hx.2.2, hfactor a ((le_max_right _ _).trans_lt ha) hax.le,
      Nat.cast_add, add_assoc]

theorem isClopen_slice (b : I) : letI := W.topology; IsClopen (slice b) := by
  letI := W.topology
  constructor
  · apply isOpen_compl_iff.mp
    apply W.isOpen_iff.mpr
    intro x hx _
    exact ⟨b, lt_of_not_ge hx, fun _ ha _ => not_le_of_gt ha⟩
  · apply W.isOpen_iff.mpr
    intro x hx hs
    obtain ⟨c, hc⟩ := W.has_below hs
    exact ⟨c, hc, fun _ _ ha => ha.le.trans hx⟩

theorem isOpen_singleton_of_not_special {x : I × ℤ} (hx : ¬ W.special x.1) :
    letI := W.topology
    IsOpen ({x} : Set (I × ℤ)) := by
  letI := W.topology
  apply W.isOpen_iff.mpr
  intro y hy hs
  exact (hx <| mem_singleton_iff.mp hy ▸ hs).elim

theorem isClopen_singleton_of_not_special {x : I × ℤ} (hx : ¬ W.special x.1) :
    letI := W.topology
    IsClopen ({x} : Set (I × ℤ)) := by
  letI := W.topology
  refine ⟨isOpen_compl_iff.mp ?_, W.isOpen_singleton_of_not_special hx⟩
  apply W.isOpen_iff.mpr
  intro y _ hs
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · refine ⟨x.1, hlt, fun a ha _ hy => ?_⟩
    exact (ne_of_gt ha) (congrArg Prod.fst (mem_singleton_iff.mp hy))
  · exact (hx (heq.symm ▸ hs)).elim
  · obtain ⟨c, hc⟩ := W.has_below hs
    refine ⟨c, hc, fun a _ ha hy => ?_⟩
    exact (ne_of_lt (ha.trans hgt)) (congrArg Prod.fst (mem_singleton_iff.mp hy))

/-- Every open neighbourhood contains a clopen graph neighbourhood or an open singleton. -/
theorem exists_clopen_subset_of_isOpen {U : Set (I × ℤ)} (x : I × ℤ)
    (hU : @IsOpen _ W.topology U) (hx : x ∈ U) :
    letI := W.topology
    ∃ V : Set (I × ℤ), x ∈ V ∧ IsClopen V ∧ V ⊆ U ∧ V ⊆ slice x.1 ∧
      Set.InjOn Prod.fst V := by
  letI := W.topology
  by_cases hs : W.special x.1
  · obtain ⟨c, hc, htail⟩ := W.isOpen_iff.mp hU x hx hs
    refine ⟨W.graph x.1 x.2 c, W.mem_graph_self hc, W.isClopen_graph _ _ _,
      ?_, W.graph_subset_slice _ _ _, ?_⟩
    · intro y hy
      rcases hy.2.1.lt_or_eq with hlt | heq
      · obtain ⟨a, k⟩ := y
        exact (show k = x.2 + (W.length a x.1 : ℤ) from hy.2.2).symm ▸
          htail a hy.1 hlt
      · have hyx : y = x := Prod.ext heq (by simpa [heq, W.length_self] using hy.2.2)
        simpa [hyx] using hx
    · intro a ha b hb hab
      exact Prod.ext hab (ha.2.2.trans (by simpa [hab] using hb.2.2.symm))
  · refine ⟨{x}, mem_singleton x, W.isClopen_singleton_of_not_special hs,
      singleton_subset_iff.mpr hx, singleton_subset_iff.mpr le_rfl, ?_⟩
    intro a ha b hb _
    exact (mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm

theorem t2Space : @T2Space (I × ℤ) W.topology := by
  letI := W.topology
  apply (t2Space_iff (I × ℤ)).2
  intro x y hxy
  suffices h : ∃ V : Set (I × ℤ), IsClopen V ∧ x ∈ V ∧ y ∉ V by
    obtain ⟨V, hV, hxV, hyV⟩ := h
    exact ⟨V, Vᶜ, hV.2, hV.1.isOpen_compl, hxV, hyV, disjoint_compl_right⟩
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact ⟨slice x.1, W.isClopen_slice _, le_rfl, not_le_of_gt hlt⟩
  · obtain ⟨V, hxV, hV, _, _, hinj⟩ := W.exists_clopen_subset_of_isOpen x isOpen_univ
      (mem_univ x)
    exact ⟨V, hV, hxV, fun hyV => hxy (hinj hxV hyV heq)⟩
  · exact ⟨(slice y.1)ᶜ, (W.isClopen_slice _).compl, not_le_of_gt hgt, fun h => h le_rfl⟩

theorem isPSpace : @IsPSpace (I × ℤ) W.topology := by
  letI := W.topology
  intro U hU
  apply W.isOpen_iff.mpr
  intro x hx hs
  choose c hc htail using fun n => W.isOpen_iff.mp (hU n) x (mem_iInter.mp hx n) hs
  obtain ⟨b, hb, hbound⟩ := W.locally_bounded hs c hc
  exact ⟨b, hb, fun a ha hax => mem_iInter.mpr fun n => htail n a ((hbound n).trans_lt ha) hax⟩

theorem isPSpace_subspace (Y : Set (I × ℤ)) :
    letI := W.topology
    IsPSpace Y := by
  letI := W.topology
  intro U hU
  choose V hV hUV using fun n => isOpen_induced_iff.mp (hU n)
  apply isOpen_induced_iff.mpr
  refine ⟨⋂ n, V n, W.isPSpace V hV, ?_⟩
  rw [preimage_iInter]
  simp only [hUV]

theorem isOpen_height (k : ℤ) :
    @IsOpen (I × ℤ) W.topology {x | k ≤ x.2} := by
  apply W.isOpen_iff.mpr
  intro x hx hs
  obtain ⟨c, hc⟩ := W.has_below hs
  exact ⟨c, hc, fun a _ _ => (show k ≤ x.2 from hx).trans
    (le_add_of_nonneg_right (Int.natCast_nonneg (W.length a x.1)))⟩

/-- A non-special initial segment can be exhausted by countably many earlier slices. At a
special index, countably many opens covering the top fiber cover a whole final interval. -/
theorem isLindelof_slice [WellFoundedLT I]
    (hcofinal : ∀ b, ¬ W.special b → ∃ S : Set I,
      S.Countable ∧ S ⊆ Iio b ∧ ∀ a < b, ∃ c ∈ S, a ≤ c) (b : I) :
    letI := W.topology
    IsLindelof (slice b) := by
  letI := W.topology
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    classical
    by_cases hs : W.special b
    · apply isLindelof_of_countable_subcover
      intro ι U hU hcover
      choose idx hidx using fun j : ℤ => mem_iUnion.mp (hcover (show (b, j) ∈ slice b from le_rfl))
      choose cutoff hcutoff htail using fun j : ℤ => W.isOpen_iff.mp (hU (idx j)) (b, j) (hidx j) hs
      obtain ⟨c, hcb, hc⟩ := W.locally_bounded hs cutoff hcutoff
      obtain ⟨J, hJ, hJcover⟩ := (ih c hcb).elim_countable_subcover U hU
        (fun _ hx => hcover (hx.trans hcb.le))
      refine ⟨J ∪ range idx, hJ.union (countable_range idx), ?_⟩
      rintro ⟨a, k⟩ ha
      by_cases hac : a ≤ c
      · obtain ⟨i, hi, hpoint⟩ := mem_iUnion₂.mp (hJcover (show (a, k) ∈ slice c from hac))
        exact mem_iUnion₂.mpr ⟨i, Or.inl hi, hpoint⟩
      · have hab : a ≤ b := ha
        rcases hab.lt_or_eq with hlt | rfl
        · let j : ℤ := k - (W.length a b : ℤ)
          have hpoint := htail j a ((hc j).trans_lt (lt_of_not_ge hac)) hlt
          have heq : j + (W.length a b : ℤ) = k := sub_add_cancel _ _
          rw [heq] at hpoint
          exact mem_iUnion₂.mpr ⟨idx j, Or.inr ⟨j, rfl⟩, hpoint⟩
        · exact mem_iUnion₂.mpr ⟨idx k, Or.inr ⟨k, rfl⟩, hidx k⟩
    · obtain ⟨S, hS, hSlt, hScover⟩ := hcofinal b hs
      have hslice : slice b = (⋃ c ∈ S, slice c) ∪ range (fun j : ℤ => (b, j)) := by
        ext x
        constructor
        · intro hx
          rcases (show x.1 ≤ b from hx).lt_or_eq with hlt | heq
          · obtain ⟨c, hc, hxc⟩ := hScover _ hlt
            exact Or.inl (mem_iUnion₂.mpr ⟨c, hc, hxc⟩)
          · exact Or.inr ⟨x.2, Prod.ext heq.symm rfl⟩
        · rintro (hx | ⟨j, rfl⟩)
          · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp hx
            exact (show x.1 ≤ c from hx).trans (hSlt hc).le
          · exact le_rfl
      rw [hslice]
      exact (hS.isLindelof_biUnion fun c hc => ih c (hSlt hc)).union (countable_range _).isLindelof

theorem isLocallyLindelof_closedSubspace [WellFoundedLT I]
    (hcofinal : ∀ b, ¬ W.special b → ∃ S : Set I,
      S.Countable ∧ S ⊆ Iio b ∧ ∀ a < b, ∃ c ∈ S, a ≤ c)
    (Y : Set (I × ℤ)) (hY : @IsClosed _ W.topology Y) :
    letI := W.topology
    IsLocallyLindelof Y := by
  letI := W.topology
  intro x U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨K, hxK, hK, hKO, hKs, _⟩ := W.exists_clopen_subset_of_isOpen x.val hO hxV
  refine ⟨Subtype.val ⁻¹' K, (hK.2.preimage continuous_subtype_val).mem_nhds hxK,
    fun _ ha => hVU (hKO ha), ?_⟩
  apply hY.isClosedEmbedding_subtypeVal.isLindelof_preimage
  have h := (W.isLindelof_slice hcofinal x.val.1).inter_right hK.1
  rwa [inter_eq_right.mpr hKs] at h

end WalkTopologyData

end Dowker.Walks
