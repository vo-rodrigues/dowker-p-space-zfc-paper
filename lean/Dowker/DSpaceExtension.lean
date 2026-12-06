module

public import Dowker.DSpaceFiniteBound
public import Dowker.DSpaceTopology
public import Dowker.TopologicalLemmas
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Constancy on tails of the walk space

On each bounded slice, a map with open fibers takes only countably many values.
If every fiber were bounded, an unbounded domain would have uncountably many
labels. Splitting the labels into two uncountable sets would then split the domain
into two disjoint large closed sets.
-/

open Set Topology
open scoped Topology

namespace Dowker.Walks

private theorem subset_slice_of_not_large {I : Type} [LinearOrder I] {S : Set (I × ℤ)}
    (h : ¬ Large S) : ∃ b : I, S ⊆ WalkTopologyData.slice b := by
  obtain ⟨b, hb⟩ := not_forall.mp
    (show ¬ ∀ b : I, ∃ a ∈ Prod.fst '' S, b < a from h)
  exact ⟨b, fun x hx => le_of_not_gt fun hlt => hb ⟨x.1, ⟨x, hx, rfl⟩, hlt⟩⟩

namespace WalkTopologyData

variable {I : Type} [LinearOrder I] [Nonempty I] (W : WalkTopologyData I)

/-- The eventual constancy argument in Lemma `walk-metric-constancy`, expressed
using the openness of the fibers. This also applies directly to discrete targets. -/
theorem eventually_eq_of_open_fibers {M : Type*} [Nonempty M]
    (hbound : ∀ f : ℕ → I, ∃ b, ∀ n, f n ≤ b)
    (hlindelof : ∀ b : I, @IsLindelof _ W.topology (slice b))
    (Y : Set (I × ℤ)) (hY : @IsClosed _ W.topology Y)
    (hIndiv : letI := W.topology
      ∀ H K : Set (I × ℤ), IsClosed H → IsClosed K → H ⊆ Y → K ⊆ Y →
        Disjoint H K → Large H → Large K → False) :
    letI := W.topology
    ∀ (F : Set Y), IsClosed F → ∀ (f : F → M), (∀ m : M, IsOpen (f ⁻¹' {m})) →
      ∃ b : I, ∃ m : M, ∀ x : F, b < x.val.val.1 → f x = m := by
  letI := W.topology
  intro F hF f hf
  classical
  let inclusion : F → I × ℤ := fun x => x.val.val
  have hEmbed : IsClosedEmbedding inclusion :=
    hY.isClosedEmbedding_subtypeVal.comp hF.isClosedEmbedding_subtypeVal
  let region (U : Set M) : Set (I × ℤ) := inclusion '' (f ⁻¹' U)
  have preimage_open (U : Set M) : IsOpen (f ⁻¹' U) := by
    have heq : f ⁻¹' U = ⋃ m ∈ U, f ⁻¹' ({m} : Set M) := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion₂.mpr ⟨f x, hx, rfl⟩
      · intro hx
        obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hx
        change f x ∈ U
        rw [show f x = m from mem_singleton_iff.mp hxm]
        exact hm
    rw [heq]
    exact isOpen_biUnion fun m _ => hf m
  have region_closed (U : Set M) : IsClosed (region U) :=
    hEmbed.isClosedMap _ (by
      rw [← isOpen_compl_iff, ← preimage_compl]
      exact preimage_open Uᶜ)
  have region_subset (U : Set M) : region U ⊆ Y := by
    rintro _ ⟨x, _, rfl⟩
    exact x.val.property
  have region_disjoint (U V : Set M) (h : Disjoint U V) : Disjoint (region U) (region V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq : y = x := hEmbed.injective hxy
    subst y
    exact Set.disjoint_left.mp h hx hy
  have countable_labels (b : I) : (f '' (inclusion ⁻¹' slice b)).Countable := by
    have hL := hEmbed.isLindelof_preimage (hlindelof b)
    obtain ⟨S, hS, hcover⟩ := hL.elim_countable_subcover
      (fun m : M => f ⁻¹' ({m} : Set M)) hf (by
        intro x _
        exact mem_iUnion.mpr ⟨f x, rfl⟩)
    apply hS.mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (hcover hx)
    exact (mem_singleton_iff.mp hxm).symm ▸ hm
  by_cases hLarge : Large (region Set.univ)
  · have hFiber : ∃ m : M, Large (region ({m} : Set M)) := by
      by_contra hNo
      let R : Set M := range f
      have hRnonempty : R.Nonempty := by
        obtain ⟨_, _, ⟨x, _, _⟩, _⟩ := hLarge.exists_point_above
          (Classical.choice ‹Nonempty I›)
        exact ⟨f x, mem_range_self x⟩
      have hR : ¬ R.Countable := by
        intro hCount
        obtain ⟨enumerate, hEnum⟩ := hCount.exists_surjective hRnonempty
        have hEach (n : ℕ) : ∃ b, region ({(enumerate n).val} : Set M) ⊆ slice b :=
          subset_slice_of_not_large (fun h => hNo ⟨(enumerate n).val, h⟩)
        choose bounds hBounds using hEach
        obtain ⟨b, hb⟩ := hbound bounds
        obtain ⟨a, j, ⟨x, _, hx⟩, ha⟩ := hLarge.exists_point_above b
        obtain ⟨n, hn⟩ := hEnum ⟨f x, mem_range_self x⟩
        have hx' : inclusion x ∈ region ({(enumerate n).val} : Set M) :=
          ⟨x, mem_singleton_iff.mpr (congrArg Subtype.val hn).symm, rfl⟩
        have hax : a ≤ bounds n := by
          change (a, j).1 ≤ bounds n
          rw [← hx]
          exact hBounds n hx'
        exact (not_le_of_gt ha) (hax.trans (hb n))
      letI : Uncountable R := ⟨hR⟩
      have hSum : Cardinal.mk (R ⊕ R) = Cardinal.mk R := by
        simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
          (Cardinal.add_eq_self (Cardinal.aleph0_le_mk R))
      obtain ⟨e⟩ := Cardinal.eq.mp hSum
      have large_of_labels (g : R → M) (hg : Function.Injective g) (hgR : ∀ r, g r ∈ R) :
          Large (region (range g)) := by
        by_contra hsmall
        obtain ⟨b, hb⟩ := subset_slice_of_not_large hsmall
        have hLabels (r : R) : g r ∈ f '' (inclusion ⁻¹' slice b) := by
          obtain ⟨x, hx⟩ := hgR r
          refine ⟨x, hb ⟨x, ?_, rfl⟩, hx⟩
          change f x ∈ range g
          rw [hx]
          exact mem_range_self r
        letI : Countable (f '' (inclusion ⁻¹' slice b)) := (countable_labels b).to_subtype
        let liftLabel (r : R) : f '' (inclusion ⁻¹' slice b) := ⟨g r, hLabels r⟩
        have hLift : Function.Injective liftLabel := fun _ _ heq => hg (congrArg Subtype.val heq)
        exact hR hLift.countable
      let left (r : R) := (e (Sum.inl r)).val
      let right (r : R) := (e (Sum.inr r)).val
      have hLeft : Large (region (range left)) :=
        large_of_labels left (Subtype.val_injective.comp (e.injective.comp Sum.inl_injective))
          (fun r => (e (Sum.inl r)).property)
      have hRight : Large (region (range right)) :=
        large_of_labels right (Subtype.val_injective.comp (e.injective.comp Sum.inr_injective))
          (fun r => (e (Sum.inr r)).property)
      have hDisjoint : Disjoint (range left) (range right) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, rfl⟩ ⟨y, heq⟩
        exact Sum.inr_ne_inl (e.injective (Subtype.ext heq))
      exact hIndiv _ _ (region_closed _) (region_closed _) (region_subset _) (region_subset _)
        (region_disjoint _ _ hDisjoint) hLeft hRight
    obtain ⟨m, hm⟩ := hFiber
    have hRest : ¬ Large (region (({m} : Set M)ᶜ)) := fun h =>
      hIndiv _ _ (region_closed _) (region_closed _) (region_subset _) (region_subset _)
        (region_disjoint _ _ disjoint_compl_right) hm h
    obtain ⟨b, hb⟩ := subset_slice_of_not_large hRest
    refine ⟨b, m, fun x hx => ?_⟩
    by_contra hne
    exact (not_le_of_gt hx) (hb ⟨x, fun h => hne (mem_singleton_iff.mp h), rfl⟩)
  · obtain ⟨b, hb⟩ := subset_slice_of_not_large hLarge
    refine ⟨b, Classical.choice ‹Nonempty M›, fun x hx => ?_⟩
    exact ((not_le_of_gt hx) (hb ⟨x, mem_univ _, rfl⟩)).elim

/-- A map from a closed subspace with open fibers extends continuously over the
walk space. On a bounded clopen slice we extend by a clopen partition, and on the
complement we extend by the eventual value. -/
theorem exists_extension_of_open_fibers {M : Type*} [TopologicalSpace M] [Nonempty M]
    (hbound : ∀ f : ℕ → I, ∃ b, ∀ n, f n ≤ b)
    (hlindelof : ∀ b : I, @IsLindelof _ W.topology (slice b))
    (Y : Set (I × ℤ)) (hY : @IsClosed _ W.topology Y)
    (hIndiv : letI := W.topology
      ∀ H K : Set (I × ℤ), IsClosed H → IsClosed K → H ⊆ Y → K ⊆ Y →
        Disjoint H K → Large H → Large K → False) :
    letI := W.topology
    ∀ (F : Set Y), IsClosed F → ∀ (f : F → M), (∀ m : M, IsOpen (f ⁻¹' {m})) →
      ∃ g : Y → M, Continuous g ∧ ∀ x : F, g x.val = f x := by
  letI := W.topology
  intro F hF f hf
  classical
  obtain ⟨b, m, hTail⟩ := W.eventually_eq_of_open_fibers hbound hlindelof Y hY hIndiv F hF f hf
  let B : Set Y := Subtype.val ⁻¹' slice b
  have hB : IsClopen B := (W.isClopen_slice b).preimage continuous_subtype_val
  letI : LindelofSpace B := isLindelof_iff_lindelofSpace.mp
    (hY.isClosedEmbedding_subtypeVal.isLindelof_preimage (hlindelof b))
  let A : Set B := Subtype.val ⁻¹' F
  have hA : IsClosed A := hF.preimage continuous_subtype_val
  let intoF (x : A) : F := ⟨x.val.val, x.property⟩
  have hIntoF : Continuous intoF :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let fB : A → M := f ∘ intoF
  have hasClopenBasis (x : B) (U : Set B) (hU : U ∈ 𝓝 x) :
      ∃ V : Set B, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
    obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
    obtain ⟨P, hP, rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨Q, hQ, rfl⟩ := isOpen_induced_iff.mp hP
    obtain ⟨K, hxK, hK, hKQ, _, _⟩ := W.exists_clopen_subset_of_isOpen x.val.val hQ hxO
    let incl : B → I × ℤ := fun y => y.val.val
    have hIncl : Continuous incl := continuous_subtype_val.comp continuous_subtype_val
    exact ⟨incl ⁻¹' K, hK.preimage hIncl, hxK, fun y hy => hOU (hKQ hy)⟩
  obtain ⟨gB, hgB, hgEq⟩ :=
    exists_extension_of_open_fibers_of_lindelof_of_clopenBasis hasClopenBasis hA fB
      (fun t => (hf t).preimage hIntoF)
  let g (x : Y) : M := if hx : x ∈ B then gB ⟨x, hx⟩ else m
  refine ⟨g, ?_, ?_⟩
  · apply continuous_def.2
    intro U hU
    let V : Set Y := Subtype.val '' (gB ⁻¹' U)
    let C : Set Y := if m ∈ U then Bᶜ else ∅
    have hV : IsOpen V := hB.2.isOpenMap_subtype_val _ (hU.preimage hgB)
    have hC : IsOpen C := by
      by_cases hm : m ∈ U
      · simpa only [C, if_pos hm] using hB.1.isOpen_compl
      · simp [C, hm]
    have heq : g ⁻¹' U = V ∪ C := by
      ext x
      by_cases hx : x ∈ B
      · have hmemV : x ∈ V ↔ gB ⟨x, hx⟩ ∈ U := by
          constructor
          · rintro ⟨y, hy, heq⟩
            exact (show y = (⟨x, hx⟩ : B) from Subtype.ext heq) ▸ hy
          · intro hy
            exact ⟨⟨x, hx⟩, hy, rfl⟩
        have hnotC : x ∉ C := by
          by_cases hm : m ∈ U <;> simp [C, hx, hm]
        simp [g, hx, hmemV, hnotC]
      · have hnotV : x ∉ V := by
          rintro ⟨y, _, rfl⟩
          exact hx y.property
        by_cases hm : m ∈ U <;> simp [g, C, hx, hm, hnotV]
    rw [heq]
    exact hV.union hC
  · intro x
    by_cases hx : x.val ∈ B
    · simpa only [g, dite_eq_left hx, fB, Function.comp_apply, intoF] using
        hgEq (⟨⟨x.val, hx⟩, x.property⟩ : A)
    · have hxb : ¬ x.val.val.1 ≤ b := hx
      simpa only [g, dite_eq_right hx] using (hTail x (lt_of_not_ge hxb)).symm

/-- Closed subspaces of the walk space have the continuous extension property
for discrete targets. -/
theorem discreteExtension
    (hbound : ∀ f : ℕ → I, ∃ b, ∀ n, f n ≤ b)
    (hlindelof : ∀ b : I, @IsLindelof _ W.topology (slice b))
    (Y : Set (I × ℤ)) (hY : @IsClosed _ W.topology Y)
    (hIndiv : letI := W.topology
      ∀ H K : Set (I × ℤ), IsClosed H → IsClosed K → H ⊆ Y → K ⊆ Y →
        Disjoint H K → Large H → Large K → False) :
    letI := W.topology
    ∀ (F : Set Y), IsClosed F → ∀ {M : Type} [TopologicalSpace M] [DiscreteTopology M]
      [Nonempty M] (f : F → M), Continuous f →
      ∃ g : Y → M, Continuous g ∧ ∀ x : F, g x.val = f x := by
  letI := W.topology
  intro F hF M _ _ _ f hf
  exact W.exists_extension_of_open_fibers hbound hlindelof Y hY hIndiv F hF f
    (fun m => (isOpen_discrete {m}).preimage hf)

end WalkTopologyData

end Dowker.Walks
