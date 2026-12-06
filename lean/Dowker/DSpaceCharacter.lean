module

public import Dowker.DSpaceFiniteBound
public import Dowker.DSpaceTopology
public import Dowker.DWalks
public import Dowker.TopologicalLemmas

@[expose] public section

/-!
# Cardinality and character of the walk space

Large subsets of the walk space have cardinality `ℵ₂`. Its subspaces have
character at most `ℵ₁`, and a subspace that fails countable paracompactness
has character exactly `ℵ₁`.
-/

open Set Filter
open scoped Topology

namespace Dowker.Walks

theorem index_product_card : Cardinal.mk (Index × ℤ) = Cardinal.aleph 2 := by
  have h : Cardinal.aleph0 ≤ Cardinal.aleph 2 := Cardinal.aleph0_le_aleph _
  rw [Cardinal.mk_prod, index_card, Cardinal.mk_int, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mul_eq_max h le_rfl,
    max_eq_left h]

/-- A large set in the walk space has the cardinality of the whole space. -/
theorem large_iff_cardinalMk_eq (Y : Set (Index × ℤ)) :
    Large Y ↔ Cardinal.mk Y = Cardinal.aleph 2 := by
  constructor
  · intro hY
    have hcofinal : IsCofinal (Prod.fst '' Y) := fun b ↦ by
      obtain ⟨x, hx, hbx⟩ := hY b
      exact ⟨x, hx, hbx.le⟩
    have hcard := Order.cof_le hcofinal
    rw [index_cof] at hcard
    apply le_antisymm ((Cardinal.mk_set_le Y).trans_eq index_product_card)
    exact hcard.trans Cardinal.mk_image_le
  · intro hY
    by_contra h
    have hbound : BddAbove (Prod.fst '' Y) := by
      by_contra h'
      exact h (not_bddAbove_iff.mp h')
    obtain ⟨b, hb⟩ := hbound
    let f : Y → Iic b × ℤ := fun x ↦ (⟨x.1.1, hb ⟨x.1, x.2, rfl⟩⟩, x.1.2)
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : Iic b × ℤ ↦ z.1.1) hxy)
        (congrArg (fun z : Iic b × ℤ ↦ z.2) hxy)
    have hsmall : Cardinal.mk Y ≤ Cardinal.aleph 1 := by
      calc
        Cardinal.mk Y ≤ Cardinal.mk (Iic b × ℤ) := Cardinal.mk_le_of_injective hf
        _ = Cardinal.mk (Iic b) * Cardinal.aleph0 := by
          simp only [Cardinal.mk_prod, Cardinal.mk_int, Cardinal.lift_id]
        _ ≤ Cardinal.aleph 1 * Cardinal.aleph0 :=
          mul_le_mul_left (index_initialSegment_card_le b) _
        _ = Cardinal.aleph 1 := by
          have h₁ := Cardinal.aleph0_lt_aleph_one.le
          rw [Cardinal.mul_eq_max h₁ le_rfl, max_eq_left h₁]
    exact aleph_one_lt_aleph_two.not_ge (hY ▸ hsmall)

namespace WalkTopologyData

variable (W : WalkTopologyData Index)

/-- Every subspace of a walk space has character at most `ℵ₁`. -/
theorem spaceCharacter_subtype_le (Y : Set (Index × ℤ)) :
    letI := W.topology
    spaceCharacter Y ≤ Cardinal.aleph 1 := by
  let := W.topology
  apply spaceCharacter_le_of_pointCharacter_le
  intro x
  by_cases hs : W.special x.1.1
  · let N (c : Iio x.1.1) : Set Y := Subtype.val ⁻¹' W.graph x.1.1 x.1.2 c.1
    have hN : (𝓝 x).HasBasis (fun _ : Iio x.1.1 ↦ True) N := by
      refine Filter.hasBasis_iff.mpr fun U ↦ ⟨?_, ?_⟩
      · intro hU
        obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
        obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV
        obtain ⟨c, hc, htail⟩ := W.isOpen_iff.mp hO x.1 hxV hs
        refine ⟨⟨c, hc⟩, trivial, fun y hy ↦ hVU ?_⟩
        change y.1 ∈ W.graph x.1.1 x.1.2 c at hy
        change y.1 ∈ O
        rcases hy.2.1.lt_or_eq with hlt | heq
        · have hyEq : y.1 = (y.1.1, x.1.2 + (W.length y.1.1 x.1.1 : ℤ)) :=
            Prod.ext rfl hy.2.2
          exact hyEq.symm ▸ htail _ hy.1 hlt
        · have hyEq : y.1 = x.1 :=
            Prod.ext heq (by simpa [heq, W.length_self] using hy.2.2)
          exact hyEq.symm ▸ hxV
      · rintro ⟨c, -, hsub⟩
        have hO : IsOpen (N c) :=
          (W.isClopen_graph _ _ _).2.preimage continuous_subtype_val
        exact mem_of_superset (hO.mem_nhds (W.mem_graph_self c.2)) hsub
    exact (pointCharacter_le_of_hasBasis hN).trans
      ((Cardinal.mk_le_mk_of_subset Iio_subset_Iic_self).trans
        (index_initialSegment_card_le x.1.1))
  · have hIso : IsOpen ({x} : Set Y) := by
      have heq : Subtype.val ⁻¹' ({x.1} : Set (Index × ℤ)) = ({x} : Set Y) := by
        ext y
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
      rw [← heq]
      exact (W.isOpen_singleton_of_not_special hs).preimage continuous_subtype_val
    have hN : (𝓝 x).HasBasis (fun _ : Unit ↦ True) (fun _ ↦ ({x} : Set Y)) := by
      refine Filter.hasBasis_iff.mpr fun U ↦ ⟨?_, ?_⟩
      · intro hU
        exact ⟨(), trivial, singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩
      · rintro ⟨_, -, hsub⟩
        exact mem_of_superset (hIso.mem_nhds (mem_singleton x)) hsub
    exact (pointCharacter_le_of_hasBasis hN).trans
      (by simpa using (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).le)

private theorem countablyParacompact_of_open_singletons {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, IsOpen ({x} : Set X)) : CountablyParacompact X := by
  intro U _ hU
  let V := range (fun x : X ↦ ({x} : Set X))
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact h x
  · apply eq_univ_of_forall
    intro x
    exact mem_sUnion.mpr ⟨{x}, mem_range_self x, mem_singleton x⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⋃ n, U n := hU.symm ▸ mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨n, singleton_subset_iff.mpr hn⟩
  · intro x
    refine ⟨{x}, (h x).mem_nhds (mem_singleton x), (finite_singleton
      (⟨{x}, mem_range_self x⟩ : V)).subset ?_⟩
    rintro ⟨v, ⟨y, rfl⟩⟩ ⟨z, hzy, hzx⟩
    have hyx : y = x := (mem_singleton_iff.mp hzy).symm.trans (mem_singleton_iff.mp hzx)
    exact mem_singleton_iff.mpr (Subtype.ext (congrArg (fun t : X ↦ ({t} : Set X)) hyx))

/-- A non-countably-paracompact subspace of a walk space has character `ℵ₁`. -/
theorem spaceCharacter_eq_aleph_one_of_not_countablyParacompact (Y : Set (Index × ℤ))
    (hY : letI := W.topology; ¬ CountablyParacompact Y) :
    letI := W.topology
    spaceCharacter Y = Cardinal.aleph 1 := by
  let := W.topology
  let := W.t2Space
  apply le_antisymm (W.spaceCharacter_subtype_le Y)
  have hx : ∃ x : Y, ¬ IsOpen ({x} : Set Y) := by
    by_contra! h
    exact hY (countablyParacompact_of_open_singletons h)
  obtain ⟨x, hx⟩ := hx
  exact aleph_one_le_spaceCharacter_of_not_isOpen_singleton (W.isPSpace_subspace Y) hx

end WalkTopologyData

end Dowker.Walks
