module

public import Dowker.DSpaceCharacter
public import Dowker.DSpaceExtension
public import Dowker.DSpaceSquare

@[expose] public section

/-!
# Theorem D

The closed large subspace of the walk space is collectionwise ultranormal,
locally Lindelöf and a Dowker P-space. Its character is `ℵ₁` and its square
is not normal.
-/

open Set

namespace Dowker

/-- The walk-space construction of a Dowker P-space of cardinality `ℵ₂`. -/
theorem theoremD : TheoremD := by
  let W := Walks.omegaTwoWalk
  letI : TopologicalSpace (Walks.Index × ℤ) := W.topology
  letI : T2Space (Walks.Index × ℤ) := W.t2Space
  letI : Nonempty Walks.Index := by
    obtain ⟨a, _⟩ := Walks.special_isStationary.nonempty
    exact ⟨a⟩
  obtain ⟨Y, hY, hlarge, hIndiv⟩ := Walks.exists_closed_indivisible
  have hcofinal : ∀ b, ¬ W.special b → ∃ S : Set Walks.Index,
      S.Countable ∧ S ⊆ Iio b ∧ ∀ a < b, ∃ c ∈ S, a ≤ c :=
    fun _ h => Walks.index_initialSegment_countableCofinal h
  have hL := W.isLindelof_slice hcofinal
  have hUltranormal : CollectionwiseUltranormal Y :=
    collectionwiseUltranormal_of_discreteExtension
      (W.discreteExtension Walks.index_countable_bounded hL Y hY hIndiv)
  have hnotCP := Walks.not_countablyParacompact_of_closed_indivisible hY hlarge hIndiv
  have hconst (f : Y → ℝ) (hf : Continuous f) : ∃ c : Walks.Index, ∃ m : ℝ,
      ∀ x : Y, c < x.val.1 → f x = m := by
    let F : Set Y := univ
    let g : F → ℝ := fun x => f x.val
    have hg (m : ℝ) : IsOpen (g ⁻¹' {m}) :=
      (Walks.isOpen_realFiber f hf m).preimage continuous_subtype_val
    obtain ⟨c, m, h⟩ := W.eventually_eq_of_open_fibers Walks.index_countable_bounded hL
      Y hY hIndiv F isClosed_univ g hg
    exact ⟨c, m, fun x hx => h ⟨x, mem_univ x⟩ hx⟩
  exact ⟨Y, inferInstance, (Walks.large_iff_cardinalMk_eq Y).mp hlarge, hUltranormal,
    W.isLocallyLindelof_closedSubspace hcofinal Y hY,
    ⟨inferInstance, normalSpace_of_collectionwiseUltranormal hUltranormal, hnotCP⟩,
    W.isPSpace_subspace Y, W.spaceCharacter_eq_aleph_one_of_not_countablyParacompact Y hnotCP,
    Walks.not_normalSquare_of_eventuallyConstant hY hlarge hconst⟩

end Dowker
