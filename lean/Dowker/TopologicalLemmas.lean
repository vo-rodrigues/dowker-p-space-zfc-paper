module

public import Dowker.Statements

@[expose] public section

/-!
# Discrete families and countable covers

These lemmas apply to both of the topological constructions in the paper.
-/

open Filter Set
open scoped Topology

namespace Dowker

universe u

variable {X : Type u} [TopologicalSpace X]

theorem IsDiscreteFamily.locallyFinite {ι : Type*} {F : ι → Set X}
    (hF : IsDiscreteFamily F) : LocallyFinite F := by
  intro x
  obtain ⟨U, hUx, hU⟩ := hF x
  exact ⟨U, hUx, hU.finite⟩

theorem IsDiscreteFamily.of_locallyFinite {ι : Type*} {F : ι → Set X}
    (hF : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j))) : IsDiscreteFamily F := by
  intro x
  let U := ⋂ (i) (_ : x ∉ F i), (F i)ᶜ
  have hU (i : ι) (hi : (F i ∩ U).Nonempty) : x ∈ F i := by
    by_contra hxi
    obtain ⟨z, hzi, hzU⟩ := hi
    exact (mem_iInter.mp (mem_iInter.mp hzU i) hxi) hzi
  refine ⟨U, hF.iInter_compl_mem_nhds hclosed x, ?_⟩
  intro i hi j hj
  by_contra hij
  exact Set.disjoint_left.mp (hdisj hij) (hU i hi) (hU j hj)

/-- A discrete family is continuously labeled by its indices on its union. -/
theorem IsDiscreteFamily.exists_continuous_label {ι : Type*} [TopologicalSpace ι]
    {F : ι → Set X} (hF : IsDiscreteFamily F) :
    ∃ f : (⋃ i, F i) → ι, Continuous f ∧
      ∀ (x : (⋃ i, F i)) i, (x : X) ∈ F i → f x = i := by
  classical
  let f : (⋃ i, F i) → ι := fun x ↦ Classical.choose (mem_iUnion.mp x.property)
  have hf (x : (⋃ i, F i)) : (x : X) ∈ F (f x) :=
    Classical.choose_spec (mem_iUnion.mp x.property)
  refine ⟨f, ?_, ?_⟩
  · refine continuous_def.mpr fun W _ ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    obtain ⟨U, hUx, hU⟩ := hF (x : X)
    refine (mem_nhds_subtype _ x _).mpr ⟨U, hUx, ?_⟩
    intro y hy
    have heq : f y = f x :=
      hU ⟨y, hf y, hy⟩ ⟨x, hf x, mem_of_mem_nhds hUx⟩
    change f y ∈ W
    rw [heq]
    exact hx
  · intro x i hxi
    obtain ⟨U, hUx, hU⟩ := hF (x : X)
    exact hU ⟨x, hf x, mem_of_mem_nhds hUx⟩ ⟨x, hxi, mem_of_mem_nhds hUx⟩

/-- Discrete extensions over closed subspaces suffice for collectionwise ultranormality. -/
theorem collectionwiseUltranormal_of_discreteExtension
    (hext : ∀ (A : Set X), IsClosed A →
      ∀ {ι : Type u} [TopologicalSpace ι] [DiscreteTopology ι] [Nonempty ι]
        (f : A → ι), Continuous f → ∃ g : X → ι, Continuous g ∧ ∀ x : A, g x = f x) :
    CollectionwiseUltranormal X := by
  intro ι hι F hclosed _ hdiscrete
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨f, hfcont, hflabel⟩ := hdiscrete.exists_continuous_label
  obtain ⟨g, hgcont, hgf⟩ :=
    hext _ (hdiscrete.locallyFinite.isClosed_iUnion hclosed) f hfcont
  refine ⟨fun i ↦ g ⁻¹' {i}, fun i ↦ (isClopen_discrete {i}).preimage hgcont, ?_, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    exact (mem_singleton_iff.mp hxi).symm.trans (mem_singleton_iff.mp hxj)
  · apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨g x, rfl⟩
  · intro i x hx
    let y : (⋃ i, F i) := ⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩
    exact mem_singleton_iff.mpr ((hgf y).trans (hflabel y i hx))

theorem normalSpace_of_collectionwiseUltranormal
    (hX : CollectionwiseUltranormal X) : NormalSpace X := by
  constructor
  intro S T hS hT hST
  by_cases hSn : S.Nonempty
  · by_cases hTn : T.Nonempty
    · let F : ULift.{u} Bool → Set X := fun i ↦ if i.down then T else S
      haveI : Finite (ULift.{u} Bool) := Finite.of_injective ULift.down ULift.down_injective
      have hclosed (i : ULift.{u} Bool) : IsClosed (F i) := by
        obtain ⟨i⟩ := i
        cases i
        · exact hS
        · exact hT
      have hnonempty (i : ULift.{u} Bool) : (F i).Nonempty := by
        obtain ⟨i⟩ := i
        cases i
        · exact hSn
        · exact hTn
      have hdisj : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
        rintro ⟨i⟩ ⟨j⟩ hij
        cases i <;> cases j
        · exact (hij rfl).elim
        · exact hST
        · exact hST.symm
        · exact (hij rfl).elim
      obtain ⟨V, hV, hVdisj, _, hFV⟩ :=
        hX F hclosed hnonempty
          (IsDiscreteFamily.of_locallyFinite (locallyFinite_of_finite F) hclosed hdisj)
      exact ⟨V ⟨false⟩, V ⟨true⟩, (hV _).isOpen, (hV _).isOpen, hFV ⟨false⟩, hFV ⟨true⟩,
        hVdisj (fun h ↦ Bool.false_ne_true (congrArg ULift.down h))⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hTn]
      exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ S, Subset.rfl, disjoint_empty _⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hSn]
    exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ T, empty_disjoint _⟩

/-- A point-finite open refinement of an increasing cover gives a closed shrinking. -/
theorem pointFinite_closed_shrinking {ι : Type*} (V : ι → Set X) (W : ℕ → Set X)
    (k : ι → ℕ) (hVopen : ∀ i, IsOpen (V i)) (hcover : ∀ x, ∃ i, x ∈ V i)
    (hfinite : ∀ x, {i | x ∈ V i}.Finite) (hlevels : ∀ i, V i ⊆ W (k i))
    (hmono : Monotone W) :
    ∃ P : ℕ → Set X, (∀ n, IsClosed (P n)) ∧ (∀ n, P n ⊆ W n) ∧
      (∀ x, ∃ n, x ∈ P n) := by
  let P : ℕ → Set X := fun n ↦ {x | ∀ i, x ∈ V i → k i ≤ n}
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n
    have heq : P n = (⋃ i : {i // n < k i}, V i.1)ᶜ := by
      ext x
      simp only [P, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, Subtype.forall]
      exact ⟨fun hx i hi hxi ↦ (Nat.not_lt_of_ge (hx i hxi)) hi,
        fun hx i hxi ↦ Nat.le_of_not_gt (fun hi ↦ hx i hi hxi)⟩
    rw [heq]
    exact isClosed_compl_iff.mpr (isOpen_iUnion fun i ↦ hVopen i.1)
  · intro n x hx
    obtain ⟨i, hi⟩ := hcover x
    exact hmono (hx i hi) (hlevels i hi)
  · intro x
    obtain ⟨n, hn⟩ := ((hfinite x).image k).bddAbove
    exact ⟨n, fun i hi ↦ hn ⟨i, hi, rfl⟩⟩

theorem not_countablyParacompact_of_no_closed_shrinking (U : ℕ → Set X)
    (hU : ∀ n, IsOpen (U n)) (hmono : Monotone U) (hcover : (⋃ n, U n) = univ)
    (hno : ¬ ∃ P : ℕ → Set X, (∀ n, IsClosed (P n)) ∧ (∀ n, P n ⊆ U n) ∧
      (∀ x, ∃ n, x ∈ P n)) : ¬ CountablyParacompact X := by
  intro hX
  obtain ⟨V, hVopen, hVcover, hVsub, hVfinite⟩ := hX U hU hcover
  choose k hk using fun v : V ↦ hVsub v v.property
  refine hno (pointFinite_closed_shrinking (fun v : V ↦ v.val) U k
    (fun v ↦ hVopen v v.property) ?_ hVfinite.point_finite hk hmono)
  intro x
  have hx : x ∈ ⋃₀ V := hVcover.symm ▸ mem_univ x
  obtain ⟨v, hvV, hxv⟩ := mem_sUnion.mp hx
  exact ⟨⟨v, hvV⟩, hxv⟩

/-- The minimum cardinal in the definition of point character is attained. -/
theorem exists_pointCharacter_basis (x : X) :
    ∃ B : Set (Set X), Cardinal.mk B = pointCharacter x ∧ (𝓝 x).HasBasis (· ∈ B) id := by
  let sizes : Set Cardinal.{u} :=
    {c | ∃ B : Set (Set X), Cardinal.mk B = c ∧ (𝓝 x).HasBasis (· ∈ B) id}
  have hsizes : sizes.Nonempty := ⟨_, _, rfl, (𝓝 x).basis_sets⟩
  exact csInf_mem hsizes

theorem pointCharacter_le_of_hasBasis {x : X} {ι : Type u} {U : ι → Set X}
    (hU : (𝓝 x).HasBasis (fun _ : ι ↦ True) U) : pointCharacter x ≤ Cardinal.mk ι := by
  have hB : (𝓝 x).HasBasis (· ∈ range U) id := by simpa using hU.to_image_id
  let sizes : Set Cardinal.{u} :=
    {c | ∃ B : Set (Set X), Cardinal.mk B = c ∧ (𝓝 x).HasBasis (· ∈ B) id}
  have hsizes : Cardinal.mk (range U) ∈ sizes := ⟨range U, rfl, hB⟩
  exact (csInf_le' hsizes).trans Cardinal.mk_range_le

theorem spaceCharacter_le_of_pointCharacter_le {c : Cardinal.{u}}
    (h : ∀ x : X, pointCharacter x ≤ c) : spaceCharacter X ≤ c :=
  ciSup_le' h

theorem pointCharacter_le_spaceCharacter (x : X) : pointCharacter x ≤ spaceCharacter X :=
  le_ciSup Cardinal.bddAbove_of_small x

theorem isOpen_singleton_of_pointCharacter_le_aleph0 [T1Space X] (hP : IsPSpace X) {x : X}
    (hx : pointCharacter x ≤ Cardinal.aleph0) : IsOpen ({x} : Set X) := by
  obtain ⟨B, hcard, hB⟩ := exists_pointCharacter_basis x
  have hcount : B.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hcard.trans_le hx)
  obtain ⟨U, hUB, _⟩ := hB.mem_iff.mp (show univ ∈ 𝓝 x from univ_mem)
  obtain ⟨f, hf⟩ := hcount.exists_eq_range ⟨U, hUB⟩
  have hfn (n : ℕ) : f n ∈ 𝓝 x := hB.mem_of_mem (hf.symm ▸ mem_range_self n)
  choose V hVsub hVopen hxV using fun n ↦ mem_nhds_iff.mp (hfn n)
  have heq : (⋂ n, V n) = ({x} : Set X) := by
    ext y
    refine ⟨fun hy ↦ mem_singleton_iff.mpr ?_, ?_⟩
    · by_contra hne
      have hxy : x ∈ ({y} : Set X)ᶜ := fun h ↦ hne (mem_singleton_iff.mp h).symm
      obtain ⟨W, hWB, hWsub⟩ :=
        hB.mem_iff.mp (isOpen_compl_singleton.mem_nhds hxy)
      obtain ⟨n, rfl⟩ := mem_range.mp (hf ▸ hWB)
      exact hWsub (hVsub n (mem_iInter.mp hy n)) (mem_singleton y)
    · rintro rfl
      exact mem_iInter.mpr hxV
  rw [← heq]
  exact hP V hVopen

theorem aleph_one_le_spaceCharacter_of_not_isOpen_singleton [T1Space X] (hP : IsPSpace X)
    {x : X} (hx : ¬ IsOpen ({x} : Set X)) : Cardinal.aleph 1 ≤ spaceCharacter X :=
  (Cardinal.aleph_one_le_iff.mpr
    (lt_of_not_ge fun h ↦ hx (isOpen_singleton_of_pointCharacter_le_aleph0 hP h))).trans
      (pointCharacter_le_spaceCharacter x)

/-- A locally constant map on a closed subspace of a Lindelöf space with a clopen basis
extends by assigning one value to each piece of a countable clopen partition. -/
theorem exists_extension_of_open_fibers_of_lindelof_of_clopenBasis
    {ι : Type*} [TopologicalSpace ι] [Nonempty ι] [LindelofSpace X]
    (hbase : ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
      ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U)
    {A : Set X} (hA : IsClosed A) (f : A → ι)
    (hf : ∀ i, IsOpen (f ⁻¹' {i})) :
    ∃ g : X → ι, Continuous g ∧ ∀ x : A, g x = f x := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · letI := hX
    exact ⟨fun _ ↦ Classical.arbitrary ι, continuous_const, fun x ↦ isEmptyElim x.val⟩
  letI := hX
  have hex (x : X) : ∃ (V : Set X) (a : ι), IsClopen V ∧ x ∈ V ∧
      ∀ y : A, (y : X) ∈ V → f y = a := by
    by_cases hx : x ∈ A
    · let y : A := ⟨x, hx⟩
      have hy : f ⁻¹' {f y} ∈ 𝓝 y := (hf (f y)).mem_nhds rfl
      obtain ⟨U, hU, hUf⟩ := (mem_nhds_subtype A y _).mp hy
      obtain ⟨V, hVc, hxV, hVU⟩ := hbase x U hU
      exact ⟨V, f y, hVc, hxV, fun z hz ↦ mem_singleton_iff.mp (hUf (hVU hz))⟩
    · obtain ⟨V, hVc, hxV, hVU⟩ := hbase x Aᶜ (hA.isOpen_compl.mem_nhds hx)
      exact ⟨V, Classical.arbitrary ι, hVc, hxV, fun y hy ↦ ((hVU hy) y.property).elim⟩
  choose C a hC hxC hCa using hex
  obtain ⟨e, he⟩ := isLindelof_univ.indexed_countable_subcover C
    (fun x ↦ (hC x).isOpen) (fun x _ ↦ mem_iUnion.mpr ⟨x, hxC x⟩)
  let U (n : ℕ) := C (e n)
  have hcover (x : X) : ∃ n, x ∈ U n := mem_iUnion.mp (he (mem_univ x))
  let P (n : ℕ) := U n \ ⋃ k ∈ {k | k < n}, U k
  have hP (n : ℕ) : IsClopen (P n) :=
    (hC (e n)).diff ((finite_lt_nat n).isClopen_biUnion fun k _ ↦ hC (e k))
  let g (x : X) : ι := a (e (Nat.find (hcover x)))
  have hPx (x : X) : x ∈ P (Nat.find (hcover x)) := by
    refine ⟨Nat.find_spec (hcover x), ?_⟩
    intro hx
    rcases mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
    exact Nat.find_min (hcover x) hk hxk
  have hg (n : ℕ) (x : X) (hx : x ∈ P n) : g x = a (e n) := by
    have hnx : Nat.find (hcover x) = n := by
      refine le_antisymm (Nat.find_min' (hcover x) hx.1) (le_of_not_gt fun hlt ↦ ?_)
      exact hx.2 (mem_iUnion₂.mpr ⟨_, hlt, Nat.find_spec (hcover x)⟩)
    change a (e (Nat.find (hcover x))) = a (e n)
    rw [hnx]
  refine ⟨g, ?_, fun y ↦ (hCa _ y (Nat.find_spec (hcover y.val))).symm⟩
  refine continuous_def.mpr fun W _ ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  let n := Nat.find (hcover x)
  refine Filter.mem_of_superset ((hP n).isOpen.mem_nhds (hPx x)) (fun y hy ↦ ?_)
  change g y ∈ W
  rwa [hg n y hy, ← hg n x (hPx x)]

end Dowker
