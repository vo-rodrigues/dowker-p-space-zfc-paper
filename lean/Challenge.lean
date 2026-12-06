module

public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Separation.Regular

/-!
# Dowker spaces at the first two uncountable cardinals

This is the independent statement of Theorems A, C and D of the accompanying
preprint. In each conclusion, the square uses the product topology of the
witnessing topology. Theorems A and C are conditional on the matrix and category
hypotheses given below, respectively. Theorem D is unconditional in classical Lean.
-/

@[expose] public section

open Set
open scoped Ordinal Topology

namespace Dowker

universe u

/-- The well-order of all countable ordinals. -/
noncomputable abbrev OmegaOne := Set.Iio (ω₁ : Ordinal.{0})

/-- The least size of a family of meager subsets of the real line whose union is nonmeager. -/
noncomputable def meagerAdditivity : Cardinal.{0} :=
  sInf {c | ∃ A : Set (Set ℝ), Cardinal.mk A = c ∧
    (∀ s ∈ A, IsMeagre s) ∧ ¬ IsMeagre (⋃₀ A)}

/-- A weakly hereditarily finally dense matrix on `ω₁ × ω₁`. Each uncountable set of
rows contains countably infinitely many rows that realize all finite binary patterns on
a final segment of the columns. -/
def IsHFDw (F : OmegaOne → OmegaOne → Bool) : Prop :=
  ∀ B : Set OmegaOne, ¬ B.Countable →
    ∃ D : Set OmegaOne, D ⊆ B ∧ D.Countable ∧ ¬ D.Finite ∧
      ∃ α : OmegaOne, ∀ E : Finset OmegaOne, (∀ η ∈ E, α ≤ η) →
        ∀ h : OmegaOne → Bool, ∃ ξ ∈ D, ∀ η ∈ E, F ξ η = h η

/-- A family is discrete if each point has a neighborhood meeting at most one member. -/
def IsDiscreteFamily {X ι : Type*} [TopologicalSpace X] (F : ι → Set X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, {i | (F i ∩ U).Nonempty}.Subsingleton

/-- Every nonempty discrete family of nonempty closed sets expands to a clopen
partition indexed by the same family. -/
def CollectionwiseUltranormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {ι : Type u} [Nonempty ι] (F : ι → Set X),
    (∀ i, IsClosed (F i)) → (∀ i, (F i).Nonempty) → IsDiscreteFamily F →
      ∃ V : ι → Set X,
        (∀ i, IsClopen (V i)) ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
          (⋃ i, V i) = univ ∧ (∀ i, F i ⊆ V i)

/-- Every countable open cover has a locally finite open refinement. A sequence suffices
to express countability, since any nonempty countable family can be enumerated with
repetitions (and the empty cover can only cover an empty space). -/
def CountablyParacompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v) ∧ (⋃₀ V) = univ ∧
      (∀ v ∈ V, ∃ n, v ⊆ U n) ∧ LocallyFinite (fun v : V ↦ (v : Set X))

/-- A Dowker space is a normal Hausdorff space that fails countable paracompactness. -/
def IsDowkerSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ NormalSpace X ∧ ¬ CountablyParacompact X

/-- Every countable intersection of open sets is open. -/
def IsPSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n)

/-- Each point has a neighborhood basis of Lindelöf subsets. -/
def IsLocallyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
    ∃ K : Set X, K ∈ 𝓝 x ∧ K ⊆ U ∧ IsLindelof K

/-- The character of a point is the least size of a basis of its neighborhood filter. -/
noncomputable def pointCharacter {X : Type u} [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {c | ∃ B : Set (Set X), Cardinal.mk B = c ∧ (𝓝 x).HasBasis (· ∈ B) id}

/-- The character of a space is the supremum of its point characters. -/
noncomputable def spaceCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, pointCharacter x

/-- The common topological conclusion of Theorems A and C. -/
def SmallDowkerExists : Prop :=
  ∃ (X : Type 1) (t : TopologicalSpace X),
    letI := t
    Cardinal.mk X = Cardinal.aleph 1 ∧ CollectionwiseUltranormal X ∧ IsDowkerSpace X ∧
      ¬ NormalSpace (X × X)

/-- Theorem A of the manuscript. -/
def TheoremA : Prop :=
  (∃ F, IsHFDw F) → SmallDowkerExists

/-- Theorem C of the manuscript. -/
def TheoremC : Prop :=
  meagerAdditivity = Cardinal.aleph 1 → (∃ F, IsHFDw F) ∧ SmallDowkerExists

/-- Theorem D of the manuscript. -/
def TheoremD : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X),
    letI := t
    Cardinal.mk X = Cardinal.aleph 2 ∧ CollectionwiseUltranormal X ∧
      IsLocallyLindelof X ∧ IsDowkerSpace X ∧ IsPSpace X ∧
      spaceCharacter X = Cardinal.aleph 1 ∧ ¬ NormalSpace (X × X)

/-- Existence of a small Dowker space from a weakly hereditarily finally dense matrix. -/
theorem theoremA : TheoremA := by
  sorry

/-- Additivity of the meager ideal at `ℵ₁` yields an HFDw matrix and a small Dowker space. -/
theorem theoremC : TheoremC := by
  sorry

/-- Existence in classical set theory of the Dowker P-space of cardinality `ℵ₂`. -/
theorem theoremD : TheoremD := by
  sorry

end Dowker
