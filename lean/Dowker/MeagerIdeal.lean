module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace Dowker

/-- The least size of a family of meager subsets of the real line whose union is nonmeager. -/
noncomputable def meagerAdditivity : Cardinal.{0} :=
  sInf {c | ∃ A : Set (Set ℝ), Cardinal.mk A = c ∧
    (∀ s ∈ A, IsMeagre s) ∧ ¬ IsMeagre (⋃₀ A)}

end Dowker
