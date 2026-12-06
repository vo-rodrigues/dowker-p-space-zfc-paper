module

public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Topology.Algebra.Group.SubmonoidClosure

public section

/-!
# A dense rotation of the circle

The image of the square root of two in the real circle has infinite
additive order and its nonnegative multiples are dense.
-/

namespace Dowker

/-- There exists a rotation of infinite additive order with dense forward orbit. -/
theorem exists_dense_circle_rotation :
    ∃ t : UnitAddCircle, addOrderOf t = 0 ∧ DenseRange (fun n : ℕ ↦ n • t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let t : UnitAddCircle := (Real.sqrt 2 : ℝ)
  have hd : DenseRange (fun n : ℤ ↦ n • t) :=
    AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := 1) |>.mpr
      (by simpa using irrational_sqrt_two)
  exact ⟨t, AddCircle.denseRange_zsmul_iff.mp hd, denseRange_zsmul_iff_nsmul.mp hd⟩

end Dowker
