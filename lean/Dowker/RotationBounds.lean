module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Data.Finset.Lattice.Fold

public section

/-!
# Uniform bounds for dense rotations

In a compact additive group, the translates of a nonempty open set by a
dense forward orbit have a finite subcover.
-/

open Set

namespace Dowker

/-- In a compact additive group, each translate of a dense forward orbit
meets a given nonempty open set within a uniform number of steps. -/
theorem exists_rotation_hitting_bound {G : Type*} [AddGroup G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalAddGroup G] {t : G}
    (ht : DenseRange (fun n : ℕ ↦ n • t)) {U : Set G} (hU : IsOpen U)
    (hnonempty : U.Nonempty) : ∃ m : ℕ, 0 < m ∧ ∀ x : G, ∃ j < m, x + j • t ∈ U := by
  let V (n : ℕ) : Set G := (fun x : G ↦ x + n • t) ⁻¹' U
  have hVo (n : ℕ) : IsOpen (V n) := hU.preimage (continuous_id.add continuous_const)
  have hcover : univ ⊆ ⋃ n, V n := by
    intro x _
    let W : Set G := (fun y : G ↦ x + y) ⁻¹' U
    have hW : IsOpen W := hU.preimage (continuous_const.add continuous_id)
    obtain ⟨y, hy⟩ := hnonempty
    have hWne : W.Nonempty := ⟨-x + y, by simpa [W, ← add_assoc] using hy⟩
    obtain ⟨_, hyW, ⟨n, rfl⟩⟩ := Dense.inter_open_nonempty ht W hW hWne
    exact mem_iUnion.mpr ⟨n, hyW⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo hcover
  refine ⟨s.sup id + 1, Nat.succ_pos _, fun x ↦ ?_⟩
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn), hxn⟩

end Dowker
