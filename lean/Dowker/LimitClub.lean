module

public import Dowker.OmegaOne

public section

open Order Set

namespace Dowker

/-- The nonzero limit ordinals below `ω₁` form a club in `ω₁`. -/
theorem isClub_limit_omegaOne :
    IsClub {x : OmegaOne | IsSuccLimit x} where
  dirSupClosed := by
    intro s hs hs₀ _ x hx
    by_cases h : x ∈ s
    · exact hs h
    · exact hx.isSuccLimit_of_notMem hs₀ h
  isCofinal := by
    intro x
    choose step hstep using fun a : OmegaOne ↦ exists_gt a
    let f : ℕ → OmegaOne := Nat.rec x fun _ a ↦ step a
    obtain ⟨y, hy⟩ := exists_isLUB_omegaOne (range_nonempty f)
      (bddAbove_of_countable_omegaOne (countable_range f))
    have hy' : y ∉ range f := by
      rintro ⟨n, rfl⟩
      exact (hstep (f n)).not_ge (hy.1 ⟨n + 1, rfl⟩)
    exact ⟨y, hy.isSuccLimit_of_notMem (range_nonempty f) hy', hy.1 ⟨0, rfl⟩⟩

end Dowker
