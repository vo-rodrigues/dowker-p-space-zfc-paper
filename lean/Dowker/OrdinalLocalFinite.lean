module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Set.Finite.Basic

public section

open Order Set

namespace Dowker

/-- A subset of an ordinal is finite if its intersection with every limit
initial segment is bounded strictly below that limit. -/
theorem finite_of_bounded_below_limits {β : Ordinal.{0}} {S : Set Ordinal.{0}}
    (hS : S ⊆ Iio β)
    (h : ∀ δ ≤ β, IsSuccLimit δ → ∃ ξ < δ, ∀ ⦃α⦄, α ∈ S → α < δ → α ≤ ξ) :
    S.Finite := by
  have hfin : ∀ γ ≤ β, (S ∩ Iio γ).Finite := by
    intro γ
    induction γ using Ordinal.limitRecOn with
    | zero =>
        intro _
        exact Set.finite_empty.subset fun x hx ↦
          ((not_lt_of_ge (show (0 : Ordinal.{0}) ≤ x from bot_le)) (mem_Iio.mp hx.2)).elim
    | add_one γ ih =>
        intro hγ
        rw [← Order.succ_eq_add_one] at hγ ⊢
        refine ((ih ((le_succ γ).trans hγ)).union (finite_singleton γ)).subset ?_
        intro x hx
        have hle : x ≤ γ := Order.lt_succ_iff.mp (mem_Iio.mp hx.2)
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨hx.1, hlt⟩
        · exact Or.inr rfl
    | limit γ hγlim ih =>
        intro hγ
        obtain ⟨ξ, hξ, hbound⟩ := h γ hγ hγlim
        refine (ih (succ ξ) (hγlim.succ_lt hξ) ((hγlim.succ_lt hξ).le.trans hγ)).subset ?_
        exact fun _ hx ↦ ⟨hx.1, Order.lt_succ_iff.mpr (hbound hx.1 hx.2)⟩
  exact (hfin β le_rfl).subset fun x hx ↦ ⟨hx, hS hx⟩

end Dowker
