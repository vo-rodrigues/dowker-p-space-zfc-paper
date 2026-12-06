module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club

public section

/-!
# Reflection on a club

Countably many predicates over each initial segment suffice for the reflection
arguments in Moore's oscillation theorem. The club is obtained by taking a
diagonal intersection of closure conditions for the individual predicates.
-/

open Cardinal Order Set

namespace Dowker

variable {α : Type*} [LinearOrder α] [NoMaxOrder α]

private theorem bddAbove_of_countable_of_cof_ne (hcof : cof α ≠ ℵ₀)
    [Nonempty α] {s : Set α} (hs : s.Countable) : BddAbove s := by
  apply BddAbove.of_not_isCofinal
  intro h
  have hlarge : ℵ₀ < cof α := aleph0_le_cof.lt_of_ne' hcof
  exact (cof_le h).not_gt (lt_of_le_of_lt (le_aleph0_iff_set_countable.mpr hs) hlarge)

variable [WellFoundedLT α]

private theorem exists_isLUB_strictMono_range (hcof : cof α ≠ ℵ₀)
    {g : ℕ → α} (hg : StrictMono g) :
    ∃ δ, IsLUB (range g) δ ∧ ∀ n, g n < δ := by
  let : Nonempty α := ⟨g 0⟩
  let : OrderBot α := WellFoundedLT.toOrderBot α
  let : ConditionallyCompleteLinearOrderBot α := WellFoundedLT.conditionallyCompleteLinearOrderBot α
  have hb := bddAbove_of_countable_of_cof_ne hcof (countable_range g)
  have hs : IsLUB (range g) (⨆ n, g n) := isLUB_ciSup hb
  exact ⟨_, hs, fun n ↦ (hg (Nat.lt_succ_self n)).trans_le (hs.1 ⟨n + 1, rfl⟩)⟩

/-- The points below which an unbounded set is cofinal form a club. -/
theorem isClub_limit_points (hcof : cof α ≠ ℵ₀) {S : Set α} (hS : ¬ BddAbove S) :
    IsClub {δ | ∀ x < δ, ∃ y ∈ S, x < y ∧ y < δ} where
  dirSupClosed T hT _ _ δ hδ x hx := by
    obtain ⟨b, hb, hxb, hbδ⟩ := hδ.exists_between hx
    obtain ⟨y, hy, hxy, hyb⟩ := hT hb x hxb
    exact ⟨y, hy, hxy, hyb.trans_le hbδ⟩
  isCofinal a := by
    choose f hf using not_bddAbove_iff.mp hS
    let g : ℕ → α := Nat.rec a fun _ b ↦ f b
    have hg : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ (hf (g n)).2
    obtain ⟨δ, hδ, hlt⟩ := exists_isLUB_strictMono_range hcof hg
    refine ⟨δ, ?_, hδ.1 ⟨0, rfl⟩⟩
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hxn, _⟩ := hδ.exists_between hx
    exact ⟨g (n + 1), (hf (g n)).1, hxn.trans (hf (g n)).2, hlt (n + 1)⟩

private theorem exists_club_reflection_set (hcof : cof α ≠ ℵ₀) (S : Set α) :
    ∃ C : Set α, IsClub C ∧ ∀ δ ∈ C, (∀ y ∈ S, δ ≤ y → ¬ BddAbove S) ∧
      (¬ BddAbove S → ∀ x < δ, ∃ y ∈ S, x < y ∧ y < δ) := by
  by_cases hS : BddAbove S
  · obtain ⟨a, ha⟩ := hS
    refine ⟨Ioi a, isClub_Ioi a, fun δ hδ ↦ ⟨?_, ?_⟩⟩
    · intro y hy hδy
      exact (not_lt_of_ge (hδy.trans (ha hy)) hδ).elim
    · exact fun h ↦ (h ⟨a, ha⟩).elim
  · exact ⟨_, isClub_limit_points hcof hS, fun _ hδ ↦ ⟨fun _ _ _ ↦ hS, fun _ ↦ hδ⟩⟩

/-- Closure for countably many predicates over each initial segment. At a
club point, each earlier predicate containing a point at or above that point
is unbounded, and each earlier unbounded predicate is cofinal below it. -/
theorem isClub_reflection [IsRegularCardinalOrder α] (hcof : cof α ≠ ℵ₀)
    {P : α → Type*} [∀ a, Countable (P a)] (D : ∀ a, P a → Set α) :
    ∃ C : Set α, IsClub C ∧ ∀ δ ∈ C, ∀ a < δ, ∀ p : P a,
      (∀ y ∈ D a p, δ ≤ y → ¬ BddAbove (D a p)) ∧
      (¬ BddAbove (D a p) → ∀ x < δ, ∃ y ∈ D a p, x < y ∧ y < δ) := by
  choose F hF hreflection using fun a p ↦ exists_club_reflection_set hcof (D a p)
  have hIntersection (a : α) : IsClub (⋂ p, F a p) :=
    IsClub.iInter_of_countable hcof (hF a)
  exact ⟨_, IsClub.diag hcof hIntersection,
    fun δ hδ a ha p ↦ hreflection a p δ (mem_iInter.mp (hδ a ha) p)⟩

end Dowker
