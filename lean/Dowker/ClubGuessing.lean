module

public import Dowker.LimitClub
public import Mathlib.Topology.Closure
public import Mathlib.Topology.GDelta.Basic

public section

open Set Order

namespace Dowker

/-- At each point, negligible sets form an ideal, which may be improper. -/
structure LocalNegligible (X : Type*) where
  negligible : X → Set X → Prop
  empty_mem : ∀ x, negligible x ∅
  mono : ∀ x {s t}, s ⊆ t → negligible x t → negligible x s
  union_mem : ∀ x {s t}, negligible x s → negligible x t → negligible x (s ∪ t)

/-- Club guessing with intersections controlled by a family of local ideals. -/
structure IdealClubGuessing where
  A : OmegaOne → Set OmegaOne
  N : LocalNegligible OmegaOne
  below : ∀ a, A a ⊆ Iio a
  bounded : ∀ ⦃x y : OmegaOne⦄, y < x → N.negligible x (Iic y)
  smallInter : ∀ ⦃a b : OmegaOne⦄, a < b → N.negligible a (A a ∩ A b)
  guessing : ∀ B : Set OmegaOne, ¬ B.Countable →
    ∃ C : Set OmegaOne, IsClub C ∧ ∀ δ ∈ C, IsSuccLimit δ ∧ ¬ N.negligible δ (A δ ∩ B)

private theorem exists_club_of_eventual_tails
    (P : OmegaOne → Set OmegaOne → Prop)
    (hP : ∀ B : Set OmegaOne, ¬ B.Countable → ∃ a₀, ∀ a, a₀ ≤ a → P a B)
    (B : Set OmegaOne) (hB : ¬ B.Countable) :
    ∃ C : Set OmegaOne, IsClub C ∧ ∀ δ ∈ C, IsSuccLimit δ ∧
      ∀ ε < δ, P δ (B \ Iic ε) := by
  classical
  have htail (ε : OmegaOne) : ¬ (B \ Iic ε).Countable := by
    intro h
    apply hB
    refine (h.union (countable_Iic_omegaOne ε)).mono ?_
    intro b hb
    by_cases hb' : b ∈ Iic ε
    · exact Or.inr hb'
    · exact Or.inl ⟨hb, hb'⟩
  choose h hh using fun ε ↦ hP (B \ Iic ε) (htail ε)
  let C : Set OmegaOne := {δ | ∀ ε < δ, h ε < δ}
  have hC : IsClub C :=
    IsClub.diag cof_omegaOne_ne_aleph0 (fun ε ↦ isClub_Ioi (h ε))
  refine ⟨C ∩ {δ | IsSuccLimit δ}, hC.inter cof_omegaOne_ne_aleph0 isClub_limit_omegaOne, ?_⟩
  intro δ hδ
  exact ⟨hδ.2, fun ε hεδ ↦ hh ε δ (le_of_lt (hδ.1 ε hεδ))⟩

/-- At a limit point, a set is negligible if the column maps some tail of it
to a nowhere dense set. At other points no restriction is imposed. -/
def tailNowhereDenseNegligible {Y : Type*} [TopologicalSpace Y]
    (q : OmegaOne → OmegaOne → Y) : LocalNegligible OmegaOne where
  negligible a E := ¬ IsSuccLimit a ∨ ∃ η < a, IsNowhereDense (q a '' (E \ Iic η))
  empty_mem := by
    intro a
    by_cases h : IsSuccLimit a
    · exact Or.inr ⟨⊥, h.bot_lt, by simp⟩
    · exact Or.inl h
  mono := by
    intro a E F hEF h
    rcases h with h | ⟨η, hη, hnd⟩
    · exact Or.inl h
    · exact Or.inr ⟨η, hη, hnd.mono (image_mono (sdiff_subset_sdiff_left hEF))⟩
  union_mem := by
    intro a E F hE hF
    rcases hE with h | ⟨η, hη, hE⟩
    · exact Or.inl h
    rcases hF with h | ⟨θ, hθ, hF⟩
    · exact Or.inl h
    refine Or.inr ⟨max η θ, max_lt hη hθ, (hE.union hF).mono ?_⟩
    rintro _ ⟨z, ⟨hz, hbound⟩, rfl⟩
    rcases hz with hz | hz
    · exact Or.inl ⟨z, ⟨hz, fun h ↦
        hbound (mem_Iic.mpr ((mem_Iic.mp h).trans (le_max_left _ _)))⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨hz, fun h ↦
        hbound (mem_Iic.mpr ((mem_Iic.mp h).trans (le_max_right _ _)))⟩, rfl⟩

/-- Dense images of every tail give positive guesses modulo the local
nowhere-density ideals. -/
theorem idealClubGuessing_of_eventually_dense {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (A : OmegaOne → Set OmegaOne) (q : OmegaOne → OmegaOne → Y)
    (hbelow : ∀ a, A a ⊆ Iio a)
    (hsmall : ∀ ⦃a b : OmegaOne⦄, IsSuccLimit a → a < b →
      ∃ η < a, IsNowhereDense (q a '' ((A a ∩ A b) \ Iic η)))
    (hdense : ∀ B : Set OmegaOne, ¬ B.Countable →
      ∃ a₀, ∀ a, a₀ ≤ a → Dense (q a '' (A a ∩ B))) : Nonempty IdealClubGuessing := by
  classical
  refine ⟨⟨A, tailNowhereDenseNegligible q, hbelow, ?_, ?_, ?_⟩⟩
  · intro a η hη
    exact Or.inr ⟨η, hη, by simp⟩
  · intro a b hab
    by_cases ha : IsSuccLimit a
    · exact Or.inr (hsmall ha hab)
    · exact Or.inl ha
  · intro B hB
    obtain ⟨C, hC, ht⟩ :=
      exists_club_of_eventual_tails (fun a B ↦ Dense (q a '' (A a ∩ B))) hdense B hB
    refine ⟨C, hC, fun δ hδ ↦ ⟨(ht δ hδ).1, ?_⟩⟩
    rintro (h | ⟨η, hη, hnd⟩)
    · exact h (ht δ hδ).1
    have hd : Dense (q δ '' ((A δ ∩ B) \ Iic η)) := by
      simpa only [inter_sdiff_assoc] using (ht δ hδ).2 η hη
    rw [IsNowhereDense, hd.closure_eq, interior_univ] at hnd
    exact univ_nonempty.ne_empty hnd

end Dowker
