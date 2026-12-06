module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Finite.Lattice
public import Dowker.OscillationReflection

public section

/-!
# Extending a coherent column profile

The singleton case of Moore's Claim 4.5 uses cofinality of the sets of
ordinals at which a prescribed column profile can be extended. We express
the required reflection directly in terms of club sets.
-/

open Set

namespace Dowker

variable {α : Type*} [LinearOrder α]

/-- A column above `δ` can be changed while preserving any prescribed initial
segment below `δ` and becoming large on a finite set above `δ`. -/
@[expose] def ProfileExtension (e : α → α → ℕ) (A : Set α) (δ : α) : Prop :=
  ∀ ⦃a η⦄, a ∈ A → δ ≤ a → η < δ → ∀ (ε : α) (n : ℕ) (F : Finset α),
    (∀ ξ ∈ F, δ ≤ ξ) → ∃ a' ∈ A, ε < a' ∧ (∀ ξ < η, e a' ξ = e a ξ) ∧
      (∀ ξ ∈ F, ξ < a' ∧ n < e a' ξ)

private abbrev ColumnProfile (e : α → α → ℕ) (ρ : α) :=
  {f : Set.Iio ρ → ℕ // ∃ b, ρ ≤ b ∧ f = fun x : Set.Iio ρ ↦ e b x}

private def profileLevels (e : α → α → ℕ) (A : Set α) (ρ : α)
    (p : ColumnProfile e ρ × ℕ) : Set α :=
  {δ | ∃ a ∈ A, δ ≤ a ∧ (∀ ξ : Set.Iio ρ, e a ξ = p.1.1 ξ) ∧
    (∀ ξ, ρ < ξ → ξ < δ → p.2 < e a ξ)}

private theorem profileExtension_of_reflection {e : α → α → ℕ} {A : Set α} {δ : α}
    (hfin : ∀ b n, {a | a < b ∧ e b a ≤ n}.Finite)
    (hreflect : ∀ ρ < δ, ∀ p : ColumnProfile e ρ × ℕ,
      δ ∈ profileLevels e A ρ p → ¬ BddAbove (profileLevels e A ρ p)) :
    ProfileExtension e A δ := by
  classical
  intro a η ha hδa hη ε n F hF
  have : Nonempty α := ⟨ε⟩
  let s : Set α := {ξ | ξ < δ ∧ e a ξ ≤ n} ∪ {η}
  have hsmall : {ξ : α | ξ < δ ∧ e a ξ ≤ n}.Finite := (hfin a n).subset (by
    rintro ξ ⟨hξ, he⟩
    exact ⟨hξ.trans_le hδa, he⟩)
  have hs : s.Finite := hsmall.union (finite_singleton η)
  obtain ⟨ρ, hρ, hmax⟩ := hs.exists_maximal ⟨η, Or.inr rfl⟩
  have hρδ : ρ < δ := by
    rcases hρ with hρ | rfl
    · exact hρ.1
    · exact hη
  have hprotected : ∀ ξ ∈ s, ξ ≤ ρ := fun ξ hξ ↦
    le_of_not_gt fun hlt ↦ hlt.not_ge (hmax hξ hlt.le)
  let p : ColumnProfile e ρ × ℕ := ⟨⟨fun ξ ↦ e a ξ, ⟨a, hρδ.le.trans hδa, rfl⟩⟩, n⟩
  have hδ : δ ∈ profileLevels e A ρ p := by
    refine ⟨a, ha, hδa, fun _ ↦ rfl, fun ξ hρξ hξδ ↦ ?_⟩
    exact lt_of_not_ge (fun h ↦ hρξ.not_ge (hprotected ξ (Or.inl ⟨hξδ, h⟩)))
  obtain ⟨b, hb⟩ := F.finite_toSet.bddAbove
  obtain ⟨δ', hδ', hδ'gt⟩ := not_bddAbove_iff.mp (hreflect ρ hρδ p hδ) (max ε b)
  obtain ⟨a', ha', hδ'a', heq, hlarge⟩ := hδ'
  refine ⟨a', ha', (le_max_left _ _).trans_lt (hδ'gt.trans_le hδ'a'), ?_, ?_⟩
  · intro ξ hξη
    exact heq ⟨ξ, hξη.trans_le (hprotected η (Or.inr rfl))⟩
  · intro ξ hξ
    have hξδ' : ξ < δ' := (hb hξ).trans_lt ((le_max_right _ _).trans_lt hδ'gt)
    exact ⟨hξδ'.trans_le hδ'a', hlarge ξ (hρδ.trans_le (hF ξ hξ)) hξδ'⟩

/-- There exists a club of ordinals at which column profiles can be extended. -/
theorem exists_isClub_profileExtension [WellFoundedLT α] [NoMaxOrder α]
    [IsRegularCardinalOrder α] (hcof : Order.cof α ≠ Cardinal.aleph0)
    (e : α → α → ℕ) (A : Set α)
    (hfin : ∀ b n, {a | a < b ∧ e b a ≤ n}.Finite)
    (hcount : ∀ a, {f : Set.Iio a → ℕ | ∃ b, a ≤ b ∧
      f = fun x : Set.Iio a ↦ e b x}.Countable) :
    ∃ C : Set α, IsClub C ∧ ∀ δ ∈ C, ProfileExtension e A δ := by
  have hcountable (a : α) : Countable (ColumnProfile e a × ℕ) := by
    have : Countable (ColumnProfile e a) := (hcount a).to_subtype
    infer_instance
  obtain ⟨C, hC, hreflect⟩ := isClub_reflection hcof (profileLevels e A)
  exact ⟨C, hC, fun δ hδ ↦ profileExtension_of_reflection hfin
    (fun ρ hρ p hp ↦ (hreflect δ hδ ρ hρ p).1 δ hp le_rfl)⟩

end Dowker
