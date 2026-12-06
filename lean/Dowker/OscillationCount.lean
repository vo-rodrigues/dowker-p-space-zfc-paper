module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

public section

/-!
# Oscillation counts on finite ordered sets

An oscillation is a change from `f ≤ g` to `g < f` between
consecutive elements of the ordered set.
-/

namespace Dowker

variable {X : Type*}

private def oscillationStep (f g : X → ℕ) (a b : X) : ℕ :=
  if f a ≤ g a ∧ g b < f b then 1 else 0

private def oscCountList (f g : X → ℕ) : List X → ℕ
  | a :: b :: l => oscCountList f g (b :: l) + oscillationStep f g a b
  | _ => 0

private theorem oscCountList_congr {f g f' g' : X → ℕ} (l : List X)
    (hf : ∀ a ∈ l, f a = f' a) (hg : ∀ a ∈ l, g a = g' a) :
    oscCountList f g l = oscCountList f' g' l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [oscCountList, oscCountList, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
      simp [oscillationStep, hf a (by simp), hf b (by simp),
        hg a (by simp), hg b (by simp)]

private theorem oscCountList_eq_zero {f g : X → ℕ} (l : List X)
    (h : ∀ a ∈ l, ∀ b ∈ l, ¬ (f a ≤ g a ∧ g b < f b)) :
    oscCountList f g l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [oscCountList, ih (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
      simp [oscillationStep, h a (by simp) b (by simp)]

private theorem oscCountList_le (f g : X → ℕ) (l : List X) :
    oscCountList f g l ≤ l.length - 1 := by
  induction l with
  | nil => simp [oscCountList]
  | cons a l ih =>
    cases l with
    | nil => simp [oscCountList]
    | cons b l =>
      rw [oscCountList]
      have h : oscillationStep f g a b ≤ 1 := by
        unfold oscillationStep
        split <;> simp
      simp only [List.length_cons] at ih ⊢
      omega

private theorem oscCountList_append (f g : X → ℕ) (s t : List X)
    (hs : s ≠ []) (ht : t ≠ []) :
    oscCountList f g (s ++ t) =
      oscCountList f g s + oscCountList f g t +
        oscillationStep f g (s.getLast hs) (t.head ht) := by
  induction s with
  | nil => exact (hs rfl).elim
  | cons a s ih =>
    cases s with
    | nil =>
      cases t with
      | nil => exact (ht rfl).elim
      | cons b t => simp [oscCountList]
    | cons b s =>
      have ih' := ih (List.cons_ne_nil b s)
      change oscCountList f g ((b :: s) ++ t) + oscillationStep f g a b =
        oscCountList f g (b :: s) + oscillationStep f g a b + oscCountList f g t +
          oscillationStep f g ((a :: b :: s).getLast hs) (t.head ht)
      rw [ih', List.getLast_cons (List.cons_ne_nil b s)]
      ac_rfl

variable [LinearOrder X]

/-- Count the oscillations between `f` and `g` along `s` in increasing order. -/
def oscCount (f g : X → ℕ) (s : Finset X) : ℕ := oscCountList f g s.sort

@[simp] theorem oscCount_empty (f g : X → ℕ) : oscCount f g ∅ = 0 := by
  simp [oscCount, oscCountList]

theorem oscCount_congr {f g f' g' : X → ℕ} {s : Finset X}
    (hf : Set.EqOn f f' ↑s) (hg : Set.EqOn g g' ↑s) :
    oscCount f g s = oscCount f' g' s := by
  exact oscCountList_congr s.sort (fun a ha => hf ((Finset.mem_sort _).mp ha))
    (fun a ha => hg ((Finset.mem_sort _).mp ha))

theorem oscCount_eq_zero_of_le {f g : X → ℕ} {s : Finset X}
    (h : ∀ a ∈ s, f a ≤ g a) : oscCount f g s = 0 := by
  apply oscCountList_eq_zero
  intro a _ b hb hab
  exact (Nat.not_lt_of_ge (h b ((Finset.mem_sort _).mp hb))) hab.2

theorem oscCount_eq_zero_of_gt {f g : X → ℕ} {s : Finset X}
    (h : ∀ a ∈ s, g a < f a) : oscCount f g s = 0 := by
  apply oscCountList_eq_zero
  intro a ha b _ hab
  exact (Nat.not_le_of_gt (h a ((Finset.mem_sort _).mp ha))) hab.1

theorem oscCount_le_card_sub_one (f g : X → ℕ) (s : Finset X) :
    oscCount f g s ≤ s.card - 1 := by
  calc
    oscCount f g s ≤ (s.sort (· ≤ ·)).length - 1 :=
      oscCountList_le f g (s.sort (· ≤ ·))
    _ = s.card - 1 := congrArg (· - 1) (Finset.length_sort (s := s) (· ≤ ·))

theorem oscCount_le_card (f g : X → ℕ) (s : Finset X) : oscCount f g s ≤ s.card :=
  (oscCount_le_card_sub_one f g s).trans (Nat.sub_le _ _)

private theorem sort_union_of_lt {s t : Finset X}
    (h : ∀ a ∈ s, ∀ b ∈ t, a < b) : (s ∪ t).sort = s.sort ++ t.sort := by
  have hsort : (s.sort ++ t.sort).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    exact ⟨(s.sortedLT_sort).pairwise, (t.sortedLT_sort).pairwise,
      fun a ha b hb => h a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)⟩
  have heq : (s.sort ++ t.sort).toFinset = s ∪ t := by
    ext a
    simp
  rw [← heq]
  exact (List.toFinset_sort (· ≤ ·) hsort.nodup).mpr hsort.sortedLE.pairwise

/-- Two ordered blocks contribute their internal oscillations and at most
one more between the last point of the first block and the first point of the next. -/
theorem oscCount_union_of_lt {s t : Finset X} (f g : X → ℕ)
    (hs : s.Nonempty) (ht : t.Nonempty) (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    oscCount f g (s ∪ t) = oscCount f g s + oscCount f g t +
      (if f (s.max' hs) ≤ g (s.max' hs) ∧ g (t.min' ht) < f (t.min' ht) then 1 else 0) := by
  have hs' : s.sort ≠ [] := by
    obtain ⟨a, ha⟩ := hs
    exact List.ne_nil_of_mem ((Finset.mem_sort _).mpr ha)
  have ht' : t.sort ≠ [] := by
    obtain ⟨a, ha⟩ := ht
    exact List.ne_nil_of_mem ((Finset.mem_sort _).mpr ha)
  simp only [oscCount, sort_union_of_lt h, oscCountList_append f g _ _ hs' ht',
    oscillationStep, List.getLast_eq_getElem, Finset.sorted_last_eq_max',
    List.head_eq_getElem_zero, Finset.sorted_zero_eq_min']

theorem oscCount_union_bounds_of_lt {s t : Finset X} (f g : X → ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    oscCount f g t ≤ oscCount f g (s ∪ t) ∧
      oscCount f g (s ∪ t) ≤ oscCount f g t + s.card := by
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · rw [oscCount_union_of_lt f g hs ht h]
      have hcount := oscCount_le_card_sub_one f g s
      have hcard := Finset.card_pos.mpr hs
      split <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht, oscCount_le_card]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end Dowker
