module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.BoundedOrder.Basic

public section

/-!
# Running maxima of a finite walk

The lower trace records the running maximum of the ladder cutoffs met
along the upper walk. Repetitions do not affect the trace.
-/

namespace Dowker

variable {α : Type*} [LinearOrder α]

private def runningMaxFrom (a : α) : List α → Finset α
  | [] => ∅
  | x :: l => insert (max a x) (runningMaxFrom (max a x) l)

/-- The set of maxima of the nonempty prefixes of a list. -/
def runningMax [OrderBot α] (l : List α) : Finset α :=
  runningMaxFrom ⊥ l

@[simp]
theorem runningMax_nil [OrderBot α] : runningMax ([] : List α) = ∅ := by
  rw [runningMax, runningMaxFrom]

private theorem runningMax_cons [OrderBot α] (x : α) (l : List α) :
    runningMax (x :: l) = insert x (runningMaxFrom x l) := by
  simp [runningMax, runningMaxFrom]

theorem mem_runningMax_cons [OrderBot α] (x : α) (l : List α) :
    x ∈ runningMax (x :: l) := by
  rw [runningMax_cons]
  exact Finset.mem_insert_self _ _

private theorem eq_or_mem_of_mem_runningMaxFrom {a v : α} {l : List α}
    (h : v ∈ runningMaxFrom a l) : v = a ∨ v ∈ l := by
  induction l generalizing a with
  | nil => simp [runningMaxFrom] at h
  | cons x l ih =>
      have aux (hv : v = max a x) : v = a ∨ v ∈ x :: l := by
        rcases le_total a x with hax | hxa
        · exact Or.inr (List.mem_cons.mpr (Or.inl (hv.trans (max_eq_right hax))))
        · exact Or.inl (hv.trans (max_eq_left hxa))
      rw [runningMaxFrom, Finset.mem_insert] at h
      rcases h with hv | hv
      · exact aux hv
      · rcases ih hv with heq | hmem
        · exact aux heq
        · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem mem_of_mem_runningMax [OrderBot α] {x : α} {l : List α}
    (h : x ∈ runningMax l) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons y l =>
      rw [runningMax_cons, Finset.mem_insert] at h
      rcases h with rfl | hy
      · exact List.mem_cons_self
      · rcases eq_or_mem_of_mem_runningMaxFrom hy with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hmem

private theorem exists_mem_runningMaxFrom_ge {a x : α} {l : List α}
    (h : x ∈ l) : ∃ y ∈ runningMaxFrom a l, x ≤ y := by
  induction l generalizing a with
  | nil => simp at h
  | cons z l ih =>
      rw [List.mem_cons] at h
      rw [runningMaxFrom]
      rcases h with rfl | hl
      · exact ⟨max a x, Finset.mem_insert_self _ _, le_max_right _ _⟩
      · obtain ⟨y, hy, hxy⟩ := ih (a := max a z) hl
        exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩

theorem exists_ge_of_mem_runningMax [OrderBot α] {x : α} {l : List α}
    (h : x ∈ l) : ∃ y ∈ runningMax l, x ≤ y :=
  exists_mem_runningMaxFrom_ge h

private theorem le_of_mem_runningMaxFrom {a y : α} {l : List α}
    (h : y ∈ runningMaxFrom a l) : a ≤ y := by
  induction l generalizing a with
  | nil => simp [runningMaxFrom] at h
  | cons z l ih =>
      rw [runningMaxFrom, Finset.mem_insert] at h
      rcases h with rfl | hmem
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (ih hmem)

theorem head_le_of_mem_runningMax [OrderBot α] {x y : α} {l : List α}
    (h : y ∈ runningMax (x :: l)) : x ≤ y := by
  rw [runningMax_cons, Finset.mem_insert] at h
  rcases h with rfl | hy
  · exact le_rfl
  · exact le_of_mem_runningMaxFrom hy

private theorem runningMaxFrom_append_cons [OrderBot α] (a y : α) (l m : List α)
    (ha : a ≤ y) (h : ∀ x ∈ l, x ≤ y) :
    runningMaxFrom a (l ++ y :: m) = runningMaxFrom a l ∪ runningMax (y :: m) := by
  induction l generalizing a with
  | nil =>
      rw [List.nil_append, runningMaxFrom, runningMaxFrom, Finset.empty_union,
        runningMax_cons, max_eq_right ha]
  | cons x l ih =>
      simp only [List.cons_append, runningMaxFrom]
      rw [ih (max a x)
        (max_le ha (h x List.mem_cons_self))
        (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)), Finset.insert_union]

/-- A later block whose first entry dominates the earlier entries starts a new
sequence of running maxima. -/
theorem runningMax_append_cons [OrderBot α] (l : List α) (y : α) (m : List α)
    (h : ∀ x ∈ l, x < y) :
    runningMax (l ++ y :: m) = runningMax l ∪ runningMax (y :: m) :=
  runningMaxFrom_append_cons ⊥ y l m bot_le (fun x hx ↦ (h x hx).le)

end Dowker
