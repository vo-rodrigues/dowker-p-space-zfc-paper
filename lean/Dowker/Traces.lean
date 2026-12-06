module

public import Dowker.CSequence
public import Dowker.RunningMax
public import Mathlib.Data.Finset.Lattice.Fold

public section

/-!
# Minimal walks on the first uncountable ordinal

A walk from `β` down to `α` repeatedly takes the least ladder point at or
above `α`. Its upper trace records the visited points, excluding `α`.
-/

open Set
open scoped Ordinal

namespace Dowker.CSequence

variable (C : CSequence)

/-- The part of the ladder at `β` strictly below `α`, for `α < β`. -/
noncomputable def cut (α β : Ordinal.{0}) : Finset Ordinal.{0} := by
  classical
  exact if h : α < β then (C.finite_below h).toFinset else ∅

theorem mem_cut {α β η : Ordinal.{0}} (h : α < β) :
    η ∈ C.cut α β ↔ η ∈ C.ladder β ∧ η < α := by
  classical
  simp [cut, h]

/-- The next step towards `α` from `β`, whenever `α < β < ω₁`. -/
noncomputable def step (α β : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : α < β ∧ β < ω₁ then
    wellFounded_lt.min (C.ladder β ∩ Ici α) (C.cofinal h.1 h.2)
  else α

theorem step_mem {α β : Ordinal.{0}} (h : α < β) (hb : β < ω₁) :
    C.step α β ∈ C.ladder β ∩ Ici α := by
  classical
  have h' : α < β ∧ β < ω₁ := ⟨h, hb⟩
  rw [step, dite_eq_left h']
  exact wellFounded_lt.min_mem _ _

theorem step_le {α β η : Ordinal.{0}} (h : α < β) (hb : β < ω₁)
    (he : η ∈ C.ladder β) (hae : α ≤ η) : C.step α β ≤ η := by
  classical
  rw [step, dite_eq_left ⟨h, hb⟩]
  have he' : η ∈ C.ladder β ∩ Ici α := ⟨he, hae⟩
  exact le_of_not_gt (wellFounded_lt.not_lt_min _ he')

theorem step_lt {α β : Ordinal.{0}} (h : α < β) (hb : β < ω₁) :
    C.step α β < β := C.lt_ladder β (C.step_mem h hb).1

/-- The upper trace of a minimal walk, in decreasing order. -/
noncomputable def walk (α β : Ordinal.{0}) : List Ordinal.{0} := by
  classical
  exact if h : α < β ∧ β < ω₁ then β :: walk α (C.step α β) else []
termination_by β
decreasing_by exact C.step_lt h.1 h.2

@[simp] theorem walk_self (α : Ordinal.{0}) : C.walk α α = [] := by
  rw [walk]
  simp

theorem walk_cons {α β : Ordinal.{0}} (h : α < β) (hb : β < ω₁) :
    C.walk α β = β :: C.walk α (C.step α β) := by
  rw [walk]
  exact dite_eq_left ⟨h, hb⟩

theorem walk_mem {α β η : Ordinal.{0}} (h : η ∈ C.walk α β) : α < η ∧ η ≤ β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases hb : α < β ∧ β < ω₁
    · rw [C.walk_cons hb.1 hb.2, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨hb.1, le_rfl⟩
      · have hstep := C.step_lt hb.1 hb.2
        obtain ⟨ha, hle⟩ := ih _ hstep h
        exact ⟨ha, hle.trans hstep.le⟩
    · rw [walk, dite_eq_right hb] at h
      exact (List.not_mem_nil h).elim

/-- The largest local bound seen at one step, with default value zero. -/
noncomputable def cutMax (α β : Ordinal.{0}) : Ordinal.{0} := (C.cut α β).sup id

theorem le_cutMax {α β η : Ordinal.{0}} (h : α < β) (he : η ∈ C.ladder β)
    (ha : η < α) : η ≤ C.cutMax α β :=
  Finset.le_sup (f := id) (C.mem_cut h |>.mpr ⟨he, ha⟩)

theorem cutMax_lt {α β : Ordinal.{0}} (h₀ : 0 < α) : C.cutMax α β < α := by
  apply (Finset.sup_lt_iff h₀).2
  intro η he
  by_cases h : α < β
  · exact (C.mem_cut h |>.mp he).2
  · simp [cut, h] at he

theorem cutMax_le {α β : Ordinal.{0}} : C.cutMax α β ≤ α := by
  rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{0}) ≤ α) with rfl | h
  · apply Finset.sup_le
    intro η he
    by_cases h : 0 < β
    · exact ((C.mem_cut h).mp he).2.le
    · simp [cut, h] at he
  · exact (C.cutMax_lt h).le

/-- A cut does not change when the smaller target remains above all of the cut points. -/
theorem cut_eq_of_cutMax_lt {α δ β : Ordinal.{0}} (had : α ≤ δ) (hdb : δ < β)
    (hmax : C.cutMax δ β < α) : C.cut α β = C.cut δ β := by
  ext x
  rw [C.mem_cut (had.trans_lt hdb), C.mem_cut hdb]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h.trans_le had⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, (C.le_cutMax hdb hx h).trans_lt hmax⟩⟩

theorem step_eq_of_cutMax_lt {α δ β : Ordinal.{0}} (had : α ≤ δ) (hdb : δ < β)
    (hb : β < ω₁) (hmax : C.cutMax δ β < α) : C.step α β = C.step δ β := by
  have hab := had.trans_lt hdb
  obtain ⟨h₁, h₂⟩ := C.step_mem hab hb
  obtain ⟨h₃, h₄⟩ := C.step_mem hdb hb
  apply le_antisymm (C.step_le hab hb h₃ (had.trans h₄))
  apply C.step_le hdb hb h₁
  exact le_of_not_gt fun h ↦ not_lt_of_ge h₂ ((C.le_cutMax hdb h₁ h).trans_lt hmax)

/-- A walk through `δ` is the concatenation of the two shorter walks. -/
theorem walk_append {α δ β : Ordinal.{0}} (had : α ≤ δ) (hdb : δ ≤ β)
    (hb : β < ω₁) (hcuts : ∀ η ∈ C.walk δ β, C.cutMax δ η < α) :
    C.walk α β = C.walk δ β ++ C.walk α δ := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le hdb with rfl | hdb
    · simp
    · have hstep := C.step_lt hdb hb
      rw [C.walk_cons hdb hb] at hcuts ⊢
      rw [C.walk_cons (had.trans_lt hdb) hb, C.step_eq_of_cutMax_lt had hdb hb
        (hcuts β (by simp)), List.cons_append]
      exact congrArg (List.cons β) (ih _ hstep (C.step_mem hdb hb).2 (hstep.trans hb)
        (fun η hη ↦ hcuts η (List.mem_cons_of_mem β hη)))

/-- Bounds on the first part of a walk stay below a sufficiently late target. -/
theorem exists_cutMax_bound {δ β : Ordinal.{0}} (hd : 0 < δ) :
    ∃ ξ < δ, ∀ η ∈ C.walk δ β, C.cutMax δ η ≤ ξ := by
  classical
  let t := (C.walk δ β).toFinset
  use t.sup (C.cutMax δ)
  exact ⟨(Finset.sup_lt_iff hd).2 (fun _ _ ↦ C.cutMax_lt hd),
    fun η hη ↦ Finset.le_sup (List.mem_toFinset.mpr hη)⟩

theorem walk_eventually_append {δ β : Ordinal.{0}} (hd : Order.IsSuccLimit δ)
    (hdb : δ ≤ β) (hb : β < ω₁) :
    ∃ ξ < δ, ∀ ⦃α⦄, ξ < α → α < δ → C.walk α β = C.walk δ β ++ C.walk α δ := by
  obtain ⟨ξ, hξ, hbound⟩ := C.exists_cutMax_bound hd.bot_lt
  refine ⟨ξ, hξ, ?_⟩
  intro α hξa ha
  exact C.walk_append ha.le hdb hb (fun η hη ↦ (hbound η hη).trans_lt hξa)

/-- Moore's lower trace is the set of successive running maxima of the
local bounds along the walk. The trace to zero is taken to be empty. -/
noncomputable def lower (α β : Ordinal.{0}) : Finset Ordinal.{0} := by
  classical
  exact if α = 0 then ∅ else runningMax ((C.walk α β).map (C.cutMax α))

theorem lower_lt {α β x : Ordinal.{0}} (hx : x ∈ C.lower α β) : x < α := by
  classical
  by_cases h : α = 0
  · simp [lower, h] at hx
  · rw [lower, ite_eq_right h] at hx
    obtain ⟨η, -, rfl⟩ := List.mem_map.mp (mem_of_mem_runningMax hx)
    exact C.cutMax_lt (bot_lt_iff_ne_bot.mpr h)

@[simp] theorem lower_self (α : Ordinal.{0}) : C.lower α α = ∅ := by
  classical
  by_cases h : α = 0 <;> simp [lower, h]

theorem cutMax_mem_lower {α β : Ordinal.{0}} (h₀ : 0 < α) (h : α < β)
    (hb : β < ω₁) : C.cutMax α β ∈ C.lower α β := by
  classical
  rw [lower, ite_eq_right h₀.ne', C.walk_cons h hb, List.map_cons]
  exact mem_runningMax_cons _ _

theorem lower_nonempty {α β : Ordinal.{0}} (h₀ : 0 < α) (h : α < β)
    (hb : β < ω₁) : (C.lower α β).Nonempty :=
  ⟨_, C.cutMax_mem_lower h₀ h hb⟩

theorem cutMax_le_of_mem_lower {α β x : Ordinal.{0}} (h : α < β)
    (hb : β < ω₁) (hx : x ∈ C.lower α β) : C.cutMax α β ≤ x := by
  classical
  have h₀ : 0 < α := (bot_le : (0 : Ordinal.{0}) ≤ x).trans_lt (C.lower_lt hx)
  rw [lower, ite_eq_right h₀.ne', C.walk_cons h hb, List.map_cons] at hx
  exact head_le_of_mem_runningMax hx

/-- Strictly separated lower traces concatenate along a walk. -/
theorem lower_concat {α δ β : Ordinal.{0}} (h₀ : 0 < α) (had : α < δ)
    (hdb : δ < β) (hb : β < ω₁)
    (hsep : ∀ x ∈ C.lower δ β, ∀ y ∈ C.lower α δ, x < y) :
    C.lower α β = C.lower δ β ∪ C.lower α δ := by
  classical
  have hd₀ := h₀.trans had
  have hδ := hdb.trans hb
  have hcuts : ∀ η ∈ C.walk δ β, C.cutMax δ η < α := by
    intro η hη
    have hm : C.cutMax δ η ∈ (C.walk δ β).map (C.cutMax δ) := List.mem_map.mpr ⟨η, hη, rfl⟩
    obtain ⟨x, hx, hle⟩ := exists_ge_of_mem_runningMax hm
    have hx' : x ∈ C.lower δ β := by simpa [lower, hd₀.ne'] using hx
    exact hle.trans_lt ((hsep x hx' _ (C.cutMax_mem_lower h₀ had hδ)).trans_le C.cutMax_le)
  have hmap : (C.walk δ β).map (C.cutMax α) = (C.walk δ β).map (C.cutMax δ) := by
    apply List.map_congr_left
    intro η hη
    have hη' := (C.walk_mem hη).1
    rw [cutMax, cutMax, C.cut_eq_of_cutMax_lt had.le hη' (hcuts η hη)]
  rw [lower, ite_eq_right h₀.ne', C.walk_append had.le hdb.le hb hcuts, List.map_append, hmap]
  simp only [lower, ite_eq_right hd₀.ne', ite_eq_right h₀.ne'] at hsep ⊢
  rw [C.walk_cons had hδ, List.map_cons] at hsep ⊢
  apply runningMax_append_cons
  intro x hx
  obtain ⟨z, hz, hle⟩ := exists_ge_of_mem_runningMax hx
  exact hle.trans_lt (hsep z hz _ (mem_runningMax_cons _ _))

/-- The lower trace towards a limit ordinal eventually lies above each
fixed ordinal below that limit. -/
theorem lower_tail {δ : Ordinal.{0}} (hd : Order.IsSuccLimit δ)
    (hδ : δ < ω₁) {η : Ordinal.{0}} (hη : η < δ) :
    ∃ γ < δ, ∀ ⦃x⦄, γ < x → x < δ → ∀ z ∈ C.lower x δ, η < z := by
  obtain ⟨γ, hγ, hγle⟩ := C.cofinal (hd.succ_lt hη) hδ
  refine ⟨γ, C.lt_ladder δ hγ, ?_⟩
  intro x hγx hxd z hz
  have hηγ : η < γ := (Order.lt_succ η).trans_le hγle
  exact hηγ.trans_le ((C.le_cutMax hxd hγ hγx).trans (C.cutMax_le_of_mem_lower hxd hδ hz))

/-- For targets sufficiently close to a limit from below, the lower trace
splits into two strictly ordered parts at the limit. -/
theorem lower_eventually_concat {δ β : Ordinal.{0}} (hd : Order.IsSuccLimit δ)
    (hdb : δ < β) (hb : β < ω₁) :
    ∃ γ < δ, ∀ ⦃x⦄, γ < x → x < δ →
      C.lower x β = C.lower δ β ∪ C.lower x δ ∧
      (∀ u ∈ C.lower δ β, ∀ v ∈ C.lower x δ, u < v) := by
  classical
  let η := (C.lower δ β).sup id
  have hη : η < δ := (Finset.sup_lt_iff hd.bot_lt).2 (fun _ hu ↦ C.lower_lt hu)
  obtain ⟨γ, hγ, htail⟩ := C.lower_tail hd (hdb.trans hb) hη
  refine ⟨γ, hγ, ?_⟩
  intro x hγx hxd
  have hsep : ∀ u ∈ C.lower δ β, ∀ v ∈ C.lower x δ, u < v := by
    intro u hu v hv
    exact (Finset.le_sup (f := id) hu).trans_lt (htail hγx hxd v hv)
  exact ⟨C.lower_concat ((bot_le : (0 : Ordinal.{0}) ≤ γ).trans_lt hγx) hxd hdb hb hsep, hsep⟩

end Dowker.CSequence
