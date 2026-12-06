module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

/-!
# Minimal walks

The construction in Section 5 uses a cofinal ladder below each ordinal, with bounded
initial segments at the ordinals of cofinality `ℵ₁`. This condition suffices to factor
walks through these ordinals.
-/

open Set

namespace Dowker.Walks

/-- The ladder data needed for minimal walks. At each special point below a ladder's
index, that ladder has bounded intersection with the ordinals below the point. -/
structure CSequence {I : Type*} [LinearOrder I] (special : I → Prop) where
  ladder : I → Set I
  below : ∀ β, ladder β ⊆ Iio β
  cofinal : ∀ ⦃α β⦄, α < β → ∃ ξ ∈ ladder β, α ≤ ξ
  gap : ∀ ⦃δ β⦄, special δ → δ < β →
    ∃ γ < δ, ∀ ξ ∈ ladder β, ξ < δ → ξ ≤ γ
  hasBelow : ∀ ⦃δ⦄, special δ → ∃ γ, γ < δ

namespace CSequence

variable {I : Type*} [LinearOrder I] {special : I → Prop}
variable (c : CSequence special)
variable {α β δ ξ γ : I}

theorem tail_nonempty (h : α < β) : (c.ladder β ∩ Ici α).Nonempty :=
  c.cofinal h

variable [WellFoundedLT I]

/-- The first step from `β` towards `α` is the least ladder element at least `α`. -/
noncomputable def next (h : α < β) : I :=
  WellFoundedLT.min (c.ladder β ∩ Ici α) (c.tail_nonempty h)

theorem next_mem (h : α < β) : c.next h ∈ c.ladder β ∩ Ici α :=
  wellFounded_lt.min_mem _ (c.tail_nonempty h)

theorem le_next (h : α < β) : α ≤ c.next h :=
  (c.next_mem h).2

theorem next_lt (h : α < β) : c.next h < β :=
  c.below β (c.next_mem h).1

theorem next_le (h : α < β) (hξ : ξ ∈ c.ladder β) (hαξ : α ≤ ξ) : c.next h ≤ ξ :=
  WellFoundedLT.min_le (show ξ ∈ c.ladder β ∩ Ici α from ⟨hξ, hαξ⟩)

/-- Length of the minimal walk from `β` down to `α`. The function is extended
by zero to the unused case `β < α`. -/
noncomputable def length (α : I) : I → ℕ :=
  wellFounded_lt.fix fun β recurse ↦
    if h : α < β then recurse (c.next h) (c.next_lt h) + 1 else 0

@[simp]
theorem length_self (α : I) : c.length α α = 0 := by
  rw [length, WellFounded.fix_eq, dite_eq_right (lt_irrefl α)]

theorem length_eq_next (h : α < β) : c.length α β = c.length α (c.next h) + 1 := by
  unfold length
  rw [WellFounded.fix_eq, dite_eq_left h]

theorem length_pos (h : α < β) : 0 < c.length α β := by
  rw [c.length_eq_next h]
  exact Nat.zero_lt_succ _

private theorem next_eq_of_gap (hδβ : δ < β) (hξδ : ξ ≤ δ)
    (hgap : ∀ η ∈ c.ladder β, η < δ → η ≤ γ) (hγξ : γ < ξ) :
    c.next (hξδ.trans_lt hδβ) = c.next hδβ := by
  have hξβ := hξδ.trans_lt hδβ
  apply le_antisymm
  · exact c.next_le hξβ (c.next_mem hδβ).1 (hξδ.trans (c.le_next hδβ))
  · have hδ : δ ≤ c.next hξβ := by
      apply le_of_not_gt
      intro h
      exact (hγξ.trans_le (c.le_next hξβ)).not_ge (hgap _ (c.next_mem hξβ).1 h)
    exact c.next_le hδβ (c.next_mem hξβ).1 hδ

/-- Walk factorization near a special ordinal (Proposition 5.3 in the manuscript). -/
theorem length_factor (hδ : special δ) (hδβ : δ ≤ β) :
    ∃ γ < δ, ∀ ξ, γ < ξ → ξ ≤ δ →
      c.length ξ β = c.length δ β + c.length ξ δ := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases hδβ.eq_or_lt with rfl | hδβ
    · obtain ⟨γ, hγ⟩ := c.hasBelow hδ
      exact ⟨γ, hγ, fun _ _ _ ↦ by simp⟩
    · obtain ⟨γ₀, hγ₀, hfactor⟩ := ih (c.next hδβ) (c.next_lt hδβ) (c.le_next hδβ)
      obtain ⟨γ₁, hγ₁, hgap⟩ := c.gap hδ hδβ
      refine ⟨max γ₀ γ₁, max_lt_iff.mpr ⟨hγ₀, hγ₁⟩, fun ξ hγξ hξδ ↦ ?_⟩
      have hnext := c.next_eq_of_gap hδβ hξδ hgap ((le_max_right _ _).trans_lt hγξ)
      have hadd := hfactor ξ ((le_max_left _ _).trans_lt hγξ) hξδ
      rw [c.length_eq_next (hξδ.trans_lt hδβ), c.length_eq_next hδβ, hnext, hadd]
      exact add_right_comm _ _ _

end CSequence

open Cardinal Order Ordinal
open scoped Ordinal

noncomputable section

/-- The ordinal `ω₂`, represented by a well-ordered type. -/
abbrev Index := (Cardinal.aleph 2 : Cardinal.{0}).ord.ToType

/-- The ordinals of cofinality `ℵ₁` below `ω₂`. -/
def Special (δ : Index) : Prop := Order.cof (Iio δ) = Cardinal.aleph 1

theorem aleph_one_lt_aleph_two : Cardinal.aleph 1 < Cardinal.aleph 2 :=
  Cardinal.aleph_lt_aleph.mpr one_lt_two

theorem index_card : Cardinal.mk Index = Cardinal.aleph 2 :=
  Cardinal.mk_ord_toType _

instance : Nonempty Index :=
  Ordinal.nonempty_toType_iff.mpr (Cardinal.ord_pos.mpr (Cardinal.aleph_pos 2)).ne'

theorem index_cof : Order.cof Index = Cardinal.aleph 2 := by
  rw [Ordinal.cof_toType]
  have h : (Cardinal.aleph (1 + 1)).IsRegular := Cardinal.isRegular_aleph_add_one 1
  simpa only [one_add_one_eq_two] using h.cof_ord

theorem index_cof_ne_aleph0 : Order.cof Index ≠ Cardinal.aleph0 := by
  rw [index_cof]
  exact (Cardinal.aleph0_lt_aleph_one.trans aleph_one_lt_aleph_two).ne'

instance : IsRegularCardinalOrder Index where
  type_lt_le_ord_cof := by
    rw [index_cof, Ordinal.type_toType]

instance : NoMaxOrder Index :=
  (noTopOrder_iff_noMaxOrder Index).mp <| Order.cof_ne_one_iff.mp <| by
    rw [index_cof]
    exact ((Cardinal.one_lt_aleph0).trans_le (Cardinal.aleph0_le_aleph _)).ne'

theorem index_initialSegment_card_le (δ : Index) :
    Cardinal.mk (Iic δ) ≤ Cardinal.aleph 1 := by
  have hInf : Cardinal.aleph0 ≤ Cardinal.mk Index := by
    rw [index_card]
    exact Cardinal.aleph0_le_aleph _
  have h := Cardinal.mk_Iic_lt δ (Cardinal.ord_cardinalMk (α := Index)) hInf
  rw [index_card] at h
  have hs : Order.succ (Cardinal.aleph 1) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  exact lt_succ_iff.mp (hs.symm ▸ h)

theorem index_initialSegment_cof_le (δ : Index) :
    Order.cof (Iio δ) ≤ Cardinal.aleph 1 :=
  (Order.cof_le_cardinalMk _).trans
    ((Cardinal.mk_le_mk_of_subset Iio_subset_Iic_self).trans (index_initialSegment_card_le δ))

theorem special_has_below {δ : Index} (hδ : Special δ) : ∃ γ, γ < δ := by
  have h : Nonempty (Iio δ) :=
    Order.cof_ne_zero_iff.mp (hδ.symm ▸ (Cardinal.aleph_pos 1).ne')
  obtain ⟨γ⟩ := h
  exact ⟨γ.1, γ.2⟩

private theorem special_initialSegment_noMaxOrder {δ : Index} (hδ : Special δ) :
    NoMaxOrder (Iio δ) :=
  (noTopOrder_iff_noMaxOrder _).mp <| Order.cof_ne_one_iff.mp <| by
    change Order.cof (Iio δ) = Cardinal.aleph 1 at hδ
    rw [hδ]
    exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).ne'

private theorem exists_strict_bound_of_countable {I : Type*} [LinearOrder I]
    (hI : Cardinal.aleph0 < Order.cof I) {ι : Type*} [Countable ι] (f : ι → I) :
    ∃ γ, ∀ i, f i < γ := by
  have hn : ¬ IsCofinal (range f) :=
    fun h ↦ hI.not_ge ((Order.cof_le h).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr (countable_range f)))
  obtain ⟨γ, hγ⟩ := not_isCofinal_iff.mp hn
  exact ⟨γ, fun i ↦ hγ _ (mem_range_self i)⟩

/-- A countable subset below an ordinal of cofinality `ℵ₁` is bounded below it. -/
theorem special_countable_bounded {δ : Index} (hδ : Special δ) {ι : Type*} [Countable ι]
    (f : ι → Index) (hf : ∀ i, f i < δ) : ∃ γ < δ, ∀ i, f i ≤ γ := by
  have h : Cardinal.aleph0 < Order.cof (Iio δ) := hδ.symm ▸ Cardinal.aleph0_lt_aleph_one
  obtain ⟨γ, hγ⟩ := exists_strict_bound_of_countable h (fun i ↦ ⟨f i, hf i⟩)
  exact ⟨γ.1, γ.2, fun i ↦ (hγ i).le⟩

theorem index_countable_bounded {ι : Type*} [Countable ι] (f : ι → Index) :
    ∃ γ, ∀ i, f i ≤ γ := by
  have h : Cardinal.aleph0 < Order.cof Index :=
    index_cof.symm ▸ Cardinal.aleph0_lt_aleph_one.trans aleph_one_lt_aleph_two
  obtain ⟨γ, hγ⟩ := exists_strict_bound_of_countable h f
  exact ⟨γ, fun i ↦ (hγ i).le⟩

/-- A set of ordinals below `ω₂` with cardinality less than `ℵ₂` is bounded. -/
private theorem index_bddAbove_of_mk_lt {s : Set Index} (hs : Cardinal.mk s < Cardinal.aleph 2) :
    BddAbove s := by
  refine BddAbove.of_not_isCofinal fun hc ↦ ?_
  have h := Order.cof_le hc
  rw [index_cof] at h
  exact hs.not_ge h

/-- Below `ω₂`, an initial segment of cofinality different from `ℵ₁`
has a countable cofinal subset. -/
theorem index_initialSegment_countableCofinal {δ : Index} (hδ : ¬ Special δ) :
    ∃ S : Set Index, S.Countable ∧ S ⊆ Iio δ ∧ ∀ x < δ, ∃ y ∈ S, x ≤ y := by
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (Iio δ)
  have hlt : Order.cof (Iio δ) < Cardinal.aleph 1 :=
    lt_of_le_of_ne (index_initialSegment_cof_le δ) hδ
  have hsCount : s.Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp (hcard.trans_lt hlt))
  refine ⟨Subtype.val '' s, hsCount.image _, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · obtain ⟨y, hy, hxy⟩ := hs ⟨x, hx⟩
    exact ⟨y.1, ⟨y, hy, rfl⟩, hxy⟩

/-- Cofinal ladders of minimal order type suffice for the walk construction.
Their intersections below special ordinals are bounded by the size of proper
initial segments of the ladder. -/
def indexCSequence : CSequence Special := by
  classical
  choose s hs htype using fun β : Index ↦ Ordinal.exists_ord_cof_eq (Iio β)
  refine
    { ladder := fun β ↦ Subtype.val '' s β
      below := ?_
      cofinal := ?_
      gap := ?_
      hasBelow := @special_has_below }
  · rintro β _ ⟨y, _, rfl⟩
    exact y.2
  · intro α β hαβ
    obtain ⟨y, hy, hαy⟩ := hs β ⟨α, hαβ⟩
    exact ⟨y.1, ⟨y, hy, rfl⟩, hαy⟩
  · intro δ β hδ hδβ
    obtain ⟨b, hb, hδb⟩ := hs β ⟨δ, hδβ⟩
    let top : s β := ⟨b, hb⟩
    let t : Set (Iio δ) := {x | x.1 ∈ Subtype.val '' s β}
    let embed : t → Iio top := fun x ↦ by
      have hxβ : x.1.1 < β := x.1.2.trans hδβ
      have hxs : (⟨x.1.1, hxβ⟩ : Iio β) ∈ s β := by
        obtain ⟨y, hy, heq⟩ := x.2
        have hy' : y = (⟨x.1.1, hxβ⟩ : Iio β) := Subtype.ext heq
        simpa only [hy'] using hy
      exact ⟨⟨⟨x.1.1, hxβ⟩, hxs⟩, x.1.2.trans_le hδb⟩
    have hmk : Cardinal.mk (s β) = Order.cof (Iio β) := by
      have h := congrArg Ordinal.card (htype β)
      simpa using h
    have htc : Cardinal.mk t < Cardinal.aleph 1 := by
      calc
        Cardinal.mk t ≤ Cardinal.mk (Iio top) :=
          Cardinal.mk_le_of_injective (f := embed) (fun x y hxy ↦ by
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun z : Iio top ↦ z.1.1.1) hxy)
        _ < Cardinal.mk (s β) := Cardinal.mk_Iio_lt top (by rw [hmk, htype β])
        _ ≤ Cardinal.aleph 1 := hmk.symm ▸ index_initialSegment_cof_le β
    have hnot : ¬ IsCofinal t := by
      intro h
      have hh := Order.cof_le h
      change Order.cof (Iio δ) = Cardinal.aleph 1 at hδ
      rw [hδ] at hh
      exact htc.not_ge hh
    obtain ⟨γ, hγ⟩ := not_isCofinal_iff.mp hnot
    exact ⟨γ.1, γ.2, fun ξ hξ hξδ ↦ (hγ ⟨ξ, hξδ⟩ hξ).le⟩

private theorem index_exists_isLUB {s : Set Index} (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ δ, IsLUB s δ := by
  let := WellFoundedLT.toOrderBot Index
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot Index
  exact ⟨sSup s, isLUB_csSup hs hb⟩

/-- Every club in `ω₂` contains the supremum of a strictly increasing
sequence of length `ω₁`. -/
theorem special_isStationary : IsStationary {δ : Index | Special δ} := by
  intro C hC
  have hstart : (Cardinal.aleph 1).ord < typeLT Index := by
    rw [Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr aleph_one_lt_aleph_two
  let start : Index := Ordinal.enum (LT.lt : Index → Index → Prop) ⟨_, hstart⟩
  have hstart' : Ordinal.typein LT.lt start = (Cardinal.aleph 1).ord :=
    Ordinal.typein_enum LT.lt hstart
  have hcof : Order.cof (Iio start) = Cardinal.aleph 1 := by
    rw [Order.cof_Iio, hstart', Cardinal.isRegular_aleph_one.cof_ord]
  have hcard : Cardinal.mk (Iio start) = Cardinal.aleph 1 := by
    calc
      Cardinal.mk (Iio start) = (Ordinal.typein LT.lt start).card :=
        (Ordinal.card_typein (r := LT.lt) start).symm
      _ = Cardinal.aleph 1 := by rw [hstart', Cardinal.card_ord]
  have : Nonempty (Iio start) := by
    obtain ⟨ξ, hξ⟩ := special_has_below (δ := start) hcof
    exact ⟨⟨ξ, hξ⟩⟩
  have : NoMaxOrder (Iio start) := special_initialSegment_noMaxOrder hcof
  let f : Iio start → Index := fun ξ ↦ (Order.enum C hC.isCofinal ξ.1).1
  have hmono : StrictMono f :=
    (Set.strictMono_coe C).comp ((Order.enum C hC.isCofinal).strictMono.comp
      (Set.strictMono_coe (Iio start)))
  have hbd : BddAbove (range f) := index_bddAbove_of_mk_lt
    (Cardinal.mk_range_le.trans_lt (hcard.symm ▸ aleph_one_lt_aleph_two))
  obtain ⟨δ, hδ⟩ := index_exists_isLUB (range_nonempty f) hbd
  have hlt (ξ : Iio start) : f ξ < δ := by
    obtain ⟨η, hξη⟩ := exists_gt ξ
    exact (hmono hξη).trans_le (hδ.1 (mem_range_self η))
  let g : Iio start → Iio δ := fun ξ ↦ ⟨f ξ, hlt ξ⟩
  have hg : IsCofinal (range g) := by
    intro ξ
    obtain ⟨_, ⟨η, rfl⟩, hξη, _⟩ := hδ.exists_between ξ.2
    exact ⟨g η, mem_range_self η, hξη.le⟩
  have hgMono : StrictMono g := fun _ _ h ↦ hmono h
  have hdcof : Order.cof (Iio δ) = Cardinal.aleph 1 :=
    (Order.cof_congr_of_strictMono hgMono hg).symm.trans hcof
  refine ⟨δ, hdcof, hC.isLUB_mem ?_ (range_nonempty f) hδ⟩
  rintro _ ⟨ξ, rfl⟩
  exact (Order.enum C hC.isCofinal ξ.1).2

/-- The strict tail above an ordinal is club in `ω₂`. -/
theorem index_isClub_Ioi (α : Index) : IsClub (Ioi α) where
  dirSupClosed := by
    intro s hs hsne _ δ hδ
    obtain ⟨x, hx⟩ := hsne
    exact (hs hx).trans_le (hδ.1 hx)
  isCofinal := fun x ↦ by
    obtain ⟨δ, hδ⟩ := exists_gt (max x α)
    exact ⟨δ, (le_max_right _ _).trans_lt hδ, (le_max_left _ _).trans hδ.le⟩

/-- Ordinals closed under an ordinal-valued function form a club. -/
theorem index_isClub_closed_under (f : Index → Index) :
    IsClub {δ | ∀ ξ < δ, f ξ < δ} :=
  IsClub.diag index_cof_ne_aleph0 (fun ξ ↦ index_isClub_Ioi (f ξ))

theorem index_stationary_inter_club {s C : Set Index} (hs : IsStationary s) (hC : IsClub C) :
    IsStationary (s ∩ C) := by
  intro D hD
  simpa only [inter_assoc] using hs (IsClub.inter index_cof_ne_aleph0 hC hD)

theorem index_stationary_isCofinal {s : Set Index} (hs : IsStationary s) : IsCofinal s := by
  intro α
  obtain ⟨β, hβ, hαβ⟩ := hs (index_isClub_Ioi α)
  exact ⟨β, hβ, hαβ.le⟩

/-- The accumulation points of a cofinal set form a club in `ω₂`. -/
theorem index_isClub_acc {s : Set Index} (hs : IsCofinal s) :
    IsClub {δ | ∀ ξ < δ, ∃ η ∈ s, ξ < η ∧ η < δ} where
  dirSupClosed := by
    intro t ht _ _ δ hδ ξ hξ
    obtain ⟨β, hβ, hξβ, hβδ⟩ := hδ.exists_between hξ
    obtain ⟨η, hη, hξη, hηβ⟩ := ht hβ ξ hξβ
    exact ⟨η, hη, hξη, hηβ.trans_le hβδ⟩
  isCofinal := by
    intro α
    have hstep (ξ : Index) : ∃ η ∈ s, ξ < η := by
      obtain ⟨ζ, hξζ⟩ := exists_gt ξ
      obtain ⟨η, hη, hζη⟩ := hs ζ
      exact ⟨η, hη, hξζ.trans_le hζη⟩
    choose next hnext hlt using hstep
    let f : ℕ → Index := Nat.rec (next α) (fun _ ξ ↦ next ξ)
    obtain ⟨γ, hγ⟩ := index_countable_bounded f
    have hbd : BddAbove (range f) := ⟨γ, by
      rintro _ ⟨n, rfl⟩
      exact hγ n⟩
    obtain ⟨δ, hδ⟩ := index_exists_isLUB (range_nonempty f) hbd
    have hmem (n : ℕ) : f n ∈ s := by
      cases n with
      | zero => exact hnext α
      | succ n => exact hnext (f n)
    refine ⟨δ, fun ξ hξ ↦ ?_, (hlt α).le.trans (hδ.1 (mem_range_self 0))⟩
    obtain ⟨_, ⟨n, rfl⟩, hξn, _⟩ := hδ.exists_between hξ
    have hn : f n < f (n + 1) := hlt (f n)
    exact ⟨f n, hmem n, hξn, hn.trans_le (hδ.1 (mem_range_self (n + 1)))⟩

end

end Dowker.Walks
