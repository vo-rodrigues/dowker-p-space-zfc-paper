module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.SuccPred.Limit
public import Dowker.ColumnDensity
public import Dowker.LowerCountable
public import Dowker.MooreData
public import Dowker.OscillationCount
public import Dowker.RotationBounds

public section

/-!
# Oscillation columns

The finite-run property gives the rectangle property for the circle-valued
columns. Coherence and local concatenation of lower traces give countable
levels and bounded differences, respectively.
-/

open Set

namespace Dowker

variable {ι : Type*} [LinearOrder ι]

/-- Coherence of functions whose domains are ordinal initial segments. -/
@[expose] def CoherentColumns (e : ι → ι → ℕ) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → {x | x < a ∧ e a x ≠ e b x}.Finite

/-- The singleton form of Moore's finite-run property. -/
@[expose] def ColumnFiniteRuns (osc : ι → ι → ℕ) : Prop :=
  ∀ (B H : Set ι), ¬ B.Countable → ¬ H.Countable → ∀ n : ℕ,
    ∃ x ∈ B, ∃ a : Fin (n + 1) → ι,
      (∀ j, a j ∈ H ∧ x < a j) ∧ ∀ j, osc x (a j) = osc x (a 0) + j.val

private theorem countable_finite_modifications {X : Type*} [Countable X] (ref : X → ℕ) :
    {g : X → ℕ | {x | g x ≠ ref x}.Finite}.Countable := by
  classical
  let update (s : Finset X) (f : s → ℕ) (x : X) := if hx : x ∈ s then f ⟨x, hx⟩ else ref x
  have hcount : (⋃ s : Finset X, range (update s)).Countable :=
    countable_iUnion fun s ↦ countable_range (update s)
  apply hcount.mono
  intro g hg
  let s := hg.toFinset
  refine mem_iUnion.mpr ⟨s, fun x : s ↦ g x, ?_⟩
  funext x
  by_cases hx : x ∈ s
  · simp [update, hx]
  · have h := fun hne : g x ≠ ref x ↦
      hx (hg.mem_toFinset.mpr hne)
    simp [update, hx, not_ne_iff.mp h]

/-- Coherent columns have countably many restrictions to a countable initial segment. -/
theorem countable_coherent_restrictions (e : ι → ι → ℕ) (he : CoherentColumns e)
    (γ : ι) (hγ : (Iio γ).Countable) :
    (range fun a : Ici γ ↦ fun x : Iio γ ↦ e a x).Countable := by
  have := hγ.to_subtype
  apply (countable_finite_modifications (fun x : Iio γ ↦ e γ x)).mono
  rintro _ ⟨a, rfl⟩
  apply ((he a.property).preimage Subtype.val_injective.injOn).subset
  intro x hx
  exact ⟨x.property, Ne.symm hx⟩

/-- The oscillation associated to a pair of indices. -/
@[expose] def oscillation (D : OscillationData ι) (x a : ι) : ℕ :=
  oscCount (D.e x) (D.e a) (D.L x a)

/-- The oscillation columns obtained from the natural multiples of a fixed rotation. -/
@[expose] def oscillationColumn {G : Type*} [AddMonoid G]
    (D : OscillationData ι) (t : G) (a x : ι) : G :=
  oscillation D x a • t

/-- A finite oscillation run yields a point in every uncountable rectangle
and every nonempty open set. -/
theorem oscillationColumn_rectangle {G : Type*} [AddGroup G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalAddGroup G]
    {D : OscillationData ι} (hrun : ColumnFiniteRuns (oscillation D))
    {t : G} (ht : DenseRange (fun n : ℕ ↦ n • t)) :
    ColumnRectangle (oscillationColumn D t) := by
  unfold ColumnRectangle
  intro B H hB hH U hU hne
  obtain ⟨m, hm, hhits⟩ := exists_rotation_hitting_bound ht hU hne
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨x, hx, a, ha, hosc⟩ := hrun B H hB hH n
  obtain ⟨j, hj, hjU⟩ := hhits (oscillationColumn D t (a 0) x)
  let k : Fin (n + 1) := ⟨j, hj⟩
  refine ⟨x, hx, a k, (ha k).1, (ha k).2, ?_⟩
  simpa only [oscillationColumn, hosc k, add_nsmul] using hjU

private theorem trace_after (D : OscillationData ι)
    {l : ι} (hne : (Iio l).Nonempty) (hlim : ∀ x < l, ∃ y < l, x < y)
    (s : Finset ι) (hs : ∀ y ∈ s, y < l) :
    ∃ η < l, ∀ x, η < x → x < l →
      (∃ w, w < x) ∧ ∀ y ∈ s, ∀ z ∈ D.L x l, y < z := by
  classical
  obtain ⟨w, hw⟩ := hne
  let s' := insert w s
  have hs' : s'.Nonempty := ⟨w, Finset.mem_insert_self w _⟩
  let u := s'.max' hs'
  have hul : u < l := by
    rcases Finset.mem_insert.mp (s'.max'_mem hs') with heq | hu
    · change s'.max' hs' < l
      rw [heq]
      exact hw
    · exact hs u hu
  obtain ⟨η, hη, ht⟩ := D.traceTail ⟨w, hw⟩ hlim u hul
  refine ⟨max w η, max_lt hw hη, fun x hx hxl ↦ ⟨⟨w, (le_max_left w η).trans_lt hx⟩, ?_⟩⟩
  exact fun y hy z hz ↦
    (Finset.le_max' s' y (Finset.mem_insert_of_mem hy)).trans_lt
      (ht x ((le_max_right w η).trans_lt hx) hxl z hz)

/-- Lower traces from oscillation data have countably many restrictions to
each countable initial segment. -/
theorem OscillationData.countable_lower_restrictions [WellFoundedLT ι]
    (D : OscillationData ι) (hIio : ∀ a : ι, (Iio a).Countable) (γ : ι) :
    (range fun a : Ici γ ↦ fun x : Iio γ ↦ D.L x a).Countable := by
  refine countable_lowerTrace_restrictions D.L hIio
    (by intro _ _ _ _ hz; exact D.traceBelow hz) ?_ γ
  intro l a hne hla
  by_cases hlim : ∀ x < l, ∃ y < l, x < y
  · obtain ⟨η, hη, htail⟩ := trace_after D hne hlim (D.L l a) fun _ ↦ D.traceBelow
    refine ⟨η, hη, fun x hx hxl ↦ ?_⟩
    obtain ⟨hxne, hsep⟩ := htail x hx hxl
    exact D.traceConcat hxne hxl hla hsep
  · push Not at hlim
    obtain ⟨η, hη, hmax⟩ := hlim
    exact ⟨η, hη, fun x hx hxl ↦ (hx.not_ge (hmax x hxl)).elim⟩

/-- Restricted coherent columns and lower traces determine the restricted
oscillation columns. -/
theorem countable_oscillation_restrictions {G : Type*} [AddMonoid G]
    (D : OscillationData ι) (t : G) (γ : ι)
    (hL : (range fun a : Ici γ ↦ fun x : Iio γ ↦ D.L x a).Countable) :
    (range fun a : Ici γ ↦
      (fun x : Iio γ ↦ D.e a x, fun x : Iio γ ↦ oscillationColumn D t a x)).Countable := by
  classical
  let decode (q : (Iio γ → ℕ) × (Iio γ → Finset ι)) :=
    (q.1, fun x : Iio γ ↦
      oscCount (D.e x) (fun z ↦ if hz : z < γ then q.1 ⟨z, hz⟩ else 0) (q.2 x) • t)
  apply ((D.eCountable γ).prod hL |>.image decode).mono
  rintro _ ⟨a, rfl⟩
  refine ⟨(fun x ↦ D.e a x, fun x ↦ D.L x a),
    ⟨⟨a, a.property, rfl⟩, ⟨a, rfl⟩⟩, ?_⟩
  refine Prod.ext rfl (funext fun x ↦ ?_)
  apply congrArg (fun n : ℕ ↦ n • t)
  exact oscCount_congr (fun _ _ ↦ rfl) fun z hz ↦
    dite_eq_left ((D.traceBelow hz).trans x.property)

private theorem oscillation_close_to_limit (D : OscillationData ι)
    {l a : ι} (hl : Order.IsSuccLimit l) (hla : l ≤ a) :
    ∃ η < l, ∀ x, η < x → x < l →
      oscillation D x l ≤ oscillation D x a ∧
        oscillation D x a ≤ oscillation D x l + (D.L l a).card := by
  classical
  obtain ⟨w, hw⟩ := hl.nonempty_Iio
  obtain rfl | hlt := eq_or_lt_of_le hla
  · exact ⟨w, hw, fun _ _ _ ↦ ⟨le_rfl, Nat.le_add_right _ _⟩⟩
  have he := D.eCoherent (d := l) (b := l) (c := a) le_rfl hlt.le
  let s := he.toFinset ∪ D.L l a
  have hs : ∀ z ∈ s, z < l := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (he.mem_toFinset.mp hz).1
    · exact D.traceBelow hz
  have hlim (x : ι) (hx : x < l) : ∃ y < l, x < y := by
    obtain ⟨y, hxy, hyl⟩ := hl.lt_iff_nonempty_Ioo.mp hx
    exact ⟨y, hyl, hxy⟩
  obtain ⟨η, hη, ht⟩ := trace_after D ⟨w, hw⟩ hlim s hs
  refine ⟨η, hη, fun x hx hxl ↦ ?_⟩
  obtain ⟨hxne, habove⟩ := ht x hx hxl
  have hsep : ∀ z ∈ D.L l a, ∀ y ∈ D.L x l, z < y := fun z hz y hy ↦
    habove z (Finset.mem_union_right _ hz) y hy
  have hconcat := D.traceConcat hxne hxl hlt hsep
  have heq : EqOn (D.e a) (D.e l) ↑(D.L x l) := by
    intro z hz
    by_contra hne'
    have hin : z ∈ s :=
      Finset.mem_union_left _ (he.mem_toFinset.mpr ⟨(D.traceBelow hz).trans hxl, Ne.symm hne'⟩)
    exact (lt_irrefl z) (habove z hin z hz)
  have hcountEq :
      oscCount (D.e x) (D.e a) (D.L x l) = oscCount (D.e x) (D.e l) (D.L x l) :=
    oscCount_congr (fun _ _ ↦ rfl) heq
  unfold oscillation
  rw [hconcat, ← hcountEq]
  exact oscCount_union_bounds_of_lt _ _ hsep

/-- Near every nonzero limit, differences of two columns lie among finitely
many integer multiples of the rotation. -/
theorem oscillationColumn_finite_differences {G : Type*} [AddGroup G]
    (D : OscillationData ι) (t : G)
    {l a b : ι} (hl : Order.IsSuccLimit l) (hla : l ≤ a) (hab : a < b) :
    ∃ S : Set G, S.Finite ∧ S ⊆ range (fun k : ℤ ↦ k • t) ∧
      ∃ η < l, ∀ x, η < x → x < l →
        oscillationColumn D t b x - oscillationColumn D t a x ∈ S := by
  obtain ⟨ηa, hηa, ha⟩ := oscillation_close_to_limit D hl hla
  obtain ⟨ηb, hηb, hb⟩ := oscillation_close_to_limit D hl (hla.trans hab.le)
  let bounds : Set ℤ := Icc (-((D.L l a).card : ℤ)) ((D.L l b).card : ℤ)
  refine ⟨(fun k : ℤ ↦ k • t) '' bounds, (Set.finite_Icc _ _).image _,
    image_subset_range _ _, max ηa ηb, max_lt hηa hηb, ?_⟩
  intro x hx hxl
  have ⟨ha₁, ha₂⟩ := ha x ((le_max_left ηa ηb).trans_lt hx) hxl
  have ⟨hb₁, hb₂⟩ := hb x ((le_max_right ηa ηb).trans_lt hx) hxl
  refine ⟨(oscillation D x b : ℤ) - (oscillation D x a : ℤ), ?_, ?_⟩
  · constructor <;> omega
  · simp only [sub_zsmul, natCast_zsmul, oscillationColumn]
    exact (sub_eq_add_neg _ _).symm

end Dowker
