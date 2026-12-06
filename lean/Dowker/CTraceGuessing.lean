module

public import Dowker.ATrace
public import Dowker.ClubGuessing
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

/-!
# Trace guessing yields a weak HFD matrix

The two steps are the passage from local nowhere-density ideals to trace ideals, and
the construction of a matrix by disjointifying the traces separately in every column.
-/

open Cardinal Set

namespace Dowker

/-- The Ulam matrix argument gives countably many pairwise disjoint stationary
subsets of a stationary set in the first uncountable ordinal. -/
private theorem exists_disjoint_stationary_omegaOne {S : Set OmegaOne}
    (hS : IsStationary S) :
    ∃ P : ℕ → Set OmegaOne, (∀ n, IsStationary (P n)) ∧ (∀ n, P n ⊆ S) ∧
      Pairwise (fun m n => Disjoint (P m) (P n)) := by
  classical
  choose code hcode using fun β : OmegaOne =>
    Set.countable_iff_exists_injOn.mp (countable_Iio_omegaOne β)
  let U (n : ℕ) (ξ : OmegaOne) : Set OmegaOne :=
    {β | β ∈ S ∧ ξ < β ∧ code β ξ = n}
  have hstationary (ξ : OmegaOne) : ∃ n : ℕ, IsStationary (U n ξ) := by
    apply (isStationary_iUnion_iff_of_countable (f := fun n : ℕ => U n ξ)
      cof_omegaOne_ne_aleph0).mp
    have heq : (⋃ n : ℕ, U n ξ) = S ∩ Ioi ξ := by
      ext β
      constructor
      · intro h
        obtain ⟨_, hβS, hξβ, _⟩ := mem_iUnion.mp h
        exact ⟨hβS, hξβ⟩
      · rintro ⟨hβS, hξβ⟩
        exact mem_iUnion.mpr ⟨code β ξ, hβS, hξβ, rfl⟩
    rw [heq]
    intro C hC
    obtain ⟨η, hξη⟩ := exists_gt ξ
    obtain ⟨β, hβ, htail, hβC⟩ := hS ((Trace.club_Ici η).inter cof_omegaOne_ne_aleph0 hC)
    exact ⟨β, ⟨hβ, hξη.trans_le htail⟩, hβC⟩
  choose row hrow using hstationary
  have hrowInfinite : ∃ n : ℕ, (row ⁻¹' {n}).Infinite := by
    by_contra h
    have hf (n : ℕ) : (row ⁻¹' {n}).Finite := by
      by_contra hn
      exact h ⟨n, hn⟩
    apply not_countable_omegaOne
    have hu : (⋃ n : ℕ, row ⁻¹' {n}) = (univ : Set OmegaOne) := by
      ext x
      constructor
      · exact fun _ => mem_univ _
      · exact fun _ => mem_iUnion.mpr ⟨row x, mem_singleton _⟩
    rw [← hu]
    exact Set.countable_iUnion fun n => (hf n).countable
  obtain ⟨n, hn⟩ := hrowInfinite
  let ξ := Set.Infinite.natEmbedding (row ⁻¹' {n}) hn
  have hξ_row (m : ℕ) : row (ξ m) = n := (ξ m).property
  refine ⟨fun m => U n (ξ m), fun m => ?_, fun m _ hx => hx.1, fun i j hij => ?_⟩
  · simpa only [hξ_row m] using hrow (ξ m)
  · refine Set.disjoint_left.mpr fun β hi hj => hij (ξ.injective (Subtype.ext ?_))
    exact hcode β hi.2.1 hj.2.1 (hi.2.2.trans hj.2.2.symm)

/-- Encode the columns as distinct subsets of the naturals. Finitely many coordinates
distinguish any finite collection of these codes, so finite tests realize all patterns. -/
private theorem exists_binary_patterns :
    ∃ d : ℕ → OmegaOne → Bool, ∀ (E : Finset OmegaOne) (h : OmegaOne → Bool),
      ∃ n, ∀ ξ ∈ E, d n ξ = h ξ := by
  classical
  have hcard : Cardinal.lift.{0} (Cardinal.mk OmegaOne) ≤
      Cardinal.lift.{1} (Cardinal.mk (Set ℕ)) := by
    rw [cardinalMk_omegaOne, Cardinal.mk_set_nat, Cardinal.lift_id'.{0, 1},
      Cardinal.lift_continuum]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨code⟩ := (Cardinal.lift_mk_le' (α := OmegaOne) (β := Set ℕ)).mp hcard
  have separate (x y : OmegaOne) (hxy : x ≠ y) :
      ∃ k : ℕ, ¬ (k ∈ code x ↔ k ∈ code y) := by
    by_contra hn
    apply hxy
    exact code.injective (Set.ext fun k => not_not.mp (fun hk => hn ⟨k, hk⟩))
  let test (p : OmegaOne × OmegaOne) : ℕ :=
    if hp : p.1 ≠ p.2 then (separate p.1 p.2 hp).choose else 0
  let pattern (K : Finset ℕ) (ξ : OmegaOne) : Finset ℕ := K.filter (· ∈ code ξ)
  obtain ⟨enum, henum⟩ := (countable_iff_exists_surjective
    (α := Finset ℕ × Finset (Finset ℕ))).mp inferInstance
  refine ⟨fun n ξ => decide (pattern (enum n).1 ξ ∈ (enum n).2), ?_⟩
  intro E h
  let K := (E.product E).image test
  have hinj : Set.InjOn (pattern K) (E : Set OmegaOne) := by
    intro x hx y hy hpat
    by_contra hxy
    let k := test (x, y)
    have hk : k ∈ K := Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    have hsep : ¬ (k ∈ code x ↔ k ∈ code y) := by
      simpa only [k, test, dite_eq_left hxy] using (separate x y hxy).choose_spec
    apply hsep
    simpa only [pattern, Finset.mem_filter, hk, true_and] using
      Iff.of_eq (congrArg (fun F : Finset ℕ => k ∈ F) hpat)
  let Y := (E.filter (fun ξ => h ξ = true)).image (pattern K)
  obtain ⟨n, hn⟩ := henum (K, Y)
  refine ⟨n, fun ξ hξ => ?_⟩
  have hy : pattern K ξ ∈ Y ↔ h ξ = true := by
    constructor
    · intro hmem
      obtain ⟨η, hη, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hηE, hη⟩ := Finset.mem_filter.mp hη
      exact hinj hηE hξ heq ▸ hη
    · intro htrue
      exact Finset.mem_image.mpr ⟨ξ, Finset.mem_filter.mpr ⟨hξ, htrue⟩, rfl⟩
  simp only [hn, hy, Bool.decide_coe]

private theorem traceSmall_of_finite {A : OmegaOne → Set OmegaOne} {δ : OmegaOne}
    (hδ : ∃ γ, γ < δ) {U : Set OmegaOne} (hf : U.Finite) (hU : U ⊆ Iio δ) :
    Trace.Small A δ U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact Trace.Small.empty hδ
  · have hne' : hf.toFinset.Nonempty := hf.toFinset_nonempty.mpr hne
    apply Trace.Small.bounded (γ := hf.toFinset.max' hne')
    · exact hU (hf.mem_toFinset.mp (Finset.max'_mem _ _))
    · exact fun _ hx => Finset.le_max' _ _ (hf.mem_toFinset.mpr hx)

/-- Positive guesses modulo local ideals are also positive modulo the trace ideals
when those local ideals contain bounded sets and all intersections with later traces. -/
def traceGuessing_of_idealClubGuessing (G : IdealClubGuessing) : Trace.Guessing where
  stationarySet := {δ | Order.IsSuccLimit δ}
  trace := G.A
  stationary := isClub_limit_omegaOne.isStationary cof_omegaOne_ne_aleph0
  positive := fun _ hδ => ⟨⊥, hδ.bot_lt⟩
  below := G.below
  guess := by
    intro B hB
    obtain ⟨C, hC, hguess⟩ := G.guessing B hB
    refine ⟨C, hC, fun δ hδ hsmall => (hguess δ hδ.2).2 ?_⟩
    obtain ⟨γ, hγ, E, hE, hcover⟩ := hsmall
    have hnegl (F : Finset OmegaOne) : (∀ η ∈ F, δ < η) →
        G.N.negligible δ (⋃ η ∈ (F : Set OmegaOne), G.A δ ∩ G.A η) := by
      classical
      induction F using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.coe_empty, Set.biUnion_empty]
        exact G.N.empty_mem δ
      | @insert η E _ ih =>
        intro hE
        rw [Finset.coe_insert, Set.biUnion_insert]
        exact G.N.union_mem δ
          (G.smallInter (hE η (Finset.mem_insert_self _ _)))
          (ih fun i hi => hE i (Finset.mem_insert_of_mem hi))
    refine G.N.mono δ (t := Iic γ ∪ ⋃ η ∈ (E : Set OmegaOne), G.A δ ∩ G.A η) ?_
      (G.N.union_mem δ (G.bounded hγ) (hnegl E hE))
    intro ξ hξ
    by_cases hx : ξ ≤ γ
    · exact Or.inl hx
    · obtain ⟨η, hη, hxη⟩ := hcover ξ hξ (lt_of_not_ge hx)
      exact Or.inr <| mem_iUnion.mpr ⟨η, mem_iUnion.mpr ⟨hη, hξ.1, hxη⟩⟩

/-- Trace guessing supplies a weakly hereditarily finally dense matrix. -/
theorem exists_hfd_of_traceGuessing (G : Trace.Guessing) : ∃ F, IsHFDw F := by
  classical
  obtain ⟨P, hP, hPS, hPdisj⟩ := exists_disjoint_stationary_omegaOne G.stationary
  obtain ⟨d, hd⟩ := exists_binary_patterns
  choose rank hrank using fun η : OmegaOne =>
    Set.countable_iff_exists_injOn.mp (countable_Iic_omegaOne η)
  let T (η δ : OmegaOne) : Set OmegaOne :=
    {ξ | δ ≤ η ∧ ξ ∈ G.trace δ ∧
      ∀ ρ ≤ η, rank η ρ < rank η δ → ξ ∉ G.trace ρ}
  have hdisj {η δ ε ξ : OmegaOne} (hxδ : ξ ∈ T η δ) (hxε : ξ ∈ T η ε) : δ = ε := by
    rcases lt_trichotomy (rank η δ) (rank η ε) with h | h | h
    · exact False.elim (hxε.2.2 _ hxδ.1 h hxδ.2.1)
    · exact hrank η hxδ.1 hxε.1 h
    · exact False.elim (hxδ.2.2 _ hxε.1 h hxε.2.1)
  have hloss {η δ : OmegaOne} (hS : δ ∈ G.stationarySet) (hδη : δ ≤ η) :
      Trace.Small G.trace δ (G.trace δ \ T η δ) := by
    let Q : Set OmegaOne := {ρ | ρ ≤ η ∧ rank η ρ < rank η δ}
    have hQ : Q.Finite := by
      refine Set.Finite.of_finite_image ((Set.finite_lt_nat (rank η δ)).subset ?_)
        (fun a ha b hb heq => hrank η ha.1 hb.1 heq)
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hρ.2
    refine (Trace.Small.biUnion_finset (U := G.trace) hQ.toFinset (G.positive _ hS) ?_).mono ?_
    · intro ρ hρ'
      have hρ := hQ.mem_toFinset.mp hρ'
      have hne : ρ ≠ δ := fun heq => by subst ρ; exact (lt_irrefl _ hρ.2)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Trace.Small.bounded h fun _ hx => mem_Iic.mpr (le_of_lt (mem_Iio.mp (G.below _ hx)))
      · exact Trace.Small.higher (G.positive _ hS) h Subset.rfl
    · intro ξ hξ
      by_contra hc
      apply hξ.2
      refine ⟨hδη, hξ.1, fun ρ hρη hr hξρ => hc ?_⟩
      exact mem_iUnion.mpr ⟨ρ, mem_iUnion.mpr ⟨hQ.mem_toFinset.mpr ⟨hρη, hr⟩, hξρ⟩⟩
  let F (ξ η : OmegaOne) : Bool :=
    if h : ∃ δ, ξ ∈ T η δ ∧ ∃ n, δ ∈ P n then
      d (Classical.choose (Classical.choose_spec h).2) η
    else false
  have hF {ξ η δ : OmegaOne} {n : ℕ} (hT : ξ ∈ T η δ) (hδ : δ ∈ P n) :
      F ξ η = d n η := by
    have h : ∃ δ, ξ ∈ T η δ ∧ ∃ n, δ ∈ P n := ⟨δ, hT, n, hδ⟩
    have heq := hdisj (Classical.choose_spec h).1 hT
    have hm : δ ∈ P (Classical.choose (Classical.choose_spec h).2) :=
      heq ▸ Classical.choose_spec (Classical.choose_spec h).2
    have hi : Classical.choose (Classical.choose_spec h).2 = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hPdisj hne) hm hδ
    simp only [F, dite_eq_left h, hi]
  refine ⟨F, ?_⟩
  intro B hB
  obtain ⟨C, hC, hguess⟩ := G.guess B hB
  choose δ hδ using fun n => hP n hC
  obtain ⟨β, hβ⟩ := Trace.exists_strict_bound (countable_range δ)
  have hδβ (n : ℕ) : δ n < β := hβ _ (mem_range_self n)
  have hδS (n : ℕ) : δ n ∈ G.stationarySet := hPS n (hδ n).1
  have hpos (n : ℕ) : ¬ Trace.Small G.trace (δ n) (G.trace (δ n) ∩ B) :=
    hguess _ ⟨hδS n, (hδ n).2⟩
  have hsub (n : ℕ) : G.trace (δ n) ∩ B ⊆ B ∩ Iio β :=
    fun x hx => ⟨hx.2, lt_trans (G.below _ hx.1) (hδβ n)⟩
  refine ⟨B ∩ Iio β, inter_subset_left, (countable_Iio_omegaOne β).mono inter_subset_right,
    ?_, β, ?_⟩
  · intro hf
    exact hpos 0 (traceSmall_of_finite (G.positive _ (hδS 0))
      (hf.subset (hsub 0)) fun _ hx => G.below _ hx.1)
  · intro E hE h
    obtain ⟨n, hn⟩ := hd E h
    have hbad : Trace.Small G.trace (δ n) (⋃ η ∈ (E : Set OmegaOne), G.trace (δ n) \ T η (δ n)) :=
      Trace.Small.biUnion_finset E (G.positive _ (hδS n))
        (fun η hη => hloss (hδS n) ((hδβ n).le.trans (hE η hη)))
    obtain ⟨ξ, hξ, hb⟩ :
        ∃ ξ ∈ G.trace (δ n) ∩ B, ξ ∉ ⋃ η ∈ (E : Set OmegaOne), G.trace (δ n) \ T η (δ n) := by
      by_contra hc
      exact hpos n (hbad.mono fun x hx => not_not.mp fun hxx => hc ⟨x, hx, hxx⟩)
    refine ⟨ξ, hsub n hξ, fun η hη => ?_⟩
    have ht : ξ ∈ T η (δ n) := by
      by_contra hnt
      exact hb (mem_iUnion.mpr ⟨η, mem_iUnion.mpr ⟨hη, hξ.1, hnt⟩⟩)
    exact (hF ht (hδ n).1).trans (hn η hη)

end Dowker

