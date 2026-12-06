module

public import Dowker.ATrace
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-! # The trace space on `ω₁ × ℕ`

Closed sets propagate from any uncountable level to the next one. Consequently there are
no disjoint uncountable closed sets. This obstructs closed shrinkings and, together with
continuity of the upward shift, obstructs normality of the square.
-/

namespace Dowker.Trace

open Order Set

noncomputable section

abbrev Space := OmegaOne × ℕ

/-- The part of a set on a given natural-number level. -/
def row (U : Set Space) (n : ℕ) : Set OmegaOne := {ξ | (ξ, n) ∈ U}

/-- The topology defined by the traces from the level immediately below a point. -/
@[instance_reducible] def topology (G : Guessing) : TopologicalSpace Space where
  IsOpen U := ∀ δ ∈ G.stationarySet, ∀ n : ℕ, (δ, n + 1) ∈ U →
    Small G.trace δ (G.trace δ \ row U n)
  isOpen_univ := by
    intro δ hδ n _
    exact (Small.empty (G.positive δ hδ)).mono (by simp [row])
  isOpen_inter := by
    intro U V hU hV δ hδ n hUV
    refine ((hU δ hδ n hUV.1).union (hV δ hδ n hUV.2)).mono ?_
    intro ξ hξ
    by_cases h : (ξ, n) ∈ U
    · exact Or.inr ⟨hξ.1, fun hv => hξ.2 ⟨h, hv⟩⟩
    · exact Or.inl ⟨hξ.1, h⟩
  isOpen_sUnion := by
    intro K hK δ hδ n hpt
    obtain ⟨U, hU, hpt⟩ := mem_sUnion.mp hpt
    exact (hK U hU δ hδ n hpt).mono fun ξ hξ =>
      ⟨hξ.1, fun hx => hξ.2 (mem_sUnion.mpr ⟨U, hU, hx⟩)⟩

variable (G : Guessing)

theorem isOpen_iff (U : Set Space) : @IsOpen Space (topology G) U ↔
    ∀ δ ∈ G.stationarySet, ∀ n : ℕ, (δ, n + 1) ∈ U →
      Small G.trace δ (G.trace δ \ row U n) := Iff.rfl

theorem isClosed_iff (H : Set Space) : @IsClosed Space (topology G) H ↔
    ∀ δ ∈ G.stationarySet, ∀ n : ℕ, (δ, n + 1) ∉ H →
      Small G.trace δ (G.trace δ ∩ row H n) := by
  classical
  letI := topology G
  rw [← isOpen_compl_iff, isOpen_iff]
  simp only [mem_compl_iff]
  have hr (δ : OmegaOne) (n : ℕ) : G.trace δ \ row Hᶜ n = G.trace δ ∩ row H n := by
    ext ξ
    simp [row]
  simp_rw [hr]

theorem t1Space : @T1Space Space (topology G) := by
  letI := topology G
  constructor
  intro x
  apply (isClosed_iff G _).2
  intro δ hδ n _
  by_cases hlt : x.1 < δ
  · apply Small.bounded hlt
    intro ξ hξ
    have heq : (ξ, n) = x := mem_singleton_iff.mp hξ.2
    exact (congrArg Prod.fst heq).le
  · apply (Small.empty (G.positive δ hδ)).mono
    intro ξ hξ
    have heq : (ξ, n) = x := mem_singleton_iff.mp hξ.2
    have hfirst : ξ = x.1 := congrArg Prod.fst heq
    exact (hlt (hfirst ▸ G.below δ hξ.1)).elim

theorem propagation {H : Set Space} (hH : @IsClosed Space (topology G) H)
    {n : ℕ} (hn : ¬ (row H n).Countable) : ∃ C, IsClub C ∧ G.stationarySet ∩ C ⊆ row H (n + 1) := by
  obtain ⟨C, hC, hguess⟩ := G.guess (row H n) hn
  refine ⟨C, hC, fun δ hδ => ?_⟩
  by_contra hnot
  exact hguess δ hδ ((isClosed_iff G H).mp hH δ hδ.1 n hnot)

theorem uncountable_next_row {H : Set Space} (hH : @IsClosed Space (topology G) H)
    {n : ℕ} (hn : ¬ (row H n).Countable) : ¬ (row H (n + 1)).Countable := by
  obtain ⟨C, hC, hsub⟩ := propagation G hH hn
  have hstationary : IsStationary (G.stationarySet ∩ C) := by
    intro D hD
    obtain ⟨δ, hδ, hδCD⟩ := G.stationary (hC.inter cof_ne_aleph0 hD)
    exact ⟨δ, ⟨hδ, hδCD.1⟩, hδCD.2⟩
  exact fun hc => stationary_not_countable hstationary (hc.mono hsub)

private theorem exists_uncountable_row {H : Set Space} (hH : ¬ H.Countable) :
    ∃ n : ℕ, ¬ (row H n).Countable := by
  contrapose! hH
  refine (countable_iUnion fun n : ℕ => (hH n).image fun ξ => (ξ, n)).mono ?_
  rintro ⟨ξ, n⟩ hx
  exact mem_iUnion.2 ⟨n, ⟨ξ, hx, rfl⟩⟩

theorem one_countable_of_disjoint_closed {H K : Set Space}
    (hH : @IsClosed Space (topology G) H) (hK : @IsClosed Space (topology G) K)
    (hd : Disjoint H K) : H.Countable ∨ K.Countable := by
  by_contra! h
  obtain ⟨i, hi⟩ := exists_uncountable_row h.1
  obtain ⟨j, hj⟩ := exists_uncountable_row h.2
  have propagate_to {L : Set Space} (hL : @IsClosed Space (topology G) L)
      {a b : ℕ} (hab : a ≤ b) (ha : ¬ (row L a).Countable) : ¬ (row L b).Countable := by
    induction b, hab using Nat.le_induction with
    | base => exact ha
    | succ b _ ih => exact uncountable_next_row G hL ih
  let n := max i j
  obtain ⟨C, hC, hCH⟩ := propagation G hH (propagate_to hH (le_max_left i j) hi)
  obtain ⟨D, hD, hDK⟩ := propagation G hK (propagate_to hK (le_max_right i j) hj)
  obtain ⟨δ, hδ, hδCD⟩ := G.stationary (hC.inter cof_ne_aleph0 hD)
  have hptH : (δ, n + 1) ∈ H := hCH ⟨hδ, hδCD.1⟩
  have hptK : (δ, n + 1) ∈ K := hDK ⟨hδ, hδCD.2⟩
  exact disjoint_left.mp hd hptH hptK

/-- The first `n + 1` levels form the increasing open cover in the proof. -/
def levels (n : ℕ) : Set Space := {x | x.2 ≤ n}

theorem levels_open (n : ℕ) : @IsOpen Space (topology G) (levels n) := by
  apply (isOpen_iff G _).2
  intro δ hδ m hm
  apply (Small.empty (G.positive δ hδ)).mono
  intro ξ hξ
  exact (hξ.2 (Nat.le_of_succ_le hm)).elim

theorem not_countable_space : ¬ (univ : Set Space).Countable := by
  intro h
  apply not_countable_omegaOne
  simpa only [preimage_univ] using h.preimage
    (f := fun ξ : OmegaOne => (ξ, (0 : ℕ))) (fun _ _ he => congrArg Prod.fst he)

theorem no_closed_shrinking (P : ℕ → Set Space)
    (hclosed : ∀ n, @IsClosed Space (topology G) (P n))
    (hsub : ∀ n, P n ⊆ levels n) (hcover : (⋃ n, P n) = univ) : False := by
  letI := topology G
  have hP (n : ℕ) : (P n).Countable := by
    have hd : Disjoint (P n) (levels n)ᶜ := disjoint_left.2 fun _ hx hc => hc (hsub n hx)
    rcases one_countable_of_disjoint_closed G (hclosed n) (levels_open G n).isClosed_compl hd with h | h
    · exact h
    · exfalso
      apply not_countable_omegaOne
      refine (h.preimage (f := fun ξ => (ξ, n + 1)) (fun a b he => congrArg Prod.fst he)).mono ?_
      intro ξ _
      exact Nat.not_add_one_le_self n
  have hcount := countable_iUnion hP
  rw [hcover] at hcount
  exact not_countable_space hcount

/-- The shift raises the natural-number coordinate by one. -/
def shift (x : Space) : Space := (x.1, x.2 + 1)

theorem continuous_shift : @Continuous Space Space (topology G) (topology G) shift := by
  letI := topology G
  rw [continuous_def]
  intro U hU
  exact (isOpen_iff G _).2 fun δ hδ n hpt =>
    (isOpen_iff G _).mp hU δ hδ (n + 1) hpt

private theorem secondCountable_constancy {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [T25Space M] (f : Space → M)
    (hf : @Continuous Space M (topology G) _ f) :
    ∃ E : Set Space, E.Countable ∧ ∀ x ∉ E, ∀ y ∉ E, f x = f y := by
  letI := topology G
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis M
  let T : Set (Set M) := {U ∈ B | (f ⁻¹' U).Countable}
  haveI : Countable T := (hBc.mono (show T ⊆ B from fun _ h => h.1)).to_subtype
  let E : Set Space := ⋃ U : T, f ⁻¹' (U : Set M)
  refine ⟨E, countable_iUnion fun U => U.2.2, ?_⟩
  intro x hx y hy
  by_contra hxy
  obtain ⟨U, hxU, hU, V, hyV, hV, hUV⟩ := exists_open_nhds_disjoint_closure hxy
  obtain ⟨U', hU'B, hxU', hU'sub⟩ := hB.exists_subset_of_mem_open hxU hU
  obtain ⟨V', hV'B, hyV', hV'sub⟩ := hB.exists_subset_of_mem_open hyV hV
  have hcount := one_countable_of_disjoint_closed G (isClosed_closure.preimage hf)
    (isClosed_closure.preimage hf) (Disjoint.preimage f hUV)
  rcases hcount with hcount | hcount
  · have hU'c : (f ⁻¹' U').Countable := hcount.mono (preimage_mono (hU'sub.trans subset_closure))
    exact hx (mem_iUnion.2 ⟨⟨U', hU'B, hU'c⟩, hxU'⟩)
  · have hV'c : (f ⁻¹' V').Countable := hcount.mono (preimage_mono (hV'sub.trans subset_closure))
    exact hy (mem_iUnion.2 ⟨⟨V', hV'B, hV'c⟩, hyV'⟩)

theorem not_normal_square [@T2Space Space (topology G)] :
    letI := topology G; ¬ NormalSpace (Space × Space) := by
  classical
  letI := topology G
  intro hnormal
  letI := hnormal
  have hdisj : Disjoint (diagonal Space) (Function.graph shift) := by
    apply disjoint_left.2
    rintro ⟨x, y⟩ hxy hgraph
    change x = y at hxy
    change shift x = y at hgraph
    have h := congrArg Prod.snd (hgraph.trans hxy.symm)
    change x.2 + 1 = x.2 at h
    omega
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_diagonal (continuous_shift G).isClosed_graph hdisj
  have hsections (ξ : OmegaOne) : ∃ b : OmegaOne, ∀ p q : Space, b ≤ p.1 → b ≤ q.1 →
      f ((ξ, 0), p) = f ((ξ, 0), q) := by
    obtain ⟨E, hE, hconst⟩ := secondCountable_constancy G (fun z => f ((ξ, 0), z))
      (f.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨b, hb⟩ := exists_strict_bound (hE.image Prod.fst)
    exact ⟨b, fun p q hp hq => hconst p (fun hx => (hb _ ⟨p, hx, rfl⟩).not_ge hp)
      q (fun hx => (hb _ ⟨q, hx, rfl⟩).not_ge hq)⟩
  choose b hb using hsections
  have hdiag : IsClub {δ : OmegaOne | ∀ ξ < δ, b ξ ≤ δ} :=
    IsClub.diag (f := fun ξ => Ici (b ξ)) cof_ne_aleph0 (fun ξ => club_Ici (b ξ))
  obtain ⟨C, hC, hguess⟩ := G.guess univ not_countable_omegaOne
  obtain ⟨δ, hδ, hδCD⟩ := G.stationary (hC.inter cof_ne_aleph0 hdiag)
  let p : Space := (δ, 1)
  let q : Space := shift p
  let H : Set Space := {x | f (x, p) = f (x, q)}
  have hH : IsClosed H := isClosed_eq
    (f.continuous.comp (continuous_id.prodMk continuous_const))
    (f.continuous.comp (continuous_id.prodMk continuous_const))
  have htrace : G.trace δ ⊆ row H 0 := by
    intro ξ hξ
    exact hb ξ p q (hδCD.2 ξ (G.below δ hξ)) (hδCD.2 ξ (G.below δ hξ))
  have hp : p ∈ H := by
    by_contra hp
    exact hguess δ ⟨hδ, hδCD.1⟩ (((isClosed_iff G H).mp hH δ hδ 0 hp).mono
      (fun ξ hξ => ⟨hξ.1, htrace hξ.1⟩))
  have h0 : f (p, p) = 0 := hf0 (show (p, p) ∈ diagonal Space from rfl)
  have h1 : f (p, q) = 1 := hf1 (show (p, q) ∈ Function.graph shift from rfl)
  exact zero_ne_one (h0.symm.trans ((show f (p, p) = f (p, q) from hp).trans h1))

end
end Dowker.Trace
