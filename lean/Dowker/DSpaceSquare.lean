module

public import Dowker.DSpaceCover
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# The square of the large closed subspace is not normal

The diagonal and the off-diagonal pairs at equal ordinal coordinates are closed.
A continuous function separating them contradicts eventual constancy of its sections.
-/

open Set Filter

namespace Dowker.Walks

noncomputable section

local instance : TopologicalSpace (Index × ℤ) := omegaTwoWalk.topology
local instance : T2Space (Index × ℤ) := omegaTwoWalk.t2Space

private def sameLevel (Y : Set (Index × ℤ)) : Set (Y × Y) :=
  {z | z.1.val.1 = z.2.val.1 ∧ z.1 ≠ z.2}

private theorem isClosed_sameLevel (Y : Set (Index × ℤ)) : IsClosed (sameLevel Y) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  let L (a : Index) : Set Y := Subtype.val ⁻¹' WalkTopologyData.slice a
  have hL (a : Index) : IsClopen (L a) :=
    ⟨(omegaTwoWalk.isClopen_slice a).1.preimage continuous_subtype_val,
     (omegaTwoWalk.isClopen_slice a).2.preimage continuous_subtype_val⟩
  rcases lt_trichotomy x.val.1 y.val.1 with hlt | heq | hgt
  · refine mem_of_superset (((hL x.val.1).2.prod (hL x.val.1).1.isOpen_compl).mem_nhds
      (show (x, y) ∈ L x.val.1 ×ˢ (L x.val.1)ᶜ from
        ⟨show x.val.1 ≤ x.val.1 from le_rfl, not_le_of_gt hlt⟩)) ?_
    rintro ⟨a, b⟩ hab hbad
    have h : b.val.1 ≤ x.val.1 := hbad.1 ▸ (show a.val.1 ≤ x.val.1 from hab.1)
    exact hab.2 h
  · have h : x = y := by
      by_contra hn
      exact hxy ⟨heq, hn⟩
    subst y
    obtain ⟨K, hxK, hK, _, _, hinj⟩ :=
      omegaTwoWalk.exists_clopen_subset_of_isOpen x.val isOpen_univ (mem_univ _)
    let O : Set Y := Subtype.val ⁻¹' K
    have hO : IsOpen O := hK.2.preimage continuous_subtype_val
    refine mem_of_superset ((hO.prod hO).mem_nhds (show (x, x) ∈ O ×ˢ O from ⟨hxK, hxK⟩)) ?_
    rintro ⟨a, b⟩ hab hbad
    exact hbad.2 (Subtype.ext (hinj hab.1 hab.2 hbad.1))
  · refine mem_of_superset (((hL y.val.1).1.isOpen_compl.prod (hL y.val.1).2).mem_nhds
      (show (x, y) ∈ (L y.val.1)ᶜ ×ˢ L y.val.1 from
        ⟨not_le_of_gt hgt, show y.val.1 ≤ y.val.1 from le_rfl⟩)) ?_
    rintro ⟨a, b⟩ hab hbad
    have h : a.val.1 ≤ y.val.1 := hbad.1.symm ▸ (show b.val.1 ≤ y.val.1 from hab.2)
    exact hab.1 h

theorem not_normalSquare_of_eventuallyConstant {Y : Set (Index × ℤ)} (hY : IsClosed Y)
    (hlarge : Large Y)
    (hconst : ∀ f : Y → ℝ, Continuous f → ∃ c : Index, ∃ m : ℝ,
      ∀ x : Y, c < x.val.1 → f x = m) : ¬ NormalSpace (Y × Y) := by
  classical
  intro hnormal
  letI := hnormal
  have hdisj : Disjoint (diagonal Y) (sameLevel Y) :=
    Set.disjoint_left.mpr fun z hz hR => hR.2 (mem_diagonal_iff.mp hz)
  obtain ⟨u, hu0, hu1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_diagonal
    (isClosed_sameLevel Y) hdisj
  have hsection (x : Y) : Continuous (fun z : Y => u (x, z)) :=
    u.continuous.comp (continuous_const.prodMk continuous_id)
  choose cutoff value hvalue using fun x : Y => hconst (fun z => u (x, z)) (hsection x)
  have hrow (a : Index) : ∃ d : Index, ∀ x : Y, x.val.1 = a → cutoff x ≤ d := by
    let f (j : ℤ) : Index := if h : (a, j) ∈ Y then cutoff ⟨(a, j), h⟩ else a
    obtain ⟨d, hd⟩ := index_countable_bounded f
    refine ⟨d, ?_⟩
    rintro ⟨⟨b, j⟩, hx⟩ heq
    change b = a at heq
    subst b
    simpa [f, hx] using hd j
  choose upper hupper using hrow
  obtain ⟨S, hS, hfiber⟩ := stationary_unbounded_fibers hY hlarge
  obtain ⟨δ, hδS, hδ⟩ := hS ((index_isClub_acc (index_stationary_isCofinal hS)).inter
    index_cof_ne_aleph0 (index_isClub_closed_under upper))
  have hδacc : ∀ a < δ, ∃ b ∈ S, a < b ∧ b < δ := hδ.1
  have hδupper : ∀ a < δ, upper a < δ := hδ.2
  let P (k : ℤ) (a : Index) : Prop :=
    ∃ b ∈ S, a < b ∧ b < δ ∧ (b, k + (omegaTwoWalk.length b δ : ℤ)) ∈ Y
  have hlevel : ∃ k : ℤ, ∀ a < δ, P k a := by
    by_contra hn
    have hb (k : ℤ) : ∃ a, a < δ ∧ ¬ P k a := by
      have hn' : ¬ ∀ a < δ, P k a := fun h => hn ⟨k, h⟩
      obtain ⟨a, ha⟩ := not_forall.mp hn'
      exact ⟨a, Classical.not_imp.mp ha⟩
    choose c hc hbad using hb
    obtain ⟨a, ha, hca⟩ := omegaTwoWalk.locally_bounded (hfiber δ hδS).1 c hc
    obtain ⟨b, hbS, hab, hbδ⟩ := hδacc a ha
    obtain ⟨j, _, hj⟩ := (hfiber b hbS).2 0
    apply hbad (j - (omegaTwoWalk.length b δ : ℤ))
    exact ⟨b, hbS, (hca _).trans_lt hab, hbδ, by simpa using hj⟩
  obtain ⟨k, hk⟩ := hlevel
  have hnear (O : Set (Index × ℤ)) (hO : IsOpen O) (hpO : (δ, k) ∈ O) :
      ∃ a < δ, (a, k + (omegaTwoWalk.length a δ : ℤ)) ∈ O ∩ Y := by
    obtain ⟨b, hb, htail⟩ := omegaTwoWalk.isOpen_iff.mp hO (δ, k) hpO (hfiber δ hδS).1
    obtain ⟨a, _, hba, haδ, haY⟩ := hk b hb
    exact ⟨a, haδ, htail a hba haδ, haY⟩
  have hpY : (δ, k) ∈ Y := by
    rw [← hY.closure_eq]
    apply mem_closure_iff.mpr
    intro O hO hpO
    obtain ⟨a, _, ha⟩ := hnear O hO hpO
    exact ⟨(a, k + (omegaTwoWalk.length a δ : ℤ)), ha⟩
  obtain ⟨l, hl, hqY⟩ := (hfiber δ hδS).2 k
  let p : Y := ⟨(δ, k), hpY⟩
  let q : Y := ⟨(δ, l), hqY⟩
  have hpq : p ≠ q := fun h => (ne_of_gt hl) (congrArg (fun x : Y => x.val.2) h)
  let H : Set Y := {x | u (x, p) = u (x, q)}
  have hH : IsClosed H := isClosed_eq
    (u.continuous.comp (continuous_id.prodMk continuous_const))
    (u.continuous.comp (continuous_id.prodMk continuous_const))
  have hpH : p ∈ H := by
    rw [← hH.closure_eq]
    apply mem_closure_iff.mpr
    intro O hO hpO
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨a, haδ, ha⟩ := hnear V hV hpO
    let x : Y := ⟨(a, k + (omegaTwoWalk.length a δ : ℤ)), ha.2⟩
    have hx : cutoff x < δ := (hupper a x rfl).trans_lt (hδupper a haδ)
    exact ⟨x, ha.1, (hvalue x p hx).trans (hvalue x q hx).symm⟩
  have hzero : u (p, p) = (0 : ℝ) := by simpa using hu0 (mem_diagonal p)
  have hone : u (p, q) = (1 : ℝ) := by
    simpa using hu1 (show (p, q) ∈ sameLevel Y from ⟨rfl, hpq⟩)
  exact zero_ne_one (hzero.symm.trans ((show u (p, p) = u (p, q) from hpH).trans hone))

theorem isOpen_realFiber {Y : Set (Index × ℤ)} (f : Y → ℝ) (hf : Continuous f) (r : ℝ) :
    IsOpen (f ⁻¹' {r}) := by
  obtain ⟨U, hU, heq⟩ := ((IsGδ.singleton r).preimage hf).eq_iInter_nat
  rw [heq]
  exact omegaTwoWalk.isPSpace_subspace Y U hU

end

end Dowker.Walks
