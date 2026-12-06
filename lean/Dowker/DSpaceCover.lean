module

public import Dowker.DWalks
public import Dowker.DSpaceTransport
public import Dowker.TopologicalLemmas

@[expose] public section

/-!
# The large closed subspace and its increasing height cover
-/

open Filter Set Order

namespace Dowker.Walks

noncomputable section

/-- The walk topology of the manuscript on `ω₂ × ℤ`. -/
def omegaTwoWalk : WalkTopologyData Index where
  special := Special
  length := indexCSequence.length
  length_self := indexCSequence.length_self
  length_pos := indexCSequence.length_pos
  has_below := special_has_below
  factor := indexCSequence.length_factor
  locally_bounded := special_countable_bounded

local instance : TopologicalSpace (Index × ℤ) := omegaTwoWalk.topology

/-- The condition on the closed subspace obtained from the maximal finite family. -/
def ClosedIndivisible (Y : Set (Index × ℤ)) : Prop :=
  ∀ F G : Set (Index × ℤ), IsClosed F → IsClosed G → F ⊆ Y → G ⊆ Y →
    Disjoint F G → Large F → Large G → False

theorem exists_closed_indivisible : ∃ Y : Set (Index × ℤ), IsClosed Y ∧ Large Y ∧ ClosedIndivisible Y := by
  haveI : Nonempty Index := by
    obtain ⟨a, _⟩ := special_isStationary.nonempty
    exact ⟨a⟩
  apply exists_large_closed_indivisible omegaTwoWalk.length
  · intro F hF
    obtain ⟨c, E, hE, _, htr⟩ := omegaTwoWalk.transport_of_stationary index_cof_ne_aleph0
      special_isStationary F hF
    obtain ⟨d, hd⟩ := exists_gt c
    exact ⟨d, E, IsStationary.unboundedAbove hE,
      fun n m a b hb ha hab j hj => htr n m a b hb (hd.trans_le ha) hab j hj⟩
  · intro E hE
    exact equal_length_triples omegaTwoWalk index_countable_bounded hE

/-- For a stationary set of first coordinates, the closed large set has points at
arbitrarily low integer heights. -/
theorem stationary_unbounded_fibers {Y : Set (Index × ℤ)} (hY : IsClosed Y) (hlarge : Large Y) :
    ∃ S : Set Index, IsStationary S ∧ ∀ b ∈ S, Special b ∧ ∀ k : ℤ, ∃ j < k, (b, j) ∈ Y := by
  obtain ⟨c, E, hE, hEs, htr⟩ := omegaTwoWalk.transport_of_stationary index_cof_ne_aleph0
    special_isStationary (fun _ _ => Y) (fun _ _ => hY)
  obtain ⟨a₀, j₀, h₀, hca₀⟩ := hlarge.exists_point_above c
  let C : Set Index := {b | ∀ a < b, ∃ e ∈ E, a < e ∧ e < b} ∩ Ioi a₀
  have hC : IsClub C := (index_isClub_acc (index_stationary_isCofinal hE)).inter
    index_cof_ne_aleph0 (index_isClub_Ioi a₀)
  refine ⟨E ∩ C, index_stationary_inter_club hE hC, ?_⟩
  intro b hb
  refine ⟨(hEs b hb.1).1, ?_⟩
  have points : ∀ n : ℕ, ∃ a, ∃ j : ℤ, c < a ∧ a < b ∧ (a, j) ∈ Y ∧ j ≤ j₀ - n := by
    intro n
    induction n with
    | zero => exact ⟨a₀, j₀, hca₀, hb.2.2, h₀, by simp⟩
    | succ n ih =>
      obtain ⟨a, j, hca, hab, hj, hjle⟩ := ih
      obtain ⟨e, he, hae, heb⟩ := hb.2.1 a hab
      refine ⟨e, j - omegaTwoWalk.length a e, hca.trans hae, heb, htr 0 0 a e he hca hae j hj, ?_⟩
      have hpos := omegaTwoWalk.length_pos hae
      omega
  intro k
  obtain ⟨n, hn⟩ := exists_nat_gt (j₀ - k)
  obtain ⟨a, j, hca, hab, hj, hjle⟩ := points n
  refine ⟨j - omegaTwoWalk.length a b, ?_, htr 0 0 a b hb.1 hca hab j hj⟩
  have hpos := omegaTwoWalk.length_pos hab
  omega

theorem not_countablyParacompact_of_closed_indivisible {Y : Set (Index × ℤ)}
    (hY : IsClosed Y) (hlarge : Large Y) (hIndiv : ClosedIndivisible Y) :
    ¬ CountablyParacompact Y := by
  classical
  let U (n : ℕ) : Set Y := {x | -(n : ℤ) ≤ x.val.2}
  have hU (n : ℕ) : IsOpen (U n) := (omegaTwoWalk.isOpen_height (-(n : ℤ))).preimage continuous_subtype_val
  have hmono : Monotone U := by
    intro n m hnm x hx
    have hcast : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hnm
    exact (neg_le_neg hcast).trans (show -(n : ℤ) ≤ x.val.2 from hx)
  have hcover : (⋃ n, U n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (-x.val.2)
    exact mem_iUnion.mpr ⟨n, by show -(n : ℤ) ≤ x.val.2; omega⟩
  obtain ⟨S, hS, hfiber⟩ := stationary_unbounded_fibers hY hlarge
  have hcomplement (n : ℕ) : Large (Subtype.val '' (U n)ᶜ) := by
    intro a
    obtain ⟨b, hbS, hab⟩ := IsStationary.unboundedAbove hS a
    obtain ⟨j, hj, hjY⟩ := (hfiber b hbS).2 (-(n : ℤ))
    exact ⟨b, ⟨(b, j), ⟨⟨(b, j), hjY⟩, not_le_of_gt hj, rfl⟩, rfl⟩, hab⟩
  apply not_countablyParacompact_of_no_closed_shrinking U hU hmono hcover
  rintro ⟨P, hP, hPU, hPcover⟩
  let e : Y → Index × ℤ := Subtype.val
  have hclosed (n : ℕ) : IsClosed (e '' P n) := hY.isClosedEmbedding_subtypeVal.isClosedMap _ (hP n)
  have hsmall (n : ℕ) : ¬ Large (e '' P n) := by
    intro hlargeP
    apply hIndiv (e '' P n) (e '' (U n)ᶜ) (hclosed n)
      (hY.isClosedEmbedding_subtypeVal.isClosedMap _ (hU n).isClosed_compl)
      (by rintro _ ⟨x, _, rfl⟩; exact x.property)
      (by rintro _ ⟨x, _, rfl⟩; exact x.property) _ hlargeP (hcomplement n)
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h : y = x := Subtype.ext hyx
    exact hy (h.symm ▸ hPU n hx)
  have hbounded (n : ℕ) : ∃ b : Index, ∀ x ∈ e '' P n, x.1 ≤ b := by
    have h : BddAbove (Prod.fst '' (e '' P n)) :=
      not_not.mp (fun h => hsmall n (not_bddAbove_iff.mp h))
    obtain ⟨b, hb⟩ := h
    exact ⟨b, fun x hx => hb ⟨x, hx, rfl⟩⟩
  choose c hc using hbounded
  obtain ⟨b, hb⟩ := index_countable_bounded c
  obtain ⟨a, j, hj, hba⟩ := hlarge.exists_point_above b
  obtain ⟨n, hn⟩ := hPcover ⟨(a, j), hj⟩
  exact (not_le_of_gt hba) ((hc n (a, j) ⟨⟨(a, j), hj⟩, hn, rfl⟩).trans (hb n))

end

end Dowker.Walks
