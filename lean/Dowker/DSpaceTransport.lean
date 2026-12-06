module

public import Dowker.DSpaceFiniteBound
public import Dowker.DSpaceTopology
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

@[expose] public section

/-!
# Transport of closed sets along the walks

This is the countable-family use of pressing down in the proof of Theorem D.
-/

open Set Order

namespace Dowker.Walks

section IndexLemmas

variable {I : Type} [LinearOrder I]

theorem isClub_Ici (b : I) : IsClub (Ici b) := by
  constructor
  · intro A hA hne _ z hsup
    obtain ⟨a, ha⟩ := hne
    exact (hA ha).trans (hsup.1 ha)
  · intro a
    exact ⟨max a b, le_max_right _ _, le_max_left _ _⟩

theorem IsStationary.unboundedAbove [NoMaxOrder I] {E : Set I} (hE : IsStationary E) :
    UnboundedAbove E := by
  intro a
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨c, hcE, hbc⟩ := hE (isClub_Ici b)
  exact ⟨c, hcE, hab.trans_le hbc⟩

/-- Two walks from the same sufficiently late point have the same length while the walk
between their endpoints has a fixed positive length, arbitrarily far up the index. -/
theorem equal_length_triples [Nonempty I] (W : WalkTopologyData I)
    (hbound : ∀ f : ℕ → I, ∃ b, ∀ n, f n ≤ b)
    {E : Set I} (hE : UnboundedAbove E) :
    ∃ d : ℕ, 0 < d ∧ ∀ t : I, ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E,
      t < a ∧ a < b ∧ b < c ∧ W.length a b = W.length a c ∧ W.length b c = d := by
  classical
  have hpair (a : I) : ∃ b ∈ E, ∃ c ∈ E, a < b ∧ b < c ∧ W.length a b = W.length a c := by
    have hrep (n : ℕ) : ∃ b, (∃ c ∈ E, a < c ∧ W.length a c = n) →
        b ∈ E ∧ a < b ∧ W.length a b = n := by
      by_cases h : ∃ c ∈ E, a < c ∧ W.length a c = n
      · obtain ⟨b, hb⟩ := h
        exact ⟨b, fun _ => hb⟩
      · exact ⟨a, fun h' => (h h').elim⟩
    choose b hb using hrep
    obtain ⟨u, hu⟩ := hbound b
    obtain ⟨c, hc, huc⟩ := hE (max a u)
    have hac := (le_max_left a u).trans_lt huc
    obtain ⟨hbe, hab, hlen⟩ := hb (W.length a c) ⟨c, hc, hac, rfl⟩
    exact ⟨b (W.length a c), hbe, c, hc, hab,
      ((hu _).trans (le_max_right a u)).trans_lt huc, hlen⟩
  by_contra h
  let P (d : ℕ) (t : I) : Prop := ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E,
    t < a ∧ a < b ∧ b < c ∧ W.length a b = W.length a c ∧ W.length b c = d
  have hfail (d : ℕ) : ∃ t, 0 < d → ¬ P d t := by
    by_cases hd : 0 < d
    · have hh : ¬ ∀ t, P d t := fun hf => h ⟨d, hd, hf⟩
      obtain ⟨t, ht⟩ := not_forall.mp hh
      exact ⟨t, fun _ => ht⟩
    · exact ⟨Classical.choice ‹Nonempty I›, fun hd' => (hd hd').elim⟩
  choose t ht using hfail
  obtain ⟨u, hu⟩ := hbound t
  obtain ⟨a, ha, hua⟩ := hE u
  obtain ⟨b, hb, c, hc, hab, hbc, heq⟩ := hpair a
  exact ht (W.length b c) (W.length_pos hbc)
    ⟨a, ha, b, hb, c, hc, (hu _).trans_lt hua, hab, hbc, heq, rfl⟩

end IndexLemmas

namespace WalkTopologyData

variable {I : Type} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  (W : WalkTopologyData I)

theorem transport_of_stationary (hcof : Order.cof I ≠ Cardinal.aleph0)
    (hS : IsStationary {b | W.special b}) (F : ℕ → ℕ → Set (I × ℤ))
    (hF : ∀ n m, @IsClosed _ W.topology (F n m)) :
    ∃ c : I, ∃ E : Set I, IsStationary E ∧ (∀ b ∈ E, W.special b ∧ c < b) ∧
      ∀ n m, ∀ a b : I, b ∈ E → c < a → a < b → ∀ j : ℤ,
        (a, j) ∈ F n m → (b, j - (W.length a b : ℤ)) ∈ F n m := by
  classical
  letI := W.topology
  have hlocal (b : I) (hs : W.special b) : ∃ c < b, ∀ n m j, (b, j) ∉ F n m →
      ∀ a, c < a → a < b → (a, j + (W.length a b : ℤ)) ∉ F n m := by
    have hp (i : ℕ × ℕ × ℤ) : ∃ c < b, (b, i.2.2) ∉ F i.1 i.2.1 →
        ∀ a, c < a → a < b → (a, i.2.2 + (W.length a b : ℤ)) ∉ F i.1 i.2.1 := by
      by_cases hi : (b, i.2.2) ∈ F i.1 i.2.1
      · obtain ⟨c, hc⟩ := W.has_below hs
        exact ⟨c, hc, fun h => (h hi).elim⟩
      · obtain ⟨c, hc, ht⟩ := W.isOpen_iff.mp (hF i.1 i.2.1).isOpen_compl (b, i.2.2) hi hs
        exact ⟨c, hc, fun _ => ht⟩
    choose γ hγ hpoint using hp
    obtain ⟨c, hc, hbound⟩ := W.locally_bounded hs γ hγ
    exact ⟨c, hc, fun n m j hj a ha hab => hpoint (n, m, j) hj a ((hbound _).trans_lt ha) hab⟩
  let f (b : I) : I := if hs : W.special b then (hlocal b hs).choose else b
  obtain ⟨c, hc⟩ := exists_isStationary_preimage_singleton hcof hS (f := f) (by
    intro b hb
    have hs : W.special b := hb
    simpa [f, hs] using (hlocal b hs).choose_spec.1)
  refine ⟨c, {b | W.special b} ∩ f ⁻¹' {c}, hc, ?_, ?_⟩
  · intro b hb
    have hs : W.special b := hb.1
    have hh : (hlocal b hs).choose = c := by simpa [f, hs] using hb.2
    exact ⟨hs, hh ▸ (hlocal b hs).choose_spec.1⟩
  · intro n m a b hb ha hab j hj
    by_contra hnot
    have hs : W.special b := hb.1
    have hh : (hlocal b hs).choose = c := by simpa [f, hs] using hb.2
    have h := (hlocal b hs).choose_spec.2 n m (j - (W.length a b : ℤ)) hnot a
      (hh.symm ▸ ha) hab
    exact h (by simpa using hj)

end WalkTopologyData

end Dowker.Walks
