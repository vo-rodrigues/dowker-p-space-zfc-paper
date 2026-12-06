module

public import Dowker.Statements
public import Dowker.LimitClub

@[expose] public section

/-! # Trace guessing from a weak HFD matrix

The trace ideals use a bounded part and finitely many higher traces. The nonzero limit
ordinals provide the stationary set in the construction from a weak HFD matrix.
-/

namespace Dowker
namespace Trace

open Cardinal Order Set

noncomputable section

theorem cof_ne_aleph0 : Order.cof OmegaOne ≠ ℵ₀ := cof_omegaOne_ne_aleph0

theorem exists_strict_bound {B : Set OmegaOne} (hB : B.Countable) :
    ∃ a : OmegaOne, ∀ x ∈ B, x < a := by
  obtain ⟨b, hb⟩ := bddAbove_of_countable_omegaOne hB
  obtain ⟨a, ha⟩ := exists_gt b
  exact ⟨a, fun _ hx => (hb hx).trans_lt ha⟩

theorem club_Ici (a : OmegaOne) : IsClub (Ici a) :=
  ⟨(IsUpperSet.Ici a).dirSupClosed,
    fun b => ⟨max a b, mem_Ici.mpr (le_max_left a b), le_max_right a b⟩⟩

theorem stationary_not_countable {S : Set OmegaOne} (hS : IsStationary S) : ¬ S.Countable := by
  intro hs
  obtain ⟨a, ha⟩ := exists_strict_bound hs
  obtain ⟨x, hx, hax⟩ := hS (club_Ici a)
  exact (ha x hx).not_ge hax

/-- The bounded part and finite union of higher traces that generate the trace ideal. -/
def Small (A : OmegaOne → Set OmegaOne) (δ : OmegaOne) (E : Set OmegaOne) : Prop :=
  ∃ γ < δ, ∃ F : Finset OmegaOne, (∀ η ∈ F, δ < η) ∧
    ∀ ξ ∈ E, γ < ξ → ∃ η ∈ F, ξ ∈ A η

namespace Small

variable {A : OmegaOne → Set OmegaOne} {δ : OmegaOne} {E H : Set OmegaOne}

theorem mono (hH : Small A δ H) (hEH : E ⊆ H) : Small A δ E := by
  obtain ⟨γ, hγ, F, hF, hH⟩ := hH
  exact ⟨γ, hγ, F, hF, fun x hx => hH x (hEH hx)⟩

theorem bounded {γ : OmegaOne} (hγ : γ < δ) (hE : E ⊆ Iic γ) : Small A δ E :=
  ⟨γ, hγ, ∅, by simp, fun x hx hlt => ((hlt.not_ge) (hE hx)).elim⟩

theorem empty (hδ : ∃ γ, γ < δ) : Small A δ ∅ := by
  obtain ⟨γ, hγ⟩ := hδ
  exact bounded hγ (empty_subset _)

theorem higher (hδ : ∃ γ, γ < δ) {η : OmegaOne} (hη : δ < η) (hE : E ⊆ A η) :
    Small A δ E := by
  classical
  obtain ⟨γ, hγ⟩ := hδ
  exact ⟨γ, hγ, {η}, by simpa using hη,
    fun x hx _ => ⟨η, Finset.mem_singleton_self η, hE hx⟩⟩

theorem union (hE : Small A δ E) (hH : Small A δ H) : Small A δ (E ∪ H) := by
  classical
  obtain ⟨γ, hγ, F, hF, hE⟩ := hE
  obtain ⟨ζ, hζ, G, hG, hH⟩ := hH
  refine ⟨max γ ζ, max_lt hγ hζ, F ∪ G, ?_, ?_⟩
  · intro η hη
    exact (Finset.mem_union.1 hη).elim (hF η) (hG η)
  · intro x hx hlt
    rcases hx with hx | hx
    · obtain ⟨η, hη, hxη⟩ := hE x hx ((le_max_left _ _).trans_lt hlt)
      exact ⟨η, Finset.mem_union_left _ hη, hxη⟩
    · obtain ⟨η, hη, hxη⟩ := hH x hx ((le_max_right _ _).trans_lt hlt)
      exact ⟨η, Finset.mem_union_right _ hη, hxη⟩

theorem biUnion_finset {ι : Type*} {U : ι → Set OmegaOne} (L : Finset ι)
    (hδ : ∃ γ, γ < δ) (hU : ∀ i ∈ L, Small A δ (U i)) :
    Small A δ (⋃ i ∈ (L : Set ι), U i) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.biUnion_empty]
    exact Small.empty hδ
  | @insert i L hi ih =>
    rw [Finset.coe_insert, Set.biUnion_insert]
    exact (hU _ (Finset.mem_insert_self _ _)).union
      (ih fun j hj => hU j (Finset.mem_insert_of_mem hj))

end Small

/-- The trace-guessing data required by the topological construction. -/
structure Guessing where
  stationarySet : Set OmegaOne
  trace : OmegaOne → Set OmegaOne
  stationary : IsStationary stationarySet
  positive : ∀ δ ∈ stationarySet, ∃ γ, γ < δ
  below : ∀ δ, trace δ ⊆ Iio δ
  guess : ∀ B : Set OmegaOne, ¬ B.Countable → ∃ C, IsClub C ∧
    ∀ δ ∈ stationarySet ∩ C, ¬ Small trace δ (trace δ ∩ B)

/-- The construction of trace-guessing witnesses from a weakly HFD matrix. -/
theorem guessing_of_hfd {F : OmegaOne → OmegaOne → Bool} (hF : IsHFDw F) : Nonempty Guessing := by
  classical
  let S : Set OmegaOne := {δ | IsSuccLimit δ}
  let A (δ : OmegaOne) : Set OmegaOne := {x | x < δ ∧ δ ∈ S ∧ F x δ = true}
  have hS : IsStationary S := isClub_limit_omegaOne.isStationary cof_ne_aleph0
  have hpos (δ : OmegaOne) (hδ : δ ∈ S) : ∃ γ, γ < δ :=
    ⟨⊥, (show IsSuccLimit δ from hδ).bot_lt⟩
  refine ⟨⟨S, A, hS, hpos, fun _ _ hx => hx.1, ?_⟩⟩
  intro B hB
  let N := {δ | δ ∈ S ∧ Small A δ (A δ ∩ B)}
  have hN : ¬ IsStationary N := by
    intro hN
    let cut (δ : OmegaOne) : OmegaOne := if h : δ ∈ N then h.2.choose else δ
    have hcut : ∀ δ ∈ N, cut δ < δ := by
      intro δ hδ
      simp only [cut, dite_eq_left hδ]
      exact hδ.2.choose_spec.1
    obtain ⟨γ, hγ⟩ := exists_isStationary_preimage_singleton cof_ne_aleph0 hN hcut
    have htail : ¬ (B \ Iic γ).Countable := by
      intro ht
      apply hB
      refine (ht.union (countable_Iic_omegaOne γ)).mono ?_
      intro x hx
      by_cases h : x ≤ γ
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    obtain ⟨D, hD, hDc, _, α, hα⟩ := hF (B \ Iic γ) htail
    obtain ⟨b, hb⟩ := exists_strict_bound hDc
    obtain ⟨δ, hδ, hδbound⟩ := hγ (club_Ici (max b α))
    have heq : cut δ = γ := hδ.2
    have hchoose : hδ.1.2.choose = γ := by simpa [cut, dite_eq_left hδ.1] using heq
    obtain ⟨T, hT, hcover⟩ := hδ.1.2.choose_spec.2
    obtain ⟨x, hxD, hx⟩ := hα (insert δ T)
      (fun η hη => by
        have hαδ : α ≤ δ := (le_max_right b α).trans hδbound
        rcases Finset.mem_insert.mp hη with rfl | hη
        · exact hαδ
        · exact hαδ.trans (hT _ hη).le)
      (fun η => if η = δ then true else false)
    have hxδ : x < δ := (hb x hxD).trans_le ((le_max_left b α).trans hδbound)
    have hFxδ : F x δ = true := by simpa using hx δ (Finset.mem_insert_self _ _)
    have hxγ : γ < x := lt_of_not_ge (hD hxD).2
    have hxcut : hδ.1.2.choose < x := by rwa [hchoose]
    obtain ⟨η, hη, hxη⟩ := hcover x ⟨⟨hxδ, hδ.1.1, hFxδ⟩, (hD hxD).1⟩ hxcut
    have hFxη : F x η = false := by
      simpa [(hT η hη).ne'] using hx η (Finset.mem_insert_of_mem hη)
    exact Bool.false_ne_true (hFxη.symm.trans hxη.2.2)
  obtain ⟨C, hC, hNC⟩ := not_isStationary_iff.mp hN
  exact ⟨C, hC, fun δ hδ hsmall => Set.disjoint_left.mp hNC ⟨hδ.1, hsmall⟩ hδ.2⟩

end
end Trace
end Dowker
