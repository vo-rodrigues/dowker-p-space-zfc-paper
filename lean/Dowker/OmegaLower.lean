module

public import Dowker.OmegaOne
public import Dowker.Traces

public section

/-!
# Lower traces on `ω₁`

The lower trace of a walk between countable ordinals is a finite subset of
the ordinal at its lower endpoint. Taking its elements as countable ordinals
gives the version used by the oscillation argument.
-/

open Set Order
open scoped Ordinal

namespace Dowker.CSequence

variable (C : CSequence)

/-- The lower trace, with the countability of each of its elements recorded. -/
noncomputable def omegaLower (a b : OmegaOne) : Finset OmegaOne :=
  (C.lower a.val b.val).subtype (· < (ω₁ : Ordinal.{0}))

@[simp] theorem mem_omegaLower {a b z : OmegaOne} :
    z ∈ C.omegaLower a b ↔ z.val ∈ C.lower a.val b.val := Finset.mem_subtype

theorem omegaLower_lt {a b z : OmegaOne} (hz : z ∈ C.omegaLower a b) : z < a :=
  C.lower_lt ((C.mem_omegaLower).mp hz)

theorem omegaLower_nonempty {a b : OmegaOne} (ha : ∃ x, x < a) (hab : a < b) :
    (C.omegaLower a b).Nonempty := by
  obtain ⟨x, hx⟩ := ha
  have hapos : 0 < a.val := (bot_le : (⊥ : Ordinal.{0}) ≤ x.val).trans_lt hx
  obtain ⟨z, hz⟩ := C.lower_nonempty hapos hab b.prop
  refine ⟨⟨z, (C.lower_lt hz).trans a.prop⟩, ?_⟩
  exact (C.mem_omegaLower).mpr hz

theorem omegaLower_concat {a d b : OmegaOne} (ha : ∃ x, x < a) (had : a < d)
    (hdb : d < b) (hsep : ∀ x ∈ C.omegaLower d b, ∀ y ∈ C.omegaLower a d, x < y) :
    C.omegaLower a b = C.omegaLower d b ∪ C.omegaLower a d := by
  obtain ⟨x, hx⟩ := ha
  have hapos : 0 < a.val := (bot_le : (⊥ : Ordinal.{0}) ≤ x.val).trans_lt hx
  have hsep' (x : Ordinal.{0}) (hx : x ∈ C.lower d.val b.val)
      (y : Ordinal.{0}) (hy : y ∈ C.lower a.val d.val) : x < y :=
    hsep ⟨x, (C.lower_lt hx).trans d.prop⟩ ((C.mem_omegaLower).mpr hx)
      ⟨y, (C.lower_lt hy).trans a.prop⟩ ((C.mem_omegaLower).mpr hy)
  ext z
  simp only [Finset.mem_union, mem_omegaLower]
  rw [C.lower_concat hapos had hdb b.prop hsep', Finset.mem_union]

theorem omegaLower_tail {d : OmegaOne} (hd : ∃ x, x < d)
    (hlim : ∀ x < d, ∃ y < d, x < y) (η : OmegaOne) (hη : η < d) :
    ∃ γ < d, ∀ x, γ < x → x < d → ∀ z ∈ C.omegaLower x d, η < z := by
  have hd' : IsSuccLimit d.val := by
    rw [isSuccLimit_iff, not_isMin_iff, isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hd
      exact ⟨x.val, hx⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hlim ⟨x, hx.trans d.prop⟩ hx
      exact ⟨y.val, hxy, hy⟩
  obtain ⟨γ, hγ, htail⟩ := C.lower_tail hd' d.prop hη
  exact ⟨⟨γ, hγ.trans d.prop⟩, hγ,
    fun x hγx hxd z hz ↦ htail hγx hxd z.val ((C.mem_omegaLower).mp hz)⟩

end Dowker.CSequence
