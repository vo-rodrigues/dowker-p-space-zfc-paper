module

public import Dowker.AExtension
public import Dowker.TopologicalLemmas
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

/-! # Theorem A

A weak HFD matrix gives trace guessing. The trace space on `ω₁ × ℕ` is collectionwise
ultranormal, fails countable paracompactness and has a nonnormal square.
-/

namespace Dowker

open Set

theorem Trace.smallDowkerExists (G : Trace.Guessing) : SmallDowkerExists := by
  let _ := Trace.topology G
  let _ := Trace.t1Space G
  have hultra : CollectionwiseUltranormal Trace.Space :=
    collectionwiseUltranormal_of_discreteExtension (Trace.discreteExtension G)
  let _ := normalSpace_of_collectionwiseUltranormal hultra
  have hcard : Cardinal.mk Trace.Space = Cardinal.aleph 1 := by
    rw [Cardinal.mk_prod, cardinalMk_omegaOne, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.lift_aleph0, Cardinal.aleph_mul_aleph0]
  have hcover : (⋃ n, Trace.levels n) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine mem_iUnion.2 ⟨x.2, ?_⟩
    change x.2 ≤ x.2
    exact le_rfl
  have hncp : ¬ CountablyParacompact Trace.Space := by
    refine not_countablyParacompact_of_no_closed_shrinking Trace.levels (Trace.levels_open G)
      (fun _ _ h _ hx => hx.trans h) hcover ?_
    rintro ⟨P, hclosed, hsub, hPcover⟩
    exact Trace.no_closed_shrinking G P hclosed hsub
      (eq_univ_of_forall fun x => mem_iUnion.2 (hPcover x))
  exact ⟨Trace.Space, Trace.topology G, hcard, hultra,
    ⟨inferInstance, inferInstance, hncp⟩, Trace.not_normal_square G⟩

theorem theoremA : TheoremA := by
  rintro ⟨F, hF⟩
  obtain ⟨G⟩ := Trace.guessing_of_hfd hF
  exact Trace.smallDowkerExists G

end Dowker
