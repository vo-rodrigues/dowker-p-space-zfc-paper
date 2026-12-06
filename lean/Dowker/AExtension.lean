module

public import Dowker.ALevels

@[expose] public section

/-! # Extending discrete-valued maps on the trace space

On each countable initial segment, thin the traces to disjoint sets modulo the trace
ideals. The corresponding parent map gives a retraction by following an orbit until it
reaches the closed set. Outside a sufficiently large initial segment, a continuous map
into a discrete space is constant.
-/

namespace Dowker.Trace

open Cardinal Function Set

noncomputable section

private theorem thin_traces (G : Guessing) (β : OmegaOne) :
    ∃ T : Iic β → Set OmegaOne,
      (∀ δ, T δ ⊆ G.trace δ) ∧ Pairwise (fun δ η => Disjoint (T δ) (T η)) ∧
      ∀ δ : Iic β, (δ : OmegaOne) ∈ G.stationarySet →
        Small G.trace δ (G.trace δ \ T δ) := by
  classical
  letI : Countable (Iic β) := countable_Iic_omegaOne β
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Iic β)
  let Earlier (δ : Iic β) := {η : Iic β // code η < code δ}
  let previous (δ : Iic β) : Set OmegaOne := ⋃ η : Earlier δ, G.trace η.1
  let T (δ : Iic β) := G.trace δ \ previous δ
  refine ⟨T, fun _ _ h => h.1, ?_, ?_⟩
  · intro δ η hne
    apply disjoint_left.2
    intro ξ hξδ hξη
    rcases lt_or_gt_of_ne (hcode.ne hne) with hlt | hlt
    · exact hξη.2 (mem_iUnion.2 ⟨⟨δ, hlt⟩, hξδ.1⟩)
    · exact hξδ.2 (mem_iUnion.2 ⟨⟨η, hlt⟩, hξη.1⟩)
  · intro δ hδ
    let encode (η : Earlier δ) : Fin (code δ) := ⟨code η.1, η.2⟩
    letI : Finite (Earlier δ) := Finite.of_injective encode (fun _ _ h =>
      Subtype.ext (hcode (congrArg Fin.val h)))
    letI : Fintype (Earlier δ) := Fintype.ofFinite _
    have smallEarlier (η : Earlier δ) : Small G.trace δ (G.trace δ ∩ G.trace η.1) := by
      have hne : (η.1 : OmegaOne) ≠ δ := fun he =>
        η.2.ne (congrArg code (Subtype.ext he))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Small.bounded h (fun x hx => mem_Iic.mpr
          (show x < (η.1 : OmegaOne) from G.below η.1 hx.2).le)
      · exact Small.higher (G.positive δ hδ) h inter_subset_right
    have hsmall : Small G.trace δ (⋃ η : Earlier δ, G.trace δ ∩ G.trace η.1) := by
      simpa using Small.biUnion_finset (A := G.trace) (δ := (δ : OmegaOne))
        (U := fun η : Earlier δ => G.trace δ ∩ G.trace η.1) Finset.univ (G.positive δ hδ)
        (fun η _ => smallEarlier η)
    refine hsmall.mono ?_
    intro x hx
    have hxprev : x ∈ previous δ := by
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    obtain ⟨η, hη⟩ := mem_iUnion.1 hxprev
    exact mem_iUnion.2 ⟨η, hx.1, hη⟩

/-- Follow the orbit of `x` to `F`, or use a fixed value if the orbit misses `F`. -/
private def orbitValue {X : Type*} {F : Set X} (base : F) (p : X → X) (x : X) : F := by
  classical
  exact if h : ∃ n : ℕ, (p^[n]) x ∈ F then ⟨(p^[h.choose]) x, h.choose_spec⟩ else base

private theorem orbitValue_of_hit {X : Type*} {F : Set X} (base : F) (p : X → X)
    (hfix : ∀ x ∈ F, p x = x) {x : X} {n : ℕ} (hn : (p^[n]) x ∈ F) :
    orbitValue base p x = ⟨(p^[n]) x, hn⟩ := by
  classical
  have h : ∃ k : ℕ, (p^[k]) x ∈ F := ⟨n, hn⟩
  rw [orbitValue, dite_eq_left h]
  apply Subtype.ext
  change (p^[h.choose]) x = (p^[n]) x
  have same (a b : ℕ) (hab : a ≤ b) (ha : (p^[a]) x ∈ F) : (p^[b]) x = (p^[a]) x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm a k, Function.iterate_add_apply, Function.iterate_fixed (hfix _ ha)]
  rcases le_total h.choose n with hle | hle
  · exact (same _ _ hle h.choose_spec).symm
  · exact same _ _ hle hn

private theorem orbitValue_step {X : Type*} {F : Set X} (base : F) (p : X → X)
    (hfix : ∀ x ∈ F, p x = x) {x : X} (hx : x ∉ F) :
    orbitValue base p x = orbitValue base p (p x) := by
  classical
  by_cases h : ∃ n : ℕ, (p^[n]) (p x) ∈ F
  · obtain ⟨n, hn⟩ := h
    have hn' : (p^[n + 1]) x ∈ F := by rwa [Function.iterate_succ_apply]
    apply Subtype.ext
    simpa only [orbitValue_of_hit base p hfix hn', orbitValue_of_hit base p hfix hn] using
      Function.iterate_succ_apply p n x
  · have hx' : ¬ ∃ n : ℕ, (p^[n]) x ∈ F := by
      rintro ⟨n, hn⟩
      cases n with
      | zero => exact hx hn
      | succ n => exact h ⟨n, by simpa only [Function.iterate_succ_apply] using hn⟩
    simp [orbitValue, h, hx']

private theorem closed_fibers (G : Guessing) {F : Set Space}
    (hF : @IsClosed Space (topology G) F) {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (f : F → I) (hf : letI := topology G; Continuous f) (U : Set I) :
    @IsClosed Space (topology G) ((Subtype.val : F → Space) '' (f ⁻¹' U)) := by
  letI := topology G
  exact hF.isClosedMap_subtype_val _ ((isClosed_discrete U).preimage hf)

private theorem discrete_constancy (G : Guessing) {F : Set Space}
    (hF : @IsClosed Space (topology G) F) {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [Nonempty I] (f : F → I) (hf : letI := topology G; Continuous f) :
    ∃ (E : Set Space) (i : I), E.Countable ∧ ∀ x : F, x.val ∉ E → f x = i := by
  classical
  letI := topology G
  let V (U : Set I) : Set Space := (Subtype.val : F → Space) '' (f ⁻¹' U)
  have hV (U : Set I) : IsClosed (V U) := closed_fibers G hF f hf U
  have hdisj {U W : Set I} (h : Disjoint U W) : Disjoint (V U) (V W) := by
    apply disjoint_left.2
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy : y = x := Subtype.ext heq
    exact disjoint_left.1 h hx (hxy ▸ hy)
  have hcount : (range f).Countable := by
    by_contra h
    letI : Uncountable (range f) := not_countable_iff.1 h
    obtain ⟨e⟩ : Nonempty ((range f) ≃ (range f) × Bool) := by
      simp [← Cardinal.eq, mul_two]
    let j (b : Bool) (a : range f) : I := (e.symm (a, b)).val
    have hinj (b : Bool) : Injective (j b) := fun a a' eq =>
      congrArg Prod.fst (e.symm.injective (Subtype.ext eq))
    have hdis : Disjoint (range (j false)) (range (j true)) := by
      apply disjoint_left.2
      rintro _ ⟨a, rfl⟩ ⟨a', he⟩
      exact Bool.false_ne_true (congrArg Prod.snd (e.symm.injective (Subtype.ext he))).symm
    have hVuncountable (b : Bool) : ¬ (V (range (j b))).Countable := by
      intro hc
      have hsubset : f ⁻¹' range (j b) ⊆ (Subtype.val : F → Space) ⁻¹' V (range (j b)) := by
        intro x hx
        change (x : Space) ∈ (Subtype.val : F → Space) '' (f ⁻¹' range (j b))
        exact ⟨x, hx, rfl⟩
      have hc' : (f ⁻¹' range (j b)).Countable :=
        (hc.preimage Subtype.val_injective).mono hsubset
      have hr : (range (j b)).Countable := (hc'.image f).mono (by
        rintro _ ⟨a, rfl⟩
        obtain ⟨x, hx⟩ := (e.symm (a, b)).property
        exact ⟨x, ⟨a, hx.symm⟩, hx⟩)
      haveI : Countable (range (j b)) := hr
      have hsub : Injective (fun a : range f => (⟨j b a, ⟨a, rfl⟩⟩ : range (j b))) :=
        fun _ _ eq => hinj b (congrArg (fun a : range (j b) => (a : I)) eq)
      exact h hsub.countable
    rcases one_countable_of_disjoint_closed G (hV _) (hV _) (hdisj hdis) with hc | hc
    · exact hVuncountable false hc
    · exact hVuncountable true hc
  by_cases hlarge : ∃ i : I, ¬ (V {i}).Countable
  · obtain ⟨i, hi⟩ := hlarge
    have hsmall : (V ({i}ᶜ)).Countable := by
      rcases one_countable_of_disjoint_closed G (hV {i}) (hV ({i}ᶜ))
          (hdisj disjoint_compl_right) with h | h
      · exact (hi h).elim
      · exact h
    refine ⟨V ({i}ᶜ), i, hsmall, fun x hx => ?_⟩
    by_contra h
    exact hx ⟨x, h, rfl⟩
  · letI : Countable (range f) := hcount
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have hc (a : range f) : (V {a.val}).Countable := by
      by_contra h
      exact hlarge ⟨a, h⟩
    have hFc : F.Countable := (countable_iUnion hc).mono (by
      intro x hx
      exact mem_iUnion.2 ⟨⟨f ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩)
    exact ⟨F, i, hFc, fun x hx => (hx x.2).elim⟩

/-- Every continuous discrete-valued map on a closed subspace extends. -/
theorem discreteExtension (G : Guessing) : letI := topology G;
    ∀ (F : Set Space), IsClosed F →
      ∀ {I : Type 1} [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]
        (f : F → I), Continuous f → ∃ g : Space → I, Continuous g ∧ ∀ x : F, g x = f x := by
  classical
  letI := topology G
  intro F hF I _ _ _ f hf
  by_cases hne : F.Nonempty
  swap
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨fun _ => i, continuous_const, fun x => (hne ⟨x, x.2⟩).elim⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨E, i, hE, hconst⟩ := discrete_constancy G hF f hf
  obtain ⟨β, hβ⟩ := exists_strict_bound (hE.image Prod.fst)
  obtain ⟨T, hTsub, hTdisj, hTsmall⟩ := thin_traces G β
  let Next (x y : Space) : Prop := ∃ hy : y.1 ≤ β, x.2 + 1 = y.2 ∧ x.1 ∈ T ⟨y.1, hy⟩
  have hunique {x y y' : Space} (hy : Next x y) (hy' : Next x y') : y = y' := by
    obtain ⟨hyβ, hlev, hx⟩ := hy
    obtain ⟨hy'β, hlev', hx'⟩ := hy'
    refine Prod.ext ?_ (hlev.symm.trans hlev')
    by_contra h
    exact disjoint_left.1 (hTdisj (fun he => h (congrArg Subtype.val he))) hx hx'
  let parent (x : Space) : Space :=
    if x ∈ F then x else if h : ∃ y, Next x y then h.choose else x
  have hfix (x : Space) (hx : x ∈ F) : parent x = x := ite_eq_left hx
  have hparent {x y : Space} (hx : x ∉ F) (hxy : Next x y) : parent x = y := by
    have h : ∃ y, Next x y := ⟨y, hxy⟩
    simpa only [parent, ite_eq_right hx, dite_eq_left h] using hunique h.choose_spec hxy
  let r := orbitValue ⟨z, hz⟩ parent
  have hrfix (x : Space) (hx : x ∈ F) : r x = ⟨x, hx⟩ := orbitValue_of_hit _ _ hfix (n := 0) hx
  have hrstep {x y : Space} (hx : x ∉ F) (hxy : Next x y) : r x = r y := by
    have hh := orbitValue_step ⟨z, hz⟩ parent hfix hx
    rwa [hparent hx hxy] at hh
  let g (x : Space) : I := if x.1 ≤ β then f (r x) else i
  have hext (x : F) : g x = f x := by
    by_cases h : x.val.1 ≤ β
    · simp only [g, ite_eq_left h, hrfix x.val x.2]
    · simpa only [g, ite_eq_right h] using
        (hconst x (fun hx => h (hβ _ ⟨x.val, hx, rfl⟩).le)).symm
  refine ⟨g, continuous_iff_isClosed.2 ?_, hext⟩
  intro U _
  let H : Set Space := (Subtype.val : F → Space) '' (f ⁻¹' U)
  have hH := closed_fibers G hF f hf U
  apply (isClosed_iff G _).2
  intro δ hδ n hy
  by_cases hδβ : δ ≤ β
  · have hyH : (δ, n + 1) ∉ H := by
      rintro ⟨w, hw, heq⟩
      apply hy
      change g (δ, n + 1) ∈ U
      rw [← heq, hext w]
      exact hw
    refine ((hTsmall ⟨δ, hδβ⟩ hδ).union ((isClosed_iff G H).1 hH δ hδ n hyH)).mono ?_
    intro ξ hξ
    by_cases hξT : ξ ∈ T ⟨δ, hδβ⟩
    swap
    · exact Or.inl ⟨hξ.1, hξT⟩
    right
    refine ⟨hξ.1, ?_⟩
    have hxβ : ξ ≤ β := (G.below δ (hTsub _ hξT)).le.trans hδβ
    by_cases hξF : (ξ, n) ∈ F
    · refine ⟨⟨(ξ, n), hξF⟩, ?_, rfl⟩
      have hmem : g (ξ, n) ∈ U := hξ.2
      rwa [hext (⟨(ξ, n), hξF⟩ : F)] at hmem
    · have heq : r (ξ, n) = r (δ, n + 1) := hrstep hξF ⟨hδβ, rfl, hξT⟩
      exfalso
      apply hy
      change g (δ, n + 1) ∈ U
      have hmem : g (ξ, n) ∈ U := hξ.2
      simpa only [g, ite_eq_left hxβ, ite_eq_left hδβ, heq] using hmem
  · refine Small.bounded (lt_of_not_ge hδβ) ?_
    intro ξ hξ
    by_cases hξβ : ξ ≤ β
    · exact mem_Iic.mpr hξβ
    · exfalso
      apply hy
      change g (δ, n + 1) ∈ U
      have hmem : g (ξ, n) ∈ U := hξ.2
      simpa only [g, ite_eq_right hξβ, ite_eq_right hδβ] using hmem

end
end Dowker.Trace
