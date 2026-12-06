module

public import Dowker.MooreData
public import Dowker.OscillationProfiles
public import Dowker.OscillationRuns

public section

/-!
# Moore's oscillation theorem for singletons

The reflection argument in Lemma 4.4 of Moore's *A solution to the L space
problem* uses only countably many restrictions at each ordinal. Reflecting
these restrictions on a club gives the two trace extensions directly.
-/

open Set

namespace Dowker

variable {X : Type*} [LinearOrder X]

private def ColumnProfile (d : OscillationData X) (η : X) :=
  {f : Set.Iio η → ℕ // ∃ b, η ≤ b ∧ f = fun x : Set.Iio η ↦ d.e b x}

private instance (d : OscillationData X) (η : X) : Countable (ColumnProfile d η) :=
  (d.eCountable η).to_subtype

private def profileOf (d : OscillationData X) {η b : X} (h : η ≤ b) : ColumnProfile d η :=
  ⟨fun x ↦ d.e b x, b, h, rfl⟩

private def profileWitness (d : OscillationData X) (A : Set X) (η : X)
    (p : ColumnProfile d η) : Set X :=
  {a | a ∈ A ∧ ∀ x : Set.Iio η, d.e a x = p.1 x}

private def ExtensionProfile (d : OscillationData X) (γ : X) :=
  Σ η : Set.Iic γ, Finset (Set.Iio η.1) × ColumnProfile d η.1 × Option (ColumnProfile d η.1)

private theorem countable_extensionProfile (d : OscillationData X)
    (hIio : ∀ a : X, (Set.Iio a).Countable) (γ : X) : Countable (ExtensionProfile d γ) := by
  have hc : (Set.Iic γ).Countable := by
    rw [← Set.Iio_union_right]
    exact (hIio γ).union (Set.countable_singleton γ)
  let _ : Countable (Set.Iic γ) := hc.to_subtype
  let _ (η : Set.Iic γ) : Countable (Set.Iio η.1) := (hIio η.1).to_subtype
  unfold ExtensionProfile
  infer_instance

private def extensionWitness (d : OscillationData X) (A B : Set X) (γ : X)
    (p : ExtensionProfile d γ) : Set X :=
  {ν | γ < ν ∧ ∃ b ∈ B, ν < b ∧
    d.L ν b = p.2.1.map (Function.Embedding.subtype _) ∧
    (∀ x : Set.Iio p.1.1, d.e b x = p.2.2.1.1 x) ∧
    (∀ x, γ < x → x < ν → ∀ z ∈ d.L x ν, p.1.1 < z) ∧
    ∀ f ∈ p.2.2.2, ∃ a ∈ A, ν < a ∧
      (∀ x : Set.Iio p.1.1, d.e a x = f.1 x) ∧
      ∀ x, p.1.1 ≤ x → x < ν → d.e a x = d.e b x}

private theorem finite_lt_bound {s : Set X} (hs : s.Finite) {δ : X}
    (hne : ∃ x, x < δ) (hlim : ∀ x < δ, ∃ y < δ, x < y)
    (hsub : s ⊆ Set.Iio δ) : ∃ η < δ, ∀ x ∈ s, x < η := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | @insert x s hx hs ih =>
    obtain ⟨η, hη, hbound⟩ := ih (fun _ hy ↦ hsub (Set.mem_insert_of_mem _ hy))
    obtain ⟨y, hy, hxy⟩ := hlim x (hsub (Set.mem_insert x s))
    refine ⟨max η y, max_lt hη hy, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hxy.trans_le (le_max_right _ _)
    · exact (hbound z hz).trans_le (le_max_left _ _)

private theorem coherent_on_tail (d : OscillationData X) {δ : X}
    (hne : ∃ x, x < δ) (hlim : ∀ x < δ, ∃ y < δ, x < y)
    {a b : X} (ha : δ ≤ a) (hb : δ ≤ b) :
    ∃ η < δ, ∀ x, η ≤ x → x < δ → d.e a x = d.e b x := by
  obtain ⟨η, hη, h⟩ := finite_lt_bound (d.eCoherent ha hb) hne hlim (fun _ hx ↦ hx.1)
  refine ⟨η, hη, fun x hx hxδ ↦ ?_⟩
  by_contra he
  exact (not_lt_of_ge hx) (h x ⟨hxδ, he⟩)

private theorem extend_lower_trace
    (d : OscillationData X) (A B : Set X) {δ a b η : X}
    (hreflect : ∀ γ < δ, ∀ p : ExtensionProfile d γ,
      δ ∈ extensionWitness d A B γ p → ¬ BddAbove (extensionWitness d A B γ p))
    (hne : ∃ x, x < δ) (hlim : ∀ x < δ, ∃ y < δ, x < y)
    (ha : a ∈ A) (hb : b ∈ B) (hda : δ < a) (hdb : δ < b) (hη : η < δ)
    (htrace : ∀ x ∈ d.L δ b, x < η) (R : Bool)
    (hEq : R = false → ∀ x, η ≤ x → x < δ → d.e a x = d.e b x)
    (hGrow : R = true → ProfileExtension d.e A η ∧
      ∃ η₀ < η, ∀ x ∈ d.L δ b, x < η₀) :
    ∃ a' ∈ A, ∃ b' ∈ B, δ < a' ∧ δ < b' ∧ ∃ F : Finset X,
      F.Nonempty ∧ (∀ x ∈ d.L δ b, ∀ y ∈ F, x < y) ∧ d.L δ b' = d.L δ b ∪ F ∧
      Set.EqOn (d.e a') (d.e a) ↑(d.L δ b) ∧ Set.EqOn (d.e b') (d.e b) ↑(d.L δ b) ∧
      ∀ x ∈ F, if R then d.e b' x < d.e a' x else d.e a' x = d.e b' x := by
  classical
  obtain ⟨γ₀, hγ₀, htail₀⟩ := d.traceTail hne hlim η hη
  let γ := max η γ₀
  have hγ : γ < δ := max_lt hη hγ₀
  have htail (x : X) (hx : γ < x) : x < δ → ∀ z ∈ d.L x δ, η < z :=
    htail₀ x ((le_max_right η γ₀).trans_lt hx)
  let trace : Finset (Set.Iio η) := (d.L δ b).subtype (· < η)
  have hmap : trace.map (Function.Embedding.subtype _) = d.L δ b := by
    ext x
    simp only [trace, Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, htrace x hx⟩, hx, rfl⟩
  let pa := profileOf d (hη.le.trans hda.le)
  let pb := profileOf d (hη.le.trans hdb.le)
  let opt := if R then none else some pa
  let p : ExtensionProfile d γ := ⟨⟨η, le_max_left _ _⟩, trace, pb, opt⟩
  have hδ : δ ∈ extensionWitness d A B γ p := by
    refine ⟨hγ, b, hb, hdb, hmap.symm, fun _ ↦ rfl, htail, ?_⟩
    intro f hf
    cases R
    · have hf' : f = pa := by simpa [p, opt, eq_comm] using hf
      subst f
      exact ⟨a, ha, hda, fun _ ↦ rfl, hEq rfl⟩
    · simp [p, opt] at hf
  obtain ⟨ν, hν, hδν⟩ := not_bddAbove_iff.mp (hreflect γ hγ p hδ) δ
  obtain ⟨_, b', hb', hνb', htrace', hpb', htail', hopt⟩ := hν
  let F := d.L δ ν
  have hF : F.Nonempty := d.traceNonempty hne hδν
  have hηF : ∀ y ∈ F, η < y := htail' δ hγ hδν
  have hsep (x : X) (hx : x ∈ d.L δ b) (y : X) (hy : y ∈ F) : x < y :=
    (htrace x hx).trans (hηF y hy)
  have hprefix : d.L ν b' = d.L δ b := htrace'.trans hmap
  have hnew : d.L δ b' = d.L δ b ∪ F := calc
    _ = d.L ν b' ∪ F := d.traceConcat hne hδν hνb' (by rw [hprefix]; exact hsep)
    _ = _ := by rw [hprefix]
  have hB : Set.EqOn (d.e b') (d.e b) ↑(d.L δ b) :=
    fun x hx ↦ hpb' ⟨x, htrace x hx⟩
  suffices ∃ a' ∈ A, δ < a' ∧ Set.EqOn (d.e a') (d.e a) ↑(d.L δ b) ∧
      ∀ x ∈ F, if R then d.e b' x < d.e a' x else d.e a' x = d.e b' x by
    obtain ⟨a', ha', hδa', hA, hcomp⟩ := this
    exact ⟨a', ha', b', hb', hδa', hδν.trans hνb', F, hF, hsep, hnew, hA, hB, hcomp⟩
  cases R
  · have hpa : pa ∈ opt := by simp [opt]
    obtain ⟨a', ha', hνa', hpa', heq⟩ := hopt pa hpa
    refine ⟨a', ha', hδν.trans hνa', fun x hx ↦ hpa' ⟨x, htrace x hx⟩, ?_⟩
    intro x hx
    exact heq x (hηF x hx).le ((d.traceBelow (a := δ) (b := ν) hx).trans hδν)
  · let n := F.sup (d.e b')
    obtain ⟨hExtension, η₀, hη₀, hbound⟩ := hGrow rfl
    obtain ⟨a', ha', hδa', hagree, hlarge⟩ :=
      hExtension ha (hη.le.trans hda.le) hη₀ δ n F
        (fun x hx ↦ (hηF x hx).le)
    refine ⟨a', ha', hδa', fun x hx ↦ hagree x (hbound x hx), ?_⟩
    intro x hx
    exact (Finset.le_sup (f := d.e b') hx).trans_lt (hlarge x hx).2

variable [WellFoundedLT X] [NoMaxOrder X] [IsRegularCardinalOrder X]

/-- The singleton case of Moore's oscillation theorem. For two uncountable
sets, there exists a row with a consecutive run of any prescribed finite length. -/
theorem OscillationData.exists_finite_runs (d : OscillationData X)
    (hcof : Order.cof X ≠ Cardinal.aleph0) (hIio : ∀ x : X, (Set.Iio x).Countable)
    (A B : Set X) (hA : ¬ A.Countable) (hB : ¬ B.Countable) (n : ℕ) :
    ∃ a ∈ A, ∃ b : Fin (n + 1) → X, (∀ j, b j ∈ B ∧ a < b j) ∧
      ∀ j, oscCount (d.e a) (d.e (b j)) (d.L a (b j)) =
        oscCount (d.e a) (d.e (b 0)) (d.L a (b 0)) + j.val := by
  classical
  have hUnbounded (S : Set X) (hS : ¬ S.Countable) : ¬ BddAbove S := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hxy⟩ := exists_gt x
    apply hS
    exact (hIio y).mono fun _ hz ↦ (hx hz).trans_lt hxy
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h ↦ hA (h ▸ Set.countable_empty))
  obtain ⟨a₀, _⟩ := hAne
  obtain ⟨E, hE, hEwork⟩ := exists_isClub_profileExtension hcof d.e A d.eFinite d.eCountable
  obtain ⟨CA, hCA, hreflA⟩ := isClub_reflection hcof (profileWitness d A)
  let _ (γ : X) : Countable (ExtensionProfile d γ) := countable_extensionProfile d hIio γ
  obtain ⟨CB, hCB, hreflB⟩ := isClub_reflection hcof (extensionWitness d A B)
  have hE' := isClub_limit_points hcof hE.isCofinal.not_bddAbove
  have hC := hCA.inter hcof (hCB.inter hcof hE')
  obtain ⟨δ, ⟨hδA, hδB, hδE⟩, ha₀δ⟩ := not_bddAbove_iff.mp hC.isCofinal.not_bddAbove a₀
  have hne : ∃ x, x < δ := ⟨a₀, ha₀δ⟩
  have hlim : ∀ x < δ, ∃ y < δ, x < y := fun x hx ↦ by
    obtain ⟨y, _, hxy, hyδ⟩ := hδE x hx
    exact ⟨y, hyδ, hxy⟩
  have hExtend {a b : X} (ha : a ∈ A) (hb : b ∈ B) (hda : δ < a) (hdb : δ < b)
      (R : Bool) : ∃ a' ∈ A, ∃ b' ∈ B, δ < a' ∧ δ < b' ∧ ∃ F : Finset X,
      F.Nonempty ∧ (∀ x ∈ d.L δ b, ∀ y ∈ F, x < y) ∧ d.L δ b' = d.L δ b ∪ F ∧
      Set.EqOn (d.e a') (d.e a) ↑(d.L δ b) ∧ Set.EqOn (d.e b') (d.e b) ↑(d.L δ b) ∧
      ∀ x ∈ F, if R then d.e b' x < d.e a' x else d.e a' x = d.e b' x := by
    have hbRefl (γ : X) (hγ : γ < δ) (p : ExtensionProfile d γ)
        (h : δ ∈ extensionWitness d A B γ p) : ¬ BddAbove (extensionWitness d A B γ p) := by
      exact (hreflB δ hδB γ hγ p).1 δ h le_rfl
    obtain ⟨η₀, hη₀, hbound⟩ := finite_lt_bound (d.L δ b).finite_toSet hne hlim
      (fun _ hx ↦ d.traceBelow hx)
    cases R
    · obtain ⟨η₁, hη₁, heq⟩ := coherent_on_tail d hne hlim hda.le hdb.le
      refine extend_lower_trace d A B hbRefl hne hlim ha hb hda hdb (max_lt hη₀ hη₁)
        (fun x hx ↦ (hbound x hx).trans_le (le_max_left _ _)) false ?_ (by simp)
      exact fun _ x hx hxd ↦ heq x ((le_max_right _ _).trans hx) hxd
    · obtain ⟨η, hηE, hη₀η, hηδ⟩ := hδE η₀ hη₀
      exact extend_lower_trace d A B hbRefl hne hlim ha hb hda hdb hηδ
        (fun x hx ↦ (hbound x hx).trans hη₀η) true (by simp)
        (fun _ ↦ ⟨hEwork η hηE, η₀, hη₀η, hbound⟩)
  have hAReflect (a : X) (ha : a ∈ A) (hda : δ < a) (η : X) (hη : η < δ)
      (γ : X) (hγ : γ < δ) : ∃ x ∈ A, γ < x ∧ x < δ ∧ Set.EqOn (d.e x) (d.e a) (Iio η) := by
    let p := profileOf d (hη.le.trans hda.le)
    obtain ⟨hu, hr⟩ := hreflA δ hδA η hη p
    have ha' : a ∈ profileWitness d A η p := ⟨ha, fun _ ↦ rfl⟩
    have hUnboundedProfile := hu a ha' hda.le
    obtain ⟨x, hx, hγx, hxδ⟩ := hr hUnboundedProfile γ hγ
    exact ⟨x, hx.1, hγx, hxδ, fun x hx' ↦ hx.2 ⟨x, hx'⟩⟩
  exact oscillation_runs_of_extension d.L d.e
    (fun _ h ↦ d.traceNonempty hne h) (fun _ _ _ hx ↦ d.traceBelow hx) d.traceConcat
    (d.traceTail hne hlim) (fun s hs ↦ finite_lt_bound s.finite_toSet hne hlim hs)
    (fun _ _ ↦ coherent_on_tail d hne hlim) hExtend hAReflect
    (not_bddAbove_iff.mp (hUnbounded A hA) δ) (not_bddAbove_iff.mp (hUnbounded B hB) δ) n

end Dowker
