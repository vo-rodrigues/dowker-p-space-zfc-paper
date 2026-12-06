module

public import Dowker.OscillationCount

public section

/-!
# Finite runs of oscillations

Two ordered extensions of a lower trace, first with equal values on the
new block and then with larger values in the left column, add exactly
one oscillation. Reflection below the common limit preserves the resulting
finite run.
-/

open Set

namespace Dowker

variable {X : Type*} [LinearOrder X]

private structure TracePair (A B : Set X) (δ : X) where
  a : X
  b : X
  a_mem : a ∈ A
  b_mem : b ∈ B
  lt_a : δ < a
  lt_b : δ < b

variable {A B : Set X} {δ : X}

private abbrev TracePair.trace (L : X → X → Finset X) (p : TracePair A B δ) :
    Finset X := L δ p.b

private def TracePair.score (L : X → X → Finset X) (e : X → X → ℕ)
    (p : TracePair A B δ) : ℕ :=
  oscCount (e p.a) (e p.b) (p.trace L)

private abbrev TracePair.high (L : X → X → Finset X) (e : X → X → ℕ)
    (hL : ∀ b, δ < b → (L δ b).Nonempty) (p : TracePair A B δ) : Prop :=
  e p.b ((p.trace L).max' (hL p.b p.lt_b)) < e p.a ((p.trace L).max' (hL p.b p.lt_b))

private def TracePair.extends (L : X → X → Finset X) (e : X → X → ℕ)
    (p q : TracePair A B δ) : Prop :=
  p.trace L ⊆ q.trace L ∧
    EqOn (e q.a) (e p.a) (↑(p.trace L) : Set X) ∧
    EqOn (e q.b) (e p.b) (↑(p.trace L) : Set X)

private theorem TracePair.extends_refl
    (L : X → X → Finset X) (e : X → X → ℕ) (p : TracePair A B δ) :
    p.extends L e p :=
  ⟨Finset.Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem TracePair.extends_trans {L : X → X → Finset X} {e : X → X → ℕ}
    {p q r : TracePair A B δ} (hpq : p.extends L e q) (hqr : q.extends L e r) :
    p.extends L e r :=
  ⟨hpq.1.trans hqr.1, fun _ hx ↦ (hqr.2.1 (hpq.1 hx)).trans (hpq.2.1 hx),
    fun _ hx ↦ (hqr.2.2 (hpq.1 hx)).trans (hpq.2.2 hx)⟩

private theorem tracePair_extension_score
    (L : X → X → Finset X) (e : X → X → ℕ)
    (hL : ∀ b, δ < b → (L δ b).Nonempty) {p q : TracePair A B δ}
    (F : Finset X) (R : Bool) (hF : F.Nonempty)
    (horder : ∀ x ∈ p.trace L, ∀ y ∈ F, x < y)
    (htrace : q.trace L = p.trace L ∪ F)
    (heA : EqOn (e q.a) (e p.a) (↑(p.trace L) : Set X))
    (heB : EqOn (e q.b) (e p.b) (↑(p.trace L) : Set X))
    (hcmp : ∀ x ∈ F, if R then e q.b x < e q.a x else e q.a x = e q.b x) :
    p.extends L e q ∧ (q.high L e hL ↔ R = true) ∧
      q.score L e = p.score L e + (if ¬ p.high L e hL ∧ R = true then 1 else 0) := by
  classical
  have hp : (p.trace L).Nonempty := hL p.b p.lt_b
  have hq : (q.trace L).Nonempty := hL q.b q.lt_b
  have hmax : (q.trace L).max' hq = F.max' hF := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rw [htrace, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact (horder x hx _ (F.max'_mem hF)).le
      · exact F.le_max' x hx
    · apply Finset.le_max'
      rw [htrace]
      exact Finset.mem_union_right _ (F.max'_mem hF)
  have heAmax := heA (show (p.trace L).max' hp ∈ (↑(p.trace L) : Set X) from
    (p.trace L).max'_mem hp)
  have heBmax := heB (show (p.trace L).max' hp ∈ (↑(p.trace L) : Set X) from
    (p.trace L).max'_mem hp)
  have hcongr := oscCount_congr heA heB
  refine ⟨⟨?_, heA, heB⟩, ?_, ?_⟩
  · rw [htrace]
    exact Finset.subset_union_left
  · unfold TracePair.high
    rw [hmax]
    cases R with
    | false =>
        simp [show e q.a (F.max' hF) = e q.b (F.max' hF) from
          hcmp _ (F.max'_mem hF)]
    | true =>
        simp [show e q.b (F.max' hF) < e q.a (F.max' hF) from
          hcmp _ (F.max'_mem hF)]
  · unfold TracePair.score TracePair.high
    rw [htrace, oscCount_union_of_lt (e q.a) (e q.b) hp hF horder,
      hcongr, heAmax, heBmax]
    cases R with
    | false =>
        have hEq : ∀ x ∈ F, e q.a x = e q.b x := hcmp
        rw [oscCount_eq_zero_of_le (fun x hx ↦ (hEq x hx).le)]
        simp [hEq _ (F.min'_mem hF)]
    | true =>
        have hLt : ∀ x ∈ F, e q.b x < e q.a x := hcmp
        rw [oscCount_eq_zero_of_gt hLt]
        simp [hLt _ (F.min'_mem hF), not_lt]

/-- The singleton argument in Moore's oscillation theorem, after reflecting
trace extensions and column restrictions at a common limit. -/
theorem oscillation_runs_of_extension
    (L : X → X → Finset X) (e : X → X → ℕ)
    (hLNonempty : ∀ b, δ < b → (L δ b).Nonempty)
    (hLBelow : ∀ a b, ∀ x ∈ L a b, x < a)
    (hconcat : ∀ {a d b}, (∃ x, x < a) → a < d → d < b →
      (∀ x ∈ L d b, ∀ y ∈ L a d, x < y) → L a b = L d b ∪ L a d)
    (htail : ∀ η < δ, ∃ γ < δ, ∀ ξ, γ < ξ → ξ < δ → ∀ x ∈ L ξ δ, η < x)
    (hbound : ∀ s : Finset X, (∀ x ∈ s, x < δ) → ∃ η < δ, ∀ x ∈ s, x < η)
    (hcoh : ∀ b c, δ ≤ b → δ ≤ c →
      ∃ η < δ, ∀ x, η ≤ x → x < δ → e b x = e c x)
    (hExtend : ∀ {a b}, a ∈ A → b ∈ B → δ < a → δ < b → ∀ R : Bool,
      ∃ a' ∈ A, ∃ b' ∈ B, δ < a' ∧ δ < b' ∧
        ∃ F : Finset X, F.Nonempty ∧
          (∀ x ∈ L δ b, ∀ y ∈ F, x < y) ∧ L δ b' = L δ b ∪ F ∧
          EqOn (e a') (e a) (↑(L δ b) : Set X) ∧
          EqOn (e b') (e b) (↑(L δ b) : Set X) ∧
          ∀ x ∈ F, if R then e b' x < e a' x else e a' x = e b' x)
    (hAReflect : ∀ a ∈ A, δ < a → ∀ η < δ, ∀ γ < δ,
      ∃ x ∈ A, γ < x ∧ x < δ ∧ EqOn (e x) (e a) (Iio η))
    (hA : ∃ a ∈ A, δ < a) (hB : ∃ b ∈ B, δ < b) (n : ℕ) :
    ∃ x ∈ A, ∃ b : Fin (n + 1) → X,
      (∀ j, b j ∈ B ∧ x < b j) ∧
      ∀ j, oscCount (e x) (e (b j)) (L x (b j)) =
        oscCount (e x) (e (b 0)) (L x (b 0)) + j.val := by
  classical
  have extend (p : TracePair A B δ) (R : Bool) :
      ∃ q : TracePair A B δ, p.extends L e q ∧
        (q.high L e hLNonempty ↔ R = true) ∧
        q.score L e = p.score L e + (if ¬ p.high L e hLNonempty ∧ R = true then 1 else 0) := by
    obtain ⟨a', ha', b', hb', hδa', hδb', F, hF, horder, htrace, heA, heB, hcmp⟩ :=
      hExtend p.a_mem p.b_mem p.lt_a p.lt_b R
    let q : TracePair A B δ := ⟨a', b', ha', hb', hδa', hδb'⟩
    exact ⟨q, tracePair_extension_score L e hLNonempty (q := q)
      F R hF horder htrace heA heB hcmp⟩
  obtain ⟨a₀, ha₀, hδa₀⟩ := hA
  obtain ⟨b₀, hb₀, hδb₀⟩ := hB
  obtain ⟨p₀, _, hp₀, _⟩ := extend ⟨a₀, b₀, ha₀, hb₀, hδa₀, hδb₀⟩ true
  have advance (p : {p : TracePair A B δ // p.high L e hLNonempty}) :
      ∃ q : {q : TracePair A B δ // q.high L e hLNonempty},
        p.val.extends L e q.val ∧ q.val.score L e = p.val.score L e + 1 := by
    obtain ⟨q, hpq, hq, hqscore⟩ := extend p.val false
    obtain ⟨r, hqr, hr, hrscore⟩ := extend q true
    have hqLow : ¬ q.high L e hLNonempty := by simpa using hq
    refine ⟨⟨r, hr.mpr rfl⟩, TracePair.extends_trans hpq hqr, ?_⟩
    rw [hrscore, hqscore]
    simp [hqLow]
  choose next hnext using advance
  let seq : ℕ → {p : TracePair A B δ // p.high L e hLNonempty} :=
    Nat.rec ⟨p₀, hp₀.mpr rfl⟩ fun _ p ↦ next p
  let p (i : ℕ) := (seq i).val
  have hincr : ∀ i j, i ≤ j → (p i).extends L e (p j) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact TracePair.extends_refl L e _
    | succ j _ ih => exact TracePair.extends_trans ih (hnext (seq j)).1
  have hscore : ∀ i, (p i).score L e = (p 0).score L e + i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        change (next (seq i)).val.score L e = _
        rw [(hnext (seq i)).2]
        change (p i).score L e + 1 = _
        rw [ih, Nat.add_assoc]
  let b (i : Fin (n + 1)) := (p i.val).b
  have hcolumn (i : Fin (n + 1)) :
      ∃ η < δ, ∀ x, η ≤ x → x < δ → e (b i) x = e (b 0) x :=
    hcoh (b i) (b 0) (p i.val).lt_b.le (p 0).lt_b.le
  choose η hη hηeq using hcolumn
  obtain ⟨κ, hκ, hκbound⟩ := hbound
    ((p n).trace L ∪ Finset.univ.image η) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hLBelow δ (p n).b x hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hη i)
  obtain ⟨γ, hγ, hγtail⟩ := htail κ hκ
  obtain ⟨x, hx, hγx, hxδ, hxe⟩ := hAReflect (p n).a (p n).a_mem (p n).lt_a κ hκ γ hγ
  have htailLarge (y : X) (hy : y ∈ L x δ) : κ < y := hγtail x hγx hxδ y hy
  have htotal (i : Fin (n + 1)) :
      oscCount (e x) (e (b i)) (L x (b i)) =
        (p 0).score L e + i.val + oscCount (e x) (e (b 0)) (L x δ) := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hsub := hincr i.val n hi
    have hprefixBound (z : X) (hz : z ∈ (p i.val).trace L) : z < κ :=
      hκbound z (Finset.mem_union_left _ (hsub.1 hz))
    have hprefixEq : EqOn (e x) (e (p i.val).a) (↑((p i.val).trace L) : Set X) :=
      fun z hz ↦ (hxe (hprefixBound z hz)).trans (hsub.2.1 hz)
    have hprefix : oscCount (e x) (e (b i)) ((p i.val).trace L) = (p i.val).score L e :=
      oscCount_congr hprefixEq (fun _ _ ↦ rfl)
    have hηκ : η i < κ := hκbound _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem η (Finset.mem_univ i)))
    have hsuffix : oscCount (e x) (e (b i)) (L x δ) = oscCount (e x) (e (b 0)) (L x δ) :=
      oscCount_congr (fun _ _ ↦ rfl) (fun z hz ↦
        hηeq i z ((hηκ.trans (htailLarge z hz)).le) (lt_trans (hLBelow x δ z hz) hxδ))
    have horder : ∀ y ∈ (p i.val).trace L, ∀ z ∈ L x δ, y < z :=
      fun y hy z hz ↦ (hprefixBound y hy).trans (htailLarge z hz)
    rw [hconcat ⟨γ, hγx⟩ hxδ (p i.val).lt_b horder]
    by_cases hlast : (L x δ).Nonempty
    · have hfirst := hLNonempty (b i) (p i.val).lt_b
      have hhigh := (seq i.val).property
      have hlastGt :
          e (b i) (((p i.val).trace L).max' hfirst) <
            e x (((p i.val).trace L).max' hfirst) := by
        rw [hprefixEq (show ((p i.val).trace L).max' hfirst ∈
          (↑((p i.val).trace L) : Set X) from ((p i.val).trace L).max'_mem hfirst)]
        exact hhigh
      rw [oscCount_union_of_lt (e x) (e (b i)) hfirst hlast horder, hprefix, hsuffix,
        hscore]
      change e (b i) ((L δ (b i)).max' hfirst) < e x ((L δ (b i)).max' hfirst) at hlastGt
      simp only [not_le.mpr hlastGt, false_and, ite_false, Nat.add_zero]
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hlast
      rw [hempty, Finset.union_empty, hprefix, hscore]
      simp
  refine ⟨x, hx, b, fun j ↦ ⟨(p j.val).b_mem, hxδ.trans (p j.val).lt_b⟩, fun j ↦ ?_⟩
  rw [htotal j, htotal 0]
  simp only [Fin.val_zero, Nat.add_zero]
  omega

end Dowker
