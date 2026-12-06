module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Basic

@[expose] public section

/-!
# Disjoint large closed sets in the walk space

The proof of the finite bound on disjoint large closed sets uses the transport and
equal-length-triple lemmas. This module isolates that argument from the choice of
ordinal index and the construction of the walk topology.
-/

namespace Dowker.Walks

variable {I : Type*} [LinearOrder I]

/-- A subset of a linear order meets every strict upper tail. -/
def UnboundedAbove (s : Set I) : Prop := ∀ b : I, ∃ x ∈ s, b < x

/-- A set of walk-space points is large when its first projection is unbounded. -/
def Large (s : Set (I × ℤ)) : Prop := UnboundedAbove (Prod.fst '' s)

theorem Large.exists_point_above {s : Set (I × ℤ)} (hs : Large s) (b : I) :
    ∃ a : I, ∃ j : ℤ, (a, j) ∈ s ∧ b < a := by
  obtain ⟨_, ⟨⟨a, j⟩, hj, rfl⟩, ha⟩ := hs b
  exact ⟨a, j, hj, ha⟩

variable [TopologicalSpace (I × ℤ)]

/-- Simultaneous eventual transport for a countably indexed collection of closed sets. -/
def HasTransport (ρ : I → I → ℕ) : Prop :=
  ∀ F : ℕ → ℕ → Set (I × ℤ), (∀ n m, IsClosed (F n m)) →
    ∃ γ : I, ∃ E : Set I, UnboundedAbove E ∧
      ∀ n m, ∀ a b : I, b ∈ E → γ ≤ a → a < b → ∀ j : ℤ,
        (a, j) ∈ F n m → (b, j - (ρ a b : ℤ)) ∈ F n m

/-- Each unbounded set contains arbitrarily late equal-length triples with a fixed
positive length for the final edge. -/
def HasEqualLengthTriples (ρ : I → I → ℕ) : Prop :=
  ∀ E : Set I, UnboundedAbove E → ∃ d : ℕ, 0 < d ∧
    ∀ θ : I, ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E,
      θ < a ∧ a < b ∧ b < c ∧ ρ a b = ρ a c ∧ ρ b c = d

private def IsDisjointLargeClosedFamily (A : Finset (Set (I × ℤ))) : Prop :=
  (∀ F ∈ A, IsClosed F ∧ Large F) ∧ (A : Set (Set (I × ℤ))).PairwiseDisjoint id

private theorem IsDisjointLargeClosedFamily.insert [DecidableEq (Set (I × ℤ))]
    {A : Finset (Set (I × ℤ))} {F : Set (I × ℤ)}
    (hA : IsDisjointLargeClosedFamily A) (hF : IsClosed F ∧ Large F)
    (hdisjoint : ∀ G ∈ A, Disjoint F G) : IsDisjointLargeClosedFamily (insert F A) := by
  constructor
  · intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hG
    · exact hF
    · exact hA.1 G hG
  · rw [Finset.coe_insert]
    exact Set.pairwiseDisjoint_insert.2 ⟨hA.2, fun G hG _ => hdisjoint G hG⟩

private theorem IsDisjointLargeClosedFamily.erase [DecidableEq (Set (I × ℤ))]
    {A : Finset (Set (I × ℤ))} (hA : IsDisjointLargeClosedFamily A) (F : Set (I × ℤ)) :
    IsDisjointLargeClosedFamily (A.erase F) := by
  refine ⟨fun G hG => hA.1 G (Finset.mem_of_mem_erase hG), ?_⟩
  exact hA.2.subset fun _ hG => Finset.mem_of_mem_erase hG

/-- Lemma `walk-finite-bound`. Finite disjoint collections of large closed sets have
a uniform bound on their size. -/
private theorem exists_bound_large_closed (ρ : I → I → ℕ) (htransport : HasTransport ρ)
    (htriple : HasEqualLengthTriples ρ) :
    ∃ N : ℕ, ∀ A : Finset (Set (I × ℤ)), IsDisjointLargeClosedFamily A → A.card ≤ N := by
  classical
  by_contra! hno
  choose A hA hcard using hno
  let families : ℕ → ℕ → Set (I × ℤ) := fun n m =>
    if hm : m < (A n).card then ((A n).equivFin.symm ⟨m, hm⟩).val else ∅
  have hfamilies (n m : ℕ) : IsClosed (families n m) := by
    by_cases hm : m < (A n).card
    · simpa only [families, dite_eq_left hm] using
        ((hA n).1 _ ((A n).equivFin.symm ⟨m, hm⟩).property).1
    · simpa only [families, dite_eq_right hm] using (isClosed_empty : IsClosed (∅ : Set (I × ℤ)))
  obtain ⟨γ, E, hE, hstep⟩ := htransport families hfamilies
  obtain ⟨d, hd, hlate⟩ := htriple E hE
  let collection := A d
  have hcollection : IsDisjointLargeClosedFamily collection := hA d
  have hsize : d < collection.card := hcard d
  have travel (F : collection) {a b : I} (hb : b ∈ E) (haγ : γ ≤ a) (hab : a < b)
      (j : ℤ) (hj : (a, j) ∈ F.val) : (b, j - (ρ a b : ℤ)) ∈ F.val := by
    let m := collection.equivFin F
    have hrow : families d m.val = F.val := by
      have hm : m.val < (A d).card := m.isLt
      simpa only [families, dite_eq_left hm] using
        congrArg Subtype.val (collection.equivFin.symm_apply_apply F)
    rw [← hrow] at hj ⊢
    exact hstep d m.val a b hb haγ hab j hj
  have choosePoint (F : collection) : ∃ a : I, ∃ j : ℤ, (a, j) ∈ F.val ∧ γ < a :=
    ((hcollection.1 F.val F.property).2).exists_point_above γ
  choose first start hstart hfirst using choosePoint
  let firstCoords := insert γ (Finset.univ.image first)
  have hγmem : γ ∈ firstCoords := Finset.mem_insert_self _ _
  have hfirstCoords : firstCoords.Nonempty := ⟨γ, hγmem⟩
  obtain ⟨η, hη, hηmax⟩ := hE (firstCoords.max' hfirstCoords)
  have hfirstη (F : collection) : first F < η := by
    have hF : first F ∈ firstCoords :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem first (Finset.mem_univ F))
    exact (firstCoords.le_max' _ hF).trans_lt hηmax
  have hγη : γ ≤ η := (firstCoords.le_max' _ hγmem).trans hηmax.le
  let height (F : collection) : ℤ := start F - (ρ (first F) η : ℤ)
  have hheight (F : collection) : (η, height F) ∈ F.val :=
    travel F hη (hfirst F).le (hfirstη F) (start F) (hstart F)
  have twoRoutes (ζ : I) (hζ : γ ≤ ζ) :
      ∃ ω ∈ E, ζ < ω ∧ ∃ r : ℤ, ∀ (F : collection) (j : ℤ), (ζ, j) ∈ F.val →
        (ω, j - r) ∈ F.val ∧ (ω, j - r - (d : ℤ)) ∈ F.val := by
    obtain ⟨a, ha, b, hb, c, hc, hζa, hab, hbc, hequal, hdistance⟩ := hlate ζ
    refine ⟨c, hc, hζa.trans (hab.trans hbc), (ρ ζ a : ℤ) + (ρ a c : ℤ), ?_⟩
    intro F j hj
    have haγ := hζ.trans hζa.le
    have hfa := travel F ha hζ hζa j hj
    have hfb := travel F hb haγ hab _ hfa
    have hfc := travel F hc haγ (hab.trans hbc) _ hfa
    have hfbc := travel F hc (haγ.trans hab.le) hbc _ hfb
    exact ⟨by simpa only [sub_add_eq_sub_sub] using hfc,
      by simpa only [sub_add_eq_sub_sub, hequal, hdistance] using hfbc⟩
  have collide (F G : collection) (m : ℕ) (ζ : I) (a b : ℤ)
      (hζ : γ ≤ ζ) (ha : (ζ, a) ∈ F.val) (hb : (ζ, b) ∈ G.val)
      (hdiff : a - b = (d : ℤ) * (m : ℤ)) : ∃ x, x ∈ F.val ∧ x ∈ G.val := by
    induction m generalizing ζ a b with
    | zero =>
      have hab : a = b := sub_eq_zero.mp (by simpa using hdiff)
      subst b
      exact ⟨(ζ, a), ha, hb⟩
    | succ m ih =>
      obtain ⟨ω, _, hζω, r, hroute⟩ := twoRoutes ζ hζ
      refine ih ω (a - r - (d : ℤ)) (b - r) (hζ.trans hζω.le)
        (hroute F a ha).2 (hroute G b hb).1 ?_
      rw [Nat.cast_succ, mul_add, mul_one] at hdiff
      omega
  have hdInt : (0 : ℤ) < (d : ℤ) := by omega
  have remainder_nonneg (F : collection) : 0 ≤ height F % (d : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hdInt)
  let residue (F : collection) : Fin d :=
    ⟨(height F % (d : ℤ)).toNat,
      (Int.toNat_lt (remainder_nonneg F)).2 (Int.emod_lt_of_pos _ hdInt)⟩
  have hnoninjective : ¬ Function.Injective residue := by
    intro h
    have hle := Fintype.card_le_of_injective residue h
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hsize.not_ge hle
  obtain ⟨F, G, hresidue, hFG⟩ := Function.not_injective_iff.mp hnoninjective
  have contradiction_of_order (F G : collection) (hne : F ≠ G) (hres : residue F = residue G)
      (hle : height G ≤ height F) : False := by
    have hmod : Int.ModEq (d : ℤ) (height G) (height F) := by
      change height G % (d : ℤ) = height F % (d : ℤ)
      have hnat := congrArg Fin.val hres.symm
      change (height G % (d : ℤ)).toNat = (height F % (d : ℤ)).toNat at hnat
      simpa only [Int.toNat_of_nonneg (remainder_nonneg G),
        Int.toNat_of_nonneg (remainder_nonneg F)] using congrArg (fun n : ℕ => (n : ℤ)) hnat
    obtain ⟨m, hdiff⟩ := Int.modEq_iff_dvd.mp hmod
    have hm : 0 ≤ m := by
      by_contra! hneg
      have hnegative := mul_neg_of_pos_of_neg hdInt hneg
      omega
    have hdiffNat : height F - height G = (d : ℤ) * (m.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hm, hdiff]
    obtain ⟨x, hxF, hxG⟩ := collide F G m.toNat η (height F) (height G) hγη
      (hheight F) (hheight G) hdiffNat
    have hdis : Disjoint F.val G.val :=
      hcollection.2 F.property G.property (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdis hxF hxG
  rcases le_total (height G) (height F) with hle | hle
  · exact contradiction_of_order F G hFG hresidue hle
  · exact contradiction_of_order G F hFG.symm hresidue.symm hle

/-- Lemma `walk-subspace`. A member of a largest disjoint family of large closed
sets cannot itself contain two disjoint large closed sets. -/
theorem exists_large_closed_indivisible [Nonempty I] [NoMaxOrder I] (ρ : I → I → ℕ)
    (htransport : HasTransport ρ) (htriple : HasEqualLengthTriples ρ) :
    ∃ Y : Set (I × ℤ), IsClosed Y ∧ Large Y ∧
      ∀ F G : Set (I × ℤ), IsClosed F → IsClosed G → F ⊆ Y → G ⊆ Y → Disjoint F G →
        Large F → Large G → False := by
  classical
  obtain ⟨N, hbound⟩ := exists_bound_large_closed ρ htransport htriple
  let admissible (n : ℕ) :=
    ∃ A : Finset (Set (I × ℤ)), IsDisjointLargeClosedFamily A ∧ A.card = n
  have huniv : Large (Set.univ : Set (I × ℤ)) := by
    intro b
    obtain ⟨a, ha⟩ := exists_gt b
    exact ⟨a, ⟨(a, 0), Set.mem_univ _, rfl⟩, ha⟩
  have hsingleton : IsDisjointLargeClosedFamily ({Set.univ} : Finset (Set (I × ℤ))) := by
    refine ⟨?_, ?_⟩
    · intro F hF
      rw [Finset.mem_singleton.mp hF]
      exact ⟨isClosed_univ, huniv⟩
    · intro F hF G hG hne
      exact (hne ((Finset.mem_singleton.mp hF).trans (Finset.mem_singleton.mp hG).symm)).elim
  have h₁ : admissible 1 := ⟨{Set.univ}, hsingleton, Finset.card_singleton _⟩
  have h₁N : 1 ≤ N := by simpa using hbound {Set.univ} hsingleton
  let n := Nat.findGreatest admissible N
  have hn : admissible n := Nat.findGreatest_spec h₁N h₁
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_findGreatest h₁N h₁)
  obtain ⟨A, hA, hcard⟩ := hn
  obtain ⟨Y, hY⟩ := Finset.card_pos.mp (hcard.symm ▸ hnpos)
  refine ⟨Y, (hA.1 Y hY).1, (hA.1 Y hY).2, ?_⟩
  intro F G hF hG hFY hGY hFG hlargeF hlargeG
  have hnonempty (S : Set (I × ℤ)) (hS : Large S) : S.Nonempty := by
    obtain ⟨a, j, hj, _⟩ := hS.exists_point_above (Classical.choice ‹Nonempty I›)
    exact ⟨(a, j), hj⟩
  have against_old (S : Set (I × ℤ)) (hSY : S ⊆ Y) (H : Set (I × ℤ))
      (hH : H ∈ A.erase Y) : Disjoint S H := by
    obtain ⟨hne, hHA⟩ := Finset.mem_erase.mp hH
    exact (hA.2 hY hHA hne.symm).mono_left hSY
  have fresh (S : Set (I × ℤ)) (hSY : S ⊆ Y) (hS : Large S) : S ∉ A.erase Y := by
    intro hmem
    obtain ⟨x, hx⟩ := hnonempty S hS
    exact Set.disjoint_left.mp (against_old S hSY S hmem) hx hx
  have hGF : G ≠ F := by
    intro heq
    subst G
    obtain ⟨x, hx⟩ := hnonempty F hlargeF
    exact Set.disjoint_left.mp hFG hx hx
  have hGfresh : G ∉ insert F (A.erase Y) := by
    intro hmem
    exact (Finset.mem_insert.mp hmem).elim hGF (fresh G hGY hlargeG)
  have hB : IsDisjointLargeClosedFamily (insert G (insert F (A.erase Y))) := by
    apply ((hA.erase Y).insert ⟨hF, hlargeF⟩ (against_old F hFY)).insert ⟨hG, hlargeG⟩
    intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact hFG.symm
    · exact against_old G hGY H hH
  have hBcard : (insert G (insert F (A.erase Y))).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hGfresh, Finset.card_insert_of_notMem (fresh F hFY hlargeF),
      Finset.card_erase_add_one hY, hcard]
  have hBbound : n + 1 ≤ N := hBcard ▸ hbound _ hB
  exact Nat.findGreatest_is_greatest (P := admissible) (Nat.lt_succ_self n) hBbound
    ⟨_, hB, hBcard⟩

end Dowker.Walks
