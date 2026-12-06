module

public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Topology.Baire.LocallyCompactRegular

public section

/-!
# A dense rotation of the two-dimensional torus

The rotations hitting a prescribed nonempty open set with some forward iterate
form an open dense set of parameters. Density follows because multiplication
by a sufficiently large integer maps any given real interval onto the circle.
Apply the Baire category theorem to a countable basis of the torus.
-/

open Set TopologicalSpace

namespace Dowker

/-- Every point of the circle can be reached from a real interval of length
greater than `1 / n` by multiplication by `n`. -/
private theorem exists_nsmul_eq_of_lt_mul_sub {a b : ℝ} {n : ℕ} (hn : 0 < n)
    (hab : 1 < (n : ℝ) * (b - a)) (y : UnitAddCircle) :
    ∃ x ∈ Ioo a b, n • (x : UnitAddCircle) = y := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let k : ℤ := ⌊(n : ℝ) * a - r⌋ + 1
  have ha : a * (n : ℝ) < (k : ℝ) + r := by
    dsimp [k]
    push_cast
    linarith [Int.lt_floor_add_one ((n : ℝ) * a - r)]
  have hb : (k : ℝ) + r < b * (n : ℝ) := by
    dsimp [k]
    push_cast
    linarith [Int.floor_le ((n : ℝ) * a - r)]
  refine ⟨((k : ℝ) + r) / n, ⟨(lt_div_iff₀ hn').mpr ha, (div_lt_iff₀ hn').mpr hb⟩, ?_⟩
  have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp [zsmul_eq_mul]⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne',
    AddCircle.coe_add, hk, zero_add]

/-- The two-dimensional torus has a rotation with dense forward orbit. -/
theorem exists_dense_torus_rotation :
    ∃ v : UnitAddCircle × UnitAddCircle, DenseRange (fun n : ℕ ↦ n • v) := by
  let L : ℝ × ℝ → UnitAddCircle × UnitAddCircle := fun x ↦ (x.1, x.2)
  have hL : Continuous L := by
    have hc : Continuous (fun x : ℝ ↦ (x : UnitAddCircle)) :=
      AddCircle.continuous_mk' (1 : ℝ)
    exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  let hit (U : Set (UnitAddCircle × UnitAddCircle)) : Set (ℝ × ℝ) :=
    ⋃ n : ℕ, (fun x ↦ n • L x) ⁻¹' U
  have hit_open {U : Set (UnitAddCircle × UnitAddCircle)} (hU : IsOpen U) :
      IsOpen (hit U) :=
    isOpen_iUnion fun n ↦ hU.preimage ((continuous_const_smul n).comp hL)
  have hit_dense {U : Set (UnitAddCircle × UnitAddCircle)} (hU : U.Nonempty) :
      Dense (hit U) := by
    obtain ⟨target, htarget⟩ := hU
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨⟨x, y⟩, hxy⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, hx, hy, hWV⟩ := isOpen_prod_iff.mp hV x y hxy
    obtain ⟨a, b, hab, h₁⟩ := hW₁.exists_Ioo_subset ⟨x, hx⟩
    obtain ⟨c, d, hcd, h₂⟩ := hW₂.exists_Ioo_subset ⟨y, hy⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / (b - a)) (1 / (d - c)))
    have hnb := (le_max_left (1 / (b - a)) (1 / (d - c))).trans_lt hn
    have hnd := (le_max_right (1 / (b - a)) (1 / (d - c))).trans_lt hn
    have hn₀ : 0 < n := by
      exact_mod_cast (one_div_pos.mpr (sub_pos.mpr hab)).trans hnb
    obtain ⟨u, hu, hu'⟩ := exists_nsmul_eq_of_lt_mul_sub hn₀
      ((div_lt_iff₀ (sub_pos.mpr hab)).mp hnb) target.1
    obtain ⟨w, hw, hw'⟩ := exists_nsmul_eq_of_lt_mul_sub hn₀
      ((div_lt_iff₀ (sub_pos.mpr hcd)).mp hnd) target.2
    refine ⟨(u, w), hWV ⟨h₁ hu, h₂ hw⟩, mem_iUnion.mpr ⟨n, ?_⟩⟩
    change n • L (u, w) ∈ U
    have he : n • L (u, w) = target := Prod.ext hu' hw'
    exact he.symm ▸ htarget
  let basis : Set (Set (UnitAddCircle × UnitAddCircle)) :=
    {U ∈ countableBasis (UnitAddCircle × UnitAddCircle) | U.Nonempty}
  have : Countable basis :=
    (countable_countableBasis (UnitAddCircle × UnitAddCircle)).mono fun _ hU ↦ hU.1
  have hd : Dense (⋂ U : basis, hit U.val) := dense_iInter_of_isOpen
    (fun U ↦ hit_open ((isBasis_countableBasis _).isOpen U.property.1))
    (fun U ↦ hit_dense U.property.2)
  obtain ⟨x, hx⟩ := hd.nonempty
  refine ⟨L x, dense_iff_inter_open.mpr fun U hU ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨V, hV, hyV, hVU⟩ := (isBasis_countableBasis _).isOpen_iff.mp hU y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hx ⟨V, hV, ⟨y, hyV⟩⟩)
  exact ⟨n • L x, hVU hn, mem_range_self n⟩

end Dowker
