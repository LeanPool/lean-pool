/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.AllTriangles
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The near-triangle alternative for a disk-normalized body. The unit disk
and the one-sided approximation already control the triangle's eccentricity. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory PlanarOpaqueSets
open scoped Pointwise InnerProductSpace ENNReal

/-- One-sided Hausdorff approximation in the presence of an inner unit ball
gives an actual inclusion of the inner homothetic copy. -/
theorem scaled_subset_of_oneSided_approx {d : ℕ} {K T : Set (Space d)}
    (hD : closedBall 0 1 ⊆ K) (hc : Convex ℝ T) (ht : IsClosed T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnear : ∀ x ∈ K, ∃ z ∈ T, dist x z ≤ δ) : (1 - δ) • K ⊆ T := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hbad
  obtain ⟨f, l, hf, hl⟩ := geometric_hahn_banach_closed_point hc ht hbad
  let q := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have hq (z : Space d) : ⟪q, z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
  obtain ⟨x', hx', hd⟩ := hnear x hx
  have hnon : q ≠ 0 := by
    intro he
    have hz (z : Space d) : f z = 0 := by rw [← hq, he, inner_zero_left]
    have h := hf _ hx'
    rw [hz] at h hl
    linarith
  have hp := norm_pos_iff.mpr hnon
  let u := ‖q‖⁻¹ • q
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  have hfu : f u = ‖q‖ := by
    rw [← hq]
    simp [u, real_inner_smul_right, pow_two, hp.ne']
  have hstep (y : Space d) (hy : y ∈ K) : f y-‖q‖ * δ < l := by
    obtain ⟨z, hz, hdist⟩ := hnear y hy
    have he : f y - f z ≤ ‖q‖ * δ := by
      rw [← map_sub, ← hq]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hdist) (norm_nonneg _))
    linarith [hf z hz]
  have hball := hstep u (hD (by simp [hu] : u ∈ closedBall 0 1))
  rw [hfu] at hball
  have hpoint := hstep x hx
  rw [map_smul, smul_eq_mul] at hl
  by_cases hcmp : f x ≤ ‖q‖
  · nlinarith only [hl, hball, mul_le_mul_of_nonneg_left hcmp (sub_nonneg.mpr hδ1)]
  · nlinarith only [hl, hpoint, mul_le_mul_of_nonneg_left (le_of_not_ge hcmp) hδ]

private theorem equilateral_outer : unitEquilateralTriangle ⊆ closedBall 0 1 := by
  let p := mkE2 0 0
  let q := mkE2 1 0
  let r := mkE2 (1 / 2) (Real.sqrt 3 / 2)
  obtain ⟨_, h0, _, h1⟩ := equilateral_edge_data
  have hz : p = 0 := by ext i; fin_cases i <;> rfl
  have hq : dist p q = 1 := h0
  have hr : dist p r = 1 := h1
  apply convexHull_min _ (convex_closedBall 0 1)
  intro x hx
  change x ∈ ({p, q, r} : Set _) at hx
  rcases hx with rfl|rfl|hx
  · simp [hz]
  · rw [mem_closedBall, ← hz, dist_comm, hq]
  · have he : x = r := hx
    rw [he, mem_closedBall, ← hz, dist_comm, hr]

private theorem affine_triangle_det_bound (e : Space 2 ≃ᵃ[ℝ] Space 2)
    (hout : e '' unitEquilateralTriangle ⊆ closedBall 0 2) : |e.linear.toLinearMap.det| ≤ 400 := by
  let c := mkE2 (1 / 2) (1 / 4)
  let B := closedBall c (1 / 10)
  have hsub : e '' B ⊆ closedBall 0 2 := (image_mono equilateral_inner_disk).trans hout
  have he : e '' B = (fun y => e 0 + y) '' (e.linear.toLinearMap '' B) := by
    rw [image_image]
    apply congrArg (fun f : Space 2 → Space 2 => f '' B)
    funext x
    have h := e.map_vadd 0 x
    simpa [add_comm] using h
  have hh := measureReal_mono (μ := volume) hsub ((isCompact_closedBall _ _).measure_ne_top)
  simp only [Measure.real] at hh
  rw [he, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hh
  simp only [B, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hh
  norm_num at hh
  exact le_of_mul_le_mul_right (a := Real.pi) (by nlinarith only [hh]) Real.pi_pos

private theorem affine_triangle_inverse_bound (e : Space 2 ≃ᵃ[ℝ] Space 2)
    (hin : closedBall 0 (1 / 2) ⊆ e '' unitEquilateralTriangle) :
    ∀ x : Space 2, ‖(planarAdjoint e.linear).symm x‖ ≤ (1 / 4 : ℝ)⁻¹ * ‖x‖ := by
  have hphys (v : Space 2) : ‖e.linear.symm v‖ ≤ 4 * ‖v‖ := by
    by_cases hz : v = 0
    · simp [hz]
    let u := ‖v‖⁻¹ • v
    have hp := norm_pos_iff.mpr hz
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
    obtain ⟨p, hp', he⟩ := hin (show ((1 / 2 : ℝ) • u) ∈ closedBall 0 (1 / 2) by
      norm_num [mem_closedBall, dist_zero_right, norm_smul, hu])
    obtain ⟨q, hq', hq⟩ := hin (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hback : e.linear (p - q) = (1 / 2 : ℝ) • u := by
      change e.toAffineMap.linear (p -ᵥ q) = _
      rw [AffineMap.linear_apply_vsub]
      change e p - e q = _
      rw [he, hq, sub_zero]
    have hb := congrArg e.linear.symm hback
    simp only [e.linear.symm_apply_apply, map_smul] at hb
    have hn := norm_sub_le p q
    have hp1 : ‖p‖ ≤ 1 := by simpa using equilateral_outer hp'
    have hq1 : ‖q‖ ≤ 1 := by simpa using equilateral_outer hq'
    rw [hb, norm_smul, Real.norm_eq_abs] at hn
    have hu4 : ‖e.linear.symm u‖ ≤ 4 := by norm_num at hn; linarith
    have hv : ‖v‖ • u = v := by simp [u, smul_smul, hp.ne']
    calc
      ‖e.linear.symm v‖ = ‖‖v‖ • e.linear.symm u‖ := by rw [← map_smul, hv]
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hu4 (norm_nonneg v)).trans_eq (mul_comm _ _)
  intro x
  let w := (planarAdjoint e.linear).symm x
  have he : ⟪w, w⟫_ℝ = ⟪x, e.linear.symm w⟫_ℝ :=
    LinearMap.adjoint_inner_left e.linear.symm.toLinearMap w x
  rw [real_inner_self_eq_norm_sq] at he
  have h := (real_inner_le_norm x (e.linear.symm w)).trans
    (mul_le_mul_of_nonneg_left (hphys w) (norm_nonneg _))
  change ‖w‖ ≤ (1 / 4 : ℝ)⁻¹ * ‖x‖
  by_cases hw : w = 0
  · simpa only [hw, norm_zero] using (by positivity : 0 ≤ (1 / 4 : ℝ)⁻¹ * ‖x‖)
  · apply le_of_mul_le_mul_right (a := ‖w‖) _ (norm_pos_iff.mpr hw)
    norm_num
    nlinarith only [he, h]

/-- A disk-normalized body lying within 10⁻¹⁸ of an inscribed triangle already
has the full Appendix A numerical gap. No maximal-area condition is needed. -/
theorem normalized_near_triangle_gap {K : Set (Space 2)} (hK : FullBody K)
    (hin : closedBall 0 1 ⊆ K) (hout : K ⊆ closedBall 0 2) (p q r : Space 2)
    (hsub : convexHull ℝ ({p, q, r} : Set _) ⊆ K)
    (hnear : ∀ x ∈ K, ∃ z ∈ convexHull ℝ ({p, q, r} : Set _), dist x z ≤ 1 / 10 ^ 18) :
    1 / 10 ^ 700 ≤ planarJonesGap K := by
  let T := convexHull ℝ ({p, q, r} : Set (Space 2))
  let δ : ℝ := 1 / 10 ^ 18
  let t := 1 - δ
  have ht : 0 < t := by norm_num [t, δ]
  have ht' : 1 / 2 ≤ t := by norm_num [t, δ]
  have hTc : IsCompact T := (((Set.finite_singleton r).insert q).insert p).isCompact_convexHull ℝ
  have hconv : Convex ℝ T := convex_convexHull _ _
  have hscale : t • K ⊆ T := scaled_subset_of_oneSided_approx hin hconv hTc.isClosed
    (by norm_num [δ] : 0 ≤ δ) (by norm_num [δ] : δ ≤ 1) hnear
  have hdisk : closedBall 0 (1 / 2) ⊆ T := by
    intro y hy
    refine hscale ⟨t⁻¹ • y, hin ?_, by simp [smul_smul, ht.ne']⟩
    have hny : ‖y‖ ≤ t := (show ‖y‖ ≤ 1 / 2 by simpa using hy).trans ht'
    simpa only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr ht),
      inv_mul_eq_div, div_le_one ht] using hny
  have hi : (interior T).Nonempty := ⟨0, interior_mono hdisk
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by norm_num : 0 < (1 / 2 : ℝ))))⟩
  obtain ⟨e, himg⟩ := exists_affine_equilateral_of_triangle (a := p) (b := q) (c := r) hi
  change e '' unitEquilateralTriangle = T at himg
  have hto : e '' unitEquilateralTriangle ⊆ closedBall 0 2 := by
    rw [himg]
    exact hsub.trans hout
  have hdet := affine_triangle_det_bound e hto
  have hs := affine_triangle_inverse_bound e (by rwa [himg])
  have htri := affine_equilateral_jones_lower e (by norm_num : 0 < (1 / 4 : ℝ)) hs
  rw [himg] at htri
  have hnK := hK.2.2.mono interior_subset
  have hnT := hi.mono interior_subset
  obtain ⟨hBT, hPT⟩ := finite_planar_costs hTc hnT hconv
  obtain ⟨hBK, hPK⟩ := finite_planar_costs hK.1 hnK hK.2.1
  have hgap := (ENNReal.ofReal_le_iff_le_toReal hBT).mp htri
  have hparallel := hmeasure_frontier_mono 1 (hK.1.smul (a := t)) (Set.smul_set_nonempty.mpr hnK)
    (hK.2.1.smul t) hTc hscale
  have hfr : t • frontier K = frontier (t • K) := (isHomeomorph_smul₀ ht.ne').image_frontier K
  rw [← hfr, hmeasure_pos_smul 1 ht, pow_one] at hparallel
  have hcompare := ENNReal.toReal_mono hPT hparallel
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le] at hcompare
  let P := (hmeasure 1).real (frontier K)
  let S := (hmeasure 1).real (frontier T)
  change t * P ≤ S at hcompare
  have hPbound : P ≤ 100 := by
    obtain ⟨hedges, _, _, _⟩ := equilateral_edge_data
    let A := mkE2 0 0
    let B := mkE2 1 0
    let C := mkE2 (1 / 2) (Real.sqrt 3 / 2)
    have hside (a b : Space 2) (ha : a ∈ unitEquilateralTriangle)
        (hb : b ∈ unitEquilateralTriangle) :
        dist (e a) (e b) ≤ 4 := by
      have ha' := hto ⟨a, ha, rfl⟩
      have hb' := hto ⟨b, hb, rfl⟩
      rw [mem_closedBall, dist_zero_right] at ha' hb'
      rw [dist_eq_norm]
      linarith [norm_sub_le (e a) (e b)]
    have habc : ({A, B, C} : Set (Space 2)) ⊆ unitEquilateralTriangle := subset_convexHull ℝ _
    have ha := habc (show A ∈ ({A, B, C} : Set _) by simp)
    have hb' := habc (show B ∈ ({A, B, C} : Set _) by simp)
    have hc' := habc (show C ∈ ({A, B, C} : Set _) by simp)
    have hper := triangle_frontier_cost e A B C hedges
    rw [himg] at hper
    change S ≤ _ at hper
    have hs12 : S ≤ 12 := by linarith [hside _ _ ha hb', hside _ _ hb' hc', hside _ _ hc' ha]
    have hp0 : 0 ≤ P := ENNReal.toReal_nonneg
    have hpH : (1 / 2 : ℝ) * P ≤ t * P := mul_le_mul_of_nonneg_right ht' hp0
    have hp12 := hpH.trans (hcompare.trans hs12)
    linarith only [hp12]
  have hmono := ENNReal.toReal_mono hBK (barrierInf_mono hsub)
  change (barrierInf T).toReal ≤ (barrierInf K).toReal at hmono
  have hdpos := abs_pos.mpr e.linear.isUnit_det'.ne_zero
  have hfactor : (1 / 4 : ℝ) ^ 3 / 400 ≤ (1 / 4 : ℝ) ^ 3 / |e.linear.toLinearMap.det| :=
    div_le_div_of_nonneg_left (by positivity) hdpos hdet
  have hlow := mul_le_mul_of_nonneg_right hfactor (by norm_num : 0 ≤ (166 / 10 ^ 6 : ℝ))
  change S / 2 + _ ≤ _ at hgap
  change 1 / 10 ^ 700 ≤ (barrierInf K).toReal - P / 2
  dsimp only [t, δ] at hcompare
  have hpow : 1 / (10 : ℝ) ^ 700 ≤ 1 / (10 : ℝ) ^ 18 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have hgnum : 1 / 10 ^ 700 + 50 / 10 ^ 18 ≤ (1 / 4 : ℝ) ^ 3 / 400 * (166 / 10 ^ 6) :=
    (add_le_add_left hpow _).trans (by norm_num)
  generalize (1 : ℝ) / 10 ^ 700 = gap at hgnum ⊢
  linarith only [hcompare, hPbound, hgap, hmono, hlow, hgnum]

/-- Appendix A's two approximation errors combine by convexity: a neighborhood
of a convex triangle contains the hull of all selected contacts that it contains. -/
theorem normalized_near_contact_triangle_gap {K V : Set (Space 2)} (hK : FullBody K)
    (hin : closedBall 0 1 ⊆ K) (hout : K ⊆ closedBall 0 2) (hV : V ⊆ K)
    (p q r : Space 2) (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V)
    (happrox : ∀ x ∈ K, ∃ y ∈ convexHull ℝ V, dist x y ≤ 8 * (1 / 10 ^ 20) ^ 2)
    (hcontact : ∀ x ∈ V, ∃ z ∈ convexHull ℝ ({p, q, r} : Set _), dist x z ≤ 1 / 10 ^ 20) :
    1 / 10 ^ 700 ≤ planarJonesGap K := by
  let T := convexHull ℝ ({p, q, r} : Set (Space 2))
  let ε : ℝ := 1 / 10 ^ 20
  have hTC : Convex ℝ T := convex_convexHull _ _
  have hTK : T ⊆ K := by
    apply convexHull_min _ hK.2.1
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hV hp
    · exact hV hq
    · exact hV hr
  have hV' : V ⊆ T + closedBall 0 ε := by
    intro x hx
    obtain ⟨z, hz, hd⟩ := hcontact x hx
    refine ⟨z, hz, x - z, ?_, by abel_nf⟩
    simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, ε] using hd
  have hQT := convexHull_min hV' (hTC.add (convex_closedBall 0 ε))
  apply normalized_near_triangle_gap hK hin hout p q r hTK
  intro x hx
  obtain ⟨y, hy, hd⟩ := happrox x hx
  obtain ⟨z, hz, w, hw, he⟩ := hQT hy
  refine ⟨z, hz,?_⟩
  have hdz : dist y z ≤ ε := by
    rw [← he, dist_eq_norm, add_sub_cancel_left]
    simpa using hw
  have hadd := dist_triangle x y z
  dsimp only [ε] at hdz
  linarith only [hadd, hd, hdz]

end OpaqueSets
