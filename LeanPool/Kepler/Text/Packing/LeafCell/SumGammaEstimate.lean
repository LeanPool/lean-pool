/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: AzimControl, SumGammaEstimate
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Packing.LeafCell.ChiMsbCell
public import LeanPool.Kepler.Text.Packing.LeafCell.WedgeSplit
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# Leaf Cells: Local Azimuth Control (`BDXKHTW`) and Wedge Complement (`EWYBJUA`)

Flyspeck source: `packing/leaf_cell.hl` (lines 3951–4500).
-/

@[expose] public section

/-! ### Section: `AzimControl` -/
section
namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

/-! ### Micro kit: collinearity, affine span, null sets, and azimuth helpers -/

private theorem pa18_vectorSpan_pair_le (p q : V3) :
    vectorSpan ℝ ({p, q} : Set V3) ≤ Submodule.span ℝ ({q - p} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : p ∈ ({p, q} : Set V3)), Submodule.span_le]
  rintro z ⟨u, rfl | rfl, rfl⟩
  · simp
  · exact Submodule.subset_span (Set.mem_singleton _)

/-- HOL `Collect_geom.NOT_COLLINEAR_IMP_2_UNEQUAL`. -/
theorem pa18_notCollinear3_ne {a b c : V3} (h : ¬Collinear3 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨ne₁₂_of_not_collinear h, ne₁₃_of_not_collinear h, ne₂₃_of_not_collinear h⟩

/-- HOL `Fan.th3a`: non-collinearity separates the stem pair from the tip. -/
theorem pa18_ncol3_disjoint {u0 u1 v : V3} (h : ¬Collinear3 u0 u1 v) :
    Disjoint ({u0, u1} : Set V3) ({v} : Set V3) := by
  rw [Set.disjoint_singleton_right]
  obtain ⟨_, h02, h12⟩ := pa18_notCollinear3_ne h
  rintro (rfl | rfl)
  · exact h02 rfl
  · exact h12 rfl

/-- A point of the two-point affine span is collinear with the pair. -/
theorem pa18_affSpan2_collinear {u0 u1 x : V3}
    (hx : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)) : Collinear3 u0 u1 x := by
  by_cases h01 : u0 = u1
  · subst h01
    change Collinear ℝ ({u0, u0, x} : Set V3)
    rw [show ({u0, u0, x} : Set V3) = {u0, x} by ext w; simp]
    exact collinear_pair ℝ u0 x
  · have hvs : x -ᵥ u0 ∈ vectorSpan ℝ ({u0, u1} : Set V3) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx (mem_affineSpan ℝ (by simp))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((pa18_vectorSpan_pair_le u0 u1) hvs)
    exact (collinear3_iff_smul (Ne.symm h01)).2 ⟨c, hc.symm⟩

/-- HOL `COLLINEAR_3_IN_AFFINE_HULL` (stem-pair form). -/
theorem pa18_collinear3_affSpan2 {u0 u1 x : V3} (h01 : u0 ≠ u1)
    (hcol : Collinear3 u0 u1 x) : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm h01)).1 hcol
  refine (mem_affineSpan_pair_iff_exists_lineMap_eq (p := x) (p₁ := u0) (p₂ := u1)).2 ⟨c, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, ← hc, vadd_eq_add, sub_add_cancel]

private theorem pa18_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone; norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      rw [Finset.sum_congr rfl fun w _ => smul_sub (f w) w w₀,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hvec, hone, one_smul]
    have hd : (v - w₀ : V3) ∈ vectorSpan ℝ (s ∪ t : Set V3) := by
      rw [vectorSpan_def, key]
      exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_vsub.2 ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S, rfl⟩))
    rw [SetLike.mem_coe, show v = (v -ᵥ w₀) +ᵥ w₀ from (vsub_vadd v w₀).symm,
      AffineSubspace.vadd_mem_iff_mem_direction _ (subset_affineSpan ℝ _ hw₀S),
      direction_affineSpan]
    exact hd

/-- HOL `AFF_GT_SUBSET_AFFINE_HULL` (Collect_geom). -/
theorem AFF_GT_SUBSET_AFFINE_HULL (s t : Set V3) :
    affGt s t ⊆ (affineSpan ℝ (s ∪ t) : Set V3) := fun _ hv =>
  pa18_affsign_mem_affSpan hv

/-- HOL `AFFINE_HULL_SUBSET_AFF_GE` (stem-pair form). -/
theorem pa18_affSpan2_subset_affGe {u0 u1 v : V3} (h01 : u0 ≠ u1)
    (hv : v ∉ ({u0, u1} : Set V3)) :
    (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)
      ⊆ affGe ({u0, u1} : Set V3) ({v} : Set V3) := by
  have h0v : u0 ≠ v := fun h => hv (by simp [h])
  have h1v : u1 ≠ v := fun h => hv (by simp [h])
  intro p hp
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (p := p) (p₁ := u0)
    (p₂ := u1)).1 hp
  have hfin : ({u0, u1} ∪ {v} : Set V3).Finite :=
    ((Set.finite_singleton u1).insert u0).union (Set.finite_singleton v)
  have hF := pa18_toFinset3 h01 h0v h1v hfin
  have hmem0 : u0 ∉ ({u1, v} : Finset V3) := by simp [h01, h0v]
  have hmem1 : u1 ∉ ({v} : Finset V3) := by simp [h1v]
  refine ⟨fun z => if z = u0 then 1 - r else if z = u1 then r else 0, hfin, ?_, ?_, ?_⟩
  · rw [hF, Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton,
      ← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    simp only [h01.symm, h0v.symm, h1v.symm, ↓reduceIte, zero_smul, add_zero, sub_smul,
      one_smul, smul_sub]
    abel
  · rintro z rfl
    simp [h0v.symm, h1v.symm]
  · rw [hF, Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
    simp [h01.symm, h0v.symm, h1v.symm]

/-- HOL `Conforming.NEGLIGIBLE_AFF_GE_2_1` (local form). -/
theorem pa18_nullSet_affGe2 (u0 u1 v : V3) :
    nullSet (affGe ({u0, u1} : Set V3) ({v} : Set V3)) :=
  pa18_coplanar_measure_null ⟨u0, u1, v, fun _ hx => by
    rw [show ({u0, u1, v} : Set V3) = {u0, u1} ∪ {v} by
      rw [Set.union_singleton]
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto]
    exact pa18_affsign_mem_affSpan hx⟩ subset_rfl

/-- HOL `NULLSET_RULES` (union half). -/
theorem pa18_nullSet_union {s t : Set V3} (hs : nullSet s) (ht : nullSet t) :
    nullSet (s ∪ t) :=
  le_antisymm ((MeasureTheory.measure_union_le s t).trans (by rw [hs, ht, zero_add])) zero_le

/-- HOL `NEGLIGIBLE_SUBSET`. -/
theorem pa18_nullSet_subset {s t : Set V3} (hsub : t ⊆ s) (hs : nullSet s) :
    nullSet t :=
  MeasureTheory.measure_mono_null hsub hs

/-- HOL `Local_lemmas.AZIM_DEGENERATE` contrapositive. -/
theorem pa18_azim_ne0_ncol {u0 u1 v1 v2 : V3} (h : azim u0 u1 v1 v2 ≠ 0) :
    ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 := by
  by_cases hc : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 v2
  · simp only [azim, hc, ↓reduceIte] at h; exact absurd rfl h
  · exact ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩

/-- HOL `Local_lemmas.AZIM_EQ_0_SYM2`. -/
theorem pa18_azim_sym2_ne {u0 u1 v1 v2 : V3} (h : azim u0 u1 v1 v2 ≠ 0) :
    azim u0 u1 v2 v1 ≠ 0 := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h
  intro h0
  have hsum := azim_compl hnc2 hnc1
  simp only [h0, ↓reduceIte] at hsum
  exact h hsum

/-- HOL `Local_lemmas.AZIM_RANGE`. -/
theorem pa18_azim_range (u0 u1 v1 v2 : V3) :
    0 ≤ azim u0 u1 v1 v2 ∧ azim u0 u1 v1 v2 < 2 * Real.pi :=
  ⟨azim_nonneg u0 u1 v1 v2, azim_lt_two_pi u0 u1 v1 v2⟩

/-! ### Local azimuth control kernel and `BDXKHTW` (leaf_cell.hl:3984-4166) -/

private theorem pa18w4_zOf_re (f1 f2 w u0 : V3) :
    (zOf f1 f2 (w - u0)).re = (w - u0) ⬝ᵥ f1 := by
  simp [zOf]

private theorem pa18w4_zOf_im (f1 f2 w u0 : V3) :
    (zOf f1 f2 (w - u0)).im = (w - u0) ⬝ᵥ f2 := by
  simp [zOf]

/-- Local uniform control of `azim` off the axis. -/
private theorem pa18w4_azim_loc (u0 u1 v z : V3) (h1 : ¬Collinear3 u0 u1 v)
    (hz : ¬Collinear3 u0 u1 z) (hθ0 : 0 < azim u0 u1 v z)
    (hθ1 : azim u0 u1 v z < 2 * Real.pi) (A B : ℝ)
    (hA : A < azim u0 u1 v z) (hB : azim u0 u1 v z < B) :
    ∃ ε > 0, ∀ w, dist w z < ε → ¬Collinear3 u0 u1 w ∧
      A < azim u0 u1 v w ∧ azim u0 u1 v w < B := by
  set θ₀ := azim u0 u1 v z
  have hwv : u1 ≠ u0 := fun he => h1 (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hwv)
  have hax : (u1 - u0 : V3) = dist u1 u0 • f3 := dist_eq_norm u1 u0 ▸ halign
  obtain ⟨_, _, _, _, hon13, hon23, -⟩ := id hon
  obtain ⟨ψ, ρ₁, ρz, hρ₁, hρz, hspec, hzz⟩ := azim_frame_spec h1 hz hon hax hwv
  have key : ∀ w : V3, ¬Collinear3 u0 u1 w →
      zOf f1 f2 (w - u0) = (‖zOf f1 f2 (w - u0)‖ : ℝ) *
        Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) := fun w hnc => by
    obtain ⟨ψ', t₁, tw, ht₁, htw, hw1, hww⟩ := azim_frame_spec h1 hnc hon hax hwv
    have hphase := exp_pos_mul_eq ht₁ hρ₁ (hw1.symm.trans hspec)
    have htwn : ‖zOf f1 f2 (w - u0)‖ = tw := by
      rw [hww, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htw,
        exp_unit_norm, mul_one]
    rw [htwn, hww, exp_add_I, hphase, ← exp_add_I]
  set e₀ : ℂ := Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)
  set cR : ℝ := e₀.re
  set cI : ℝ := e₀.im
  have hcunit : cR * cR + cI * cI = 1 := by
    have h2 : Complex.normSq e₀ = ‖e₀‖ ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    rw [← Complex.normSq_apply, h2, exp_unit_norm, one_pow]
  set P : V3 → ℝ := fun w => (w - u0) ⬝ᵥ f1 * cR + (w - u0) ⬝ᵥ f2 * cI
  set Q : V3 → ℝ := fun w => (w - u0) ⬝ᵥ f2 * cR - (w - u0) ⬝ᵥ f1 * cI
  have hrot : ∀ w : V3, (P w : ℂ) + (Q w : ℂ) * Complex.I = zOf f1 f2 (w - u0) * conj e₀ := by
    intro w
    refine Complex.ext ?_ ?_
    · simp [P, cR, cI, zOf]
    · simp [Q, cR, cI, zOf]; ring
  have hdotCont : ∀ f : V3, Continuous fun w : V3 => (w - u0) ⬝ᵥ f := fun f => by
    have h : Continuous fun w : V3 => inner ℝ (w - u0) f :=
      (continuous_id.sub continuous_const).inner continuous_const
    simpa only [inner_eq_dot] using h
  have hPcont : Continuous P := ((hdotCont f1).mul continuous_const).add
    ((hdotCont f2).mul continuous_const)
  have hQcont : Continuous Q := ((hdotCont f2).mul continuous_const).sub
    ((hdotCont f1).mul continuous_const)
  have hzzre : (zOf f1 f2 (z - u0)).re = ρz * cR ∧ (zOf f1 f2 (z - u0)).im = ρz * cI := by
    rw [hzz, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by ring, by ring⟩
  have hPz : P z = ρz := by
    dsimp only [P]
    rw [← pa18w4_zOf_re, ← pa18w4_zOf_im, hzzre.1, hzzre.2]
    linear_combination ρz * hcunit
  have hQz : Q z = 0 := by
    dsimp only [Q]
    rw [← pa18w4_zOf_re f1 f2 z u0, ← pa18w4_zOf_im f1 f2 z u0, hzzre.1, hzzre.2]; ring
  set m := min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
  set μ : ℝ := m / 2
  have hm_le : m ≤ θ₀ - A ∧ m ≤ B - θ₀ ∧ m ≤ θ₀ ∧ m ≤ 2 * Real.pi - θ₀ ∧ m ≤ 1 := by
    refine ⟨min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  have hμpos : 0 < μ :=
    div_pos (lt_min (by linarith) (lt_min (by linarith) (lt_min hθ0
      (lt_min (by linarith) one_pos)))) zero_lt_two
  have hμhalf : μ < Real.pi / 2 := by dsimp only [μ]; linarith [hm_le.2.2.2.2, Real.pi_gt_three]
  have htanpos : 0 < Real.tan μ := Real.tan_pos_of_pos_of_lt_pi_div_two hμpos hμhalf
  have hrt : 0 < (ρz / 2) * Real.tan μ := by positivity
  have hmemN : P ⁻¹' Set.Ioi (ρz / 2) ∩ (Q ⁻¹' Set.Iio ((ρz / 2) * Real.tan μ) ∩
      Q ⁻¹' Set.Ioi (-((ρz / 2) * Real.tan μ))) ∈ nhds z := by
    refine Filter.inter_mem (hPcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds ?_)) ?_
    · rw [Set.mem_Ioi, hPz]
      linarith
    · refine Filter.inter_mem
        (hQcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_))
        (hQcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds ?_))
      · rwa [Set.mem_Iio, hQz]
      · rw [Set.mem_Ioi, hQz]
        linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmemN
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨hPw, hQw1, hQw2⟩ := hball w (Metric.mem_ball.mpr hw)
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at hPw hQw1 hQw2
  have hncw : ¬Collinear3 u0 u1 w := fun hcol => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hwv).1 hcol
    have hdot : ∀ f : V3, f ⬝ᵥ f3 = 0 → (w - u0) ⬝ᵥ f = 0 := fun f hf => by
      rw [hc, hax, ← inner_eq_dot, real_inner_smul_left, real_inner_smul_left, inner_eq_dot,
        dotProduct_comm, hf, mul_zero, mul_zero]
    have hP0 : P w = 0 := by dsimp only [P]; rw [hdot f1 hon13, hdot f2 hon23]; ring
    linarith
  have hPne : 0 < P w := by linarith
  set Θ := Real.arctan (Q w / P w)
  have hΘbound : |Θ| < μ := by
    have hquot : |Q w / P w| < Real.tan μ := by
      rw [abs_div, abs_of_pos hPne]
      calc |Q w| / P w < (ρz / 2) * Real.tan μ / P w :=
            div_lt_div_of_pos_right (abs_lt.mpr ⟨hQw2, hQw1⟩) hPne
        _ ≤ Real.tan μ := by
            rw [div_le_iff₀ hPne, mul_comm]; exact mul_le_mul_of_nonneg_left hPw.le htanpos.le
    have hmI : μ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hμhalf⟩
    rw [abs_lt] at hquot ⊢
    exact ⟨by rw [← Real.arctan_tan hmI.1 hmI.2, ← Real.arctan_neg]; exact
      Real.arctan_lt_arctan_iff.2 hquot.1,
      by rw [← Real.arctan_tan hmI.1 hmI.2]; exact Real.arctan_lt_arctan_iff.2 hquot.2⟩
  have hΘlo : A < θ₀ + Θ ∧ 0 < θ₀ + Θ := by
    rw [abs_lt] at hΘbound; dsimp only [μ] at hΘbound
    exact ⟨by linarith [hm_le.1], by linarith [hm_le.2.2.1]⟩
  have hΘhi : θ₀ + Θ < B ∧ θ₀ + Θ < 2 * Real.pi := by
    rw [abs_lt] at hΘbound; dsimp only [μ] at hΘbound
    exact ⟨by linarith [hm_le.2.1], by linarith [hm_le.2.2.2.1]⟩
  set N := Real.sqrt (P w ^ 2 + Q w ^ 2)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hPne) (sq_nonneg
    _))
  have hroot : P w * Real.sqrt (1 + (Q w / P w) ^ 2) = N := by
    calc P w * Real.sqrt (1 + (Q w / P w) ^ 2)
        = Real.sqrt (P w ^ 2) * Real.sqrt (1 + (Q w / P w) ^ 2) := by rw [Real.sqrt_sq hPne.le]
      _ = Real.sqrt (P w ^ 2 * (1 + (Q w / P w) ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = N := by congr 1; field_simp
  have hΘexp : (N : ℂ) * Complex.exp ((Θ : ℝ) * Complex.I) = (P w : ℂ) + (Q w : ℂ) * Complex.I := by
    have hcos : N * Real.cos Θ = P w := by
      dsimp only [Θ]
      rw [Real.cos_arctan, mul_one_div, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
        ← hroot, mul_comm]
    have hsin : N * Real.sin Θ = Q w := by
      dsimp only [Θ]
      rw [Real.sin_arctan, ← hroot]; field_simp
    rw [Complex.exp_mul_I, mul_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul, hcos, ← mul_assoc, ← Complex.ofReal_mul, hsin]
  have hNzOf : N = ‖zOf f1 f2 (w - u0)‖ := by
    have hid : P w ^ 2 + Q w ^ 2 = ((w - u0) ⬝ᵥ f1) ^ 2 + ((w - u0) ⬝ᵥ f2) ^ 2 := by
      simp only [P, Q]
      linear_combination (((w - u0) ⬝ᵥ f1) ^ 2 + ((w - u0) ⬝ᵥ f2) ^ 2) * hcunit
    rw [show N = Real.sqrt (P w ^ 2 + Q w ^ 2) from rfl, hid, Complex.norm_def,
      Complex.normSq_apply, pa18w4_zOf_re, pa18w4_zOf_im]
    congr 1; ring
  have hNcn : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hcomb : Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) * conj e₀ =
      Complex.exp ((Θ : ℝ) * Complex.I) := by
    refine mul_left_cancel₀ hNcn ?_
    rw [hΘexp, hrot w, key w hncw, ← hNzOf, mul_assoc]
  have hcore : Complex.exp (((azim u0 u1 v w : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ₀ + Θ : ℝ) : ℂ) * Complex.I) := by
    have hconj : conj e₀ = Complex.exp ((-((ψ + θ₀ : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; congr 1
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I]; ring
    have h1 := congrArg (· * Complex.exp (((θ₀ : ℝ) : ℂ) * Complex.I)) hcomb
    simp only [hconj, ← Complex.exp_add] at h1
    convert h1 using 2 <;> (push_cast; ring)
  have heq := angle_eq_of_exp_eq (azim_nonneg u0 u1 v w) (azim_lt_two_pi u0 u1 v w)
    hΘlo.2.le hΘhi.2 hcore
  exact ⟨hncw, heq ▸ hΘlo.1, heq ▸ hΘhi.1⟩

private theorem pa18w4_isOpen_wedge (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1) :
    IsOpen (wedge u0 u1 v1 v2) :=
  Metric.isOpen_iff.2 fun w hw => by
    obtain ⟨ε, hε, hball⟩ := pa18w4_azim_loc u0 u1 v1 w h1 hw.1 hw.2.1
      (azim_lt_two_pi u0 u1 v1 w) 0 (azim u0 u1 v1 v2) hw.2.1 hw.2.2
    exact ⟨ε, hε, fun m hm => hball m (Metric.mem_ball.mp hm)⟩

private theorem pa18w4_isOpen_compl_wedgeGe (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1) :
    IsOpen ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) :=
  Metric.isOpen_iff.2 fun w hw => by
    have hw' : ¬(0 ≤ azim u0 u1 v1 w ∧ azim u0 u1 v1 w ≤ azim u0 u1 v1 v2) := hw.2
    have hgt : azim u0 u1 v1 v2 < azim u0 u1 v1 w :=
      not_le.mp fun hle => hw' ⟨azim_nonneg u0 u1 v1 w, hle⟩
    have hnc : ¬Collinear3 u0 u1 w := fun hcol => by
      have hz0 : azim u0 u1 v1 w = 0 := by
        simp only [azim, Or.inr hcol, ↓reduceIte]
      linarith [azim_nonneg u0 u1 v1 v2]
    obtain ⟨ε, hε, hball⟩ := pa18w4_azim_loc u0 u1 v1 w h1 hnc
      (lt_of_le_of_lt (azim_nonneg u0 u1 v1 v2) hgt) (azim_lt_two_pi u0 u1 v1 w)
      (azim u0 u1 v1 v2) (2 * Real.pi) hgt (azim_lt_two_pi u0 u1 v1 w)
    exact ⟨ε, hε, fun m hm => ⟨Set.mem_univ m, fun hcon =>
      (hball m (Metric.mem_ball.mp hm)).2.1.not_ge hcon.2⟩⟩

private theorem pa18w4_affGe_affGt {u0 u1 v x : V3} (hv : ¬Collinear3 u0 u1 v)
    (hx : x ∈ affGe ({u0, u1} : Set V3) ({v} : Set V3))
    (hline : x ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)) :
    x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3) := by
  obtain ⟨f, hfin, hvec, hsgn, hone⟩ := hx
  obtain ⟨h01, h0v, h1v⟩ := pa18_notCollinear3_ne hv
  by_cases hfv : f v = 0
  · exfalso; apply hline
    have hF := pa18_toFinset3 h01 h0v h1v hfin
    rw [hF, Finset.sum_insert (by simp [h01, h0v]), Finset.sum_insert (by simp [h1v]),
      Finset.sum_singleton] at hone hvec
    rw [hfv, zero_smul, add_zero] at hvec
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨f u1, ?_⟩
    rw [AffineMap.lineMap_apply_module, hvec, show f u0 = 1 - f u1 by linarith]
  · refine ⟨f, hfin, hvec, fun z hz => ?_, hone⟩
    rw [Set.mem_singleton_iff.1 hz]
    exact lt_of_le_of_ne (hsgn v (Set.mem_singleton v)) (Ne.symm hfv)

private theorem pa18w4_swap_via_CFFONNL {V : Set V3} {X : Set V3} {u0 u1 v : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V [u0, u1, v])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (x : V3) (hxX : x ∈ X) (hxaffGt : x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3))
    (hne : X ≠ ccCell V [u0, u1, v]) :
    X = ccCell V [u1, u0, v] := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, v]) hp hs hl'
  have hA : X ∩ ccA0 [u0, u1, v] ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨x, hxX, by simpa [ccA0] using hxaffGt⟩
  have hE : {(ccUh V [u0, u1, v]).getD 0 0, (ccUh V [u0, u1, v]).getD 1 0} ∈ edgeX V X := by
    rwa [e0, e1, pa18_getD3_0, pa18_getD3_1]
  have hcc := CFFONNL (V := V) (ul := [u0, u1, v]) hp hs hl' hX hE hA hne
  rwa [e1, e0, e2, pa18_getD3_1, pa18_getD3_0, pa18_getD3_2] at hcc

/-- HOL `BDXKHTW` (leaf_cell.hl:3984-4166). -/
theorem BDXKHTW {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0)
    (hy : ∃ y, y ∈ X ∩ wedge u0 u1 v1 v2) :
    X ⊆ wedgeGe u0 u1 v1 v2 := by
  intro x₀ hx₀
  by_contra hx₀out
  obtain ⟨hconv, _, hn1, hn2, p, q, hpw, hqX, hcopq, hpC, hqC⟩ :=
    BDXKHTW_PREP_LEMMA hs hp hl1 hl2 hX he haz hy ⟨x₀, hx₀, hx₀out⟩
  have hdisj : wedge u0 u1 v1 v2 ∩ ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, _, ht2⟩ =>
      ht2 (WEDGE_SUBSET_WEDGE_GE u0 u1 v1 v2 ht1)
  obtain ⟨x, hxseg, hxW, hxO⟩ := CONNECTED_SEGMENT_NOT_COVERED
    (pa18w4_isOpen_wedge u0 u1 v1 v2 hn1) (pa18w4_isOpen_compl_wedgeGe u0 u1 v1 v2 hn1)
    hpw.2 ⟨Set.mem_univ q, hqX.2⟩ hdisj
  have hxWG : x ∈ wedgeGe u0 u1 v1 v2 := by_contra fun h => hxO ⟨Set.mem_univ x, h⟩
  obtain ⟨v, hncv, hleafv, hxC, hpC', hqC'⟩ :
      ∃ v : V3, ¬Collinear3 u0 u1 v ∧ leaf V [u0, u1, v] ∧
        x ∈ affGe ({u0, u1} : Set V3) ({v} : Set V3) ∧
        p ∉ affGe ({u0, u1} : Set V3) ({v} : Set V3) ∧
        q ∉ affGe ({u0, u1} : Set V3) ({v} : Set V3) := by
    rcases WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2 hxWG with (h | h) | h
    · exact absurd h hxW
    · exact ⟨v1, hn1, hl1, h, fun hp => hpC (Or.inl hp), fun hq => hqC (Or.inl hq)⟩
    · exact ⟨v2, hn2, hl2, h, fun hp => hpC (Or.inr hp), fun hq => hqC (Or.inr hq)⟩
  have hxX : x ∈ X := hconv.segment_subset hpw.1 hqX.1 hxseg
  have hxp : x ≠ p := fun h => hpC' (h ▸ hxC)
  have hxq : x ≠ q := fun h => hqC' (h ▸ hxC)
  obtain ⟨c, d, hc0, hd0, hcd, hxdef⟩ := hxseg
  have hcpos : 0 < c := lt_of_le_of_ne hc0 fun h0 => by
    rw [← h0, zero_smul, zero_add, show d = 1 by linarith, one_smul] at hxdef
    exact hxq hxdef.symm
  have hdpos : 0 < d := lt_of_le_of_ne hd0 fun h0 => by
    rw [← h0, zero_smul, add_zero, show c = 1 by linarith, one_smul] at hxdef
    exact hxp hxdef.symm
  have hxspanpq : x ∈ (affineSpan ℝ ({p, q} : Set V3) : Set V3) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨d, by
      rw [AffineMap.lineMap_apply_module, show (1 - d : ℝ) = c by linarith, hxdef]⟩
  have hxnotline : x ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := fun hcon =>
    hcopq (AFF_INTER_IMP_COPLANAR p q u0 u1
      (Set.nonempty_iff_ne_empty.mp ⟨x, hxspanpq, hcon⟩))
  have hxaffGt : x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3) :=
    pa18w4_affGe_affGt hncv hxC hxnotline
  have hcontra : ∀ a b : V3, ({a, b} : Set V3) = {u0, u1} →
      leaf V [a, b, v] → X = ccCell V [a, b, v] → False := fun a b hab hlab hXeq => by
    have hset : ({a, b, v} : Set V3) = {u0, u1, v} := by
      ext t; have ht := Set.ext_iff.mp hab t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; clear * - ht; tauto
    have hncab : ¬Collinear3 a b v := fun hcol => hncv (by
      change Collinear ℝ ({u0, u1, v} : Set V3)
      rwa [← hset])
    have hχp : 0 ≤ chiMsb [a, b, v] p := CELL_NN hp hs hlab (hXeq ▸ hpw.1)
    have hχq : 0 ≤ chiMsb [a, b, v] q := CELL_NN hp hs hlab (hXeq ▸ hqX.1)
    have hχx : chiMsb [a, b, v] (c • p + d • q) = 0 := by
      refine AFFINE_IMP_CHI_MSB_0 [a, b, v] _ (by simp) ?_
      rw [pa18_set3, hxdef, hset, show ({u0, u1, v} : Set V3) = {u0, u1} ∪ {v} by
        rw [Set.union_singleton]
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto]
      exact AFF_GT_SUBSET_AFFINE_HULL _ _ hxaffGt
    rw [CHI_MSB_ADDITIVE [a, b, v] p q c d hcd] at hχx
    obtain ⟨hχp0, hχq0⟩ := ADD_NN_ZERO c d _ _ hcpos hdpos hχp hχq hχx
    have hdim := NOT_COLLINEAR_AFF_DIM2 a b v hncab
    have hmem : ∀ w : V3, chiMsb [a, b, v] w = 0 →
        w ∈ (affineSpan ℝ ({a, b, v} : Set V3) : Set V3) := fun w hw => by
      refine COPLANAR_INSERT w hdim ?_
      convert (CHI_MSB_COPLANAR a b v w).2 hw using 1
      ext t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    refine hcopq ⟨a, b, v, ?_⟩
    rintro t (ht | ht | ht | ht) <;> rw [ht]
    · exact hmem p hχp0
    · exact hmem q hχq0
    · exact mem_affineSpan ℝ (by rw [hset]; simp)
    · exact mem_affineSpan ℝ (by rw [hset]; simp)
  by_cases hXYc : X = ccCell V [u0, u1, v]
  · exact hcontra u0 u1 rfl hleafv hXYc
  · exact hcontra u1 u0 (Set.pair_comm u1 u0) (ZASUVOR hp hs hleafv).1
      (pa18w4_swap_via_CFFONNL hp hs hleafv hX he x hxX hxaffGt hXYc)

/-! ### Wedge complements and `EWYBJUA` (leaf_cell.hl:4167-4306) -/

/-- HOL `AZIM_POS_IMP_SUM_2PI_ALT`. -/
theorem AZIM_POS_IMP_SUM_2PI_ALT (a b c d : V3) (h : 0 < azim a b c d) :
    azim a b c d + azim a b d c = 2 * Real.pi := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h.ne'
  rw [azim_compl hnc1 hnc2]
  simp only [h.ne', ↓reduceIte]; ring

/-- HOL `WEDGE_GE_COMPLEMENT` (leaf_cell.hl:4167-4201). -/
theorem WEDGE_GE_COMPLEMENT (u0 u1 v1 v2 : V3) (h : azim u0 u1 v1 v2 ≠ 0) :
    (Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2 = wedge u0 u1 v2 v1 := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h
  have hu01 : u1 ≠ u0 := (ne₁₂_of_not_collinear hnc1).symm
  have hsum := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 v1 v2 (lt_of_le_of_ne (azim_nonneg _ _ _ _) h.symm)
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, wedgeGe, wedge, Set.mem_ofPred_eq]
  by_cases hcolx : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 v1 x = 0 := by simp only [azim, Or.inr hcolx, ↓reduceIte]
    exact ⟨fun hc => absurd ⟨by rw [hx0], by rw [hx0]; exact azim_nonneg _ _ _ _⟩ hc,
      fun hc _ => absurd hcolx hc.1⟩
  · constructor
    · intro hcon
      have hgt : azim u0 u1 v1 v2 < azim u0 u1 v1 x :=
        not_le.mp fun hb => hcon ⟨azim_nonneg _ _ _ _, hb⟩
      have hlt := azim_lt_two_pi u0 u1 v1 x
      have hsplit := sum4_azim_fan hu01 hnc1 hnc2 hcolx hgt.le
      exact ⟨hcolx, by linarith, by linarith⟩
    · rintro ⟨-, h3, h4⟩ hmemb
      have hsum2 := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 v2 v1 (by linarith)
      have hsplit := sum4_azim_fan hu01 hnc2 hcolx hnc1 h4.le
      have hsum3 := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 x v1 (by linarith)
      linarith [hmemb.2]

/-- HOL `WEDGE_COMPLEMENT` (leaf_cell.hl:4202-4215). -/
theorem WEDGE_COMPLEMENT (u0 u1 v1 v2 : V3) (h : azim u0 u1 v1 v2 ≠ 0) :
    (Set.univ : Set V3) \ wedge u0 u1 v1 v2 = wedgeGe u0 u1 v2 v1 := by
  have hWGC := WEDGE_GE_COMPLEMENT u0 u1 v2 v1 (pa18_azim_sym2_ne h)
  ext x
  have hiff : x ∈ wedge u0 u1 v1 v2 ↔ x ∉ wedgeGe u0 u1 v2 v1 := by
    rw [← hWGC]; simp
  simp [hiff]

/-- HOL `EWYBJUA` (leaf_cell.hl:4216-4306). -/
theorem EWYBJUA {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0) :
    X ⊆ wedgeGe u0 u1 v1 v2 ∨ X ⊆ wedgeGe u0 u1 v2 v1 := by
  by_cases hsub : X ⊆ wedgeGe u0 u1 v2 v1
  · exact Or.inr hsub
  · obtain ⟨z, hzX, hz⟩ := Set.not_subset.mp hsub
    have hzw : z ∈ wedge u0 u1 v1 v2 :=
      WEDGE_GE_COMPLEMENT u0 u1 v2 v1 (pa18_azim_sym2_ne haz) ▸ ⟨Set.mem_univ z, hz⟩
    exact Or.inl (BDXKHTW hs hp hl1 hl2 hX he haz ⟨z, hzX, hzw⟩)

end

end Kepler.Text
end

/-! ### Section: `SumGammaEstimate` -/
section
/-!
# Leaf Cells: Cluster-Sum `gammaX` Lower-Bound Estimate

Flyspeck source: `packing/sum_gamma.hl` (lines 62–1462).
-/

namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

/-! ### `setSum` arithmetic kit -/

private theorem p18_setSum_eq {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ) :
    setSum s f = ∑ x ∈ hs.toFinset, f x := by
  simp [setSum, hs]

private theorem p18_setSum_union {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (hdisj : Disjoint s t) (f : α → ℝ) : setSum (s ∪ t) f = setSum s f + setSum t f := by
  classical
  rw [p18_setSum_eq (hs.union ht), p18_setSum_eq hs, p18_setSum_eq ht, Set.Finite.toFinset_union]
  exact Finset.sum_union (Finset.disjoint_left.mpr fun a ha hb =>
    Set.disjoint_left.mp hdisj (hs.mem_toFinset.mp ha) (ht.mem_toFinset.mp hb))

private theorem p18_setSum_add {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ) :
    setSum s f + setSum s g = setSum s (fun x => f x + g x) := by
  simp only [p18_setSum_eq hs, Finset.sum_add_distrib]

private theorem p18_setSum_lmul {α : Type*} {s : Set α} (hs : s.Finite) (a : ℝ) (f : α → ℝ) :
    setSum s (fun x => a * f x) = a * setSum s f := by
  simp only [p18_setSum_eq hs, Finset.mul_sum]

private theorem p18_setSum_eq_zero {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, f a = 0) : setSum s f = 0 := by
  rw [p18_setSum_eq hs]
  exact Finset.sum_eq_zero fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_const {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (Nat.card s : ℝ) * c := by
  simp [p18_setSum_eq hs, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]

private theorem p18_setSum_fubini {α β : Type*} {B : Set α} {A : Set β}
    (hB : B.Finite) (hA : A.Finite) (f : α → β → ℝ) :
    setSum B (fun X => setSum A (fun u => f X u)) =
      setSum A (fun u => setSum B (fun X => f X u)) := by
  simp only [p18_setSum_eq hB, p18_setSum_eq hA]; exact Finset.sum_comm

private theorem p18_setSum_superset_eq {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hz : ∀ a ∈ t, a ∉ s → f a = 0) : setSum s f = setSum t f := by
  rw [p18_setSum_eq hs, p18_setSum_eq ht]
  exact Finset.sum_subset (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    fun a ha hna => hz a (ht.mem_toFinset.mp ha) (fun h => hna (hs.mem_toFinset.mpr h))

private theorem p18_setSum_filter {α : Type*} {A : Set α} (hA : A.Finite)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    setSum {u | u ∈ A ∧ P u} f = setSum A (fun u => if P u then f u else 0) := by
  have hfin : ({u | u ∈ A ∧ P u} : Set α).Finite := hA.subset fun _ hu => hu.1
  rw [p18_setSum_eq hfin, p18_setSum_eq hA,
    show hfin.toFinset = hA.toFinset.filter P by ext u; simp, Finset.sum_filter]

private theorem p18_setSum_nonneg {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ setSum s f := by
  rw [p18_setSum_eq hs]
  exact Finset.sum_nonneg fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_le {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : setSum s f ≤ setSum s g := by
  rw [p18_setSum_eq hs, p18_setSum_eq hs]
  exact Finset.sum_le_sum fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_congr {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  rw [p18_setSum_eq hs, p18_setSum_eq hs]
  exact Finset.sum_congr rfl fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_prod {α β : Type*} {A : Set α} {B : Set β} (ha : A.Finite)
    (hb : B.Finite) (f : α × β → ℝ) :
    setSum (A ×ˢ B) f = setSum A (fun a => setSum B (fun b => f (a, b))) := by
  simp only [p18_setSum_eq (ha.prod hb), p18_setSum_eq ha, p18_setSum_eq hb]
  rw [show (ha.prod hb).toFinset = ha.toFinset ×ˢ hb.toFinset by ext p; simp]
  exact Finset.sum_product ha.toFinset hb.toFinset f

/-! ### Ordered/unordered pair halving and pair-sum bound -/

private theorem p18_sum_pair_2_set (f : Set V3 → ℝ) (s : Set V3) (d : ℝ) (hs : s.Finite) :
    setSum {p : V3 × V3 | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
        (fun p => f {p.1, p.2}) =
      2 * setSum {e : Set V3 | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}} f := by
  classical
  set O : Set (V3 × V3) := {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
  set E : Set (Set V3) := {e | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}}
  have hOfin : O.Finite := (hs.prod hs).subset fun _ hp => ⟨hp.1, hp.2.1⟩
  have hEeq : E = (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' O := by
    ext e
    exact ⟨fun ⟨m, hm, n, hn, hne, hdle, he⟩ => ⟨(m, n), ⟨hm, hn, hne, hdle⟩, he.symm⟩,
      fun ⟨p, ⟨hm, hn, hne, hdle⟩, he⟩ => ⟨p.1, hm, p.2, hn, hne, hdle, he.symm⟩⟩
  have hEfin : E.Finite := hEeq ▸ hOfin.image _
  have hEtf : hEfin.toFinset = hOfin.toFinset.image (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) := by
    ext e; simp [hEeq]
  rw [p18_setSum_eq hOfin, p18_setSum_eq hEfin, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := hEfin.toFinset)
      (fun p hp => hEtf.symm ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨⟨a, b⟩, ⟨hm, hn, hne, hdle⟩, rfl⟩ := hEeq ▸ hEfin.mem_toFinset.mp he
  have hfib : hOfin.toFinset.filter (fun p => ({p.1, p.2} : Set V3) = {a, b}) = {(a, b), (b, a)} :=
    by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Set.pair_eq_pair_iff]
    constructor
    · rintro ⟨⟨_, _, huv, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hm, hn, hne, hdle⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hn, hm, hne.symm, dist_comm v u ▸ hdle⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hne' : (a, b) ≠ (b, a) := fun h => hne (Prod.mk.inj h).1
  rw [hfib, Finset.sum_pair hne', Set.pair_comm b a]
  ring

private theorem p18_pair_sum_bound {V T : Set V3} {r d M : ℝ} (hp : Packing V)
    (hTfin : T.Finite) (hTsub : T ⊆ V ∩ Metric.ball 0 r)
    (hcard : (Nat.card T : ℝ) ≤ d * r ^ 2) (hM : 0 ≤ M) :
    setSum {e : Set V3 | ∃ m ∈ T, ∃ n ∈ T, m ≠ n ∧ dist m n ≤ 2 * hplus ∧ e = {m, n}}
        (fun _ => M) ≤ 32 * (M * d) * r ^ 2 := by
  classical
  have hpair := p18_sum_pair_2_set (fun _ => M) T (2 * hplus) hTfin
  have hOeq : {p : V3 × V3 | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus} =
      {p : V3 × V3 | p ∈ T ×ˢ T ∧ (p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus)} := by
    ext p; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3,
      h4⟩⟩
  have hbound : setSum {p : V3 × V3 | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus}
      (fun _ => M) ≤ 64 * (d * r ^ 2 * M) := by
    rw [hOeq, p18_setSum_filter (hTfin.prod hTfin) _ (fun _ => M), p18_setSum_prod hTfin hTfin]
    have hinner : ∀ m ∈ T, setSum T (fun n => if m ≠ n ∧ dist m n ≤ 2 * hplus then M else 0) ≤
        64 * M := fun m hm => by
      have hfin : ({n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : Set V3).Finite :=
        hTfin.subset fun _ hn => hn.1
      rw [← p18_setSum_filter hTfin _ (fun _ => M), p18_setSum_const hfin M]
      have hfin3 : (V ∩ Metric.ball m 3).Finite :=
        (hp.finite_inter_ball (r + 3)).subset fun a ha => ⟨ha.1, Metric.mem_ball.mpr <| by
          linarith [Metric.mem_ball.mp ha.2, Metric.mem_ball.mp (hTsub hm).2, dist_triangle a m 0]⟩
      have hsub : {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} ⊆ V ∩ Metric.ball m 3 :=
        fun n ⟨hn, _, hdle⟩ => ⟨(hTsub hn).1, Metric.mem_ball.mpr <| by
          rw [dist_comm]; exact lt_of_le_of_lt hdle (by norm_num [hplus])⟩
      have hle : (Nat.card {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℝ) ≤ 64 := by
        have h1 : Nat.card {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} ≤
            Nat.card ↥(V ∩ Metric.ball m 3) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_le_ncard hsub hfin3
        have h2 := BOUNDS_VGEN_klemma m V 3 (by norm_num) hp
        linarith [show (Nat.card {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℝ) ≤
          (Nat.card ↥(V ∩ Metric.ball m 3) : ℝ) from Nat.cast_le.mpr h1]
      exact mul_le_mul_of_nonneg_right hle hM
    dsimp only
    refine (p18_setSum_le hTfin _ _ hinner).trans ?_
    rw [p18_setSum_const hTfin (64 * M)]
    calc (Nat.card T : ℝ) * (64 * M) ≤ (d * r ^ 2) * (64 * M) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 64 * (d * r ^ 2 * M) := by ring
  linarith [show 64 * (d * r ^ 2 * M) = 2 * (32 * (M * d) * r ^ 2) by ring]

/-! ### `sol0` / `mm1` / `mm2` positivity and `BOUND_GAMMA_X_lmfun` -/

private theorem p18_sol0_bounds : Real.pi / 6 ≤ sol0 ∧ sol0 < Real.pi / 5 := by
  have hpi := Real.pi_pos
  constructor
  · have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hval : Real.sqrt 3 / 2 = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
      rw [← Real.sin_pi_div_three, show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
    have hsq3 : (23 : ℝ) / 27 < Real.sqrt 3 / 2 := by
      have h46 := Real.sqrt_lt_sqrt (by norm_num) (show ((46 : ℝ) / 27) ^ 2 < 3 by norm_num)
      rw [Real.sqrt_sq (by norm_num)] at h46; linarith
    have hge : (1 : ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
      by_contra hc; push Not at hc
      have hsq : Real.sin (Real.pi / 9) ^ 2 < 1 / 9 := by nlinarith
      nlinarith [show 23 / 27 - (3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3) =
        (1 / 3 - Real.sin (Real.pi / 9)) *
          (3 - 4 * (Real.sin (Real.pi / 9) ^ 2 + Real.sin (Real.pi / 9) / 3 + 1 / 9)) by ring]
    have hcos : (1 : ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) := by
      rwa [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
    have hkey := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (by linarith) (by linarith)] at hkey
    unfold sol0; linarith
  · have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
        Real.cos_pi_div_five]
      have h25 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsqrt5 : Real.sqrt 5 < 7 / 3 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
      calc Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * Real.pi / 5)) :=
            Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) (by norm_num)
        _ = 2 * Real.pi / 5 := Real.arccos_cos (by linarith) (by linarith)
    unfold sol0; linarith

private theorem p18_mm_nonneg : 0 ≤ mm1 ∧ 0 ≤ mm2 := by
  obtain ⟨hlo, hhi⟩ := p18_sol0_bounds
  have hpi := Real.pi_pos
  have htau : 0 < tau0 := by unfold tau0; linarith
  exact ⟨div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg 8)) htau.le,
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg 2)) (by linarith)⟩

private theorem p18_cellParams_spec (V X : Set V3) (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧ X = mcell (cellParams V X).1 V
      (cellParams V X).2 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  have hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell i V ul = mcell p.1 V p.2 := by
    rcases le_or_gt i 4 with h4 | h4
    · exact ⟨(i, ul), h4, hb, rfl⟩
    · exact ⟨(4, ul), le_rfl, hb, (MCELL_EXPLICIT i V ul).2.2.2.2 h4.le⟩
  exact Classical.epsilon_spec hwit

private theorem p18_vx_finite (V X : Set V3) : (VX V X).Finite := by
  classical
  unfold VX; dsimp only; split_ifs
  · exact Set.finite_empty
  · exact Set.finite_empty
  · exact Finset.finite_toSet _

private theorem p18_edgex_finite (V X : Set V3) : (edgeX V X).Finite :=
  ((p18_vx_finite V X).prod (p18_vx_finite V X)).image (fun p : V3 × V3 => ({p.1, p.2} : Set V3))
    |>.subset fun _ ⟨u, v, he, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, he.symm⟩

private theorem p18_vx_card_le4 (V X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (VX V X) ≤ 4 := by
  classical
  obtain ⟨hk, hbarq, _⟩ := p18_cellParams_spec V X hm
  unfold VX; dsimp only; split_ifs with hnull hp0
  · simp
  · simp
  · set l := truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2
    have htsat : l.length = (cellParams V X).1 - 1 + 1 :=
      (Classical.epsilon_spec (p := fun vl : List V3 =>
        vl.length = (cellParams V X).1 - 1 + 1 ∧ initialSublist vl (cellParams V X).2)
        ⟨(cellParams V X).2.take ((cellParams V X).1 - 1 + 1),
          List.length_take_of_le (by rw [hbarq.1]; omega),
          ⟨(cellParams V X).2.drop _, (List.take_append_drop _ _).symm⟩⟩).1
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact (List.toFinset_card_le l).trans (by omega)

private theorem p18_card_edgex_le16 (V X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (edgeX V X) ≤ 16 := by
  have hfin := p18_vx_finite V X
  have hsub : edgeX V X ⊆ (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) :=
    fun _ ⟨u, v, he, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, he.symm⟩
  have h0 : Nat.card (edgeX V X) ≤
      Nat.card ((fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X)) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub ((hfin.prod hfin).image _)
  have h1 : Nat.card (edgeX V X) ≤ Nat.card (VX V X ×ˢ VX V X) :=
    h0.trans (Nat.card_image_le (hfin.prod hfin))
  rw [Nat.card_congr (Equiv.Set.prod (VX V X) (VX V X)), Nat.card_prod] at h1
  exact h1.trans (by nlinarith [p18_vx_card_le4 V X hm])

private theorem p18_BOUND_GAMMA_X_lmfun :
    ∃ c : ℝ, ∀ (V X : Set V3), Packing V → saturated V → X ∈ mcellSet V →
      gammaX V X lmfun ≤ c := by
  classical
  have h1 : (0 : ℝ) < h0 / (h0 - 1) := by norm_num [h0]
  have ⟨hmm1, hmm2⟩ := p18_mm_nonneg
  have hcoef2 : (0 : ℝ) ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have hcoef8 : (0 : ℝ) ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  refine ⟨4 / 3 * Real.pi * 8 ^ 3 + (8 * mm2 / Real.pi) * (16 * (Real.pi * (h0 / (h0 - 1)))),
    fun V X hp hs hm => ?_⟩
  rcases Set.eq_empty_or_nonempty X with rfl | ⟨p, hpX⟩
  · have hnull : nullSet (∅ : Set V3) := by simp [nullSet]
    have hvx0 : VX V ∅ = ∅ := by simp [VX, hnull]
    have hedg : edgeX V ∅ = ∅ := by ext e; simp [edgeX, hvx0]
    have hzero : gammaX V ∅ lmfun = 0 := by
      simp [gammaX, MeasureTheory.Measure.real_def, totalSolid, hvx0, hedg, setSum]
    rw [hzero]
    exact add_nonneg (by positivity) (mul_nonneg hcoef8 (mul_nonneg (by norm_num) (mul_nonneg
      Real.pi_pos.le h1.le)))
  · have hvol : MeasureTheory.volume.real X ≤ 4 / 3 * Real.pi * 8 ^ 3 := by
      have hmono : MeasureTheory.volume.real X ≤ MeasureTheory.volume.real (Metric.ball p 8) :=
        MeasureTheory.measureReal_mono (MCELL_SUBSET_BALL8_2 V X p hp hs hm hpX) (by finiteness)
      have hball : MeasureTheory.volume.real (Metric.ball p 8) = 4 / 3 * Real.pi * 8 ^ 3 := by
        rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three,
          ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by
            positivity)]
        ring
      linarith
    have hts : 0 ≤ totalSolid V X := p18_setSum_nonneg (FINITE_VX V X hp hs hm) _ fun x _ => by
      unfold sol; split
      · rename_i h
        exact div_nonneg (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg)
          (pow_nonneg (Classical.choose_spec h).1.le 3)
      · exact le_rfl
    have hsum : setSum (edgeX V X) (fun e => if e ∈ edgeX V X then
        let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
        dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) ≤
        16 * (Real.pi * (h0 / (h0 - 1))) := by
      have hle : ∀ e ∈ edgeX V X, (if e ∈ edgeX V X then
          let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
          dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) ≤ Real.pi * (h0 / (h0 - 1)) :=
        fun e he => by
          simp only [he, ↓reduceIte]
          exact mul_le_mul (DIHX_LE_PI V X _ _)
            (lmfun_bounded (by rw [HL_2]; positivity)) (lmfun_pos_le _) Real.pi_pos.le
      refine (p18_setSum_le (p18_edgex_finite V X) _ _ hle).trans ?_
      rw [p18_setSum_const (p18_edgex_finite V X)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast p18_card_edgex_le16 V X hm)
        (mul_nonneg Real.pi_pos.le h1.le)
    unfold gammaX
    have hprod := mul_le_mul_of_nonneg_left hsum hcoef8
    have hts2 := mul_nonneg hcoef2 hts
    linarith

/-! ### Auxiliary cell / vertex / critical-edge bridges -/

private theorem p18_criticalEdgeX_finite (V X : Set V3) : (criticalEdgeX V X).Finite :=
  (p18_edgex_finite V X).subset fun _ ⟨_, _, he, hex, _, _⟩ => he ▸ hex

private theorem p18_vx_sub_cell (V X : Set V3) (u : V3) (hs : saturated V) (hp : Packing V)
    (hm : X ∈ mcellSet V) (hu : u ∈ VX V X) : u ∈ X := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  by_cases hnull : nullSet (mcell i V ul)
  · simp [VX, hnull] at hu
  · rw [HDTFNFZ (v := u) hs hp hb rfl hnull] at hu; exact hu.2

private theorem p18_vx_sub_V (V X : Set V3) (u : V3) (hm : X ∈ mcellSet V)
    (hu : u ∈ VX V X) : u ∈ V := by
  obtain ⟨hk, hbarq, _⟩ := p18_cellParams_spec V X hm
  unfold VX at hu; dsimp only at hu; split_ifs at hu with hnull hp0
  · exact hu.elim
  · exact hu.elim
  · exact BARV_SUBSET V 3 _ hbarq
      (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET _ _ (by rw [hbarq.1]; omega) hu)

private theorem p18_crit_edge_mem_vx (V X : Set V3) (u v : V3)
    (he : ({u, v} : Set V3) ∈ criticalEdgeX V X) : u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v := by
  obtain ⟨_, _, _, ⟨u0, v0, hpe, hu0, hv0, hne⟩, _, _⟩ := he
  rcases Set.pair_eq_pair_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu0, hv0, hne⟩
  · exact ⟨hv0, hu0, hne.symm⟩

private theorem p18_crit_family_card (V : Set V3) (u v : V3) (hs : saturated V)
    (hp : Packing V) (hu : u ∈ V) (c2n : ℕ)
    (hc2 : ∀ (W : Set V3) (w : V3), saturated W → Packing W → w ∈ W →
      Nat.card {Y : Set V3 | Y ∈ mcellSet W ∧ w ∈ VX W Y} ≤ c2n) :
    Nat.card {X : Set V3 | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ≤ c2n := by
  have hsub : {X | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ⊆
      {X | X ∈ mcellSet V ∧ u ∈ VX V X} := fun X hX =>
    ⟨hX.1, (p18_crit_edge_mem_vx V X u v hX.2).1⟩
  have hfin2 : ({X | X ∈ mcellSet V ∧ u ∈ VX V X} : Set (Set V3)).Finite :=
    (FINITE_MCELL_SET_LEMMA_2 V 8 u hp hs).subset fun X hX =>
      ⟨MCELL_SUBSET_BALL8_2 V X u hp hs hX.1 (p18_vx_sub_cell V X u hs hp hX.1 hX.2), hX.1⟩
  refine (?_ : Nat.card _ ≤ Nat.card _).trans (hc2 V u hs hp hu)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub hfin2

/-! ### `SUM_GAMMAX_LMFUN_ESTIMATE`: cluster-sum main assembly -/

private theorem leafShellBound (V : Set V3) (width : ℝ) (hp : Packing V) :
    ∃ d : ℝ, ∀ r : ℝ, 1 ≤ r →
      (Nat.card {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - width)} : ℝ) ≤
        d * r ^ 2 := by
  obtain ⟨d, hd⟩ := PACKING_BALL_BOUNDARY V 0 0 width hp
  simp only [add_zero] at hd
  refine ⟨d, fun r hr => ?_⟩
  have heq : {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - width)} =
      (V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - width)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [heq]
  exact hd r hr

private theorem setSum_le_of_card_bound {α : Type*} {S U : Set α} {c M : ℝ}
    {f : α → ℝ} (hU : U.Finite) (hcard : (Nat.card U : ℝ) ≤ c) (hS : S ⊆ U)
    (hM : 0 ≤ M) (hf : ∀ x ∈ S, f x ≤ M) : setSum S f ≤ c * M := by
  have hSfin : S.Finite := hU.subset hS
  refine (p18_setSum_le hSfin _ _ hf).trans ?_
  rw [p18_setSum_const hSfin M]
  have hle : (Nat.card S : ℝ) ≤ (Nat.card U : ℝ) := Nat.cast_le.mpr <| by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hS hU
  exact mul_le_mul_of_nonneg_right (hle.trans hcard) hM

theorem SUM_GAMMAX_LMFUN_ESTIMATE : SUM_GAMMAX_LMFUN_ESTIMATE_concl := by
  intro V
  classical
  by_cases hsp : saturated V ∧ Packing V
  swap
  · exact ⟨0, fun _ hsat hpack _ _ _ => absurd ⟨hsat, hpack⟩ hsp⟩
  obtain ⟨hs, hp⟩ := hsp
  obtain ⟨c1, hc1⟩ := p18_BOUND_GAMMA_X_lmfun
  obtain ⟨c2n, hc2⟩ := CARD_MCELL_CONTAINS_POINT_klemma
  obtain ⟨c3, hc3⟩ := BumpP4.BOUND_BETA_BUMP
  obtain ⟨d1, hd1⟩ := leafShellBound V 8 hp
  obtain ⟨d3, hd3⟩ := leafShellBound V 16 hp
  set c2 : ℝ := (c2n : ℝ)
  set cc1 : ℝ := max c1 1
  set cc3 : ℝ := max c3 1
  have hc2pos : 0 ≤ c2 := Nat.cast_nonneg _
  have hcc1pos : 0 ≤ cc1 := le_trans zero_le_one (le_max_right c1 1)
  have hcc3pos : 0 ≤ cc3 := le_trans zero_le_one (le_max_right c3 1)
  refine ⟨-(32 * (c2 * cc1 * d1) + 32 * (c2 * cc3 * d3)), fun r hsat hpack hr1 hcc hts => ?_⟩
  set T1 : Set V3 := V ∩ Metric.ball 0 r
  set T3 : Set V3 := {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 8)}
  set T3' : Set V3 := {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 16)}
  have hT1fin : T1.Finite := hp.finite_inter_ball r
  have hT3sub : T3 ⊆ T1 := fun _ hu => ⟨hu.1, hu.2.1⟩
  have hT3'sub : T3' ⊆ T1 := fun _ hu => ⟨hu.1, hu.2.1⟩
  have hT3fin : T3.Finite := hT1fin.subset hT3sub
  have hT3'fin : T3'.Finite := hT1fin.subset hT3'sub
  have hd1r : (Nat.card T3 : ℝ) ≤ d1 * r ^ 2 := hd1 r hr1
  have hd3r : (Nat.card T3' : ℝ) ≤ d3 * r ^ 2 := hd3 r hr1
  set B : Set (Set V3) := {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
  set B0 : Set (Set V3) := {X | X ∈ B ∧ criticalEdgeX V X = ∅}
  set B1 : Set (Set V3) := {X | X ∈ B ∧ criticalEdgeX V X ≠ ∅}
  have hBfin : B.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
  have hB0fin : B0.Finite := hBfin.subset fun _ hX => hX.1
  have hB1fin : B1.Finite := hBfin.subset fun _ hX => hX.1
  have hB0pos : 0 ≤ setSum B0 (fun X => gammaX V X lmfun) :=
    p18_setSum_nonneg hB0fin _ fun X hX => hts V X hsat hpack hX.1.2 hX.2
  have hBsplit : B = B0 ∪ B1 := by
    ext X
    simp only [B0, B1, Set.mem_union, Set.mem_ofPred]
    tauto
  have hB0B1disj : Disjoint B0 B1 := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  set T2 : Set (Set V3) := {y | ∃ u ∈ T1, ∃ v ∈ T1, u ≠ v ∧ y = {u, v} ∧ hl [u, v] ≤ hplus}
  let pairsOf (S : Set V3) : Set (Set V3) :=
    {e | ∃ m ∈ S, ∃ n ∈ S, m ≠ n ∧ dist m n ≤ 2 * hplus ∧ e = {m, n}}
  set T4 := pairsOf T3
  set T4' := pairsOf T3'
  have hT2fin : T2.Finite :=
    ((hT1fin.prod hT1fin).image (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset
      fun _ ⟨u, hu, v, hv, _, he, _⟩ => ⟨(u, v), ⟨hu, hv⟩, he.symm⟩
  have hPairsFin : ∀ {S : Set V3}, S.Finite → (pairsOf S).Finite := fun hS =>
    ((hS.prod hS).image (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset
      fun _ ⟨m, hm, n, hn, _, _, he⟩ => ⟨(m, n), ⟨hm, hn⟩, he.symm⟩
  have hPairsSub : ∀ {S : Set V3}, S ⊆ T1 → pairsOf S ⊆ T2 := fun hS _ ⟨m, hm, n, hn, hne, hdle, he⟩
    =>
    ⟨m, hS hm, n, hS hn, hne, he, by rw [HL_2]; linarith⟩
  have hT4fin : T4.Finite := hPairsFin hT3fin
  have hT4'fin : T4'.Finite := hPairsFin hT3'fin
  have hT4sub : T4 ⊆ T2 := hPairsSub hT3sub
  have hT4'sub : T4' ⊆ T2 := hPairsSub hT3'sub
  have hcritT2 : ∀ X ∈ B, ∀ e ∈ criticalEdgeX V X, e ∈ T2 := by
    intro X hX e he
    rcases he with ⟨u, v, rfl, hex, hlo, hhi⟩
    obtain ⟨huVX, hvVX, huv⟩ := p18_crit_edge_mem_vx V X u v ⟨u, v, rfl, hex, hlo, hhi⟩
    exact ⟨u, ⟨p18_vx_sub_V V X u hX.2 huVX, hX.1 (p18_vx_sub_cell V X u hs hp hX.2 huVX)⟩,
      v, ⟨p18_vx_sub_V V X v hX.2 hvVX, hX.1 (p18_vx_sub_cell V X v hs hp hX.2 hvVX)⟩,
      huv, rfl, hhi⟩
  have hcritXset : ∀ X ∈ B, criticalEdgeX V X = {e | e ∈ T2 ∧ e ∈ criticalEdgeX V X} :=
    fun X hX => Set.ext fun e => ⟨fun he => ⟨hcritT2 X hX e he, he⟩, fun h => h.2⟩
  have hT2pts : ∀ e ∈ T2, ∃ u v : V3, e = {u, v} ∧ u ≠ v ∧
      u ∈ V ∧ u ∈ Metric.ball 0 r ∧ v ∈ V ∧ v ∈ Metric.ball 0 r ∧ dist u v ≤ 2 * hplus := by
    rintro e ⟨u, hu, v, hv, hne, rfl, hle⟩
    exact ⟨u, v, rfl, hne, hu.1, hu.2, hv.1, hv.2, by rw [HL_2] at hle; linarith⟩
  have hfamfin : ∀ e ∈ T2, (cellCluster V e).Finite := fun e he => by
    obtain ⟨u, v, rfl, _, _, _, _, _, _⟩ := hT2pts e he
    exact (FINITE_MCELL_SET_LEMMA_2 V 8 u hp hs).subset fun X hX =>
      ⟨MCELL_SUBSET_BALL8_2 V X u hp hs hX.2 (CRITICAL_EDGEX_SUBSET_MCELL V X _ hp hs hX.2 hX.1 (by
        simp)), hX.2⟩
  have hfamcard : ∀ e ∈ T2, (Nat.card (cellCluster V e) : ℝ) ≤ c2 := fun e he => by
    obtain ⟨u, v, rfl, _, huV, _, _, _, _⟩ := hT2pts e he
    rw [show cellCluster V {u, v} = {X | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X}
      by ext X; simp only [cellCluster, Set.mem_ofPred]; clear * -; tauto]
    exact Nat.cast_le.mpr (p18_crit_family_card V u v hs hp huV c2n hc2)
  let inB (s : ℝ) (e : Set V3) : Set (Set V3) := {X | X ∈ cellCluster V e ∧ X ⊆ Metric.ball 0 s}
  let outB (s : ℝ) (e : Set V3) : Set (Set V3) := {X | X ∈ cellCluster V e ∧ ¬(X ⊆ Metric.ball 0 s)}
  have hInFin : ∀ s, ∀ e ∈ T2, (inB s e).Finite := fun _ e he => (hfamfin e he).subset fun _ h =>
    h.1
  have hOutFin : ∀ s, ∀ e ∈ T2, (outB s e).Finite := fun _ e he => (hfamfin e he).subset fun _ h =>
    h.1
  have hSplit : ∀ s e, cellCluster V e = inB s e ∪ outB s e := fun s e => by
    ext X; simp only [inB, outB, Set.mem_union, Set.mem_ofPred]; clear * -; tauto
  have hDisj : ∀ s e, Disjoint (inB s e) (outB s e) := fun _ _ =>
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hSubLe : ∀ {e : Set V3}, e ∈ T2 → ∀ {S : Set (Set V3)}, S ⊆ cellCluster V e →
      ∀ {M : ℝ}, 0 ≤ M → ∀ {f : Set V3 → ℝ}, (∀ X ∈ S, f X ≤ M) → setSum S f ≤ c2 * M :=
    fun {e} he {_} hS {_} hM {_} hf =>
      setSum_le_of_card_bound (hfamfin e he) (hfamcard e he) hS hM hf
  have hOutEmpty : ∀ {s : ℝ} {e : Set V3}, e ∈ T2 →
      e ∉ pairsOf {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (s - 8)} →
      outB s e = ∅ := by
    intro s e he hne
    obtain ⟨u, v, rfl, huv, huV, huB, hvV, hvB, hdle⟩ := hT2pts e he
    refine Set.eq_empty_iff_forall_notMem.mpr fun X ⟨hfam, hnotsub⟩ => ?_
    obtain ⟨p, hpX, hpball⟩ := Set.not_subset.mp hnotsub
    have hsubX := CRITICAL_EDGEX_SUBSET_MCELL V X {u, v} hp hs hfam.2 hfam.1
    have hpu : dist p u < 8 := MCELL_SUBSET_BALL8_2 V X u hp hs hfam.2 (hsubX (by simp)) hpX
    have hpv : dist p v < 8 := MCELL_SUBSET_BALL8_2 V X v hp hs hfam.2 (hsubX (by simp)) hpX
    have hp0 : s ≤ dist p 0 := not_lt.mp fun hc => hpball (Metric.mem_ball.mpr hc)
    exact hne ⟨u, ⟨huV, huB, fun h => by linarith [Metric.mem_ball.mp h, dist_triangle p u 0]⟩,
      v, ⟨hvV, hvB, fun h => by linarith [Metric.mem_ball.mp h, dist_triangle p v 0]⟩,
      huv, hdle, rfl⟩
  -- reweight B1 over T2
  have hreweight : setSum B1 (fun X => gammaX V X lmfun) =
      setSum T2 (fun e => setSum (inB r e) (fun X => gammaX V X lmfun * criticalWeight V X)) := by
    have hstep : ∀ X ∈ B1, gammaX V X lmfun =
        setSum T2 (fun e => if e ∈ criticalEdgeX V X then gammaX V X lmfun * criticalWeight V X else
          0) := by
      intro X ⟨hXB, hne⟩
      have hfinC := p18_criticalEdgeX_finite V X
      have hpos : (0 : ℝ) < (Nat.card (criticalEdgeX V X) : ℝ) := Nat.cast_pos.mpr <| by
        obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinC]
        exact Finset.card_pos.mpr ⟨e, hfinC.mem_toFinset.mpr he⟩
      have h1 : setSum (criticalEdgeX V X) (fun _ => gammaX V X lmfun * criticalWeight V X) =
          gammaX V X lmfun := by
        rw [p18_setSum_lmul hfinC, p18_setSum_const hfinC, criticalWeight, mul_comm _ (1 / _),
          div_mul_cancel₀ 1 hpos.ne', mul_one]
      conv_lhs => rw [← h1, hcritXset X hXB, p18_setSum_filter hT2fin]
    rw [p18_setSum_congr hB1fin hstep, p18_setSum_fubini hB1fin hT2fin]
    refine p18_setSum_congr hT2fin fun e _ => ?_
    rw [← p18_setSum_filter hB1fin]
    congr 1
    ext Y
    refine ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ => ⟨⟨h3, h2⟩, h1⟩,
      fun ⟨⟨h3, h2⟩, h1⟩ => ⟨⟨⟨h1, h2⟩, fun hc => Set.notMem_empty e (hc ▸ h3)⟩, h3⟩⟩
  -- per-edge cluster inequality summed over T2
  have hQ1 : 0 ≤ setSum T2 (fun e => setSum (inB r e) (fun X => gammaX V X lmfun * criticalWeight V
    X)) +
      setSum T2 (fun e => setSum (outB r e) (fun X => gammaX V X lmfun * criticalWeight V X)) +
      setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) := by
    rw [p18_setSum_add hT2fin, p18_setSum_add hT2fin]
    refine p18_setSum_nonneg hT2fin _ fun e he => ?_
    have h0 : 0 ≤ setSum (cellCluster V e)
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X) := by
      simpa only [clusterGamma] using hcc e
    rw [← p18_setSum_add (hfamfin e he),
      hSplit r e, p18_setSum_union (hInFin r e he) (hOutFin r e he) (hDisj r e),
      ← hSplit r e] at h0
    linarith
  -- inner (ball (r - 8)) beta-bump sum vanishes
  have hQ3in : setSum T2 (fun e => setSum (inB (r - 8) e) (fun X => betaBumpV1 V e X)) = 0 := by
    set B8 : Set (Set V3) := {X | X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V}
    have htfin : B8.Finite := FINITE_MCELL_SET_LEMMA_2 V (r - 8) 0 hp hs
    have hstep : ∀ e, setSum (inB (r - 8) e) (fun X => betaBumpV1 V e X) =
        setSum B8 (fun X => if e ∈ criticalEdgeX V X then betaBumpV1 V e X else 0) := fun e => by
      rw [← p18_setSum_filter htfin]; congr 1
      ext X; simp only [inB, cellCluster, B8, Set.mem_ofPred]; clear * -; tauto
    simp only [hstep]
    rw [p18_setSum_fubini hT2fin htfin]
    refine p18_setSum_eq_zero htfin _ fun X ⟨hsubt, hmX⟩ => ?_
    have hXB : X ∈ B := ⟨hsubt.trans (Metric.ball_subset_ball (by linarith)), hmX⟩
    rw [← p18_setSum_filter hT2fin, ← hcritXset X hXB]
    exact BumpP4.SUM_BETA_BUMP_LEMMA V X hs hp hmX
  -- T2 remainder bounds via T4 / T4'
  have hT2Q2 : setSum T2 (fun e => setSum (outB r e)
      (fun X => gammaX V X lmfun * criticalWeight V X)) ≤ 32 * (c2 * cc1 * d1) * r ^ 2 := by
    rw [← p18_setSum_superset_eq hT4fin hT2fin hT4sub _ fun e he hne => by
      rw [hOutEmpty he hne]; exact p18_setSum_eq_zero Set.finite_empty _ fun _ h => h.elim]
    refine (p18_setSum_le hT4fin _ _ fun e he => hSubLe (S := outB r e) (hT4sub he) (fun _ h => h.1)
      hcc1pos fun X hX => ?_).trans
      (by simpa only [mul_assoc] using p18_pair_sum_bound hp hT3fin hT3sub hd1r (mul_nonneg hc2pos
        hcc1pos))
    have hgm : gammaX V X lmfun ≤ cc1 := (hc1 V X hp hs hX.1.2).trans (le_max_left _ _)
    have hW0 : 0 ≤ criticalWeight V X := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hW1 : criticalWeight V X ≤ 1 := by
      unfold criticalWeight
      by_cases h0 : Nat.card (criticalEdgeX V X) = 0
      · simp [h0]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
          (by exact_mod_cast Nat.pos_of_ne_zero h0)
    nlinarith only [hgm, hW0, hW1, hcc1pos]
  have hT2Q3 : setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) ≤
      32 * (c2 * cc3 * d3) * r ^ 2 := by
    have hQ3split : setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) =
        setSum T2 (fun e => setSum (inB (r - 8) e) (fun X => betaBumpV1 V e X)) +
        setSum T2 (fun e => setSum (outB (r - 8) e) (fun X => betaBumpV1 V e X)) := by
      rw [p18_setSum_add hT2fin]
      exact p18_setSum_congr hT2fin fun e he => by
        rw [hSplit (r - 8) e, p18_setSum_union (hInFin _ e he) (hOutFin _ e he) (hDisj _ e)]
    rw [hQ3split, hQ3in, zero_add, ← p18_setSum_superset_eq hT4'fin hT2fin hT4'sub _ fun e he hne =>
      by
      have hne' : e ∉ pairsOf {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 8 - 8)} :=
        by
        rwa [show r - 8 - 8 = r - 16 by ring]
      rw [hOutEmpty (s := r - 8) he hne']
      exact p18_setSum_eq_zero Set.finite_empty _ fun _ h => h.elim]
    refine (p18_setSum_le hT4'fin _ _ fun e he => hSubLe (S := outB (r - 8) e) (hT4'sub he) (fun _ h
      => h.1) hcc3pos fun X hX =>
      (hc3 V X e hs hp hX.1.2 hX.1.1).trans (le_max_left _ _)).trans
      (by simpa only [mul_assoc] using p18_pair_sum_bound hp hT3'fin hT3'sub hd3r (mul_nonneg hc2pos
        hcc3pos))
  -- final assembly
  rw [hBsplit, p18_setSum_union hB0fin hB1fin hB0B1disj, hreweight]
  linarith

end

end Kepler.Text
end
