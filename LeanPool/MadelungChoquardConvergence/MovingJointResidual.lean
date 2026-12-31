/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.MovingRadialSummation
public import LeanPool.MadelungChoquardConvergence.BoostedWeightTransfer
public import LeanPool.MadelungChoquardConvergence.BoostedProductRays
public import LeanPool.MadelungChoquardConvergence.BoostedStencilSecond

/-! # The joint residual in the lattice square norm -/

@[expose] public section

namespace C19Madelung

open Complex Finset Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction
noncomputable section

private theorem profile_cap_nonneg {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) : 0 ≤ C := by
  have h := profile.matterDecay 0
  simpa [macroTaxicab] using (abs_nonneg _).trans h

private def directionalCap (k : ℝ) (j : ℕ) : ℝ :=
  ∑ d : C19Neighbor, phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) j

private theorem directionalCap_nonneg (k : ℝ) (j : ℕ) : 0 ≤ directionalCap k j :=
  sum_nonneg fun d _ => phaseDerivativeCap_nonneg (k * (c19Coord 0 d : ℝ)) j

private theorem phaseCap_le_directional (k : ℝ) (j : ℕ) (d : C19Neighbor) :
    phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) j ≤ directionalCap k j :=
  single_le_sum (fun q _ => phaseDerivativeCap_nonneg (k * (c19Coord 0 q : ℝ)) j) (mem_univ d)

private theorem transfer_fixed_point_weight (x : MacroPoint) (k r T C : ℝ)
    (ht : |r| ≤ T + 1) (hc : 0 ≤ C) (j : ℕ) :
    C / (1 + macroTaxicab (x - r • boostVelocity k)) ^ j ≤
      C * (1 + (T + 1) * macroTaxicab (boostVelocity k) + 3) ^ j / (1 + macroTaxicab x) ^ j := by
  simpa only [zero_smul, add_zero, mul_one] using
    shifted_boost_ray_weight x k r 0 (T + 1) 1 C ht (by simp) hc j 0

private theorem normalize_joint_matter (e B S U F R : ℝ) :
    (6859 / 2 : ℝ) * e * (B / R ^ 2) + e * (4 * (S / R ^ 2) + 2 * (U / R ^ 2) + F / R ^ 2) =
      e * (((6859 / 2 : ℝ) * B + 4 * S + 2 * U + F) / R ^ 2) := by ring

private theorem normalize_joint_regulator (e S U F R : ℝ) :
    e * (2 * (S / R ^ 2) + 2 * (U / R ^ 2) + F / R ^ 2) = e * ((2 * S + 2 * U + F) / R ^ 2) := by
      ring

private theorem normalize_joint_scale (h δ L R : ℝ) :
    h ^ 2 * ((δ ^ 2) ^ 2) ^ 2 * ((δ ^ 2) ^ 2 * (L / R ^ 2)) = (L * δ ^ 12 / R ^ 2) * h ^ 2 := by
      ring

private theorem joint_normalized_bound {h δ cap L R B : ℝ} {defect : ℂ}
    (hh : 0 < h) (hR : 0 ≤ R ^ 2) (hcap : cap ≤ L)
    (hdefect : ‖defect‖ ≤ h ^ 2 * ((δ ^ 2) ^ 2) ^ 2 * B)
    (hB : B ≤ (δ ^ 2) ^ 2 * (cap / R ^ 2)) :
    ‖defect / (h : ℂ) ^ 2‖ ≤ L * δ ^ 12 / R ^ 2 := by
  have hDen : ‖(h : ℂ) ^ 2‖ = h ^ 2 := by simp [norm_pow, Real.norm_eq_abs, abs_of_pos hh]
  rw [norm_div, hDen, div_le_iff₀ (sq_pos_of_pos hh)]
  have hBound := hB.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hcap hR) (sq_nonneg (δ ^ 2)))
  exact (hdefect.trans (mul_le_mul_of_nonneg_left hBound (by positivity))).trans_eq
    (normalize_joint_scale h δ L R)

/-- The translated regulator fourth-derivative bound, with the fixed-point
weight transferred back to the observation site. -/
private theorem regulator_fourth_bound {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (x : MacroPoint)
    (k τ T m : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) (hT1 : |τ| ≤ T + 1) (hm₁ : m ≤ 1)
    (d : C19Neighbor) (s : ℝ) (hs : s ∈ Icc (-m) m) :
    |iteratedDeriv 4 (spatialLine (boostedPotential V k τ) x d) s| ≤
      C * (1 + (T + 1) * macroTaxicab (boostVelocity k) + 3) ^ 3 /
        (1 + macroTaxicab x) ^ 2 := by
  let Q := 1 + (T + 1) * macroTaxicab (boostVelocity k) + 3
  let R := 1 + macroTaxicab x
  have hR : 1 ≤ R := le_add_of_nonneg_right (macroTaxicab_nonneg x)
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hQ : 0 ≤ Q := by dsimp only [Q]; have := macroTaxicab_nonneg (boostVelocity k); positivity
  let Sχ := C * Q ^ 3
  change _ ≤ Sχ / R ^ 2
  have hline : spatialLine (boostedPotential V k τ) x d =
      spatialLine V (x - τ • boostVelocity k) d := by
    funext r
    unfold boostedPotential translatedProfile spatialLine
    abel_nf
  rw [hline]
  have hq : |s| ≤ 1 := (abs_le.mpr hs).trans hm₁
  refine (profile.fourthRegulator (x - τ • boostVelocity k) d s hq).trans ?_
  have hc := transfer_fixed_point_weight x k τ T C hT1 hC 3
  change C / (1 + macroTaxicab (x - τ • boostVelocity k)) ^ 3 ≤ Sχ / R ^ 3 at hc
  refine hc.trans ?_
  apply div_le_div_of_nonneg_left (by dsimp only [Sχ]; positivity) hR2
  rw [pow_succ R 2]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (sq_nonneg R)

/-- Both native defining defects have order delta to the ninth in the
whole lattice square norm on any fixed slow-time window. All derivative
and nonlinear-force coefficients come from the same Choquard witness. -/
theorem moving_choquard_joint_l2_residual {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 ≤ T) :
    ∃ D ≥ 0, ∀ {h δ : ℝ}, 0 < h → 0 < δ → δ ≤ 1 → h ≤ δ ^ 2 →
      0 ≤ centeredPhaseRateSq h 361 →
      ∀ n : ℕ, slowSampleTime h (δ ^ 2) (n + 1) ≤ T →
        let ref := movingChoquardSamples A V freq k h (δ ^ 2) (carrierStep h)
        SpatialBound 2 (fun i => matterStepDefect h ref n i / (h : ℂ) ^ 2) (D * δ ^ 9) ∧
        SpatialBound 2 (fun i => regulatorStepDefect h ref n i / (h : ℂ) ^ 2) (D * δ ^ 9) := by
  have hC := profile_cap_nonneg profile
  let Q := 1 + (T + 1) * macroTaxicab (boostVelocity k) + 3
  have hQ : 0 ≤ Q := by dsimp only [Q]; have := macroTaxicab_nonneg (boostVelocity k); positivity
  let M := C * Q + C * Q ^ 3 + 48 * (directionalCap k 2) * (20 * C + 960 * C ^ 2) * Q ^ 2
  have hM : 0 ≤ M := by dsimp only [M]; have := directionalCap_nonneg k 2; positivity
  let Sψ := directionalCap k 4 * (20 * C * Q ^ 2)
  let Sχ := C * Q ^ 3
  let a := 2 * kinetic * k
  let Tψ := phaseDerivativeCap (-boostFrequency freq k) 2 * ((max 1 |a|) ^ 2 * (20 * C)) * Q ^ 2
  let Tχ := a ^ 2 * (12 * C) * Q ^ 2
  let Bψ := phaseDerivativeCap (-boostFrequency freq k) 1 * ((max 1 |a|) * (20 * C)) * Q ^ 2
  let Fψ := M ^ 2 / 19 + (19 + M) * M / 361 + 2 * M ^ 3
  let Fχ := M ^ 3 + 20 * M ^ 2 / 361 + 3 * ((38 + M) * M) ^ 5 * (19 + M) / 19 ^ 8
  let Lψ := (6859 / 2 : ℝ) * Bψ + 4 * Sψ + 2 * Tψ + Fψ
  let Lχ := 2 * Sχ + 2 * Tχ + Fχ
  let L := max Lψ Lχ
  have hLψ : 0 ≤ Lψ := by
    dsimp only [Lψ, Bψ, Sψ, Tψ, Fψ]
    have := phaseDerivativeCap_nonneg (-boostFrequency freq k) 1
    have := phaseDerivativeCap_nonneg (-boostFrequency freq k) 2
    have := directionalCap_nonneg k 4
    positivity
  have hL : 0 ≤ L := hLψ.trans (le_max_left _ _)
  refine ⟨150 * L, by positivity, ?_⟩
  intro h δ hh hd hd₁ hstep hstable n hwin ref
  let m := δ ^ 2
  let e := m ^ 2
  let τ := slowSampleTime h m (n + 1)
  have hm : 0 < m := sq_pos_of_pos hd
  have hm₁ : m ≤ 1 := pow_le_one₀ hd.le hd₁
  have he : 0 ≤ e := sq_nonneg _
  have hτ : 0 ≤ τ := by unfold τ slowSampleTime; positivity
  have hτT : |τ| ≤ T := by rwa [abs_of_nonneg hτ]
  have hT1 : |τ| ≤ T + 1 := hτT.trans (by linarith)
  have htick : h * m ^ 2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg m) (hstep.trans hm₁)).trans
    (pow_le_one₀ hm.le hm₁)
  have hTickR (r : ℝ) (hr : r ∈ Icc (τ - h * m ^ 2) (τ + h * m ^ 2)) : |r| ≤ T + 1 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hτ, hT, htick, hr.1], by linarith only [hwin, htick, hr.2]⟩
  have hall (i : CubicSite) :
      ‖matterStepDefect h ref n i / (h : ℂ) ^ 2‖ ≤ L * δ ^ 12 / (1 + m * latticeTaxicab i) ^ 2 ∧
      ‖regulatorStepDefect h ref n i / (h : ℂ) ^ 2‖ ≤ L * δ ^ 12 / (1 + m * latticeTaxicab i) ^ 2
        := by
    let x := samplePoint m i
    let R := 1 + macroTaxicab x
    have hR : 1 ≤ R := le_add_of_nonneg_right (macroTaxicab_nonneg x)
    have hR0 : 0 < R := by linarith
    have hR2 : 0 < R ^ 2 := by positivity
    let Pm := boostedMatter A freq k τ
    let Pv := boostedPotential V k τ
    let p := fun j => Pm (samplePoint m j)
    let v := fun j => Pv (samplePoint m j)
    let K := scaledStencil infiniteC19 e p i
    let P := scaledStencil infiniteC19 e (fun j => (v j : ℂ) * p j) i
    have hq (s : ℝ) (hs : s ∈ Icc (-m) m) : |s| ≤ 1 := (abs_le.mpr hs).trans hm₁
    have hRay j (hj : j ≤ 4) (d : C19Neighbor) (s : ℝ) (hs : s ∈ Icc (-m) m) :
        ‖iteratedDeriv j (macroRay Pm x d) s‖ ≤ directionalCap k j * (20 * C * Q ^ 2) / R ^ 2 := by
      refine (boosted_matter_ray_weight profile k τ x d s j hj).trans ?_
      have hb := shifted_boost_ray_weight x k τ s (T + 1) 1 (20 * C) hT1 (hq s hs)
        (by positivity) 2 d
      simp only [mul_one] at hb
      change 20 * C / (1 + macroTaxicab (x - τ • boostVelocity k + s • offsetVector d)) ^ 2 ≤ 20 *
        C * Q ^ 2 / R ^ 2 at hb
      exact (mul_le_mul (phaseCap_le_directional k j d) hb (by positivity)
        (directionalCap_nonneg k j)).trans_eq (by ring)
    have hK : ‖K‖ ≤ M / R ^ 2 := by
      have hb := scaledStiffness_of_ray_second m (directionalCap k 2 * (20 * C * Q ^ 2) / R ^ 2) hm
        Pm ((boostedMatter_space_smooth A profile.matterSmooth freq k τ).of_le (by norm_num))
        i (hRay 2 (by decide))
      change ‖K‖ ≤ _ at hb
      refine hb.trans ?_
      dsimp only [M]
      rw [show 48 * (directionalCap k 2 * (20 * C * Q ^ 2) / R ^ 2) = 48 * directionalCap k 2 *
        (20 * C) * Q ^ 2 / R ^ 2 by
        ring]
      apply div_le_div_of_nonneg_right _ hR2.le
      have hDir := directionalCap_nonneg k 2
      have hPlus : 0 ≤ 48 * directionalCap k 2 * (960 * C ^ 2) * Q ^ 2 := by positivity
      have hOff : 0 ≤ C * Q + C * Q ^ 3 := by positivity
      linarith only [hPlus, hOff]
    have hVSmooth : ContDiff ℝ 4 Pv := by
      unfold Pv boostedPotential translatedProfile
      exact profile.regulatorSmooth.comp (by fun_prop)
    have hPSmooth : ContDiff ℝ 4 (fun y => (Pv y : ℂ) * Pm y) :=
      (ofRealCLM.contDiff.comp hVSmooth).mul (boostedMatter_space_smooth A profile.matterSmooth
        freq k τ)
    have hP : ‖P‖ ≤ M / R ^ 2 := by
      have hbp (d : C19Neighbor) (s : ℝ) (hs : s ∈ Icc (-m) m) :
          ‖iteratedDeriv 2 (macroRay (fun y => (Pv y : ℂ) * Pm y) x d) s‖ ≤
            directionalCap k 2 * (960 * C ^ 2 * Q ^ 2) / R ^ 2 := by
        refine (boosted_product_ray_weight profile k τ x d s 2 le_rfl).trans ?_
        have hb := shifted_boost_ray_weight x k τ s (T + 1) 1 (960 * C ^ 2) hT1 (hq s hs)
          (by positivity) 2 d
        simp only [mul_one] at hb
        change 960 * C ^ 2 / (1 + macroTaxicab (x - τ • boostVelocity k + s • offsetVector d)) ^ 2 ≤
          960 * C ^ 2 * Q ^ 2 / R ^ 2 at hb
        exact (mul_le_mul (phaseCap_le_directional k 2 d) hb (by positivity)
          (directionalCap_nonneg k 2)).trans_eq (by ring)
      have hb := scaledStiffness_of_ray_second m _ hm (fun y => (Pv y : ℂ) * Pm y)
        (hPSmooth.of_le (by norm_num)) i hbp
      change ‖P‖ ≤ _ at hb
      refine hb.trans ?_
      dsimp only [M]
      rw [show 48 * (directionalCap k 2 * (960 * C ^ 2 * Q ^ 2) / R ^ 2) =
        48 * directionalCap k 2 * (960 * C ^ 2) * Q ^ 2 / R ^ 2 by ring]
      apply div_le_div_of_nonneg_right _ hR2.le
      have hDir := directionalCap_nonneg k 2
      have hPlus : 0 ≤ 48 * directionalCap k 2 * (20 * C) * Q ^ 2 := by positivity
      have hOff : 0 ≤ C * Q + C * Q ^ 3 := by positivity
      linarith only [hPlus, hOff]
    have hV : |v i| ≤ M / R := by
      refine (profile.regulatorDecay (x - τ • boostVelocity k)).trans ?_
      have hb := transfer_fixed_point_weight x k τ T C hT1 hC 1
      simp only [pow_one] at hb
      refine hb.trans ?_
      apply div_le_div_of_nonneg_right _ hR0.le
      dsimp only [M]
      have := directionalCap_nonneg k 2
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
    have hA : ‖p i‖ ≤ M / R ^ 2 := by
      have hb := profile.matterDecay (x - τ • boostVelocity k)
      have hamp : ‖p i‖ = |A (x - τ • boostVelocity k)| := by
        change ‖boostedMatter A freq k τ x‖ = _
        simp [boostedMatter, Complex.norm_real, Real.norm_eq_abs]
      rw [hamp]
      refine (hb.trans (transfer_fixed_point_weight x k τ T C hT1 hC 3)).trans ?_
      have hMR : C * Q ^ 3 ≤ M := by
        dsimp only [M]
        have := directionalCap_nonneg k 2
        exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      refine (div_le_div_of_nonneg_right hMR (by positivity : 0 ≤ R ^ 3)).trans ?_
      apply div_le_div_of_nonneg_left hM hR2
      rw [pow_succ R 2]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (sq_nonneg R)
    obtain ⟨hfψ, hfχ⟩ := native_force_tails_inverse_square e (v i) M R (p i) K P
      (by rw [abs_of_nonneg he]; exact pow_le_one₀ hm.le hm₁) hM hR hV hA hK hP
    have hSpaceχ (d : C19Neighbor) (s : ℝ) (hs : s ∈ Icc (-m) m) :
        |iteratedDeriv 4 (spatialLine Pv x d) s| ≤ Sχ / R ^ 2 :=
      regulator_fourth_bound profile x k τ T m hC hT hT1 hm₁ d s hs
    have hTimeψ (r : ℝ) (hr : r ∈ Icc (τ - h * m ^ 2) (τ + h * m ^ 2)) :
        ‖iteratedDeriv 2 (fun t => boostedMatter A freq k t x) r‖ ≤ Tψ / R ^ 2 := by
      obtain ⟨hb, _⟩ := boosted_time_second_weights profile k r x
      refine hb.trans ?_
      have hw := transfer_fixed_point_weight x k r T (20 * C) (hTickR r hr) (by positivity) 2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
        (phaseDerivativeCap_nonneg _ _)).trans_eq (by dsimp only [Tψ, R, Q, a]; ring)
    have hTimeχ (r : ℝ) (hr : r ∈ Icc (τ - h * m ^ 2) (τ + h * m ^ 2)) :
        ‖iteratedDeriv 2 (fun t => (boostedPotential V k t x : ℂ)) r‖ ≤ Tχ / R ^ 2 := by
      obtain ⟨_, hb⟩ := boosted_time_second_weights profile k r x
      refine hb.trans ?_
      have hw := transfer_fixed_point_weight x k r T (12 * C) (hTickR r hr) (by positivity) 2
      exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by
        dsimp only [Tχ, R, Q, a]
        ring)
    have hB : ‖boostedTimeRate A freq k τ x‖ ≤ Bψ / R ^ 2 := by
      refine (boosted_time_rate_weight profile k τ x).trans ?_
      have hw := transfer_fixed_point_weight x k τ T (20 * C) hT1 (by positivity) 2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity))
        (phaseDerivativeCap_nonneg _ _)).trans_eq (by dsimp only [Bψ, R, Q, a]; ring)
    obtain ⟨hp, hc⟩ := moving_sample_pointwise_consistency profile k hh hm hstable n i
      (hRay 4 le_rfl) hSpaceχ hTimeψ hTimeχ
    change ‖matterStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 * ((6859 / 2 : ℝ) * h ^ 2 *
      ‖boostedTimeRate A freq k τ x‖ +
      e * (4 * (Sψ / R ^ 2) + 2 * (Tψ / R ^ 2) + ‖psiTail e (v i) (p i) K P‖)) at hp
    change ‖regulatorStepDefect h ref n i‖ ≤ h ^ 2 * e ^ 2 * (e * (2 * (Sχ / R ^ 2) + 2 * (Tχ / R
      ^ 2)+
      ‖chiTail e (v i) (p i) K P‖)) at hc
    have hhE : h ^ 2 ≤ e := pow_le_pow_left₀ hh.le hstep 2
    have hcoef : (6859 / 2 : ℝ) * h ^ 2 * ‖boostedTimeRate A freq k τ x‖ ≤ (6859 / 2 : ℝ) * e *
      (Bψ / R ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hhE (by norm_num)) hB (norm_nonneg _) (by positivity)
    have heq : R = 1 + m * latticeTaxicab i := by
      dsimp only [R, x]
      rw [macroTaxicab, samplePoint_taxicab _ hm.le]
    rw [← heq]
    constructor
    · refine joint_normalized_bound hh hR2.le (le_max_left Lψ Lχ) hp ?_
      change ‖psiTail e (v i) (p i) K P‖ ≤ Fψ / R ^ 2 at hfψ
      exact (add_le_add hcoef (mul_le_mul_of_nonneg_left
        (add_le_add_right hfψ (4 * (Sψ / R ^ 2) + 2 * (Tψ / R ^ 2))) he)).trans_eq
        (normalize_joint_matter e Bψ Sψ Tψ Fψ R)
    · refine joint_normalized_bound hh hR2.le (le_max_right Lψ Lχ) hc ?_
      change ‖chiTail e (v i) (p i) K P‖ ≤ Fχ / R ^ 2 at hfχ
      exact (mul_le_mul_of_nonneg_left
        (add_le_add_right hfχ (2 * (Sχ / R ^ 2) + 2 * (Tχ / R ^ 2))) he).trans_eq
        (normalize_joint_regulator e Sχ Tχ Fχ R)
  exact ⟨moving_defect_l2_of_radial δ L hd hd₁ hL _ (fun i => (hall i).1),
    moving_defect_l2_of_radial δ L hd hd₁ hL _ (fun i => (hall i).2)⟩

end
end C19Madelung
