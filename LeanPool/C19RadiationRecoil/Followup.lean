/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Support

/-! # The exact longitudinal bond sum and the next material displacement -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac LeanGauge.Matter C19Core.CoarseGraining Complex
open scoped BigOperators
noncomputable section

/-- Phase overlap of the full native area field on an oriented planar bond. -/
def areaOverlap {S : Type} (q : State S) (i j : S) : ℝ :=
  ∑ k, cross (LeanGauge.area q k i) (LeanGauge.area q k j)

theorem area_overlap_swap {S : Type} (q : State S) (i j : S) :
    areaOverlap q i j = -areaOverlap q j i := by
  rw [areaOverlap, areaOverlap, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [cross, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

variable {N : ℕ} [NeZero N]

/-- Six in each directed longitudinal C19 shell become twelve in the
unoriented chart-weighted phase-charge transfer. -/
theorem planar_transfer (x : ZMod N → ℝ) (q : State (ZMod N)) :
    chargeTransfer x (c19Bond (geometry N)) q =
      -(12 / 361 : ℝ) * ∑ z, (x (z + 1) - x z) * areaOverlap q z (z + 1) := by
  have each (z : ZMod N) :
      ∑ n : C19Neighbor,
        (x ((c19Bond (geometry N) (z,n)).target) -
          x ((c19Bond (geometry N) (z,n)).source)) * flux q (c19Bond (geometry N) (z,n)) =
        -(6 / 361 : ℝ) * ((x (z + 1) - x z) * areaOverlap q z (z + 1) +
          (x (z - 1) - x z) * areaOverlap q z (z - 1)) := by
    simp only [flux, areaOverlap, c19Bond, geometry]
    norm_num [c19Coord, c19Weight, Fin.sum_univ_succ, sub_eq_add_neg, add_comm z]
    ring
  have shift : (∑ z, (x (z - 1) - x z) * areaOverlap q z (z - 1)) =
      ∑ z, (x (z + 1) - x z) * areaOverlap q z (z + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun z => (x (z - 1) - x z) * areaOverlap q z (z - 1))]
    apply Finset.sum_congr rfl
    intro z _
    change (x (z + 1 - 1) - x (z + 1)) * areaOverlap q (z + 1) (z + 1 - 1) = _
    rw [add_sub_cancel_right, area_overlap_swap q (z + 1) z]
    ring
  rw [chargeTransfer, Fintype.sum_prod_type]
  simp_rw [each]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, shift]
  ring

private def oldLine : VectorLayer ℤ := lineLaunch true true 1
private def newLine : VectorLayer ℤ := lineLaunch true false 1
private def firstLine : VectorLayer ℤ := lineStep dt oldLine newLine
private def secondLine : VectorLayer ℤ := lineStep dt newLine firstLine

private def lineOverlap (i : ℤ) : ℝ :=
  let l := secondLine i
  let r := secondLine (i + 1)
  ∑ k, cross (wedge l.2 l.1 k) (wedge r.2 r.1 k)

private theorem second_link_sum_negative :
    lineOverlap (-2) + lineOverlap (-1) + lineOverlap 0 + lineOverlap 1 < 0 := by
  norm_num [lineOverlap, secondLine, firstLine, oldLine, newLine, lineStep, siteStep, siteForce,
    lineLaunch, sampleAt, dt_sq, vec, channels, wedge, wedgeAdjoint,
    localForce, onsiteGradient, stateOfLayer, transportResponse, c3ScaleReal, density,
    Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
    Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, cross, c3Zero]

private abbrev layerNine : State (ZMod 9) := (history 9 true 1 2).2

private theorem site_second (z : ℤ) (l : -2 ≤ z) (r : z ≤ 2) :
    atSite layerNine (z : ZMod 9) = secondLine z := by
  exact (launch_no_wrap (N := 9) 2 2 (by decide) true 1).2 z (by omega) (by omega)

private theorem actual_pair (z : ℤ) (l : -2 ≤ z) (r : z ≤ 1) :
    areaOverlap layerNine (z : ZMod 9) ((z : ZMod 9) + 1) = lineOverlap z := by
  have h₁ := site_second z l (by omega)
  have h₂ := site_second (z + 1) (by omega) (by omega)
  simp only [Int.cast_add, Int.cast_one] at h₂
  have f : LeanGauge.area layerNine = fun k i =>
      channels (atSite layerNine i) |>.1 k := rfl
  simp only [areaOverlap, lineOverlap, f, h₁, h₂, channels]

private theorem vacant_middle (i : ZMod 9) (outside : 2 < |i.valMinAbs|) :
    layerNine.psi i = 0 := by
  apply (matter_cone true 1 2 i ?_).2
  rintro ⟨k, b, rfl⟩
  have t := abs_le.mp b
  have e : ((k : ZMod 9)).valMinAbs = k :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  rw [e] at outside
  omega

private theorem zero_pair_right (i j : ZMod 9) (empty : layerNine.psi j = 0) :
    areaOverlap layerNine i j = 0 := by
  simp [areaOverlap, cross, LeanGauge.area, empty, wedge, Fin.sum_univ_three]

private theorem zero_pair_left (i j : ZMod 9) (empty : layerNine.psi i = 0) :
    areaOverlap layerNine i j = 0 := by
  rw [area_overlap_swap, zero_pair_right _ _ empty, neg_zero]

private theorem sum_nine (f : ZMod 9 → ℝ) :
    ∑ z, f z = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have cover : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} :=
    by decide
  rw [cover]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem chart_link (z : ℤ) (l : -2 ≤ z) (r : z ≤ 1) :
    centerChart 9 ((z : ZMod 9) + 1) - centerChart 9 (z : ZMod 9) = 1 := by
  have h₁ : 2 * |z| < (9 : ℤ) := by
    have e := abs_le.mpr (show -(2 : ℤ) ≤ z ∧ z ≤ 2 by omega)
    omega
  have h₂ : 2 * |z + 1| < (9 : ℤ) := by
    have e := abs_le.mpr (show -(2 : ℤ) ≤ z + 1 ∧ z + 1 ≤ 2 by omega)
    omega
  have p := chart_on_cover (N := 9) z h₁
  have q := chart_on_cover (N := 9) (z + 1) h₂
  rw [Int.cast_add, Int.cast_one] at q
  rw [q, p, Int.cast_add, Int.cast_one]
  ring

private theorem weighted_nine :
    ∑ z : ZMod 9, (centerChart 9 (z + 1) - centerChart 9 z) *
      areaOverlap layerNine z (z + 1) =
        lineOverlap (-2) + lineOverlap (-1) + lineOverlap 0 + lineOverlap 1 := by
  let f : ZMod 9 → ℝ := fun z =>
    (centerChart 9 (z + 1) - centerChart 9 z) * areaOverlap layerNine z (z + 1)
  have on (z : ℤ) (l : -2 ≤ z) (r : z ≤ 1) : f (z : ZMod 9) = lineOverlap z := by
    unfold f
    rw [chart_link z l r, actual_pair z l r, one_mul]
  have zero : f 0 = lineOverlap 0 := by
    simpa only [Int.cast_zero] using on 0 (by decide) (by decide)
  have one : f 1 = lineOverlap 1 := by simpa only [Int.cast_one] using on 1 (by decide) (by decide)
  have seven : f 7 = lineOverlap (-2) := by
    have eq : ((-2 : ℤ) : ZMod 9) = 7 := by decide
    simpa only [eq] using on (-2) (by decide) (by decide)
  have eight : f 8 = lineOverlap (-1) := by
    have eq : ((-1 : ℤ) : ZMod 9) = 8 := by decide
    simpa only [eq] using on (-1) (by decide) (by decide)
  have a₂ : f 2 = 0 := by
    unfold f
    rw [show (2 : ZMod 9) + 1 = 3 by decide,
      zero_pair_right 2 3 (vacant_middle 3 (by decide)), mul_zero]
  have a₃ : f 3 = 0 := by
    unfold f
    rw [zero_pair_left 3 (3 + 1) (vacant_middle 3 (by decide)), mul_zero]
  have a₄ : f 4 = 0 := by
    unfold f
    rw [zero_pair_left 4 (4 + 1) (vacant_middle 4 (by decide)), mul_zero]
  have a₅ : f 5 = 0 := by
    unfold f
    rw [zero_pair_left 5 (5 + 1) (vacant_middle 5 (by decide)), mul_zero]
  have a₆ : f 6 = 0 := by
    unfold f
    rw [zero_pair_left 6 (6 + 1) (vacant_middle 6 (by decide)), mul_zero]
  change ∑ z, f z = _
  rw [sum_nine f, zero, one, a₂, a₃, a₄, a₅, a₆, seven, eight]
  ring

private theorem first_link_matches (z : ℤ) (lo : -1 ≤ z) (hi : z ≤ 1) :
    dt * charge dt (history 9 true 1 2).1 (history 9 true 1 2).2 (z : ZMod 9) =
      linkCharge (second true 1) (third true 1) (z : Plane) := by
  have a := launch_no_wrap (N := 9) 2 1 (by decide) true 1
  have b := launch_no_wrap (N := 6) 2 1 (by decide) true 1
  rw [linkCharge_eq]
  have old := congrArg Prod.fst ((a.1 z (by omega) (by omega)).trans
    (b.1 z (by omega) (by omega)).symm)
  have now := congrArg Prod.fst ((a.2 z (by omega) (by omega)).trans
    (b.2 z (by omega) (by omega)).symm)
  have h₁ : (history 9 true 1 2).1.psi (z : ZMod 9) =
      (second true 1).psi (z : Plane) := by
    simpa only [cover, atSite, history, layers, launch_six, step, geometry,
      RadiationPressure.second, RadiationPressure.next, RadiationPressure.geometry] using old
  have h₂ : (history 9 true 1 2).2.psi (z : ZMod 9) =
      (third true 1).psi (z : Plane) := by
    simpa only [cover, atSite, history, layers, launch_six, step, geometry,
      RadiationPressure.second, RadiationPressure.third, RadiationPressure.next,
      RadiationPressure.geometry] using now
  simp only [charge, h₁, h₂]

private theorem previous_pair_psi :
    (history 9 true 1 2).1.psi = (history 9 true 1 1).2.psi := rfl

private theorem first_wide_charge_supported (z : ZMod 9)
    (n₀ : z ≠ 0) (n₁ : z ≠ 1) (nLeft : z ≠ -1) :
    dt * charge dt (history 9 true 1 2).1 (history 9 true 1 2).2 z = 0 := by
  have outside : ¬ reaches 1 z := by
    rintro ⟨k, b, e⟩
    have kb := abs_le.mp b
    have alt : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases alt with h | h | h <;> subst k <;> simp_all
  have hz := (matter_cone true 1 1 z outside).2
  simp [charge, cross, previous_pair_psi, hz]

private theorem one_link_moment_zero :
    chargeMoment dt (centerChart 9) (history 9 true 1 1).1 (history 9 true 1 1).2 = 0 := by
  unfold chargeMoment
  apply Finset.sum_eq_zero
  intro z _
  by_cases h : z = 0
  · subst z
    simp [centerChart]
  · have hz : (history 9 true 1 1).1.psi z = 0 := by
      simp [history, layers, launch_charge, h]
    simp [charge, cross, hz]

/-- The original kick occurs on the same nine-plane history used for the
follow-up displacement. No conclusion is transferred between preparations. -/
theorem first_interval_on_nine :
    displacement (history 9 true 1) 1 1 = moment (second true 1) (third true 1) := by
  unfold displacement
  rw [one_link_moment_zero, sub_zero]
  unfold chargeMoment
  let f := fun z : ZMod 9 =>
    centerChart 9 z * (dt * charge dt (history 9 true 1 2).1 (history 9 true 1 2).2 z)
  change ∑ z, f z = _
  have reduce : (∑ z, f z) = ∑ z ∈ ({0,1,-1} : Finset (ZMod 9)), f z := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ h
    have outside : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by simpa [not_or] using h
    simp only [f, first_wide_charge_supported z outside.1 outside.2.1 outside.2.2, mul_zero]
  have v₀ : f 0 = 0 := by simp [f, centerChart]
  have v₁ : f 1 = linkCharge (second true 1) (third true 1) 1 := by
    have chart := chart_on_cover (N := 9) 1 (by decide)
    have link := first_link_matches 1 (by decide) (by decide)
    simp only [Int.cast_one] at chart link
    unfold f
    rw [chart, link, one_mul]
  have vLeft : f (-1) = -linkCharge (second true 1) (third true 1) (-1) := by
    have chart := chart_on_cover (N := 9) (-1) (by decide)
    have link := first_link_matches (-1) (by decide) (by decide)
    simp only [Int.cast_neg, Int.cast_one] at chart link
    unfold f
    rw [chart, link, neg_mul, one_mul]
  rw [reduce, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, v₀, v₁, vLeft]
  simp [moment, sub_eq_add_neg]

/-- The first forward kick is followed by another forward interval on the
wider grid. The earlier optical wake is still relevant, so this sign alone
does not certify post-clearance recoil. -/
theorem next_forward_interval :
    0 < displacement (history 9 true 1) 2 1 := by
  have h := moment_window dt dt_pos.ne' (centerChart 9) (c19Bond (geometry 9))
    (launch 9 true true 1) (launch 9 true false 1) 2 1
  change displacement (history 9 true 1) 2 1 =
    dt ^ 2 * (∑ k ∈ Finset.range 1,
      chargeTransfer (centerChart 9) (c19Bond (geometry 9)) (history 9 true 1 (2+k)).2) at h
  rw [h, Finset.sum_range_one, Nat.add_zero, planar_transfer, weighted_nine]
  exact mul_pos (sq_pos_of_ne_zero dt_pos.ne')
    (mul_pos_of_neg_of_neg (by norm_num) second_link_sum_negative)


/-- The extra forward interval also has an exact reversal and a zero
no-pulse control, with the same slab layers in all three runs. -/
theorem next_interval_controls :
    let forward := history 9 true 1
    let reverse :=
      layers (step dt) (mirror (launch 9 true true 1)) (mirror (launch 9 true false 1))
    0 < displacement forward 2 1 ∧
      displacement reverse 2 1 = -displacement forward 2 1 ∧
      displacement (history 9 false 1) 2 1 = 0 := by
  refine ⟨next_forward_interval, reflected_window true 1 2 1 _ (center_chart_odd 9), ?_⟩
  unfold displacement
  rw [no_pulse_moment_zero 1 _ _ (center_chart_odd 9),
    no_pulse_moment_zero 1 _ _ (center_chart_odd 9), sub_zero]

end
end RadiationPressure.Wide
