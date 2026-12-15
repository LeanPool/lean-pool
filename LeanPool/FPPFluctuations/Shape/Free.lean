/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.Final
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! The free passage-time shape estimate on a finite planar window. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Shape

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem planar_dist_sq (x y : Pt 1) :
    dist x y ^ 2 = (Pt.lon x - Pt.lon y) ^ 2 + (trv x - trv y) ^ 2 := by
  rw [Proofs.Labels.dist_sq_eq_lon_tr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    PiLp.sub_apply]
  rfl

private theorem dist_le_two_mul_of_coord {x y : Pt 1} {A : ℝ} (hA : 0 ≤ A)
    (h₁ : |Pt.lon x - Pt.lon y| ≤ A) (h₂ : |trv x - trv y| ≤ A) :
    dist x y ≤ 2 * A := by
  apply (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by norm_num) hA) two_ne_zero).mp
  have hh₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hh₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hh₁ hh₂
  rw [planar_dist_sq]
  nlinarith only [hh₁, hh₂, sq_nonneg A]

private noncomputable def netPoint (z : Pt 1) (p : ℤ × ℤ) : Pt 1 :=
  pt (Pt.lon z + p.1) (trv z + p.2)

private theorem lon_netPoint (z : Pt 1) (p : ℤ × ℤ) :
    Pt.lon (netPoint z p) = Pt.lon z + p.1 := rfl

private theorem trv_netPoint (z : Pt 1) (p : ℤ × ℤ) :
    trv (netPoint z p) = trv z + p.2 := by
  simp [netPoint, trv, pt, Pt.tr_mk]

private theorem floor_mem_netInterval {a : ℝ} {K : ℤ} (ha : |a| ≤ K) :
    ⌊a⌋ ∈ Finset.Icc (-K) K := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact Finset.mem_Icc.mpr
    ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg] using hl),
      (Int.floor_le_floor hu).trans_eq (Int.floor_intCast K)⟩

private theorem net_covers {z : Pt 1} {R : ℝ} {K : ℤ} (hK : R ≤ K)
    {x : Pt 1} (hx : x ∈ closedBall z R) :
    ∃ p ∈ (Finset.Icc (-K) K).product (Finset.Icc (-K) K), dist x (netPoint z p) ≤ 2 := by
  let a := Pt.lon x - Pt.lon z
  let b := trv x - trv z
  have hd := (mem_closedBall.mp hx).trans hK
  refine ⟨(⌊a⌋, ⌊b⌋), Finset.mem_product.mpr
    ⟨floor_mem_netInterval ((Infra.Slab.abs_lon_sub_le x z).trans hd),
     floor_mem_netInterval ((Proofs.Labels.abs_tr_sub_le_dist x z 0).trans hd)⟩, ?_⟩
  rw [← mul_one (2 : ℝ)]
  apply dist_le_two_mul_of_coord (A := 1) zero_le_one
  · rw [lon_netPoint, abs_le]
    exact ⟨by linarith only [Int.floor_le a], by linarith only [Int.lt_floor_add_one a]⟩
  · rw [trv_netPoint, abs_le]
    exact ⟨by linarith only [Int.floor_le b], by linarith only [Int.lt_floor_add_one b]⟩

private theorem net_dist_center {z : Pt 1} {K : ℤ} (hK : 0 ≤ K) {p : ℤ × ℤ}
    (hp : p ∈ (Finset.Icc (-K) K).product (Finset.Icc (-K) K)) :
    dist (netPoint z p) z ≤ 2 * (K : ℝ) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
  have bound (i : ℤ) (hi : i ∈ Finset.Icc (-K) K) : |(i : ℝ)| ≤ K := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  apply dist_le_two_mul_of_coord (by exact_mod_cast hK)
  · simpa only [lon_netPoint, add_sub_cancel_left] using bound p.1 h₁
  · simpa only [trv_netPoint, add_sub_cancel_left] using bound p.2 h₂

private theorem netInterval_card {K : ℤ} (hK : 0 ≤ K) :
    ((Finset.Icc (-K) K).card : ℝ) = 2 * (K : ℝ) + 1 := by
  have h := Int.card_Icc_of_le (a := -K) (b := K) (by omega)
  exact_mod_cast (show ((Finset.Icc (-K) K).card : ℤ) = 2 * K + 1 by omega)

private theorem sqrt_mul_log_le_shape_power {d : ℝ} (hd : 1 ≤ d) :
    Real.sqrt (d * Real.log (2 + d)) ≤ 3 * d ^ ((7 : ℝ) / 10) := by
  have hd₀ := zero_lt_one.trans_le hd
  have hp := Real.rpow_nonneg hd₀.le ((2 : ℝ) / 5)
  have hc : (3 : ℝ) ^ ((2 : ℝ) / 5) ≤ 3 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by norm_num : (2 : ℝ) / 5 ≤ 1))
  have hlog : Real.log (2 + d) ≤ 9 * d ^ ((2 : ℝ) / 5) := calc
    _ ≤ (2 + d) ^ ((2 : ℝ) / 5) / ((2 : ℝ) / 5) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    _ ≤ (3 * d) ^ ((2 : ℝ) / 5) / ((2 : ℝ) / 5) := by
      gcongr
      linarith only [hd]
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hd₀.le]
      have h := mul_le_mul_of_nonneg_right hc hp
      linarith only [h, hp]
  calc
    _ ≤ Real.sqrt (d * (9 * d ^ ((2 : ℝ) / 5))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hd₀.le)
    _ = _ := by
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show d * (9 * d ^ ((2 : ℝ) / 5)) = 9 * (d ^ (1 : ℝ) * d ^ ((2 : ℝ) / 5)) by
        rw [Real.rpow_one]; ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9, ← Real.rpow_add hd₀,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hd₀.le]
      norm_num

private theorem exists_isOs_shape_pairs (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, 1 ≤ D → ∀ x y : Pt 1, dist x y ≤ D →
      Cited.IsOs X.P 1 (A * D ^ ((7 : ℝ) / 10))
        (fun ω => |X.passTime ω x y - dist x y|) := by
  obtain ⟨B, hB, hclass⟩ := Proofs.Induction.exists_isOs_abs_TRV_sub
    Proofs.Classical.classicalBoundsStatement_holds (m := 1) le_rfl X hnorm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := max (3 * B) ((M + 1) / Real.log 2)
  have hA : 0 < A := (mul_pos (by norm_num) hB).trans_le (le_max_left _ _)
  refine ⟨A, hA, fun D hD x y hxy => ?_⟩
  have hDp : 1 ≤ D ^ ((7 : ℝ) / 10) := Real.one_le_rpow hD (by norm_num)
  by_cases hd : 1 ≤ dist x y
  · apply Proofs.Profiles.isOs_passTime_of_TRV (X := X) le_rfl
      (f := fun t => |t - dist x y|) (by fun_prop)
    have hpos : 0 < B * Real.sqrt (dist x y * Real.log (2 + dist x y)) := by
      have hd' := zero_lt_one.trans_le hd
      exact mul_pos hB (Real.sqrt_pos.mpr (mul_pos hd' (Real.log_pos (by linarith only [hd]))))
    apply (hclass _ hd).mono_scale zero_le_one hpos
    calc
      _ ≤ B * (3 * dist x y ^ ((7 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_left (sqrt_mul_log_le_shape_power hd) hB.le
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm B 3]
        exact mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow dist_nonneg hxy (by norm_num)) (by positivity) hA.le
  · apply Proofs.Induction.isOs_one_of_le
      (continuous_abs.measurable.comp_aemeasurable
        ((Proofs.Profiles.aemeasurable_passTime (X := X) x y).sub_const _))
      (mul_pos hA (zero_lt_one.trans_le hDp))
    refine ae_of_all _ fun ω => ?_
    have hbound := Infra.TimeConstant.passage_bounds hm.le (hX ω) x y
    have hM : 0 ≤ M := hm.le.trans ((hX ω x).1.trans (hX ω x).2)
    have hAlog : M + 1 ≤ A * Real.log 2 := by
      exact (div_le_iff₀ hlog).mp (le_max_right _ _)
    calc
      _ ≤ M + 1 := by
        have hdist : dist x y ≤ 1 := (lt_of_not_ge hd).le
        have hT₀ := (mul_nonneg hm.le (dist_nonneg (x := x) (y := y))).trans hbound.1
        have hT₁ := hbound.2.trans (mul_le_of_le_one_right hM hdist)
        change |Infra.TimeConstant.passage (X.ρ ω) x y - dist x y| ≤ M + 1
        exact abs_le.mpr ⟨by linarith only [hT₀, hdist, hM],
          by linarith only [hT₁, dist_nonneg (x := x) (y := y)]⟩
      _ ≤ A * D ^ ((7 : ℝ) / 10) * Real.log 2 :=
        hAlog.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA.le hDp) hlog.le)

private theorem bad_pairs_measure (X : Setting.{u} 1) (M r : ℝ) (hM : 0 ≤ M)
    (hUpper : X.IsUpperBound M) (hlarge : 4 * (M + 1) ≤ r ^ ((9 : ℝ) / 10) / 2)
    (z : Pt 1) (R : ℝ) (hR : 0 ≤ R) {pTail : ℝ≥0∞}
    (hpair : ∀ x y : Pt 1, dist x y ≤ 4 * (R + 1) →
      X.P {ω | r ^ ((9 : ℝ) / 10) / 2 < |X.passTime ω x y - dist x y|} ≤ pTail) :
    X.P {ω | ∃ x ∈ closedBall z R, ∃ y ∈ closedBall z R,
        r ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|} ≤
      ENNReal.ofReal ((2 * R + 3) ^ 4) * pTail := by
  classical
  let K := ⌈R⌉
  have hK : 0 ≤ K := by exact_mod_cast hR.trans (Int.le_ceil R)
  have hRK : (K : ℝ) ≤ R + 1 := (Int.ceil_lt_add_one R).le
  let I := Finset.Icc (-K) K
  let J := I.product I
  let E (p : (ℤ × ℤ) × (ℤ × ℤ)) := {ω |
    r ^ ((9 : ℝ) / 10) / 2 <
      |X.passTime ω (netPoint z p.1) (netPoint z p.2) - dist (netPoint z p.1) (netPoint z p.2)|}
  have hsubset : {ω | ∃ x ∈ closedBall z R, ∃ y ∈ closedBall z R,
      r ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|} ⊆ ⋃ p ∈ J.product J, E p := by
    rintro ω ⟨x, hx, y, hy, hbad⟩
    obtain ⟨p, hp, hxp⟩ := net_covers (Int.le_ceil R) hx
    obtain ⟨q, hq, hyq⟩ := net_covers (Int.le_ceil R) hy
    refine mem_iUnion.mpr ⟨(p, q), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩⟩
    let x' := netPoint z p
    let y' := netPoint z q
    have ht : |X.passTime ω x y - X.passTime ω x' y'| ≤ M * (dist x x' + dist y y') :=
      Infra.TimeConstant.abs_passage_sub_le (X.measurable_ρ.comp measurable_prodMk_left)
        hM (hUpper ω) x y x' y'
    have hdist : |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
      apply abs_sub_le_iff.mpr
      have ha := dist_triangle4 x x' y' y
      have hb := dist_triangle4 x' x y y'
      rw [dist_comm y' y] at ha
      rw [dist_comm x' x] at hb
      exact ⟨by linarith only [ha], by linarith only [hb]⟩
    have herr :
        |(X.passTime ω x y - dist x y) - (X.passTime ω x' y' - dist x' y')| ≤
          4 * (M + 1) := by
      rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ((add_le_add ht hdist).trans ?_)
      have hd : dist x x' + dist y y' ≤ 4 := by linarith only [hxp, hyq]
      linarith only [mul_le_mul_of_nonneg_left hd hM, hd]
    have habs := abs_sub_abs_le_abs_sub (X.passTime ω x y - dist x y)
      (X.passTime ω x' y' - dist x' y')
    change r ^ ((9 : ℝ) / 10) / 2 < |X.passTime ω x' y' - dist x' y'|
    linarith only [hbad, habs.trans herr, hlarge]
  calc
    _ ≤ X.P (⋃ p ∈ J.product J, E p) := measure_mono hsubset
    _ ≤ ∑ p ∈ J.product J, X.P (E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ J.product J, pTail := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
      apply hpair
      have hd := dist_triangle_right (netPoint z p.1) (netPoint z p.2) z
      linarith only [hd, net_dist_center hK h₁ (z := z), net_dist_center hK h₂ (z := z), hRK]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
      apply mul_le_mul_of_nonneg_right _ (zero_le (a := pTail))
      apply ENNReal.ofReal_le_ofReal
      have hI : (I.card : ℝ) = 2 * (K : ℝ) + 1 := netInterval_card hK
      have hJ : (J.card : ℝ) = (2 * (K : ℝ) + 1) ^ 2 := by
        rw [show J.card = I.card * I.card from Finset.card_product I I,
          Nat.cast_mul, hI, pow_two]
      rw [show (J.product J).card = J.card * J.card from Finset.card_product J J,
        Nat.cast_mul, hJ, ← pow_two, ← pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hRK]) _

private theorem eventually_shape_polynomial_absorbed {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, r ^ (4 : ℕ) * Real.exp (-(c * r ^ ((1 : ℝ) / 5))) ≤
      Real.exp (-(c / 2 * r ^ ((1 : ℝ) / 5))) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 20 (c / 2) (by positivity)).comp
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 5))
  have hsmall := ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with r hr h₁
  have hr₀ := zero_le_one.trans h₁
  have he : (r ^ ((1 : ℝ) / 5)) ^ (20 : ℝ) = r ^ (4 : ℕ) := by
    rw [← Real.rpow_mul hr₀, show (1 : ℝ) / 5 * 20 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  change (r ^ ((1 : ℝ) / 5)) ^ (20 : ℝ) *
    Real.exp (-(c / 2) * r ^ ((1 : ℝ) / 5)) ≤ 1 at hr
  rw [he, neg_mul] at hr
  have h := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-(c / 2 * r ^ ((1 : ℝ) / 5)))).le
  rw [one_mul, mul_assoc, ← Real.exp_add,
    show -(c / 2 * r ^ ((1 : ℝ) / 5)) + -(c / 2 * r ^ ((1 : ℝ) / 5)) =
      -(c * r ^ ((1 : ℝ) / 5)) by ring] at h
  exact h

/-- **Lemma `shape`, free part** (l.187). -/
theorem measure_shape_free (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : ∀ C₁ : ℝ, 0 < C₁ →
    ∃ C c₀ σ r₀ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ z : Pt 1,
      X.P {ω | ∃ x ∈ Metric.closedBall z (C₁ * r), ∃ y ∈ Metric.closedBall z (C₁ * r),
          r ^ ((9 : ℝ) / 10) < |X.passTime ω x y - dist x y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * r ^ σ))) := by
  intro C₁ hC₁
  obtain ⟨A, hA, hpair⟩ := exists_isOs_shape_pairs m M X hnorm hm hX
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 ≤ M := hm.le.trans ((hX ω₀ 0).1.trans (hX ω₀ 0).2)
  let B := 4 * (C₁ + 1)
  let a := A * B ^ ((7 : ℝ) / 10)
  have ha : 0 < a := by dsimp [a, B]; positivity
  let c := 1 / (2 * a)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlarge : ∀ᶠ r : ℝ in atTop, 8 * (M + 1) ≤ r ^ ((9 : ℝ) / 10) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (9 : ℝ) / 10))) _
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and (hlarge.and (eventually_shape_polynomial_absorbed hc)))
  refine ⟨2 * (2 * C₁ + 3) ^ 4, c / 2, 1 / 5, r₀, by positivity, by norm_num, ?_⟩
  intro r hr z
  obtain ⟨hr₁, hlargeR, habsorb⟩ := hr₀ r hr
  have hrpos := zero_lt_one.trans_le hr₁
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hC₁]
  have hD : 1 ≤ B * r := hr₁.trans (le_mul_of_one_le_left hrpos.le hB)
  let pTail := ENNReal.ofReal (2 * Real.exp (-(c * r ^ ((1 : ℝ) / 5))))
  have htail (x y : Pt 1) (hd : dist x y ≤ 4 * (C₁ * r + 1)) :
      X.P {ω | r ^ ((9 : ℝ) / 10) / 2 < |X.passTime ω x y - dist x y|} ≤ pTail := by
    have hd' : dist x y ≤ B * r := by
      dsimp [B]
      linarith only [hd, hr₁]
    have hos := hpair (B * r) hD x y hd'
    rw [Real.mul_rpow (zero_le_one.trans hB) hrpos.le, ← mul_assoc] at hos
    have ht : a * r ^ ((7 : ℝ) / 10) * (c * r ^ ((1 : ℝ) / 5)) =
        r ^ ((9 : ℝ) / 10) / 2 := by
      calc
        _ = (a * c) * (r ^ ((7 : ℝ) / 10) * r ^ ((1 : ℝ) / 5)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hrpos, show (7 : ℝ) / 10 + 1 / 5 = 9 / 10 by norm_num,
            show a * c = 1 / 2 by dsimp [c]; field_simp]
          ring
    have h := Infra.Os.measure_ge_le_of_isOs hos zero_lt_one
      (mul_pos ha (Real.rpow_pos_of_pos hrpos _))
      (show 0 ≤ c * r ^ ((1 : ℝ) / 5) by positivity)
    rw [Real.rpow_one, ht] at h
    refine le_trans (measure_mono (μ := X.P) ?_) h
    intro ω hω
    exact (show r ^ ((9 : ℝ) / 10) / 2 < |X.passTime ω x y - dist x y| from hω).le
  refine (bad_pairs_measure X M r hM (fun ω x => (hX ω x).2)
    (by linarith only [hlargeR]) z _ (by positivity) htail).trans ?_
  have hcount : (2 * (C₁ * r) + 3) ^ 4 ≤ (2 * C₁ + 3) ^ 4 * r ^ 4 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hr₁]
  dsimp only [pTail]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((2 * C₁ + 3) ^ 4 * r ^ 4) * (2 * Real.exp (-(c * r ^ ((1 : ℝ) / 5)))) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (2 * (2 * C₁ + 3) ^ 4) * (r ^ 4 * Real.exp (-(c * r ^ ((1 : ℝ) / 5)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habsorb (by positivity)

end FPPFluctuations.Shape
