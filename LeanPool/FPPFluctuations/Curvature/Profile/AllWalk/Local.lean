/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Tail
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Price
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two-cap comparison and the uniform probability bound for one bad piece. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private noncomputable def allWalkPairTest (μ : PtNorm 1) (t q C v : ℝ) (m : ℕ)
    (x y : Vertex 1) : Set (Config 1) :=
  {ω | let r := ((y.1 : ℝ) - (x.1 : ℝ)) / m
    0 < r ∧ r ≤ 6 ∧ |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ (5 / 2) * (m * r) ∧
    C * v ^ 2 * (3 + Real.sqrt (|regTransverse t x y| / q ^ 2)) * q <
      |(passageTime ω x y : ℝ) - μ.val (point y - point x)|}

private theorem allWalk_pair_test_bound (P : Measure (Config 1)) (μ : PtNorm 1)
    {t q C v : ℝ} {m : ℕ} {u z : Vertex 1} (hmr : 0 < (m : ℝ))
    (hpoint : 0 < (z.1 : ℝ) - u.1 → (z.1 : ℝ) - u.1 ≤ 6 * m →
      |(z.2 0 : ℝ) - u.2 0| ≤ (5 / 2) * ((z.1 : ℝ) - u.1) →
        P {ω | C * v ^ 2 * (3 + Real.sqrt (|regTransverse t u z| / q ^ 2)) * q <
          |(passageTime ω u z : ℝ) - μ.val (point z - point u)|} ≤
          ENNReal.ofReal (Real.exp (-v))) :
    P (allWalkPairTest μ t q C v m u z) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  let r := ((z.1 : ℝ) - (u.1 : ℝ)) / m
  by_cases h : 0 < r ∧ r ≤ 6 ∧ |(z.2 0 : ℝ) - (u.2 0 : ℝ)| ≤ (5 / 2) * (m * r)
  · have hpos := (div_pos_iff_of_pos_right hmr).mp h.1
    have hlen := (div_le_iff₀ hmr).mp h.2.1
    have har : (m : ℝ) * r = (z.1 : ℝ) - u.1 := by dsimp [r]; field_simp
    have hsl := h.2.2
    rw [har] at hsl
    exact (measure_mono (s := allWalkPairTest μ t q C v m u z) (fun _ hω => hω.2.2.2)).trans
      (hpoint hpos hlen hsl)
  · have he : allWalkPairTest μ t q C v m u z = ∅ := by
      ext ω
      exact ⟨fun hω => (h ⟨hω.1, hω.2.1, hω.2.2.1⟩).elim, fun hω => hω.elim⟩
    simp [he]

private theorem allWalk_absorb_cell_count {K B D v : ℝ} {count : ℕ} (hK : 0 ≤ K)
    (hD₁ : 1 ≤ D) (hcard : (count : ℝ) ≤ B * D) (hExp : D ≤ Real.exp (v / 2)) :
    (K + (count : ℝ) * (K + 1)) * Real.exp (-v) ≤
      (K + B * (K + 1)) * Real.exp (-(1 / 2 * v)) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg count).trans hcard) (zero_lt_one.trans_le hD₁)
  have he : Real.exp (-v) = Real.exp (-(v / 2)) * Real.exp (-(v / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (K + (count : ℝ) * (K + 1)) * Real.exp (-v) ≤
      (K + B * (K + 1)) * D * Real.exp (-v) := by
        have hK' := le_mul_of_one_le_right hK hD₁
        have hcard' := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K + 1)
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hK', hcard']) (Real.exp_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg (-(v / 2)))
      change D * Real.exp (-(v / 2)) ≤ Real.exp (v / 2) * Real.exp (-(v / 2)) at h
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      have hh := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(v / 2)))
      rw [one_mul] at hh
      rw [he, mul_assoc (K + B * (K + 1)), ← mul_assoc D]
      change _ ≤ (K + B * (K + 1)) * Real.exp (-(1 / 2 * v))
      rw [show (1 : ℝ) / 2 * v = v / 2 by ring]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem allWalk_window_budget {U D G H : ℝ} (hU : 0 < U) (hD : 0 < D)
    (hG : 0 < G) (hH : 0 < H) :
    let ε := min (U / (2 * (D + 2))) (min (1 / (2 * (D + 2))) (G / H))
    0 < ε ∧ 2 * (D + 2) * ε ≤ U ∧ 2 * (D + 2) * ε ≤ 1 ∧ H * ε ≤ G := by
  intro ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεU : 2 * (D + 2) * ε ≤ U := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hε₁ : 2 * (D + 2) * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hεG : H * ε ≤ G := by
    rw [mul_comm]
    exact (le_div_iff₀ hH).1 ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨hε, hεU, hε₁, hεG⟩

private theorem allWalk_span_slopes {t q m D ε U n z d : ℝ}
    (hmr : 0 < m) (hn : 0 < n) (ht : |t| ≤ 5 / 4) (hD : 1 ≤ D)
    (hU₀ : 0 < U) (hn₀ : m / 2 ≤ n) (hz : |z| ≤ (D + 2) * q ^ 2)
    (hqM : q ^ 2 ≤ ε * m) (hε₁ : 2 * (D + 2) * ε ≤ 1)
    (hεU : 2 * (D + 2) * ε ≤ U) (he : d = z + t * n) :
    |d| ≤ (5 / 2) * n ∧ |z| / n ≤ U := by
  have hmq : (D + 2) * q ^ 2 ≤ (D + 2) * ε * m := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hqM (by linarith)
  constructor
  · rw [he]
    have htn := mul_le_mul_of_nonneg_right ht hn.le
    have hsmall := mul_le_mul_of_nonneg_right hε₁ hmr.le
    have htri := abs_add_le z (t * n)
    rw [abs_mul, abs_of_pos hn] at htri
    nlinarith only [htri, htn, hz, hmq, hsmall, hn₀, hn.le]
  · apply (div_le_iff₀ hn).2
    have hsmall := mul_le_mul_of_nonneg_right hεU hmr.le
    have hUn := mul_le_mul_of_nonneg_left hn₀ hU₀.le
    nlinarith only [hz, hmq, hsmall, hUn]

private theorem allWalk_backward_exclusion {μ : PtNorm 1} {ω : Config 1} {x y : Vertex 1}
    {J D a m t b q ε G : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D) (ha : 0 < a) (hm : 0 ≤ m)
    (hqM : q ^ 2 ≤ ε * m) (hqM' : q ≤ ε * m)
    (hbudget : (J * (D + 1) + 20 * a) * ε ≤ G) (hslope : G ≤ slopeCost μ t)
    (hb : |b| ≤ J) (htrans : |regTransverse t x y| ≤ (D + 1) * q ^ 2)
    (hback : (y.1 : ℝ) - (x.1 : ℝ) = -m)
    (hbad : (passageTime ω x y : ℝ) - regLinear μ t b x y < 20 * a * q) : False := by
  have hprod : b * regTransverse t x y ≤ J * ((D + 1) * q ^ 2) := by
    calc
      _ ≤ |b * regTransverse t x y| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have hGM := mul_le_mul_of_nonneg_right hbudget hm
  have hbb := mul_le_mul_of_nonneg_left hqM (show 0 ≤ J * (D + 1) by positivity)
  have hqq := mul_le_mul_of_nonneg_left hqM' (show 0 ≤ 20 * a by positivity)
  have hsl := mul_le_mul_of_nonneg_right hslope hm
  have hpt := NNReal.coe_nonneg (passageTime ω x y)
  rw [regLocal_linear_eq, hback] at hbad
  nlinarith only [hbad, hprod, hGM, hbb, hqq, hsl, hpt]

private theorem allWalk_double_scale_bound {m n q Q : ℝ} (hm : 0 < m) (hq : 0 ≤ q)
    (hn : n = 2 * m) (h : Q ≤ Real.sqrt (n / m) * q) : Q ≤ 2 * q := by
  rw [hn, mul_div_cancel_right₀ _ hm.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 (by norm_num)) hq)

private theorem allWalk_cap_charge_bound {Kc v Q q : ℝ} (hKc : 0 ≤ Kc) (hQq : Q ≤ 2 * q) :
    (Kc + 1) * v ^ 2 * Q ≤ 2 * (Kc + 1) * v ^ 2 * q :=
  (mul_le_mul_of_nonneg_left hQq (by positivity)).trans_eq (by ring)

private theorem allWalk_exception_bound (P : Measure (Config 1)) (S : Finset (ℤ × ℤ))
    (E : Set (Config 1)) (F G : ℤ × ℤ → Set (Config 1))
    {C v : ℝ} (hC : 0 ≤ C)
    (hE : P E ≤ ENNReal.ofReal (C * Real.exp (-v)))
    (hF : ∀ i ∈ S, P (F i) ≤ ENNReal.ofReal (C * Real.exp (-v)))
    (hG : ∀ i ∈ S, P (G i) ≤ ENNReal.ofReal (Real.exp (-v))) :
    P (E ∪ ⋃ i ∈ S, F i ∪ G i) ≤
      ENNReal.ofReal ((C + (S.card : ℝ) * (C + 1)) * Real.exp (-v)) := by
  have hs : P (⋃ i ∈ S, F i ∪ G i) ≤
      ∑ _i ∈ S, (ENNReal.ofReal (C * Real.exp (-v)) + ENNReal.ofReal (Real.exp (-v))) := by
    refine (measure_biUnion_finset_le S _).trans (Finset.sum_le_sum ?_)
    intro i hi
    exact (measure_union_le _ _).trans (add_le_add (hF i hi) (hG i hi))
  refine (measure_union_le _ _).trans ((add_le_add hE hs).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C * Real.exp (-v))
    (Real.exp_nonneg _), Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

private theorem allWalk_error_size {D C K z : ℝ} (hD : 1 ≤ D)
    (hC : 0 < C) (hK : 0 < K) (hz : z ≤ D + 2) :
    let v := D ^ (1 / 10 : ℝ)
    C * v ^ 2 * (3 + Real.sqrt z) + 2 * K * v ^ 2 ≤
      (6 * C + 2 * K) * D ^ (7 / 10 : ℝ) := by
  intro v
  have hD₀ : 0 < D := by linarith
  have hs : Real.sqrt z ≤ 2 * Real.sqrt D := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hD₀.le]
    linarith
  have hs₁ : 1 ≤ Real.sqrt D := (Real.sqrt_le_sqrt hD).trans_eq' Real.sqrt_one
  have hv : v ^ 2 * Real.sqrt D = D ^ (7 / 10 : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast (D ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hD₀.le, Real.sqrt_eq_rpow,
      ← Real.rpow_add hD₀]
    norm_num
  have ha : 3 + Real.sqrt z ≤ 6 * Real.sqrt D := by linarith
  rw [← hv]
  calc _ ≤ C * v ^ 2 * (6 * Real.sqrt D) + 2 * K * v ^ 2 * Real.sqrt D := by
          exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
            (le_mul_of_one_le_right (by positivity) hs₁)
    _ = _ := by ring

private theorem allWalk_large_D {K B : ℝ} (hB : 0 < B) :
    ∃ D₀ : ℝ, 24 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      K * D ^ (7 / 10 : ℝ) ≤ D ^ (4 / 5 : ℝ) / 2 ∧
      21 * D ^ (4 / 5 : ℝ) ≤ B * D ∧ D ≤ Real.exp (D ^ (1 / 10 : ℝ) / 2) := by
  have hpow := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  have hdecay := (isLittleO_rpow_exp_pos_mul_atTop 10
    (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto hpow
  have hlim := hdecay.eventuallyLE
  have hpow' := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((hpow.eventually_ge_atTop (2 * K)).and
      ((hpow'.eventually_ge_atTop (21 / B)).and hlim))
  refine ⟨max 24 M, le_max_left _ _, fun D hD => ?_⟩
  have hDpos : 0 < D := by linarith [le_max_left 24 M]
  obtain ⟨h₁, h₂, h₃⟩ := hM D ((le_max_right _ _).trans hD)
  have ha : D ^ (7 / 10 : ℝ) * D ^ (1 / 10 : ℝ) = D ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add hDpos]
    norm_num
  have hb : D ^ (4 / 5 : ℝ) * D ^ (1 / 5 : ℝ) = D := by
    rw [← Real.rpow_add hDpos]
    norm_num
  have he : (D ^ (1 / 10 : ℝ)) ^ (10 : ℝ) = D := by
    rw [← Real.rpow_mul hDpos.le]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hDpos.le (7 / 10 : ℝ))
    rw [ha] at this
    linarith
  · have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).1 h₂)
      (Real.rpow_nonneg hDpos.le (4 / 5 : ℝ))
    calc 21 * D ^ (4 / 5 : ℝ) ≤ D ^ (4 / 5 : ℝ) * (D ^ (1 / 5 : ℝ) * B) := by linarith only [this]
      _ = _ := by rw [← mul_assoc, hb, mul_comm]
  · change ‖(D ^ (1 / 10 : ℝ)) ^ (10 : ℝ)‖ ≤ ‖Real.exp (1 / 2 * D ^ (1 / 10 : ℝ))‖ at h₃
    rw [he, Real.norm_of_nonneg hDpos.le, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_div, ← div_eq_inv_mul] at h₃
    exact h₃

private theorem allWalk_anchor_span {μ : PtNorm 1} {t D w : ℝ} {m : ℕ}
    (hw' : w ≤ 1 / 4) (hD : 1 ≤ D) {a b x y : Vertex 1}
    (hr : |(y.1 : ℝ) - (x.1 : ℝ)| ≤ m)
    (hx : |((x.1 : ℝ) - (a.1 : ℝ)) - 2 * m| ≤ w * m)
    (hy : |((b.1 : ℝ) - (y.1 : ℝ)) - 2 * m| ≤ w * m)
    (hax : |regTransverse t a x| ≤ w * scaleR μ m t ^ 2)
    (hyb : |regTransverse t y b| ≤ w * scaleR μ m t ^ 2)
    (hxy : |regTransverse t x y| ≤ (D + 1) * scaleR μ m t ^ 2) :
    (m : ℝ) / 2 ≤ (b.1 : ℝ) - (a.1 : ℝ) ∧ (b.1 : ℝ) - (a.1 : ℝ) ≤ 6 * (m : ℝ) ∧
    |regTransverse t a b| ≤ (D + 2) * scaleR μ m t ^ 2 ∧
    (D * scaleR μ m t ^ 2 ≤ |regTransverse t x y| →
      D / 2 * scaleR μ m t ^ 2 ≤ |regTransverse t a b|) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hwM := mul_le_mul_of_nonneg_right hw' hm
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  refine ⟨by linarith, by linarith, ?_, fun hfar => ?_⟩
  · have h₁ := abs_add_le (regTransverse t a x) (regTransverse t x b)
    have h₂ := abs_add_le (regTransverse t x y) (regTransverse t y b)
    rw [← regLocal_transverse_add t a x b] at h₁
    rw [← regLocal_transverse_add t x y b] at h₂
    have hwQ := mul_le_mul_of_nonneg_right hw' (sq_nonneg (scaleR μ m t))
    linarith only [h₁, h₂, hax, hyb, hxy, hwQ, sq_nonneg (scaleR μ m t)]
  · have hd := mul_le_mul_of_nonneg_right hD (sq_nonneg (scaleR μ m t))
    have hsplit : regTransverse t x y =
        regTransverse t a b - regTransverse t a x - regTransverse t y b := by
      rw [regLocal_transverse_add t a x b, regLocal_transverse_add t x y b]
      ring
    have h := abs_add_le (regTransverse t a b - regTransverse t a x) (-regTransverse t y b)
    rw [← sub_eq_add_neg, abs_neg] at h
    have h' := abs_add_le (regTransverse t a b) (-regTransverse t a x)
    rw [← sub_eq_add_neg, abs_neg] at h'
    have hwQ := mul_le_mul_of_nonneg_right hw' (sq_nonneg (scaleR μ m t))
    rw [hsplit] at hfar
    linarith only [hfar, h, h', hax, hyb, hwQ, hd]

private theorem allWalk_triangle (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (u x y v : Vertex 1) :
    (passageTime ω u v : ℝ) - regLinear μ t b u v ≤
      ((passageTime ω u x : ℝ) - regLinear μ t b u x) +
      ((passageTime ω x y : ℝ) - regLinear μ t b x y) +
      ((passageTime ω y v : ℝ) - regLinear μ t b y v) := by
  have h₁ : (passageTime ω u v : ℝ) ≤ (passageTime ω u x : ℝ) + (passageTime ω x v : ℝ) := by
    exact_mod_cast passageTime_triangle ω u x v
  have h₂ : (passageTime ω x v : ℝ) ≤ (passageTime ω x y : ℝ) + (passageTime ω y v : ℝ) := by
    exact_mod_cast passageTime_triangle ω x y v
  rw [regLocal_linear_add μ t b u x v, regLocal_linear_add μ t b x y v]
  linarith

private theorem allWalk_scale_eventually (μ : PtNorm 1) {c C ξ : ℝ} (hc : 0 < c)
    (hξ : 0 < ξ)
    (hscale : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ m t ∧
      scaleR μ m t ≤ C * (m : ℝ) ^ (1 / 2 - ξ : ℝ))
    {ε B : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ t : ℝ, |t| ≤ 5 / 4 →
      let q := scaleR μ m t
      0 < q ∧ B ≤ q ^ 2 ∧ q ^ 2 ≤ ε * (m : ℝ) ∧ q ≤ ε * m := by
  have hsmall : Tendsto (fun m : ℕ => C ^ 2 * (m : ℝ) ^ (-2 * ξ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ξ)).comp
      tendsto_natCast_atTop_atTop |>.const_mul (C ^ 2)
  have hbig : Tendsto (fun m : ℕ => c * (m : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop |>.const_mul_atTop hc
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hsmall.eventually_le_const hε).and (hbig.eventually_ge_atTop (max 1 (Real.sqrt B))))
  refine ⟨max 2 N, le_max_left _ _, fun m hm t ht => ?_⟩
  have hm₂ : 2 ≤ m := (le_max_left _ _).trans hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hlo, hhi⟩ := hscale t ht m (by omega)
  obtain ⟨hs, hb⟩ := hN m ((le_max_right _ _).trans hm)
  let q := scaleR μ m t
  have hq₁ : 1 ≤ q := (le_max_left _ _).trans (hb.trans hlo)
  have hB : B ≤ q ^ 2 := by
    by_cases h : 0 ≤ B
    · have hq := (le_max_right 1 (Real.sqrt B)).trans (hb.trans hlo)
      simpa only [Real.sq_sqrt h] using pow_le_pow_left₀ (Real.sqrt_nonneg B) hq 2
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  have hq₂ : q ^ 2 ≤ ε * m := by
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ q) hhi 2
    have hep : ((1 / 2 - ξ : ℝ) * 2) = -2 * ξ + 1 := by ring
    have hp : ((m : ℝ) ^ (1 / 2 - ξ : ℝ)) ^ (2 : ℕ) =
        (m : ℝ) ^ ((1 / 2 - ξ : ℝ) * 2) := by
      rw [Real.rpow_mul hmR.le]
      exact (Real.rpow_natCast _ 2).symm
    rw [mul_pow, hp, hep,
      Real.rpow_add hmR, Real.rpow_one, ← mul_assoc] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right hs hmR.le)
  exact ⟨by linarith, hB, hq₂, (le_mul_of_one_le_right (by linarith : 0 ≤ q) hq₁).trans
    (by simpa only [pow_two] using hq₂)⟩

/-- The statement assumed as `h_tangent_secondDiff_scaleR_powers_of_useful` in
`allWalk_measure_cheap_witness_of_inputs`. -/
private abbrev TangentSecondDiffScaleRPowersOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t)

/-- The statement assumed as `h_scaleR_growth` in `allWalk_measure_cheap_witness_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_width_bounds_and_abs_symmSecant_sub_le` in
`allWalk_measure_cheap_witness_of_inputs`. -/
private abbrev WidthBoundsAndAbsSymmSecantSubLeInput : Prop :=
    ∀ (μ : PtNorm 1) {s q w : ℝ} (_hs : 0 < s)
    (_hw : 0 < w) (t : ℝ) (_hq : scaleR μ s t ≤ q) (_heq : s * secondDiff μ t (w / s) = q)
    {b : ℝ} (_hb : ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y),
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 ∧
      |symmSecant μ t (w / s) - b| ≤ q / w

/-- The statement assumed as `h_measure_pair_tail_of_abs_le` in
`allWalk_measure_cheap_witness_of_inputs`. -/
private abbrev MeasurePairTailOfAbsLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (K : ℝ) (_hK : 1 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * T →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))

/-- The statement assumed as `h_measure_free_connect_of_abs_le` in
`allWalk_measure_cheap_witness_of_inputs`. -/
private abbrev MeasureFreeConnectOfAbsLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (_hT₂ : T ≤ 2)
    (K : ℝ) (_hK : 1 ≤ K),
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v))

/-- The conclusion of `allWalk_measure_cheap_witness_of_inputs`. -/
private abbrev AllWalkMeasureCheapWitnessOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ c₀ : ℤ × ℤ,
          let b := deriv (slopeCost μ) t
          P (witnessEvent (regCheapWitnesses μ t b θ D m c₀)) ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α)))

private theorem allWalk_measure_cheap_witness_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (c : ℝ)
    (_hscale : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → c * (s / r) ^ (1 /
        10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ c * s ^
        (1 / 4 : ℝ) ≤ scaleR μ s t) (Cp : ℝ) (hCp : (0 : ℝ) < Cp) (Kc w₀ : ℝ) (_hKc : (0 : ℝ) < Kc)
    (hw₀ : (0 : ℝ) < w₀) (_hw₀' : w₀ ≤ (1 / 32 : ℝ)) (Nc : ℕ) :
    let w : ℝ := (2 : ℝ) * w₀
    let K : ℝ := (2 : ℝ) * (Kc + (1 : ℝ))
    ∀ (_hw : (0 : ℝ) < w) (_hw' : w ≤ (1 / 4 : ℝ)) (_hK : (0 : ℝ) < K) (p : ℝ) (aux1 : ℝ) (k : ℝ)
      (C : ℝ) (U : ℝ) (_hp : (1 : ℝ) < p) (_hk : (0 : ℝ) < k) (_hU₀ : (0 : ℝ) < U) (G : ℝ)
      (_hslope : ∀ (t : ℝ), G ≤ slopeCost μ t),
    let J : ℝ := ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    ∀ (_hJ : (0 : ℝ) ≤ J),
    let θ : ℝ := w / (4 : ℝ)
    ∀ (_hθ : (0 : ℝ) < θ) (D₀ : ℝ) (_hD₀ : (24 : ℝ) ≤ D₀)
      (_hlarge : ∀ (D : ℝ), D₀ ≤ D → ((6 : ℝ) * Cp + (2 : ℝ) * K) * D ^ (7 / 10 : ℝ) ≤ D ^ (4 / 5
          : ℝ) / (2 : ℝ) ∧ (21 : ℝ) * D ^ (4 / 5 : ℝ) ≤ k ^ (2 : ℕ) / (24 : ℝ) * D ∧ D ≤ Real.exp
          (D ^ (1 / 10 : ℝ) / (2 : ℝ))) (D : ℝ) (_hD : D₀ ≤ D) (_hD₂₄ : (24 : ℝ) ≤ D)
      (_hD₁ : (1 : ℝ) ≤ D) (_hDpos : (0 : ℝ) < D),
    let a : ℝ := D ^ (4 / 5 : ℝ)
    let v : ℝ := D ^ (1 / 10 : ℝ)
    ∀ (_ha : (0 : ℝ) < a),
    let H : ℝ := J * (D + (1 : ℝ)) + (20 : ℝ) * a
    ∀
      (_hεU : (2 : ℝ) * (D + (2 : ℝ)) * min (U / ((2 : ℝ) * (D + (2 : ℝ)))) (min ((1 : ℝ) / ((2 :
          ℝ) * (D + (2 : ℝ)))) (G / H)) ≤ U)
      (_hε₁ : (2 : ℝ) * (D + (2 : ℝ)) * min (U / ((2 : ℝ) * (D + (2 : ℝ)))) (min ((1 : ℝ) / ((2 :
          ℝ) * (D + (2 : ℝ)))) (G / H)) ≤ (1 : ℝ))
      (_hεG : H * min (U / ((2 : ℝ) * (D + (2 : ℝ)))) (min ((1 : ℝ) / ((2 : ℝ) * (D + (2 : ℝ))))
          (G / H)) ≤ G) (Ns : ℕ) (_hNs : (2 : ℕ) ≤ Ns),
    let N : ℕ := max Ns (max Nc ⌈(2 : ℝ) / w⌉₊)
    ∀ (m : ℕ) (_hm : N ≤ m) (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (c₀ : ℤ × ℤ),
    let b : ℝ := deriv (slopeCost μ) t
    let q : ℝ := scaleR μ (↑m : ℝ) t
    ∀ (_hmS : Ns ≤ m) (_hmC' : Nc ≤ m) (_hmW : (2 : ℝ) / w ≤ (↑m : ℝ)) (_hm₂ : (2 : ℕ) ≤ m)
      (_hmr : (0 : ℝ) < (↑m : ℝ)) (_hqW : (4 : ℝ) / w ≤ scaleR μ (↑m : ℝ) t ^ (2 : ℕ))
      (_hqM : scaleR μ (↑m : ℝ) t ^ (2 : ℕ) ≤ min (U / ((2 : ℝ) * (D + (2 : ℝ)))) (min ((1 : ℝ) /
          ((2 : ℝ) * (D + (2 : ℝ)))) (G / H)) * (↑m : ℝ))
      (_hqM' : scaleR μ (↑m : ℝ) t ≤ min (U / ((2 : ℝ) * (D + (2 : ℝ)))) (min ((1 : ℝ) / ((2 : ℝ)
          * (D + (2 : ℝ)))) (G / H)) * (↑m : ℝ)) (_hq : (0 : ℝ) < q)
      (_hwq : q ^ (2 : ℕ) * θ + (1 : ℝ) ≤ w / (2 : ℝ) * q ^ (2 : ℕ))
      (_hwm : (↑m : ℝ) * θ + (1 : ℝ) ≤ w * (↑m : ℝ)),
    let n : ℕ := (2 : ℕ) * m
    ∀ (_hn : (↑n : ℝ) = (2 : ℝ) * (↑m : ℝ)) (_hmn : (↑m : ℝ) ≤ (↑n : ℝ)),
    let Q : ℝ := scaleR μ (↑n : ℝ) t
    ∀ (_hqQ : q ≤ Q) (_hQq : Q ≤ (2 : ℝ) * q)
      (_htan : ∀ (u : ℝ), (0 : ℝ) < u → u ≤ U → (0 : ℝ) < secondDiff μ t u ∧ k * secondDiff μ t u
          ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧ regTangent μ t (deriv (slopeCost μ) t) u ≤
          C * secondDiff μ t u ∧ k * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t)
          (-u) ∧ regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧ k * (u *
          (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤ secondDiff μ t u ∧
          secondDiff μ t u ≤ C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t -
          u))))
      (_hpow : ∀ (u v : ℝ), (0 : ℝ) < u → u ≤ v → v ≤ U → k * (v / u) ^ p * secondDiff μ t u ≤
          secondDiff μ t v ∧ secondDiff μ t v ≤ C * (v / u) ^ aux1 * secondDiff μ t u),
    let u : Vertex (1 : ℕ) := regLocalAnchor m μ t θ (-((2 : ℝ) * (↑m : ℝ))) c₀
    let V : ℤ × ℤ → Vertex (1 : ℕ) := regLocalAnchor m μ t θ ((2 : ℝ) * (↑m : ℝ))
    let L : ℝ := (Kc + (1 : ℝ)) * v ^ (2 : ℕ) * Q
    let E : Set (Config (1 : ℕ)) := regLocalForward μ t b w₀ Q L n u
    let F' : ℤ × ℤ → Set (Config (1 : ℕ)) := fun (d : ℤ × ℤ) ↦ regLocalBackward μ t b w₀ Q L n (V
        d)
    let G' : ℤ × ℤ → Set (Config (1 : ℕ)) := fun (d : ℤ × ℤ) ↦ allWalkPairTest μ t q Cp v m u (V
        d)
    let S : Finset (ℤ × ℤ) := regLocalCells θ D c₀
    ∀ (_hKL : L ≤ K * v ^ (2 : ℕ) * q),
    {ω : Config (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y : Vertex (1 : ℕ)), regInCell m μ t θ c₀ x ∧
        |(↑y.1 : ℝ) - (↑x.1 : ℝ)| ≤ (↑m : ℝ) ∧ |regTransverse t x y| ≤ (D + (1 : ℝ)) * scaleR μ
        (↑m : ℝ) t ^ (2 : ℕ) ∧
        have a := D ^ (4 / 5 : ℝ);
        have q := scaleR μ (↑m : ℝ) t;
        have cost := (↑(passageTime ω x y) : ℝ) - regLinear μ t b x y;
        cost < -(a / (2 : ℝ)) * q ∨ (D * q ^ (2 : ℕ) ≤ |regTransverse t x y| ∨ (↑y.1 : ℝ) - (↑x.1
        : ℝ) = -(↑m : ℝ)) ∧ cost < (20 : ℝ) * a * q} ⊆ E ∪ ⋃ d ∈ S, F' d ∪ G' d := by
  intro w K hw hw' hK p _ k C U hp hk hU₀ G hslope J hJ θ hθ D₀ hD₀ hlarge D hD hD₂₄ hD₁ hDpos a v
    ha H hεU hε₁ hεG Ns hNs N m hm t ht c₀ b q hmS hmC' hmW hm₂ hmr hqW hqM hqM' hq hwq hwm n hn
      hmn Q hqQ hQq htan hpow u V L E F' G' S hKL
  rintro ω ⟨x, y, hx, hr, htrans, hcost⟩
  by_contra hb
  let d : ℤ × ℤ := (⌊(y.1 : ℝ) / (m * θ)⌋, ⌊regTransverse t 0 y / (q ^ 2 * θ)⌋)
  have hy : regInCell m μ t θ d y := regLocal_mem_floor_cell m μ t θ y hmr hq hθ
  have hd := regLocal_mem_cells hmr hq hθ hx hy hr htrans
  have hbE : ω ∉ E := fun he => hb (Or.inl he)
  have hbF : ω ∉ F' d := fun hf => hb (Or.inr (mem_iUnion₂.2 ⟨d, hd, Or.inl hf⟩))
  have hbG : ω ∉ G' d := fun hg => hb (Or.inr (mem_iUnion₂.2 ⟨d, hd, Or.inr hg⟩))
  obtain ⟨hux₀, hux₁⟩ := regLocal_anchor_close m μ t θ (-(2 * (m : ℝ))) c₀ x hx
  obtain ⟨hyv₀, hyv₁⟩ := regLocal_anchor_close m μ t θ (2 * (m : ℝ)) d y hy
  have hux : |((x.1 : ℝ) - (u.1 : ℝ)) - 2 * m| ≤ w * m := by
    simpa only [sub_eq_add_neg] using hux₀.trans hwm
  have hyv : |(((V d).1 : ℝ) - (y.1 : ℝ)) - 2 * m| ≤ w * m := by
    convert hyv₀.trans hwm using 1
    rw [← abs_neg]
    congr 1
    ring
  have huxT := hux₁.trans hwq
  have hyvT : |regTransverse t y (V d)| ≤ (w / 2) * q ^ 2 := by
    have he : regTransverse t y (V d) = -regTransverse t (V d) y := by
      unfold regTransverse
      ring
    rw [he, abs_neg]
    exact hyv₁.trans hwq
  have hwQ : (w / 2) * q ^ 2 ≤ w₀ * Q ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqQ 2) hw₀.le
    rw [show w / 2 = w₀ by dsimp [w]; ring]
    exact hh
  have huxC : |((x.1 : ℝ) - (u.1 : ℝ)) - n| ≤ w₀ * n := by
    rw [hn, ← mul_assoc, mul_comm w₀ 2]
    exact hux
  have hyvC : |(((V d).1 : ℝ) - (y.1 : ℝ)) - n| ≤ w₀ * n := by
    rw [hn, ← mul_assoc, mul_comm w₀ 2]
    exact hyv
  have hlx : (passageTime ω u x : ℝ) - regLinear μ t b u x ≤ L :=
    le_of_not_gt fun h => hbE ⟨x, huxC, huxT.trans hwQ, h⟩
  have hly : (passageTime ω y (V d) : ℝ) - regLinear μ t b y (V d) ≤ L :=
    le_of_not_gt fun h => hbF ⟨y, hyvC, hyvT.trans hwQ, h⟩
  obtain ⟨hn₀, hn₁, hz, hzfar⟩ :=
    allWalk_anchor_span hw' hD₁ hr hux hyv (huxT.trans (by gcongr; linarith)) (hyvT.trans (by
      gcongr; linarith)) htrans
  let n : ℝ := ((V d).1 : ℝ) - (u.1 : ℝ)
  let z := regTransverse t u (V d)
  let r := n / m
  have hn : 0 < n := by dsimp [n]; linarith
  have hr₀ : 0 < r := div_pos hn hmr
  have hr₆ : r ≤ 6 := (div_le_iff₀ hmr).2 hn₁
  have he : ((V d).2 0 : ℝ) - (u.2 0 : ℝ) = z + t * n := by dsimp [z, n, regTransverse]; ring
  obtain ⟨hsl, hzu⟩ := allWalk_span_slopes hmr hn ht hD₁ hU₀ hn₀
    hz hqM hε₁ hεU he
  have hsl' : |((V d).2 0 : ℝ) - (u.2 0 : ℝ)| ≤ (5 / 2) * (m * r) := by
    rwa [show (m : ℝ) * r = n by dsimp [r]; field_simp]
  have htest : |(passageTime ω u (V d) : ℝ) - μ.val (point (V d) - point u)| ≤
      Cp * v ^ 2 * (3 + Real.sqrt (|z| / q ^ 2)) * q :=
    le_of_not_gt fun h => hbG ⟨hr₀, hr₆, hsl', h⟩
  have hz' : |z| / q ^ 2 ≤ D + 2 := (div_le_iff₀ (by positivity : 0 < q ^ 2)).2 hz
  obtain ⟨hsmallD, hlargeD, _⟩ := hlarge D hD
  have herr := allWalk_error_size hD₁ hCp hK hz'
  have htotal :
      (Cp * v ^ 2 * (3 + Real.sqrt (|z| / q ^ 2)) + 2 * K * v ^ 2) * q ≤
        a / 2 * q := mul_le_mul_of_nonneg_right (herr.trans hsmallD) hq.le
  obtain ⟨hnorm, hnormfar⟩ := allWalk_reducedNorm_bounds μ hmr hk hp.le hD₂₄
    (fun s hs hsu => ⟨(htan s hs hsu).2.1, (htan s hs hsu).2.2.2.1⟩)
    (fun s z hs hsz hzu => (hpow s z hs hsz hzu).1) u (V d) hn₀ hn₁ hzu
  have htri := allWalk_triangle μ t b ω u x y (V d)
  have hdev := (abs_le.mp htest).1
  -- Subtract the same linear charge along each leg of the triangle inequality.
  have hlower : μ.val (point (V d) - point u) - regLinear μ t b u (V d) - a / 2 * q ≤
      (passageTime ω x y : ℝ) - regLinear μ t b x y := by
    have hlx' := hlx.trans hKL
    have hly' := hly.trans hKL
    rw [add_mul] at htotal
    linarith only [htri, hlx', hly', hdev, htotal]
  rcases hcost with hbad | ⟨hgeom, hbad⟩
  · linarith only [hbad, hlower, hnorm]
  · rcases hgeom with hfar | hback
    · have hfar' := hnormfar (hzfar hfar)
      have hlargeD' := mul_le_mul_of_nonneg_right hlargeD hq.le
      linarith only [hbad, hlower, hfar', hlargeD', mul_nonneg ha.le hq.le]
    · exact allWalk_backward_exclusion hJ hDpos.le ha hmr.le hqM hqM'
        hεG (hslope t) (regLocal_deriv_bound μ t) htrans hback hbad

/-- The proof of `allWalk_measure_cheap_witness_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem allWalk_measure_cheap_witness_of_inputs_core
    (h_tangent_secondDiff_scaleR_powers_of_useful : TangentSecondDiffScaleRPowersOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_width_bounds_and_abs_symmSecant_sub_le : WidthBoundsAndAbsSymmSecantSubLeInput)
    (h_measure_pair_tail_of_abs_le : MeasurePairTailOfAbsLeInput)
    (h_measure_free_connect_of_abs_le : MeasureFreeConnectOfAbsLeInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    AllWalkMeasureCheapWitnessOfInputsConclusion P μ := by
  unfold AllWalkMeasureCheapWitnessOfInputsConclusion
  obtain ⟨c, hc, hscale⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let K₀ := max 1 c⁻¹
  have hK₀ : 1 ≤ K₀ := le_max_left ..
  have hBnd (t : ℝ) (ht : |t| ≤ 5 / 4) (s : ℝ) (hs : 1 ≤ s) :
      envelopeB μ (1 / 10) 1 s t ≤ K₀ * scaleR μ s t :=
    allWalk_envelope_le μ t hc hs fun r hr hrs => (hscale t ht r s hr hrs).1
  obtain ⟨Cp, hCp, hpoint⟩ :=
    allWalk_measure_pair h_measure_pair_tail_of_abs_le F hU P hP μ hμ K₀ hK₀
  obtain ⟨Kc, w₀, hKc, hw₀, hw₀', Nc, hNc, hconn⟩ :=
    allWalk_measure_caps h_measure_free_connect_of_abs_le h_width_bounds_and_abs_symmSecant_sub_le
      F hU P hP μ hμ K₀ hK₀
  let w := 2 * w₀
  let K := 2 * (Kc + 1)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw' : w ≤ 1 / 4 := by dsimp [w]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨p, _, _, β, k, C, U, hp, _, _, _, hβ, hk, hC, hU₀, htangent⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨_, R, _, hR, hrough⟩ := scaleRA_rough μ
  have hR₁ (t : ℝ) (ht : |t| ≤ 5 / 4) : scaleR μ 1 t ≤ 2 * R := by
    have hh := (hrough t (ht.trans (by norm_num)) 1 1 le_rfl one_pos).2
    simpa only [scaleRA_one, one_pow, one_mul, mul_one, Real.sqrt_one, ← two_mul, mul_comm R 2]
      using hh
  have hsc (t : ℝ) (ht : |t| ≤ 5 / 4) (m : ℕ) (hm : 1 ≤ m) :
      c * (m : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ m t ∧
      scaleR μ m t ≤ (C * (2 * R)) * (m : ℝ) ^ (1 / 2 - (1 / 2 - β) : ℝ) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have he := ((htangent t ht).2.2 1 m le_rfl hm').2
    rw [div_one] at he
    refine ⟨(hscale t ht 1 m le_rfl hm').2.2, he.trans ?_⟩
    rw [show (1 : ℝ) / 2 - (1 / 2 - β) = β by ring]
    calc
      _ ≤ C * (m : ℝ) ^ β * (2 * R) := mul_le_mul_of_nonneg_left (hR₁ t ht) (by positivity)
      _ = _ := by ring
  obtain ⟨G, hG, hslope⟩ := regLocal_slope_lower F P hP μ hμ
  let J := μ.val (pt2 0 1)
  have hJ : 0 ≤ J := apply_nonneg _ _
  let θ := w / 4
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨B, hB, hcards⟩ := regLocal_card_cells hθ
  obtain ⟨D₀, hD₀, hlarge⟩ := allWalk_large_D
    (K := 6 * Cp + 2 * K) (show 0 < k ^ 2 / 24 by positivity)
  refine ⟨θ, K + B * (K + 1), 1 / 2, 1 / 10, D₀, hθ, by positivity, by norm_num,
    by norm_num, by linarith, fun D hD => ?_⟩
  have hD₂₄ : 24 ≤ D := hD₀.trans hD
  have hD₁ : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  let a := D ^ (4 / 5 : ℝ)
  let v := D ^ (1 / 10 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hDpos _
  have hv : 1 ≤ v := Real.one_le_rpow hD₁ (by norm_num)
  let H := J * (D + 1) + 20 * a
  have hH : 0 < H := by dsimp [H]; positivity
  let ε := min (U / (2 * (D + 2))) (min (1 / (2 * (D + 2))) (G / H))
  obtain ⟨hε, hεU, hε₁, hεG⟩ := allWalk_window_budget hU₀ hDpos hG hH
  obtain ⟨Ns, hNs, hsmall⟩ := allWalk_scale_eventually μ hc (sub_pos.mpr hβ) hsc
    (B := 4 / w) hε
  let N := max Ns (max Nc ⌈2 / w⌉₊)
  refine ⟨N, hNs.trans (le_max_left _ _), ?_⟩
  intro m hm t ht c₀ b
  let q := scaleR μ m t
  have hmS : Ns ≤ m := (le_max_left _ _).trans hm
  have hmC' : Nc ≤ m := by dsimp [N] at hm; omega
  have hmW : 2 / w ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈2 / w⌉₊ ≤ m by dsimp [N] at hm; omega))
  have hm₂ : 2 ≤ m := hNs.trans hmS
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hq, hqW, hqM, hqM'⟩ := hsmall m hmS t ht
  change 0 < q at hq
  have hwq : q ^ 2 * θ + 1 ≤ (w / 2) * q ^ 2 := by
    have hh := (div_le_iff₀ hw).1 hqW
    dsimp [θ]
    nlinarith only [hh]
  have hwm : (m : ℝ) * θ + 1 ≤ w * m := by
    have hh := (div_le_iff₀ hw).1 hmW
    dsimp [θ]
    nlinarith only [hh]
  let n := 2 * m
  have hn : (n : ℝ) = 2 * m := by simp [n]
  have hn₁ : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hmn : (m : ℝ) ≤ n := by rw [hn]; linarith
  let Q := scaleR μ n t
  have hqQ : q ≤ Q := scaleR_mono μ hmr hmn t
  have hQ : 0 < Q := hq.trans_le hqQ
  have hQq : Q ≤ 2 * q :=
    allWalk_double_scale_bound hmr hq.le hn
      (hscale t ht m n (by exact_mod_cast (show 1 ≤ m by omega)) hmn).2.1
  have hcapN : Nc ≤ n := by dsimp [n]; omega
  obtain ⟨htan, hpow, _⟩ := htangent t ht
  have hsupp := allWalk_tangent_support μ t b hU₀ fun u hu huU =>
    ⟨(mul_nonneg hk.le (htan u hu huU).1.le).trans (htan u hu huU).2.1,
      (mul_nonneg hk.le (htan u hu huU).1.le).trans (htan u hu huU).2.2.2.1⟩
  let u := regLocalAnchor m μ t θ (-(2 * (m : ℝ))) c₀
  let V := regLocalAnchor m μ t θ (2 * (m : ℝ))
  let L := (Kc + 1) * v ^ 2 * Q
  let E := regLocalForward μ t b w₀ Q L n u
  let F' := fun d => regLocalBackward μ t b w₀ Q L n (V d)
  let G' := fun d => allWalkPairTest μ t q Cp v m u (V d)
  let S := regLocalCells θ D c₀
  have hKL : L ≤ K * v ^ 2 * q := allWalk_cap_charge_bound hKc.le hQq
  have hbound : ENNReal.ofReal (Kc * Real.exp (-v)) ≤ ENNReal.ofReal (K * Real.exp (-v)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.exp_nonneg
      _))
  have hE : P E ≤ ENNReal.ofReal (K * Real.exp (-v)) :=
    (hconn t ht hsupp n hcapN (hBnd t ht n hn₁) u v hv).1.trans hbound
  have hF (d : ℤ × ℤ) (_hd : d ∈ S) : P (F' d) ≤ ENNReal.ofReal (K * Real.exp (-v)) :=
    (hconn t ht hsupp n hcapN (hBnd t ht n hn₁) (V d) v hv).2.trans hbound
  have hG' (d : ℤ × ℤ) (_hd : d ∈ S) : P (G' d) ≤ ENNReal.ofReal (Real.exp (-v)) := by
    exact allWalk_pair_test_bound P μ hmr
      (fun hp hl hs => hpoint t ht m (by omega)
        (hBnd t ht m (by exact_mod_cast (show 1 ≤ m by omega))) u (V d) hp hl hs v hv)
  refine (measure_mono (regCheapWitnesses_subset_localTest μ t b θ D m c₀ hDpos.le hq.le)).trans
    ((measure_mono (t := E ∪ ⋃ d ∈ S, F' d ∪ G' d) ?_).trans
      ((allWalk_exception_bound P S E F' G' hK.le hE hF hG').trans ?_))
  · exact allWalk_measure_cheap_witness_of_inputs_core_part1 μ c hscale Cp hCp Kc w₀ hKc hw₀ hw₀'
      Nc hw hw' hK p _ k C U hp hk hU₀ G hslope hJ hθ D₀ hD₀ hlarge D hD hD₂₄ hD₁ hDpos ha hεU hε₁
      hεG Ns hNs m hm t ht c₀ hmS hmC' hmW hm₂ hmr hqW hqM hqM' hq hwq hwm hn hmn hqQ hQq htan
      hpow hKL
  · apply ENNReal.ofReal_le_ofReal
    exact allWalk_absorb_cell_count hK.le hD₁ (hcards hD₁ c₀) (hlarge D hD).2.2

theorem allWalk_measure_cheap_witness_of_inputs
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_width_bounds_and_abs_symmSecant_sub_le : ∀ (μ : PtNorm 1) {s q w : ℝ} (_hs : 0 < s)
    (_hw : 0 < w) (t : ℝ) (_hq : scaleR μ s t ≤ q) (_heq : s * secondDiff μ t (w / s) = q)
    {b : ℝ} (_hb : ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y),
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 ∧
      |symmSecant μ t (w / s) - b| ≤ q / w)
    (h_measure_pair_tail_of_abs_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (K : ℝ) (_hK : 1 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * T →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_measure_free_connect_of_abs_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (_hT₂ : T ≤ 2)
    (K : ℝ) (_hK : 1 ≤ K),
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ c₀ : ℤ × ℤ,
          let b := deriv (slopeCost μ) t
          P (witnessEvent (regCheapWitnesses μ t b θ D m c₀)) ≤
            ENNReal.ofReal (A * Real.exp (-(c * D ^ α))) :=
  allWalk_measure_cheap_witness_of_inputs_core h_tangent_secondDiff_scaleR_powers_of_useful
    h_scaleR_growth h_width_bounds_and_abs_symmSecant_sub_le h_measure_pair_tail_of_abs_le
    h_measure_free_connect_of_abs_le F hU P hP μ hμ

end FPPCurvature
