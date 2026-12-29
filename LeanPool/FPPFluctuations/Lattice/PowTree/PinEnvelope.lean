/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowTree.Terminal
import LeanPool.FPPFluctuations.Lattice.PowTree.Exception
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.IntMoments
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.PowTree.PinGeometry
import Mathlib.MeasureTheory.Integral.Layercake
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Terminal minima on the good event and an integrable charge for its complement. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

private theorem pin_boundary_cost_le (μ : PtNorm 1) {D n t w lam κ : ℝ} {a k : ℤ}
    (hn₀ : 0 < n) (ht : |t| ≤ 3 / 2) (hwn : w ≤ n / 4)
    (hlam : 0 ≤ lam) (hlamκ : lam ≤ κ) (hκ : 0 < κ)
    (hk : |(k : ℝ)| ≤ w / 8) (ha : |(a : ℝ) - n * t| ≤ w / 8) :
    let p := deriv (slopeCost μ) t
    let M := μ.val (pt2 0 1)
    let f := -(n * slopeCost μ t) - p * ((k : ℝ) - k - n * t) + lam * |(k : ℝ) - a|
    |f| ≤ (D + slopeCost μ 0 + 4 * M + 2 * κ - D) * n := by
  intro p M f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hμt : slopeCost μ t ≤ slopeCost μ 0 + 3 / 2 * M := by
    have hh := (le_abs_self _).trans (abs_slopeCost_sub_le μ t 0)
    rw [sub_zero] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left ht hM]
  have hka : |(k : ℝ) - a| ≤ 2 * n := by
    have he : (k : ℝ) - a = k - ((a : ℝ) - n * t) - n * t := by ring
    rw [he]
    have h := (abs_sub ((k : ℝ) - ((a : ℝ) - n * t)) (n * t)).trans
      (add_le_add_left (abs_sub (k : ℝ) ((a : ℝ) - n * t)) |n * t|)
    rw [abs_mul, abs_of_nonneg hn₀.le] at h
    have hnt : n * |t| ≤ n * (3 / 2) := mul_le_mul_of_nonneg_left ht hn₀.le
    linarith only [h, hk, ha, hwn, hnt, hn₀.le]
  have hpn : |p * (n * t)| ≤ M * (3 / 2 * n) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hn₀.le]
    have hnt := mul_le_mul_of_nonneg_left ht hn₀.le
    exact (mul_le_mul (powTree_abs_deriv_le μ t) hnt (by positivity) hM).trans_eq (by ring)
  have hμg : 0 ≤ n * slopeCost μ t := mul_nonneg hn₀.le (apply_nonneg _ _)
  have hpen := mul_le_mul hlamκ hka (abs_nonneg _) hκ.le
  have hf' : f = -(n * slopeCost μ t) + p * (n * t) + lam * |(k : ℝ) - a| := by
    dsimp [f]
    ring
  rw [hf']
  refine (abs_add_le ..).trans ?_
  have h := abs_add_le (-(n * slopeCost μ t)) (p * (n * t))
  rw [abs_neg, abs_of_nonneg hμg] at h
  rw [abs_of_nonneg (mul_nonneg hlam (abs_nonneg _))]
  nlinarith only [h, hpn, hpen, mul_le_mul_of_nonneg_right hμt hn₀.le,
    mul_nonneg hM hn₀.le]

/-- The conclusion of `powTree_pin_finish`. -/
private abbrev PowTreePinFinishConclusion (P : Measure (Config 1)) (μ : PtNorm 1)
    (κ : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → ∀ t w lam : ℝ,
      |t| ≤ 3 / 2 → 0 ≤ w → w ≤ n / 4 →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ → 0 ≤ lam → lam ≤ κ →
      ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
      ∀ (U : Config 1 → ℝ), Integrable U P → (∀ᵐ ω ∂P, 0 ≤ U ω) →
      (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - k - n * t| ≤ w / 3 →
        |(stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
          powTangent μ t (point (vtx n y) - point (vtx 0 k))| ≤ U ω) →
      ∀ (B : Set (Config 1)), MeasurableSet B → P.real B ≤ (n : ℝ) ^ (-4 : ℝ) →
      (∀ᵐ ω ∂P, ω ∉ B → ∀ a y : ℤ, |(a : ℝ) - n * t| ≤ w / 8 → w / 3 < |(y : ℝ) - k - n * t| →
        0 ≤ (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
          powTangent μ t (point (vtx n y) - point (vtx 0 k)) + lam * |(y : ℝ) - a|) →
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ (∫ ω, U ω ∂P) + C ∧
        (∀ᵐ ω ∂P, ∀ a : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
          |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a ω).toReal| ≤ V ω)

/-- The proof of `powTree_pin_finish`, stated with names for its long hypotheses and its
conclusion. -/
private theorem powTree_pin_finish_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    PowTreePinFinishConclusion P μ κ := by
  unfold PowTreePinFinishConclusion
  let κ₀ : ℝ≥0 := ⟨κ, hκ.le⟩
  let M := μ.val (pt2 0 1)
  have hM : 0 ≤ M := apply_nonneg _ _
  obtain ⟨D, c, hD, hc, hcore⟩ :=
    pow_ae_terminalMin_attained_of_atom_lt_half F hexp hzero P hP μ hμ κ₀ hκ
  obtain ⟨K, hK, hind⟩ := powTree_integral_indicator_le P
  obtain ⟨N, hN⟩ := eventually_atTop.mp (powTree_eventually_exp_neg_sqrt_le 4)
  let A := D + slopeCost μ 0 + 4 * M + 2 * κ
  have hA : 0 < A := by
    have h : 0 ≤ slopeCost μ 0 := apply_nonneg _ _
    dsimp only [A]
    linarith only [hD, h, hM, hκ]
  let E := D * (1 + Real.log (max D 1)) / c
  have hlog : 0 ≤ Real.log (max D 1) := Real.log_nonneg (le_max_right ..)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨A + 2 * E + 2 * E * K, by positivity, max N 2, le_max_right .., ?_⟩
  intro n hn t w lam ht hw hwn hp hlam hlamκ k hk U hU hU₀ hnear B hB hprob hfar
  have hn₂ : 2 ≤ n := (le_max_right ..).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  let p := deriv (slopeCost μ) t
  let f (a y : ℤ) := -(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + lam * |(y : ℝ) - a|
  let Y a ω := |(powPinCost μ n t p lam k a ω).toReal|
  let I := Finset.Icc ⌈(n : ℝ) * t - w / 8⌉ ⌊(n : ℝ) * t + w / 8⌋
  have hmem (a : ℤ) : a ∈ I ↔ |(a : ℝ) - n * t| ≤ w / 8 := by
    dsimp only [I]
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hcard : (I.card : ℝ) ≤ n :=
    (powTree_card_window_le ((n : ℝ) * t) (w / 8) (by positivity)).trans (by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      linarith only [hwn, hn'])
  have hLip (a y y' : ℤ) :
      |f a y - f a y'| ≤ (M - κ) * |(y : ℝ) - y'| := by
    have he : f a y - f a y' = -p * ((y : ℝ) - y') +
        lam * (|(y : ℝ) - a| - |(y' : ℝ) - a|) := by dsimp [f]; ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hlam]
    have habs : abs (|(y : ℝ) - a| - |(y' : ℝ) - a|) ≤ |(y : ℝ) - y'| := by
      convert abs_abs_sub_abs_le_abs_sub ((y : ℝ) - a) ((y' : ℝ) - a) using 2
      ring
    have h₁ := mul_le_mul_of_nonneg_left habs hlam
    have h₂ := mul_le_mul_of_nonneg_right (show |p| + lam ≤ M - κ by
      change |p| ≤ M - 4 * κ at hp
      linarith only [hp, hlamκ, hκ]) (abs_nonneg ((y : ℝ) - y'))
    linarith only [h₁, h₂]
  have hcores (a) := hcore n hn₂ (f a) (hLip a) k
  have hYa (a) : Measurable (Y a) := continuous_abs.measurable.comp
    (hcores a).1.ereal_toReal
  have hf (a : ℤ) (ha : a ∈ I) : |f a k| ≤ (A - D) * n :=
    pin_boundary_cost_le μ (D := D) hn₀ ht hwn hlam hlamκ hκ hk ((hmem a).mp ha)
  have htail (a) (ha : a ∈ I) (x : ℝ) (hx : 1 ≤ x) :
      P {ω | A * n + E * x ^ 2 < Y a ω} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    let u := E * x ^ 2 / D
    have hu : 0 ≤ u := by positivity
    have hDu : D * u = E * x ^ 2 := by dsimp [u]; field_simp
    refine (measure_mono ?_).trans (((hcores a).2.2 u hu).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      apply Or.inl
      have hg := abs_sub_le ((termCost n ω (f a) (vtx 0 k)).toReal) (f a k) 0
      rw [sub_zero, sub_zero] at hg
      change A * n + E * x ^ 2 < |(termCost n ω (f a) (vtx 0 k)).toReal| at hω
      change D * (n + u) < _
      nlinarith only [hg, hf a ha, hω, hDu]
    · have hD' : D ≤ Real.exp (Real.log (max D 1)) := by
        rw [Real.exp_log (zero_lt_one.trans_le (le_max_right ..))]
        exact le_max_left ..
      have hcu : c * u = (1 + Real.log (max D 1)) * x ^ 2 := by
        dsimp [u, E]
        field_simp
      calc
        _ ≤ Real.exp (Real.log (max D 1)) * Real.exp (-(c * u)) :=
          mul_le_mul_of_nonneg_right hD' (Real.exp_nonneg _)
        _ ≤ _ := by
          rw [← Real.exp_add, Real.exp_le_exp, hcu]
          nlinarith only [one_le_pow₀ (n := 2) hx, hlog,
            mul_nonneg hlog (sub_nonneg.mpr (one_le_pow₀ (n := 2) hx)),
            mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)]
  have hYi (a) (ha : a ∈ I) : Integrable (Y a) P := by
    let W := fun ω => max (Y a ω - A * n) 0
    have hW : Measurable W := ((hYa a).sub_const _).max measurable_const
    obtain ⟨_, _, hWtail⟩ := int_memLp_evariance_of_tail P hW
    obtain ⟨hWp, _⟩ := hWtail 0 E hE (by
      intro x hx
      have hEx : 0 ≤ x ^ 2 * E := by positivity
      have he : x ^ 2 * E = E * x ^ 2 := mul_comm _ _
      refine (measure_mono ?_).trans (htail a ha x hx)
      intro ω hω
      change x ^ 2 * E < |max (Y a ω - A * n) 0 - 0| at hω
      rw [sub_zero, abs_of_nonneg (le_max_right _ _), lt_max_iff] at hω
      have hh := lt_sub_iff_add_lt.mp (hω.resolve_right (not_lt_of_ge hEx))
      change A * (n : ℝ) + E * x ^ 2 < Y a ω
      rw [he, add_comm] at hh
      exact hh)
    have hWi : Integrable W P := hWp.integrable (by norm_num)
    refine (hWi.add (integrable_const (A * n))).mono' (hYa a).aestronglyMeasurable (ae_of_all _ ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have hh := le_max_left (Y a ω - A * n) 0
    change Y a ω ≤ W ω + A * n
    linarith only [hh]
  let Z (a : ℤ) := B.indicator (Y a)
  have hZ (a) (ha : a ∈ I) : Integrable (Z a) P := (hYi a ha).indicator hB
  have hZ₀ (a) (ω) : 0 ≤ Z a ω := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hZmean (a) (ha : a ∈ I) : (∫ ω, Z a ω ∂P) ≤ (A + 2 * E + 2 * E * K) * (n : ℝ) ^ (-3 : ℝ) :=
    by
    have hh := hind (hYi a ha) hE
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁)
      (mul_nonneg hA.le hn₀.le) (htail a ha) hB
    rw [Real.sq_sqrt hn₀.le, ← add_mul] at hh
    have hne : (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ (-3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      norm_num
    have hexp' := hN n ((le_max_left ..).trans hn)
    have hp : (n : ℝ) ^ (-4 : ℝ) ≤ (n : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    refine hh.trans ?_
    calc
      _ ≤ ((A + 2 * E) * n) * (n : ℝ) ^ (-4 : ℝ) +
          2 * E * (n : ℝ) ^ (-3 : ℝ) * K :=
        add_le_add (mul_le_mul_of_nonneg_left hprob (by positivity))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexp'.trans hp) (by positivity)) hK)
      _ = _ := by rw [mul_assoc (A + 2 * E), hne]; ring
  have hZsum : ∑ a ∈ I, ∫ ω, Z a ω ∂P ≤ A + 2 * E + 2 * E * K := by
    let C := A + 2 * E + 2 * E * K
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have he : (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀]
      norm_num
    calc
      _ ≤ ∑ _a ∈ I, C * (n : ℝ) ^ (-3 : ℝ) := Finset.sum_le_sum hZmean
      _ = (I.card : ℝ) * (C * (n : ℝ) ^ (-3 : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (C * (n : ℝ) ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * (n : ℝ) ^ (-2 : ℝ) := by rw [mul_left_comm, he]
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hn₁ (show (-2 : ℝ) ≤ 0 by norm_num)) hC
      _ = _ := mul_one C
  have hsum := integrable_finsetSum I hZ
  let V := fun ω => U ω + ∑ a ∈ I, Z a ω
  refine ⟨V, hU.add hsum, ?_, ?_, ?_⟩
  · filter_upwards [hU₀] with ω hω
    exact add_nonneg hω (Finset.sum_nonneg fun a _ => hZ₀ a ω)
  · dsimp [V]
    rw [integral_add hU hsum, integral_finsetSum _ hZ]
    exact add_le_add_right hZsum _
  have hattain : ∀ᵐ ω ∂P, ∀ a : ℤ, ∃ y : ℤ,
      termCost n ω (f a) (vtx 0 k) =
        ((stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f a y : ℝ) :=
    ae_all_iff.mpr fun a => (hcores a).2.1
  filter_upwards [hU₀, hattain, hnear, hfar] with ω hU₀ω haω hnω hfω
  intro a ha
  have haI := (hmem a).mpr ha
  have hnon : 0 ≤ ∑ a ∈ I, Z a ω := Finset.sum_nonneg fun a _ => hZ₀ a ω
  by_cases hbad : ω ∈ B
  · have hh := Finset.single_le_sum (f := fun a => Z a ω) (fun a _ => hZ₀ a ω) haI
    rw [show Z a ω = Y a ω from indicator_of_mem hbad _] at hh
    exact hh.trans (le_add_of_nonneg_left hU₀ω)
  obtain ⟨y, hy⟩ := haω a
  change termCost n ω (f a) (vtx 0 k) = _ at hy
  have hcost (z : ℤ) : (stripTime 0 n ω (vtx 0 k) (vtx n z)).toReal + f a z =
      (stripTime 0 n ω (vtx 0 k) (vtx n z)).toReal -
        powTangent μ t (point (vtx n z) - point (vtx 0 k)) + lam * |(z : ℝ) - a| := by
    rw [powTree_point_vtx_sub, powTree_tangent_pt2]
    push_cast
    dsimp [f]
    ring
  have hpin : (powPinCost μ n t p lam k a ω).toReal =
      (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal + f a y := by
    change (termCost n ω (f a) (vtx 0 k)).toReal = _
    rw [hy, EReal.toReal_coe]
  have hupper : (powPinCost μ n t p lam k a ω).toReal ≤ U ω := by
    have hh : termCost n ω (f a) (vtx 0 k) ≤
        (stripTime 0 n ω (vtx 0 k) (vtx n a) : EReal) + (f a a : EReal) := iInf_le _ a
    have hfin : stripTime 0 n ω (vtx 0 k) (vtx n a) ≠ ⊤ := by
      simpa only [zero_add] using powTree_strip_finite hn₂ 0 k a ω
    rw [hy, ← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, EReal.coe_le_coe_iff, hcost a,
      sub_self, abs_zero, mul_zero, add_zero] at hh
    rw [hpin]
    exact hh.trans ((le_abs_self _).trans (hnω a (powTree_pin_center_mem k a hw hk ha)))
  have hlower : -U ω ≤ (powPinCost μ n t p lam k a ω).toReal := by
    rw [hpin, hcost]
    rcases le_or_gt |(y : ℝ) - k - n * t| (w / 3) with h | h
    · exact ((abs_le.mp (hnω y h)).1).trans (le_add_of_nonneg_right (by positivity))
    · exact (neg_nonpos.mpr hU₀ω).trans (hfω hbad a y ha h)
  exact (abs_le.mpr ⟨hlower, hupper⟩).trans (le_add_of_nonneg_right hnon)

theorem powTree_pin_finish
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → ∀ t w lam : ℝ,
      |t| ≤ 3 / 2 → 0 ≤ w → w ≤ n / 4 →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ → 0 ≤ lam → lam ≤ κ →
      ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
      ∀ (U : Config 1 → ℝ), Integrable U P → (∀ᵐ ω ∂P, 0 ≤ U ω) →
      (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - k - n * t| ≤ w / 3 →
        |(stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
          powTangent μ t (point (vtx n y) - point (vtx 0 k))| ≤ U ω) →
      ∀ (B : Set (Config 1)), MeasurableSet B → P.real B ≤ (n : ℝ) ^ (-4 : ℝ) →
      (∀ᵐ ω ∂P, ω ∉ B → ∀ a y : ℤ, |(a : ℝ) - n * t| ≤ w / 8 → w / 3 < |(y : ℝ) - k - n * t| →
        0 ≤ (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
          powTangent μ t (point (vtx n y) - point (vtx 0 k)) + lam * |(y : ℝ) - a|) →
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ (∫ ω, U ω ∂P) + C ∧
        (∀ᵐ ω ∂P, ∀ a : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
          |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a ω).toReal| ≤ V ω) :=
  powTree_pin_finish_core F hexp hzero P hP μ hμ κ hκ

end FPPLattice
