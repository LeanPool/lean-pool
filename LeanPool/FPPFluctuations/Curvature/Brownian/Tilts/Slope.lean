/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inverse tilt and stability of its scales (pl:2996–3001). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Uniform power decay of the transverse unit and an upper bound at unit length. -/
theorem scaleU_le_rpow_of_useful_of_inputs
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ) := by
  obtain ⟨_, _, _, β, _, A, _, _, _, _, _, hβ, _, hA, _, hpower⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨_, B, _, hB, hrough⟩ := scaleRA_rough_of_abs_le μ (5 / 4)
  let C := max (2 * B) ((A * (2 * B)) ^ 2)
  refine ⟨1 - 2 * β, C, by linarith only [hβ], ?_, ?_⟩
  · exact (mul_pos (by norm_num) hB).trans_le (le_max_left _ _)
  intro t ht
  have h1 : scaleR μ 1 t ≤ 2 * B := by
    have h := (hrough t ht 1 1 le_rfl zero_lt_one).2
    simpa only [scaleRA, one_pow, div_one, one_mul, Real.sqrt_one, mul_one, ← two_mul,
      mul_comm B 2] using h
  refine ⟨h1.trans (le_max_left _ _), ?_⟩
  intro s hs
  have hs0 := zero_lt_one.trans_le hs
  have h := ((hpower t ht).2.2 1 s le_rfl hs).2
  rw [div_one] at h
  have hbound : scaleR μ s t ≤ (A * (2 * B)) * s ^ β := by
    rw [mul_right_comm]
    exact h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hsq := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hs0 t).1.le hbound 2
  calc
    scaleU μ s t ≤ ((A * (2 * B)) * s ^ β) ^ 2 / s :=
      div_le_div_of_nonneg_right hsq hs0.le
    _ = (A * (2 * B)) ^ 2 * s ^ (-(1 - 2 * β)) := by
      rw [mul_pow, mul_div_assoc, sq (s ^ β), ← Real.rpow_add hs0,
        div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs0]
      congr 2
      ring
    _ ≤ C * s ^ (-(1 - 2 * β)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem resp_tilt_scaleU_antitone (μ : PtNorm 1) {s n : ℝ} (hs : 0 < s) (hsn : s ≤ n)
    (t : ℝ) : scaleU μ n t ≤ scaleU μ s t := by
  have hn := hs.trans_le hsn
  have h := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hn t).1.le
    (scaleR_le_sqrt_mul μ hs hsn t) 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg hn.le hs.le)] at h
  unfold scaleU
  apply (div_le_iff₀ hn).2
  convert h using 1
  ring

-- Comparing the second difference at one trial displacement controls the scale.
private theorem resp_tilt_scaleR_le_of_secondDiff (μ : PtNorm 1) {s t b M : ℝ}
    (hs : 0 < s) (hM : 1 ≤ M)
    (hm : secondDiff μ t (scaleU μ s t) ≤ M * secondDiff μ b (scaleU μ s t)) :
    scaleR μ s b ≤ M * scaleR μ s t := by
  let Q := scaleR μ s t
  let R := scaleR μ s b
  obtain ⟨hQ, heQ⟩ := FPPLattice.Provider.scaleR_spec μ hs t
  obtain ⟨hR, heR⟩ := FPPLattice.Provider.scaleR_spec μ hs b
  change 0 < Q at hQ
  change 0 < R at hR
  change R ≤ M * Q
  by_cases h : R ≤ Q
  · exact h.trans (le_mul_of_one_le_left hQ.le hM)
  have hQR : Q ≤ R := le_of_lt (lt_of_not_ge h)
  let a := (R / Q) ^ 2
  have ha : 1 ≤ a := one_le_pow₀ ((le_div_iff₀ hQ).2 (by simpa only [one_mul]))
  have ha0 := zero_lt_one.trans_le ha
  have he : scaleU μ s b / a = scaleU μ s t := by
    change (R ^ 2 / s) / (R / Q) ^ 2 = Q ^ 2 / s
    field_simp
  have hd := secondDiff_div_le μ b (scaleU_pos μ hs b).le ha
  rw [he] at hd
  have htrial := mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hM))) hs.le
  change s * secondDiff μ t (Q ^ 2 / s) ≤ s * (M * (secondDiff μ b (R ^ 2 / s) / a)) at htrial
  rw [heQ, ← mul_div_assoc, ← mul_div_assoc, mul_left_comm s, heR] at htrial
  have hcross := (le_div_iff₀ ha0).1 htrial
  have hcancel : Q * a = R ^ 2 / Q := by
    dsimp only [a]
    field_simp
  rw [hcancel, div_le_iff₀ hQ] at hcross
  exact le_of_mul_le_mul_left (by nlinarith only [hcross]) hR

private theorem resp_tilt_mass_le {g : ℝ → ℝ} (hg : Monotone g)
    {t b u v : ℝ} (hb : |b - t| ≤ v - u) :
    g (b + u) - g (b - u) ≤ g (t + v) - g (t - v) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hb
  exact sub_le_sub (hg (by linarith only [hh])) (hg (by linarith only [hl]))

private theorem resp_tilt_secondDiff_le (μ : PtNorm 1) {A c C p u₀ : ℝ}
    (hA : 1 ≤ A) (hc : 0 < c) (hC : 0 < C) (hg : Monotone (deriv (slopeCost μ)))
    (hmass : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤ secondDiff μ t u ∧
      secondDiff μ t u ≤ C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))))
    (hpower : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
      secondDiff μ t v ≤ C * (v / u) ^ p * secondDiff μ t u)
    {t b u : ℝ} (ht : |t| ≤ 5 / 4) (hb : |b| ≤ 5 / 4)
    (hu : 0 < u) (hv : (A + 1) * u ≤ u₀) (hclose : |b - t| ≤ A * u) :
    secondDiff μ b u ≤ (C * (C * (A + 1) ^ p) / c) * secondDiff μ t u := by
  let v := (A + 1) * u
  have huv : u ≤ v := le_mul_of_one_le_left hu.le (by linarith only [hA])
  have hmono := resp_tilt_mass_le hg (u := u) (v := v)
    (hclose.trans_eq (by dsimp only [v]; ring))
  have hm : u * (deriv (slopeCost μ) (b + u) - deriv (slopeCost μ) (b - u)) ≤
      v * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v)) :=
    mul_le_mul huv hmono (sub_nonneg.mpr (hg (by linarith only [hu]))) (hu.le.trans huv)
  have h := (hmass b hb u hu (huv.trans hv)).2.trans (mul_le_mul_of_nonneg_left hm hC.le)
  have h' : v * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) (t - v)) ≤
      secondDiff μ t v / c := (le_div_iff₀ hc).2 (by
    rw [mul_comm]
    exact (hmass t ht v (hu.trans_le huv) hv).1)
  have hp := hpower t ht u v hu huv hv
  rw [show v / u = A + 1 by exact mul_div_cancel_right₀ _ hu.ne'] at hp
  calc
    _ ≤ C * (secondDiff μ t v / c) := h.trans (mul_le_mul_of_nonneg_left h' hC.le)
    _ ≤ C * ((C * (A + 1) ^ p * secondDiff μ t u) / c) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hc.le) hC.le
    _ = _ := by ring

-- A linear amount of derivative mass in each direction suffices for inversion.
private theorem resp_tilt_bracket (μ : PtNorm 1) {s t A c C D p u₀ : ℝ}
    (hs : 0 < s) (hA : 1 ≤ A) (hC : 0 < C) (hD : 1 ≤ D)
    (hlarge : C * (D + 1) ≤ c * A ^ (p - 1))
    (hpower : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
      c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v)
    (hmass : ∀ u : ℝ, 0 < u → u ≤ u₀ →
      secondDiff μ t u ≤
        C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))))
    (hdouble : ∀ v : ℝ, 0 < v → -(3 / 2 : ℝ) ≤ t - v → t + v ≤ 3 / 2 →
      deriv (slopeCost μ) t - deriv (slopeCost μ) (t - v) ≤
        D * (deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) t) ∧
      deriv (slopeCost μ) (t + v) - deriv (slopeCost μ) t ≤
        D * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - v)))
    (ht : |t| ≤ 1) (hv : A * scaleU μ s t ≤ min (1 / 4) u₀) :
    1 / scaleR μ s t ≤ deriv (slopeCost μ) t - deriv (slopeCost μ) (t - A * scaleU μ s t) ∧
    1 / scaleR μ s t ≤ deriv (slopeCost μ) (t + A * scaleU μ s t) - deriv (slopeCost μ) t := by
  let u := scaleU μ s t
  let v := A * u
  let g := deriv (slopeCost μ)
  let Q := scaleR μ s t
  let B := C * (D + 1)
  have hu : 0 < u := scaleU_pos μ hs t
  have hA0 := zero_lt_one.trans_le hA
  have huv : u ≤ v := le_mul_of_one_le_left hu.le hA
  have hv0 := hu.trans_le huv
  have hv1 : v ≤ 1 / 4 := hv.trans (min_le_left _ _)
  have hvu : v ≤ u₀ := hv.trans (min_le_right _ _)
  obtain ⟨htl, hth⟩ := abs_le.mp ht
  obtain ⟨hdl, hdr⟩ := hdouble v hv0 (by linarith only [hv1, htl]) (by linarith only [hv1, hth])
  obtain ⟨hQ, heQ⟩ := FPPLattice.Provider.scaleR_spec μ hs t
  change 0 < Q at hQ
  change s * secondDiff μ t u = Q at heQ
  have hdu : 0 ≤ secondDiff μ t u := secondDiff_nonneg μ t u
  have hnorm : secondDiff μ t u = u * (1 / Q) := by
    change secondDiff μ t u = (Q ^ 2 / s) * (1 / Q)
    calc
      _ = Q / s := (eq_div_iff hs.ne').2 (by rw [mul_comm]; exact heQ)
      _ = _ := by field_simp
  have hp := hpower u v hu huv hvu
  rw [show v / u = A by exact mul_div_cancel_right₀ _ hu.ne'] at hp
  have hstep : B * v * (1 / Q) ≤ secondDiff μ t v := by
    calc
      _ = (B * A) * secondDiff μ t u := by rw [hnorm]; dsimp only [v]; ring
      _ ≤ (c * A ^ (p - 1) * A) * secondDiff μ t u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlarge hA0.le) hdu
      _ = c * A ^ p * secondDiff μ t u := by
        rw [mul_assoc c, ← Real.rpow_add_one hA0.ne', sub_add_cancel]
      _ ≤ _ := hp
  have hbound {z : ℝ} (hz : g (t + v) - g (t - v) ≤ (D + 1) * z) : 1 / Q ≤ z := by
    have h' := hstep.trans ((hmass v hv0 hvu).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hv0.le) hC.le))
    have hr : C * (v * ((D + 1) * z)) = B * v * z := by dsimp only [B]; ring
    rw [hr] at h'
    exact le_of_mul_le_mul_left h' (mul_pos (mul_pos hC (by linarith only [hD])) hv0)
  exact ⟨hbound (by dsimp only [g]; linarith only [hdr]),
    hbound (by dsimp only [g]; linarith only [hdl])⟩

private theorem respTilt_slope_scales_of_useful_of_inputs_part1 (μ : PtNorm (1 : ℕ)) (γ B : ℝ)
    (hdecay : ∀ (t : ℝ),
          |t| ≤ (5 / 4 : ℝ) →
            scaleR μ (1 : ℝ) t ≤ B ∧ ∀ (s : ℝ), (1 : ℝ) ≤ s → scaleU μ s t ≤ B * s ^ (-γ))
    (p q aux1 aux2 c C u₀ : ℝ) (hc : (0 : ℝ) < c) (hC : (0 : ℝ) < C)
    (hpowers : ∀ (t : ℝ),
          |t| ≤ (5 / 4 : ℝ) →
            (∀ (u : ℝ),
                (0 : ℝ) < u →
                  u ≤ u₀ →
                    (0 : ℝ) < secondDiff μ t u ∧
                      c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
                        regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
                          c * secondDiff μ t u ≤
                              regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
                            regTangent μ t (deriv (slopeCost μ) t) (-u) ≤
                                C * secondDiff μ t u ∧
                              c *
                                    (u *
                                      (deriv (slopeCost μ) (t + u) -
                                        deriv (slopeCost μ) (t - u))) ≤
                                  secondDiff μ t u ∧
                                secondDiff μ t u ≤
                                  C *
                                    (u *
                                      (deriv (slopeCost μ) (t + u) -
                                        deriv (slopeCost μ) (t - u)))) ∧
              (∀ (u v : ℝ),
                  (0 : ℝ) < u →
                    u ≤ v →
                      v ≤ u₀ →
                        c * (v / u) ^ p * secondDiff μ t u ≤ secondDiff μ t v ∧
                          secondDiff μ t v ≤ C * (v / u) ^ q * secondDiff μ t u) ∧
                ∀ (r s : ℝ),
                  (1 : ℝ) ≤ r →
                    r ≤ s →
                      c * (s / r) ^ aux1 * scaleR μ r t ≤ scaleR μ s t ∧
                        scaleR μ s t ≤ C * (s / r) ^ aux2 * scaleR μ r t)
    (_hd : Differentiable ℝ (slopeCost μ)) (a : ℝ) (ha : (0 : ℝ) < a)
    (hgrowth : ∀ (t : ℝ),
          |t| ≤ (5 / 4 : ℝ) →
            ∀ (r s : ℝ),
              (1 : ℝ) ≤ r →
                r ≤ s →
                  a * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
                    scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧
                      a * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    let g : ℝ → ℝ := deriv (slopeCost μ)
    ∀ (_hg : Monotone g),
    ∀ (A : ℝ),
    ∀ (_hA : (1 : ℝ) ≤ A),
    ∀ (_hA0 : (0 : ℝ) < A),
    let δ : ℝ := min ((1 / 4 : ℝ) / A) (u₀ / (A + (1 : ℝ)))
    ∀ (S : ℝ),
    ∀ (_hS : ∀ (b : ℝ), S ≤ b → B * b ^ (-γ) ≤ δ),
    let s₀ : ℝ := max (1 : ℝ) S
    ∀ (_hs₀ : (1 : ℝ) ≤ s₀),
    ∀ (_hsmall : ∀ (s : ℝ), s₀ ≤ s → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → scaleU μ s t ≤ δ),
    ∀ (k₀ : ℕ),
    ∀ (_hk₀ : ∀ (b : ℕ), k₀ ≤ b → s₀ ≤ ↑b ^ (20 : ℕ)),
    let M : ℝ := max (1 : ℝ) (max (B * √s₀ / a) (C * (C * (A + (1 : ℝ)) ^ q) / c))
    ∀ (_hM : (1 : ℝ) ≤ M),
    ∀ (_hM0 : (0 : ℝ) < M),
    ∀ (_hSM : B * √s₀ / a ≤ M),
    ∀ (_hCM : C * (C * (A + (1 : ℝ)) ^ q) / c ≤ M),
    ∀ (k : ℕ),
    ∀ (_hk : k₀ ≤ k),
    ∀ (t : ℝ),
    ∀ (_ht : |t| ≤ (1 : ℝ)),
    let n : ℝ := ↑k ^ (20 : ℕ)
    ∀ (_hnS : s₀ ≤ n),
    ∀ (_ht' : |t| ≤ (5 / 4 : ℝ)),
    let v : ℝ := A * scaleU μ n t
    ∀ (_hnv : scaleU μ n t ≤ δ),
    ∀ (_hvquarter : v ≤ (1 / 4 : ℝ)),
    ∀ (_hlarge : ∀ (s : ℝ),
          s₀ ≤ s → ∀ (w : ℝ), |w| ≤ (5 / 4 : ℝ) → (A + (1 : ℝ)) * scaleU μ s w ≤ u₀),
    ∀ (tq : ℝ),
    ∀ (_htq : tq ∈ Icc (t - v) (t + v)),
    ∀ (_hdist : |tq - t| ≤ v),
    ∀ (_hq : |tq| ≤ (5 / 4 : ℝ)),
    ∀ (s : ℝ),
    ∀ (_hs : (1 : ℝ) ≤ s),
    ∀ (_hsn : s ≤ n),
    ∀ (_hs0 : (0 : ℝ) < s),
    scaleR μ s tq ≤ M * scaleR μ s t ∧ scaleR μ s t ≤ M * scaleR μ s tq := by
  intro g hg A hA hA0 δ S hS s₀ hs₀ hsmall k₀ hk₀ M hM hM0 hSM hCM k hk t ht n hnS ht' v hnv
    hvquarter hlarge tq htq hdist hq s hs hsn hs0
  by_cases hbig : s₀ ≤ s
  · have hdist' (w : ℝ) : scaleU μ n w ≤ scaleU μ s w := resp_tilt_scaleU_antitone μ hs0 hsn w
    have hmass (w : ℝ) (hw : |w| ≤ 5 / 4) (u : ℝ) (hu : 0 < u) (hv : u ≤ u₀) :=
      ((hpowers w hw).1 u hu hv).2.2.2.2.2
    have hpower (w : ℝ) (hw : |w| ≤ 5 / 4) (u z : ℝ) (hu : 0 < u) (huz : u ≤ z)
        (hz : z ≤ u₀) := ((hpowers w hw).2.1 u z hu huz hz).2
    have htw : |tq - t| ≤ A * scaleU μ s t :=
      hdist.trans (mul_le_mul_of_nonneg_left (hdist' t) hA0.le)
    -- For the reverse comparison use the same trial radius centered at both slopes.
    have hrev : |t - tq| ≤ A * scaleU μ s t := by rwa [abs_sub_comm t tq]
    have hlow := resp_tilt_secondDiff_le μ hA hc hC hg hmass hpower hq ht'
      (scaleU_pos μ hs0 t) (hlarge s hbig t ht') hrev
    have hbound : secondDiff μ t (scaleU μ s t) ≤ M * secondDiff μ tq (scaleU μ s t) :=
      hlow.trans (mul_le_mul_of_nonneg_right hCM (secondDiff_nonneg _ _ _))
    refine ⟨resp_tilt_scaleR_le_of_secondDiff μ hs0 hM hbound, ?_⟩
    -- If the second scale is smaller, its own radius is also smaller.
    have htQ := (FPPLattice.Provider.scaleR_spec μ hs0 t).1
    have hbQ := (FPPLattice.Provider.scaleR_spec μ hs0 tq).1
    by_cases hle : scaleR μ s t ≤ scaleR μ s tq
    · exact hle.trans (le_mul_of_one_le_left hbQ.le hM)
    have hradii : scaleU μ s tq ≤ scaleU μ s t :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hbQ.le (le_of_lt (lt_of_not_ge hle)) 2) hs0.le
    have htrial : scaleR μ s tq ≤ s * secondDiff μ tq (scaleU μ s t) := by
      rw [← (FPPLattice.Provider.scaleR_spec μ hs0 tq).2]
      exact mul_le_mul_of_nonneg_left ((secondDiff_monotoneOn μ tq)
        (scaleU_pos μ hs0 tq).le (scaleU_pos μ hs0 t).le hradii) hs0.le
    have hw : scaleR μ s t ^ 2 ≤ (s * secondDiff μ tq (scaleU μ s t)) * scaleR μ s tq :=
      (sq_le_and_le_mul_of_secondDiff_eq μ hs0 hbQ htrial (sq_pos_of_pos htQ)
        (FPPLattice.Provider.scaleR_spec μ hs0 tq).2 rfl).2
    have hdiff := (resp_tilt_secondDiff_le μ hA hc hC hg hmass hpower ht' hq
        (scaleU_pos μ hs0 t) (hlarge s hbig t ht') htw).trans
      (mul_le_mul_of_nonneg_right hCM (secondDiff_nonneg _ _ _))
    have htrialUpper : s * secondDiff μ tq (scaleU μ s t) ≤ M * scaleR μ s t := by
      have h := mul_le_mul_of_nonneg_left hdiff hs0.le
      rwa [mul_left_comm s, show s * secondDiff μ t (scaleU μ s t) = scaleR μ s t from
        (FPPLattice.Provider.scaleR_spec μ hs0 t).2] at h
    have h := hw.trans (mul_le_mul_of_nonneg_right htrialUpper hbQ.le)
    exact le_of_mul_le_mul_left (by nlinarith only [h]) htQ
  · have hbnd (w : ℝ) (hw : |w| ≤ 5 / 4) :
        a ≤ scaleR μ s w ∧ scaleR μ s w ≤ B * Real.sqrt s₀ := by
      have h1 : 1 ≤ s ^ (1 / 4 : ℝ) := Real.one_le_rpow hs (by norm_num)
      refine ⟨(le_mul_of_one_le_right ha.le h1).trans (hgrowth w hw 1 s le_rfl hs).2.2, ?_⟩
      calc
        _ ≤ Real.sqrt s * scaleR μ 1 w := by
          simpa only [div_one] using scaleR_le_sqrt_mul μ zero_lt_one hs w
        _ ≤ Real.sqrt s₀ * B :=
          mul_le_mul (Real.sqrt_le_sqrt (le_of_not_ge hbig)) (hdecay w hw).1
            (FPPLattice.Provider.scaleR_spec μ zero_lt_one w).1.le (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
    have hMa : B * Real.sqrt s₀ ≤ M * a := (div_le_iff₀ ha).1 hSM
    exact ⟨(hbnd tq hq).2.trans (hMa.trans
      (mul_le_mul_of_nonneg_left (hbnd t ht').1 hM0.le)),
      (hbnd t ht').2.trans (hMa.trans (mul_le_mul_of_nonneg_left (hbnd tq hq).1 hM0.le))⟩

/-- The inverse of the tilt and its scales (pl:2996–3001), conditional on the published inputs. -/
theorem respTilt_slope_scales_of_useful_of_inputs
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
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
    (h_slopeCost_deriv_adjacent_doubling_of_useful : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
        0 < deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ∧
        0 < deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ∧
        deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u) ≤
          C * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t) ∧
        deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t ≤
          C * (deriv (slopeCost μ) t - deriv (slopeCost μ) (t - u)))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t) := by
  obtain ⟨γ, B, hγ, hB, hdecay⟩ :=
    scaleU_le_rpow_of_useful_of_inputs h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨p, q, _, _, c, C, u₀, hp, _, _, _, _, hc, hC, hu₀, hpowers⟩ :=
    h_tangent_secondDiff_scaleR_powers_of_useful F hU P hP μ hμ
  obtain ⟨hd, hcont, D, hD, hdouble⟩ := h_slopeCost_deriv_adjacent_doubling_of_useful F hU P hP μ hμ
  obtain ⟨a, ha, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let g := deriv (slopeCost μ)
  have hg : Monotone g := fun _ _ hab =>
    (slopeCost_convexOn μ).monotoneOn_deriv (fun z _ => hd z) (mem_univ _) (mem_univ _) hab
  have hg' : StrictMonoOn g (Icc (-(3 / 2 : ℝ)) (3 / 2)) := by
    intro x hx y hy hxy
    let m := (x + y) / 2
    let v := (y - x) / 2
    have hl : m - v = x := by dsimp only [m, v]; ring
    have hr : m + v = y := by dsimp only [m, v]; ring
    have hh := hdouble m v (by dsimp only [v]; linarith only [hxy])
      (by rw [hl]; exact hx.1) (by rw [hr]; exact hy.2)
    rw [hl, hr] at hh
    change g x < g y
    linarith only [hh.1, hh.2.1]
  have hAevent := ((tendsto_rpow_atTop (sub_pos.mpr hp)).const_mul_atTop hc).eventually_ge_atTop
    (C * (D + 1))
  obtain ⟨A, hA, hAlarge⟩ := ((eventually_ge_atTop (1 : ℝ)).and hAevent).exists
  have hA0 := zero_lt_one.trans_le hA
  let δ := min ((1 / 4) / A) (u₀ / (A + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hlim : Tendsto (fun s : ℝ => B * s ^ (-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ).const_mul B
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim.eventually_le_const hδ)
  let s₀ := max 1 S
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  have hsmall (s : ℝ) (hs : s₀ ≤ s) (t : ℝ) (ht : |t| ≤ 5 / 4) :
      scaleU μ s t ≤ δ :=
    ((hdecay t ht).2 s (hs₀.trans hs)).trans (hS s ((le_max_right 1 S).trans hs))
  have hlimN : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (20 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlimN.eventually_ge_atTop s₀)
  let M := max 1 (max (B * Real.sqrt s₀ / a) (C * (C * (A + 1) ^ q) / c))
  let K := max A M
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 := zero_lt_one.trans_le hM
  have hMK : M ≤ K := le_max_right _ _
  have hAK : A ≤ K := le_max_left _ _
  have hSM : B * Real.sqrt s₀ / a ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCM : C * (C * (A + 1) ^ q) / c ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨1 / M, K, one_div_pos.mpr hM0, hM0.trans_le hMK, k₀, ?_⟩
  intro k hk t ht x hx
  let n := (k : ℝ) ^ 20
  have hnS : s₀ ≤ n := hk₀ k hk
  have hn := hs₀.trans hnS
  have hn0 := zero_lt_one.trans_le hn
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  let v := A * scaleU μ n t
  have hnv := hsmall n hnS t ht'
  have hvquarter : v ≤ 1 / 4 := by
    have h := hnv.trans (min_le_left _ _)
    rw [le_div_iff₀ hA0, mul_comm] at h
    exact h
  have hlarge (s : ℝ) (hs : s₀ ≤ s) (w : ℝ) (hw : |w| ≤ 5 / 4) :
      (A + 1) * scaleU μ s w ≤ u₀ := by
    have h := (hsmall s hs w hw).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : 0 < A + 1), mul_comm] at h
    exact h
  have hvu : v ≤ u₀ := (mul_le_mul_of_nonneg_right (by linarith) (scaleU_pos μ hn0 t).le).trans
    (hlarge n hnS t ht')
  obtain ⟨hleft, hright⟩ := resp_tilt_bracket μ hn0 hA hC hD hAlarge
    (fun u v hu huv hv => ((hpowers t ht').2.1 u v hu huv hv).1)
    (fun u hu hv => ((hpowers t ht').1 u hu hv).2.2.2.2.2.2)
    (fun v hv hl hr => (hdouble t v hv hl hr).2.2) ht (le_min hvquarter hvu)
  have hv0 : 0 ≤ v := mul_nonneg hA0.le (scaleU_pos μ hn0 t).le
  have hQ : 0 < scaleR μ n t := (FPPLattice.Provider.scaleR_spec μ hn0 t).1
  obtain ⟨hxl, hxh⟩ := abs_le.mp hx
  have hlx : -(1 / scaleR μ n t) ≤ x / scaleR μ n t := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hxl hQ.le
  have hhx : x / scaleR μ n t ≤ 1 / scaleR μ n t := div_le_div_of_nonneg_right hxh hQ.le
  have htarget : respTilt μ k t x ∈ Icc (g (t - v)) (g (t + v)) := by
    change g (t - v) ≤ g t + x / scaleR μ n t ∧ g t + x / scaleR μ n t ≤ g (t + v)
    change 1 / scaleR μ n t ≤ g t - g (t - v) at hleft
    change 1 / scaleR μ n t ≤ g (t + v) - g t at hright
    exact ⟨by linarith only [hleft, hlx], by linarith only [hright, hhx]⟩
  obtain ⟨tq, htq, heq⟩ := intermediate_value_Icc (show t - v ≤ t + v by linarith only [hv0])
    hcont.continuousOn htarget
  have hdist : |tq - t| ≤ v := abs_le.mpr ⟨by linarith only [htq.1], by linarith only [htq.2]⟩
  have hq : |tq| ≤ 5 / 4 := by
    have e : tq = (tq - t) + t := by ring
    calc
      |tq| = |(tq - t) + t| := congrArg abs e
      _ ≤ |tq - t| + |t| := abs_add_le _ _
      _ ≤ 5 / 4 := by linarith only [hdist, hvquarter, ht]
  have huniq (w : ℝ) (hw : g w = respTilt μ k t x) : w = tq := by
    have hh : g w = g tq := hw.trans heq.symm
    obtain ⟨hql, hqh⟩ := abs_le.mp hq
    have hqi : tq ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) :=
      ⟨by linarith only [hql], by linarith only [hqh]⟩
    by_cases hwlow : w < -(3 / 2 : ℝ)
    · have hlt : g (-(3 / 2 : ℝ)) < g tq :=
        hg' ⟨le_rfl, by norm_num⟩ hqi (by linarith only [hql])
      exact False.elim (hlt.not_ge (hh.ge.trans (hg hwlow.le)))
    by_cases hwhigh : (3 / 2 : ℝ) < w
    · have hlt : g tq < g (3 / 2 : ℝ) :=
        hg' hqi ⟨by norm_num, le_rfl⟩ (by linarith only [hqh])
      exact False.elim (hlt.not_ge ((hg hwhigh.le).trans hh.le))
    exact hg'.injOn ⟨le_of_not_gt hwlow, le_of_not_gt hwhigh⟩ hqi hh
  have hcompare (s : ℝ) (hs : 1 ≤ s) (hsn : s ≤ n) :
      scaleR μ s tq ≤ M * scaleR μ s t ∧ scaleR μ s t ≤ M * scaleR μ s tq := by
    have hs0 := zero_lt_one.trans_le hs
    exact respTilt_slope_scales_of_useful_of_inputs_part1 μ γ B hdecay p q _ _ c C u₀ hc hC
      hpowers hd a ha hgrowth hg A hA hA0 S hS hs₀ hsmall k₀ hk₀ hM hM0 hSM hCM k hk t ht hnS ht'
      hnv hvquarter hlarge tq htq hdist hq s hs hsn hs0
  refine ⟨tq, heq, huniq, hdist.trans (mul_le_mul_of_nonneg_right hAK (scaleU_pos μ hn0 t).le),
    hq, ?_, ?_⟩
  · intro s hs hsn
    obtain ⟨hup, hlo⟩ := hcompare s hs hsn
    have hdiv : scaleR μ s t / M ≤ scaleR μ s tq :=
      (div_le_iff₀ hM0).2 (by rw [mul_comm]; exact hlo)
    exact ⟨by simpa only [one_div, inv_mul_eq_div] using hdiv,
      hup.trans (mul_le_mul_of_nonneg_right hMK
        (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1.le)⟩
  · intro s hns
    calc
      _ ≤ Real.sqrt (s / n) * scaleR μ n tq := scaleR_le_sqrt_mul μ hn0 hns tq
      _ ≤ Real.sqrt (s / n) * (M * scaleR μ n t) :=
        mul_le_mul_of_nonneg_left (hcompare n hn le_rfl).1 (Real.sqrt_nonneg _)
      _ = M * Real.sqrt (s / n) * scaleR μ n t := by ring
      _ ≤ K * Real.sqrt (s / n) * scaleR μ n t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMK (Real.sqrt_nonneg _)) hQ.le

end FPPCurvature
