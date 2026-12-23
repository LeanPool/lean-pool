/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct

/-!
# Sobolev estimates at two levels

Pointwise flux and Sobolev inequalities give the lower bound on the clipped
level test. Measure estimates and local Sobolev operations support this test.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section PointwiseFlux

theorem WU2_dot_add {n : ℕ} (a c d : Fin n → ℝ) : dot a (c + d) = dot a c + dot a d := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- Young's inequality with a weight: `X^{p-1} Y ≤ ε X^p + ε^{1-p} Y^p`. -/
theorem WU2_young_eps {p X Y ε : ℝ} (hp : 1 < p) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hε : 0 < ε) :
    X ^ (p - 1) * Y ≤ ε * X ^ p + ε ^ (1 - p) * Y ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hw2 : 0 ≤ 1 / p := by positivity
  have hs : 0 ≤ ε * X ^ p := mul_nonneg hε.le (Real.rpow_nonneg hX _)
  have hu : 0 ≤ ε ^ (1 - p) * Y ^ p := mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hY _)
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hs hu (by field_simp; ring)
  have e : (ε * X ^ p) ^ ((p - 1) / p) * (ε ^ (1 - p) * Y ^ p) ^ (1 / p) = X ^ (p - 1) * Y := by
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg hX _),
      Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hY _),
      ← Real.rpow_mul hX, ← Real.rpow_mul hε.le, ← Real.rpow_mul hY]
    have e1 : p * ((p - 1) / p) = p - 1 := by field_simp
    have e2 : (1 - p) * (1 / p) = -((p - 1) / p) := by field_simp; ring
    have e3 : p * (1 / p) = 1 := by field_simp
    rw [e1, e2, e3, Real.rpow_one, Real.rpow_neg hε.le]
    have hε' : 0 < ε ^ ((p - 1) / p) := Real.rpow_pos_of_pos hε _
    field_simp
  rw [e] at h
  have h1 : (p - 1) / p * (ε * X ^ p) ≤ ε * X ^ p :=
    mul_le_of_le_one_left hs ((div_le_one hp0).2 (by linarith))
  have h2 : 1 / p * (ε ^ (1 - p) * Y ^ p) ≤ ε ^ (1 - p) * Y ^ p :=
    mul_le_of_le_one_left hu ((div_le_one hp0).2 hp.le)
  linarith

/-- The pointwise lower bound for the flux against the test `ψ = φ^m V`,
`V = ((t - a)₊ - (t - a')₊)/Δ`, in the three cases `t ≤ a`, `a < t ≤ a'`, `a' < t`. -/
theorem WU2_pointwise {n : ℕ} {p ν Λ a a' t f : ℝ} {m : ℕ} {g d B : Fin n → ℝ}
    (hp : 1 < p) (hpm : p ≤ m) (hν : 0 < ν) (hΛ : 0 ≤ Λ) (haa : a < a')
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hco : ν * len g ^ p ≤ dot B g) (hgr : len B ≤ Λ * len g ^ (p - 1)) :
    ν * (a' - a) ^ (p - 1) / 2 * (f ^ m *
        len ((1 / (a' - a)) • ((if a < t then g else 0) - (if a' < t then g else 0))) ^ p) -
      (2 / ν) ^ (p - 1) * (Λ * m) ^ p * (a' - a) ^ (p - 1) *
        ((if a < t then (1 : ℝ) else 0) * len d ^ p) -
      Λ * m * (len (if a' < t then g else 0) ^ (p - 1) * len d) ≤
    dot B (f ^ m • ((1 / (a' - a)) • ((if a < t then g else 0) - (if a' < t then g else 0))) +
      ((max (t - a) 0 - max (t - a') 0) / (a' - a)) • (((m : ℝ) * f ^ (m - 1)) • d)) := by
  set Δ := a' - a with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  have hp0 : 0 < p := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hlg := PLaplace.len_nonneg g
  have hld := PLaplace.len_nonneg d
  have hlB := PLaplace.len_nonneg B
  have hBd : -(len B * len d) ≤ dot B d := by
    have := PLaplace.abs_dot_le B d
    linarith [neg_abs_le (dot B d)]
  have hfm1 : f ^ (m - 1) ≤ 1 := pow_le_one₀ hf0 hf1
  have hfm0 : 0 ≤ f ^ (m - 1) := pow_nonneg hf0 _
  set KY := (2 / ν) ^ (p - 1) * (Λ * m) ^ p with hKY
  have hKY0 : 0 ≤ KY := by positivity
  have hzp : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
  have hzp1 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
  rcases le_or_gt t a with h1 | h1
  · -- below the band
    have h2 : ¬ a' < t := fun h => by linarith
    have h1' : ¬ a < t := not_lt.2 h1
    simp only [h1', h2, ↓reduceIte]
    have hV : max (t - a) 0 - max (t - a') 0 = 0 := by
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [hV]
    simp only [sub_self, smul_zero, zero_div, zero_smul, add_zero, PLaplace.len_zero, hzp, hzp1,
      mul_zero, zero_mul, PLaplace.dot_zero, le_refl]
  rcases le_or_gt t a' with h2 | h2
  · -- in the band
    have h2' : ¬ a' < t := not_lt.2 h2
    simp only [h1, h2', ↓reduceIte, sub_zero, one_mul]
    have hV0 : 0 ≤ (max (t - a) 0 - max (t - a') 0) / Δ := by
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      exact div_nonneg (by linarith) hΔ0.le
    have hV1 : (max (t - a) 0 - max (t - a') 0) / Δ ≤ 1 := by
      rw [max_eq_left (by linarith), max_eq_right (by linarith), div_le_one hΔ0, hΔ]
      linarith
    set V := (max (t - a) 0 - max (t - a') 0) / Δ with hVdef
    rw [smul_smul, WU2_dot_add, PLaplace.dot_smul, PLaplace.dot_smul, PLaplace.dot_smul,
        PLaplace.len_smul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Δ)]
    -- the main estimates
    have hfm : 0 ≤ f ^ m := pow_nonneg hf0 _
    set X := f ^ ((m : ℝ) / p) * len g with hX
    have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hf0 _) hlg
    have hXp : X ^ p = f ^ m * len g ^ p := by
      rw [hX, Real.mul_rpow (Real.rpow_nonneg hf0 _) hlg, ← Real.rpow_mul hf0,
        div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    have hfX : f ^ (m - 1) * len g ^ (p - 1) ≤ X ^ (p - 1) := by
      rw [hX, Real.mul_rpow (Real.rpow_nonneg hf0 _) hlg, ← Real.rpow_mul hf0]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlg _)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge' hf0 hf1
        (mul_nonneg (div_nonneg hm0.le hp0.le) (by linarith)) ?_
      rw [Nat.cast_sub (by exact_mod_cast (show 1 ≤ m by exact_mod_cast hm1)), Nat.cast_one]
      rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
      have : (m : ℝ) * (p - 1) = m * p - m := by ring
      have : ((m : ℝ) - 1) * p = m * p - p := by ring
      linarith
    have hY := WU2_young_eps (X := X) (Y := Λ * m * len d) hp hX0 (by positivity)
      (div_pos hν (by positivity : (0 : ℝ) < 2 * Δ))
    have hε : (ν / (2 * Δ)) ^ (1 - p) = (2 / ν) ^ (p - 1) * Δ ^ (p - 1) := by
      have h0 : (ν / (2 * Δ)) ^ (1 - p) = ((2 * Δ) / ν) ^ (p - 1) := by
        rw [show (1 - p) = -(p - 1) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow
          (by positivity), inv_div]
      rw [h0, Real.div_rpow (x := 2 * Δ) (y := ν) (by positivity) hν.le,
        Real.mul_rpow (x := 2) (y := Δ) (by norm_num) hΔ0.le,
        Real.div_rpow (x := 2) (y := ν) (by norm_num) hν.le]
      ring
    rw [hε, Real.mul_rpow (by positivity) hld] at hY
    have hgB : dot B g ≥ ν * len g ^ p := hco
    have hdB : V * ((m : ℝ) * f ^ (m - 1) * dot B d) ≥
        -(Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d) := by
      have h3 : len B * len d ≤ Λ * len g ^ (p - 1) * len d :=
        mul_le_mul_of_nonneg_right hgr hld
      have h4 : (m : ℝ) * f ^ (m - 1) * dot B d ≥ -((m : ℝ) * f ^ (m - 1) * (len B * len d)) := by
        have := mul_le_mul_of_nonneg_left hBd (by positivity : (0 : ℝ) ≤ m * f ^ (m - 1))
        linarith
      have h5 : -((m : ℝ) * f ^ (m - 1) * (len B * len d)) ≥
          -(Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d) := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m * f ^ (m - 1))
        have e : (m : ℝ) * f ^ (m - 1) * (Λ * len g ^ (p - 1) * len d) =
            Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d := by ring
        linarith
      have h6 : V * ((m : ℝ) * f ^ (m - 1) * dot B d) ≥
          -(Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d) := by
        rcases le_total 0 ((m : ℝ) * f ^ (m - 1) * dot B d) with h7 | h7
        · have : 0 ≤ V * ((m : ℝ) * f ^ (m - 1) * dot B d) := mul_nonneg hV0 h7
          have : 0 ≤ Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d := by positivity
          linarith
        · have h8 := mul_le_mul_of_nonpos_right hV1 h7
          rw [one_mul] at h8
          linarith
      exact h6
    have hΛX : Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d ≤ X ^ (p - 1) * (Λ * m * len d) := by
      have := mul_le_mul_of_nonneg_right hfX (by positivity : (0 : ℝ) ≤ Λ * m * len d)
      have e : Λ * m * (f ^ (m - 1) * len g ^ (p - 1)) * len d =
          f ^ (m - 1) * len g ^ (p - 1) * (Λ * m * len d) := by ring
      linarith
    have hmain : f ^ m * (1 / Δ) * dot B g ≥ ν / Δ * (f ^ m * len g ^ p) := by
      have := mul_le_mul_of_nonneg_left hgB (by positivity : (0 : ℝ) ≤ f ^ m * (1 / Δ))
      have e : f ^ m * (1 / Δ) * (ν * len g ^ p) = ν / Δ * (f ^ m * len g ^ p) := by ring
      linarith
    have hpow : (1 / Δ * len g) ^ p = len g ^ p / Δ ^ p := by
      rw [Real.mul_rpow (by positivity) hlg, Real.div_rpow (by norm_num) hΔ0.le, Real.one_rpow]
      ring
    have hΔp : Δ ^ (p - 1) / Δ ^ p = 1 / Δ := by
      rw [Real.rpow_sub hΔ0, Real.rpow_one]
      field_simp
    rw [hpow]
    have e1 : ν * Δ ^ (p - 1) / 2 * (f ^ m * (len g ^ p / Δ ^ p)) =
        ν / (2 * Δ) * (f ^ m * len g ^ p) := by
      rw [show ν * Δ ^ (p - 1) / 2 * (f ^ m * (len g ^ p / Δ ^ p)) =
        ν / 2 * (Δ ^ (p - 1) / Δ ^ p) * (f ^ m * len g ^ p) by ring, hΔp]
      field_simp
    rw [e1]
    have hXp' : ν / (2 * Δ) * X ^ p = ν / (2 * Δ) * (f ^ m * len g ^ p) := by rw [hXp]
    simp only [hzp1, PLaplace.len_zero, zero_mul, mul_zero, sub_zero]
    have hK : KY * Δ ^ (p - 1) * len d ^ p =
        (2 / ν) ^ (p - 1) * Δ ^ (p - 1) * ((Λ * m) ^ p * len d ^ p) := by rw [hKY]; ring
    have e2 : ν / Δ * (f ^ m * len g ^ p) = 2 * (ν / (2 * Δ) * (f ^ m * len g ^ p)) := by
      field_simp
    linarith [hY, hdB, hΛX, hmain, hXp', hK]
  · -- above the band
    have h1' : a < t := h1
    simp only [h1', h2, ↓reduceIte, sub_self, smul_zero, zero_add, one_mul]
    have hV : (max (t - a) 0 - max (t - a') 0) / Δ = 1 := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith), div_eq_one_iff_eq hΔ0.ne', hΔ]
      ring
    rw [hV, one_smul, PLaplace.dot_smul, PLaplace.len_zero, hzp, mul_zero, mul_zero, zero_sub]
    have h3 : len B * len d ≤ Λ * len g ^ (p - 1) * len d := mul_le_mul_of_nonneg_right hgr hld
    have h4 : (m : ℝ) * f ^ (m - 1) * dot B d ≥ -((m : ℝ) * f ^ (m - 1) * (len B * len d)) := by
      have := mul_le_mul_of_nonneg_left hBd (by positivity : (0 : ℝ) ≤ m * f ^ (m - 1))
      linarith
    have h5 : (m : ℝ) * f ^ (m - 1) * (len B * len d) ≤ m * (Λ * len g ^ (p - 1) * len d) := by
      have h6 : len B * len d ≤ Λ * len g ^ (p - 1) * len d := h3
      have h7 : 0 ≤ len B * len d := mul_nonneg hlB hld
      calc (m : ℝ) * f ^ (m - 1) * (len B * len d) ≤ m * 1 * (len B * len d) := by gcongr
        _ ≤ m * (Λ * len g ^ (p - 1) * len d) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left h6 hm0.le
    have h8 : 0 ≤ KY * Δ ^ (p - 1) * (1 * len d ^ p) := by positivity
    have e : (m : ℝ) * (Λ * len g ^ (p - 1) * len d) = Λ * m * (len g ^ (p - 1) * len d) := by
      ring
    linarith [h4, h5, h8]

end PointwiseFlux

section SobolevLowerBound

open scoped ENNReal ContDiff

/-- Subadditivity of `t ↦ t^r` for `0 ≤ r ≤ 1` on `[0, ∞)`. -/
theorem WU2_rpow_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  have h := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hr0 hr1
  have h' := NNReal.coe_le_coe.2 h
  push_cast at h'
  exact h'

/-- The Sobolev lower bound in the level step: if `η V ≥ 1` on `E` and `V |Dη| = 0` off `F`,
then `|E|^{1/p*} ≤ C ((∫ θ |∇V|^p)^{1/p} + L |F|^{1/p})` for `η^p ≤ θ`, `|Dη| ≤ L`. -/
theorem WU2_sobolev_lower {n : ℕ} {p CS L : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hCS : 0 < CS)
    (hS : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ)
      (H : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolevLoc Q p hp1.le w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal CS * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))))
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ}
    {GV : (Fin n → ℝ) → (Fin n → ℝ)} (hV : MemSobolevLoc Q p hp1.le V GV)
    (hV0 : ∀ y, 0 ≤ V y) (hV1 : ∀ y, V y ≤ 1)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηQ : tsupport η ⊆ (Q : Set (Fin n → ℝ))) (hη0 : ∀ y, 0 ≤ η y) (hL : 0 ≤ L)
    (hDη : ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ L)
    {θ : (Fin n → ℝ) → ℝ} (hθ : ∀ y, η y ^ p ≤ θ y)
    (hJ : Integrable (fun y => θ y * len (GV y) ^ p) (volume.restrict (Q : Set (Fin n → ℝ))))
    {E F : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hEQ : E ⊆ (Q : Set (Fin n → ℝ)))
    (hEfin : volume E < ⊤) (hE1 : ∀ y ∈ E, 1 ≤ η y * V y) (hF : MeasurableSet F)
    (hFfin : volume F < ⊤)
    (hF0 : ∀ y, y ∉ F → V y * len (fun i => fderiv ℝ η y (Pi.single i 1)) = 0) :
    volume.real E ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) ≤
      CS * ((∫ y in (Q : Set (Fin n → ℝ)), θ y * len (GV y) ^ p) ^ (1 / p) +
        L * volume.real F ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  set P : ℝ := (n : ℝ) * p / ((n : ℝ) - p) with hPdef
  have hP0 : 0 < P := by
    have : (0 : ℝ) < n := by linarith
    positivity
  set μ := volume.restrict (Q : Set (Fin n → ℝ)) with hμ
  set Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ η y (Pi.single i 1) with hDηdef
  have hDηc : Continuous Dη :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hK : IsCompact (tsupport η) := hηc.isCompact
  have hGVK : MemLp GV (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hV.2.1 hK hηQ
  have hVK : MemLp V (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hV.1 hK hηQ
  -- the Sobolev inequality
  have h1 := hS Q V GV hV η hη hηc hηQ
  -- the lower bound by the measure of `E`
  have hPne : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.2 hP0).ne'
  have h2 := mul_meas_ge_le_pow_eLpNorm' (μ := μ) hPne ENNReal.ofReal_ne_top
    (f := fun x => η x * V x) 1
  rw [ENNReal.one_rpow, one_mul, ENNReal.toReal_ofReal hP0.le] at h2
  have hμE : μ E = volume E := by
    rw [hμ, Measure.restrict_apply hE, Set.inter_eq_left.2 hEQ]
  have hEsub : volume E ≤ μ {x | (1 : ℝ≥0∞) ≤ ‖η x * V x‖ₑ} := by
    rw [← hμE]
    refine measure_mono fun y hy => ?_
    have h := hE1 y hy
    change (1 : ℝ≥0∞) ≤ ‖η y * V y‖ₑ
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))
  have h3 : volume E ≤ eLpNorm (fun x => η x * V x) (ENNReal.ofReal P) μ ^ P :=
    hEsub.trans h2
  have h4 : volume E ^ (1 / P) ≤ eLpNorm (fun x => η x * V x) (ENNReal.ofReal P) μ := by
    have := ENNReal.rpow_le_rpow h3 (by positivity : (0 : ℝ) ≤ 1 / P)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one] at this
  -- the upper bound
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hDη0 : ∀ y, y ∉ tsupport η → Dη y = 0 := fun y hy => by
    have : y ∉ tsupport (fderiv ℝ η) := fun h => hy (tsupport_fderiv_subset ℝ h)
    funext i
    simp [hDηdef, image_eq_zero_of_notMem_tsupport this]
  have hlenDη : Continuous fun y => len (Dη y) :=
    (PLaplace.continuous_len_sub 0).comp hDηc |>.congr fun y => by simp
  have hA1 : AEStronglyMeasurable (fun y => η y * len (GV y)) μ :=
    (PLaplace.aestronglyMeasurable_of_vanish hK.measurableSet
      (hη.continuous.aestronglyMeasurable.mul (PLaplace.memLp_len hGVK).aestronglyMeasurable)
      fun y hy => by
        change η y * len (GV y) = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]).restrict
  have hA2 : AEStronglyMeasurable (fun y => V y * len (Dη y)) μ :=
    (PLaplace.aestronglyMeasurable_of_vanish hK.measurableSet
      (hVK.aestronglyMeasurable.mul hlenDη.aestronglyMeasurable)
      fun y hy => by
        change V y * len (Dη y) = 0
        rw [hDη0 y hy, PLaplace.len_zero, mul_zero]).restrict
  have hA3 : AEStronglyMeasurable (fun x => len (η x • GV x + V x • Dη x)) μ :=
    (PLaplace.aestronglyMeasurable_of_vanish hK.measurableSet
      ((PLaplace.continuous_len_sub 0).comp_aestronglyMeasurable
        ((hη.continuous.aestronglyMeasurable.smul hGVK.aestronglyMeasurable).add
          (hVK.aestronglyMeasurable.smul hDηc.aestronglyMeasurable)) |>.congr
            (Eventually.of_forall fun y => by simp))
      fun y hy => by
        change len (η y • GV y + V y • Dη y) = 0
        rw [image_eq_zero_of_notMem_tsupport hy, hDη0 y hy, zero_smul, smul_zero, add_zero,
          PLaplace.len_zero]).restrict
  have h5 : eLpNorm (fun x => len (η x • GV x + V x • Dη x)) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun y => η y * len (GV y)) (ENNReal.ofReal p) μ +
        eLpNorm (fun y => V y * len (Dη y)) (ENNReal.ofReal p) μ := by
    refine (eLpNorm_mono_real (g := fun y => η y * len (GV y) + V y * len (Dη y)) hA3
      ?_).trans (eLpNorm_add_le (f := fun y => η y * len (GV y))
        (g := fun y => V y * len (Dη y)) hp1')
    intro y
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    refine (PLaplace.len_add_le _ _).trans (le_of_eq ?_)
    rw [PLaplace.len_smul, PLaplace.len_smul, abs_of_nonneg (hη0 y), abs_of_nonneg (hV0 y)]
  -- the gradient term
  set J := ∫ y in (Q : Set (Fin n → ℝ)), θ y * len (GV y) ^ p with hJdef
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => (Real.rpow_nonneg (hη0 y) _).trans (hθ y)
  have hJ0 : 0 ≤ J := integral_nonneg fun y => mul_nonneg (hθ0 y) (Real.rpow_nonneg
    (PLaplace.len_nonneg _) _)
  have h6 : eLpNorm (fun y => η y * len (GV y)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (J ^ (1 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hA1, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg hJ0 (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [hJdef, ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun y =>
      mul_nonneg (hθ0 y) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))]
    refine lintegral_mono fun y => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (mul_nonneg (hη0 y) (PLaplace.len_nonneg _)),
      Real.mul_rpow (hη0 y) (PLaplace.len_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hθ y) (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
  -- the cutoff term
  have h7 : eLpNorm (fun y => V y * len (Dη y)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal L * volume F ^ (1 / p) := by
    have hle : eLpNorm (fun y => V y * len (Dη y)) (ENNReal.ofReal p) μ ≤
        eLpNorm (F.indicator fun _ => L) (ENNReal.ofReal p) μ := by
      refine eLpNorm_mono_real hA2 fun y => ?_
      by_cases hy : y ∈ F
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (mul_nonneg (hV0 y)
          (PLaplace.len_nonneg _))]
        calc V y * len (Dη y) ≤ 1 * L :=
              mul_le_mul (hV1 y) (hDη y) (PLaplace.len_nonneg _) zero_le_one
          _ = L := one_mul L
      · rw [Set.indicator_of_notMem hy, hF0 y hy, norm_zero]
    refine hle.trans ?_
    rw [eLpNorm_indicator_const hF.nullMeasurableSet (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hL]
    gcongr
    exact Measure.restrict_le_self
  -- assemble
  have h8 : volume E ^ (1 / P) ≤
      ENNReal.ofReal CS * (ENNReal.ofReal (J ^ (1 / p)) + ENNReal.ofReal L * volume F ^ (1 / p)) :=
    h4.trans (h1.trans (by gcongr; exact h5.trans (add_le_add h6 h7)))
  have hFr : volume F ^ (1 / p) = ENNReal.ofReal (volume.real F ^ (1 / p)) := by
    rw [measureReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hFfin.ne]
  have hEr : volume E ^ (1 / P) = ENNReal.ofReal (volume.real E ^ (1 / P)) := by
    rw [measureReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hEfin.ne]
  rw [hFr, hEr, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hCS.le] at h8
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h8

end SobolevLowerBound

section LevelAlgebra

/-- The real-number core of the Sobolev step: from
`(δ ω ρⁿ)^{1/P} ≤ C (J^{1/p} + L ρ⁻¹ (δ ω 2ⁿ ρⁿ)^{1/p})` and the smallness
`2 C L (ω 2ⁿ)^{1/p} δ^{1/p} ≤ (δ ω)^{1/P}`, `J ≥ ((δ ω)^{1/P} / (2C))^p ρ^{n-p}`. -/
theorem WU2_sobolev_algebra {n p P C L ω δ ρ J EV FV : ℝ} (hp : 1 < p) (hP : 0 < P)
    (hnP : n / P = (n - p) / p) (hC : 0 < C) (hL : 0 ≤ L) (hω : 0 < ω) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hJ : 0 ≤ J) (hEV : δ * (ω * ρ ^ n) ≤ EV) (hFV : 0 ≤ FV)
    (hFV' : FV ≤ δ * (ω * (2 ^ n * ρ ^ n)))
    (hsob : EV ^ (1 / P) ≤ C * (J ^ (1 / p) + L / ρ * FV ^ (1 / p)))
    (hsmall : 2 * C * L * (ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) ≤ (δ * ω) ^ (1 / P)) :
    ((δ * ω) ^ (1 / P) / (2 * C)) ^ p * ρ ^ (n - p) ≤ J := by
  have hp0 : 0 < p := by linarith
  have hρn : 0 < ρ ^ n := Real.rpow_pos_of_pos hρ n
  have hσ : 0 < ρ ^ ((n - p) / p) := Real.rpow_pos_of_pos hρ _
  -- the left side
  have h1 : (δ * ω) ^ (1 / P) * ρ ^ ((n - p) / p) ≤ EV ^ (1 / P) := by
    have e : (δ * ω) ^ (1 / P) * ρ ^ ((n - p) / p) = (δ * (ω * ρ ^ n)) ^ (1 / P) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) hρn.le, ← Real.rpow_mul hρ.le]
      congr 2
      rw [← hnP]
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hEV (by positivity)
  -- the cutoff term
  have h2 : L / ρ * FV ^ (1 / p) ≤ L * (ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) * ρ ^ ((n - p) / p) := by
    have e : (δ * (ω * (2 ^ n * ρ ^ n))) ^ (1 / p) =
        (ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) * ρ ^ (n / p) := by
      rw [show δ * (ω * (2 ^ n * ρ ^ n)) = (ω * 2 ^ n) * δ * ρ ^ n by ring,
        Real.mul_rpow (by positivity) hρn.le, Real.mul_rpow (by positivity) hδ.le,
        ← Real.rpow_mul hρ.le]
      ring_nf
    have h3 : FV ^ (1 / p) ≤ (ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) * ρ ^ (n / p) := by
      rw [← e]
      exact Real.rpow_le_rpow hFV hFV' (by positivity)
    have h4 : ρ ^ (n / p) = ρ * ρ ^ ((n - p) / p) := by
      rw [show n / p = 1 + (n - p) / p by field_simp; ring, Real.rpow_add hρ, Real.rpow_one]
    calc L / ρ * FV ^ (1 / p) ≤ L / ρ * ((ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) * ρ ^ (n / p)) :=
          mul_le_mul_of_nonneg_left h3 (div_nonneg hL hρ.le)
      _ = L * (ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) * ρ ^ ((n - p) / p) := by
          rw [h4]
          field_simp
  -- combine
  have h5 : (δ * ω) ^ (1 / P) * ρ ^ ((n - p) / p) ≤
      C * J ^ (1 / p) + 2⁻¹ * ((δ * ω) ^ (1 / P) * ρ ^ ((n - p) / p)) := by
    have := h1.trans hsob
    have h6 : C * (L * (ω * 2 ^ n) ^ (1 / p) * δ ^ (1 / p) * ρ ^ ((n - p) / p)) ≤
        2⁻¹ * ((δ * ω) ^ (1 / P) * ρ ^ ((n - p) / p)) := by
      have := mul_le_mul_of_nonneg_right hsmall hσ.le
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have h7 : (δ * ω) ^ (1 / P) / (2 * C) * ρ ^ ((n - p) / p) ≤ J ^ (1 / p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h8 := Real.rpow_le_rpow (by positivity) h7 hp0.le
  rw [Real.mul_rpow (by positivity) hσ.le, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hJ,
    one_div_mul_cancel hp0.ne', Real.rpow_one, div_mul_cancel₀ _ hp0.ne'] at h8
  exact h8

/-- The real-number core of the level increment: from the Sobolev lower bound `c₀ δ^α ρ' ≤ J`,
the flux bound and the smallness of `δ`,
`Δ ≤ ((4/(ν c₀)) δ^{-α})^{1/(p-1)} (μ₀/ρ')^{1/(p-1)} + m/2`. -/
theorem WU2_level_algebra {p ν c₀ δ α ρ' J Δ μ₀ KY K₃ m : ℝ} (hp : 2 ≤ p) (hν : 0 < ν)
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hρ' : 0 < ρ') (hΔ : 0 < Δ) (hμ₀ : 0 ≤ μ₀) (hK₃ : 0 ≤ K₃)
    (hm : 0 ≤ m) (hJ : c₀ * δ ^ α * ρ' ≤ J)
    (hflux : ν * Δ ^ (p - 1) / 2 * J ≤ μ₀ + KY * Δ ^ (p - 1) * δ * ρ' + K₃ * δ * ρ' * m ^ (p - 1))
    (hc2 : KY * δ ≤ ν / 4 * c₀ * δ ^ α)
    (hc3 : 4 * K₃ / (ν * c₀) * δ ^ (1 - α) ≤ 2 ^ (1 - p)) :
    Δ ≤ (4 / (ν * c₀) * δ ^ (-α)) ^ (1 / (p - 1)) * (μ₀ / ρ') ^ (1 / (p - 1)) + m / 2 := by
  have hp1 : 0 < p - 1 := by linarith
  have hΔp : 0 < Δ ^ (p - 1) := Real.rpow_pos_of_pos hΔ _
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hmp : 0 ≤ m ^ (p - 1) := Real.rpow_nonneg hm _
  -- the inequality for `Δ^{p-1}`
  have h1 : ν / 4 * c₀ * δ ^ α * ρ' * Δ ^ (p - 1) ≤ μ₀ + K₃ * δ * ρ' * m ^ (p - 1) := by
    have h2 : ν * Δ ^ (p - 1) / 2 * (c₀ * δ ^ α * ρ') ≤ ν * Δ ^ (p - 1) / 2 * J :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    have h3 : KY * Δ ^ (p - 1) * δ * ρ' ≤ ν / 4 * c₀ * δ ^ α * ρ' * Δ ^ (p - 1) := by
      have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hΔp.le hρ'.le)
      nlinarith
    nlinarith
  have hA : 0 < ν / 4 * c₀ * δ ^ α * ρ' := by positivity
  have h4 : Δ ^ (p - 1) ≤ 4 / (ν * c₀) * δ ^ (-α) * (μ₀ / ρ') +
      4 * K₃ / (ν * c₀) * δ ^ (1 - α) * m ^ (p - 1) := by
    have e1 : 4 / (ν * c₀) * δ ^ (-α) * (μ₀ / ρ') = μ₀ / (ν / 4 * c₀ * δ ^ α * ρ') := by
      rw [Real.rpow_neg hδ.le]
      field_simp
    have e2 : 4 * K₃ / (ν * c₀) * δ ^ (1 - α) * m ^ (p - 1) =
        K₃ * δ * ρ' * m ^ (p - 1) / (ν / 4 * c₀ * δ ^ α * ρ') := by
      rw [Real.rpow_sub hδ, Real.rpow_one]
      field_simp
    rw [e1, e2, ← add_div, le_div_iff₀ hA]
    linarith
  -- the root
  have hr0 : 0 ≤ 1 / (p - 1) := by positivity
  have hpr : (Δ ^ (p - 1)) ^ (1 / (p - 1)) = Δ := by
    rw [← Real.rpow_mul hΔ.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hX0 : 0 ≤ 4 / (ν * c₀) * δ ^ (-α) * (μ₀ / ρ') := by
    have := Real.rpow_pos_of_pos hδ (-α)
    positivity
  have hY0 : 0 ≤ 4 * K₃ / (ν * c₀) * δ ^ (1 - α) * m ^ (p - 1) := by
    have := Real.rpow_pos_of_pos hδ (1 - α)
    positivity
  have hr1 : 1 / (p - 1) ≤ 1 := by
    rw [div_le_one hp1]
    linarith
  have h5 := (Real.rpow_le_rpow hΔp.le h4 hr0).trans (WU2_rpow_add_le hX0 hY0 hr0 hr1)
  rw [hpr, Real.mul_rpow (by positivity) (by positivity)] at h5
  have hKδ : 0 ≤ 4 * K₃ / (ν * c₀) * δ ^ (1 - α) := by
    have := Real.rpow_pos_of_pos hδ (1 - α)
    positivity
  have h6 : (4 * K₃ / (ν * c₀) * δ ^ (1 - α) * m ^ (p - 1)) ^ (1 / (p - 1)) ≤ m / 2 := by
    rw [Real.mul_rpow hKδ hmp, ← Real.rpow_mul hm, mul_one_div_cancel hp1.ne', Real.rpow_one]
    have h7 : (4 * K₃ / (ν * c₀) * δ ^ (1 - α)) ^ (1 / (p - 1)) ≤ (2 ^ (1 - p)) ^ (1 / (p - 1)) :=
      Real.rpow_le_rpow hKδ hc3 hr0
    rw [← Real.rpow_mul (by norm_num), show (1 - p) * (1 / (p - 1)) = -1 by field_simp; ring,
      Real.rpow_neg_one] at h7
    have h8 := mul_le_mul_of_nonneg_right h7 hm
    linarith
  linarith

end LevelAlgebra

section MeasureEstimates

/-- An a.e. property on a compact set follows from a.e. properties on neighbourhoods of its
points. -/
theorem WU2_ae_of_local {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {P : (Fin n → ℝ) → Prop} (U : (Fin n → ℝ) → Set (Fin n → ℝ)) (hU : ∀ y ∈ K, U y ∈ 𝓝 y)
    (hP : ∀ y ∈ K, ∀ᵐ z ∂(volume.restrict (U y)), P z) :
    ∀ᵐ z ∂(volume.restrict K), P z := by
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U hU
  refine ae_restrict_of_ae_restrict_of_subset hcov ?_
  exact (ae_restrict_biUnion_finset_iff U t P).2 fun y hy => hP y (htK y hy)

/-- The tangent-line inequality for `t ↦ t^q`, `0 < q < 1`: `t^q ≤ λ^{q-1} (q t + (1-q) λ)`. -/
theorem WU2_rpow_le_tangent {t l q : ℝ} (ht : 0 ≤ t) (hl : 0 < l) (hq0 : 0 < q) (hq1 : q < 1) :
    t ^ q ≤ l ^ (q - 1) * (q * t + (1 - q) * l) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hq0.le (by linarith : 0 ≤ 1 - q) ht hl.le
    (by ring)
  have hl' : 0 < l ^ (q - 1) := Real.rpow_pos_of_pos hl _
  have e : l ^ (q - 1) * (t ^ q * l ^ (1 - q)) = t ^ q := by
    rw [mul_left_comm, ← Real.rpow_add hl, show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero,
      mul_one]
  calc t ^ q = l ^ (q - 1) * (t ^ q * l ^ (1 - q)) := e.symm
    _ ≤ l ^ (q - 1) * (q * t + (1 - q) * l) := mul_le_mul_of_nonneg_left h hl'.le

/-- A reverse Hölder bound for `0 < q < 1`: for `f ≥ 0` integrable and vanishing off `S`,
`∫ f^q ≤ (∫ f)^q |S|^{1-q}`. -/
theorem WU2_integral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    {S : Set α} (hS : MeasurableSet S) (hSfin : μ S < ⊤) (hfS : ∀ x, x ∉ S → f x = 0) :
    ∫ x, f x ^ q ∂μ ≤ (∫ x, f x ∂μ) ^ q * μ.real S ^ (1 - q) := by
  set I := ∫ x, f x ∂μ with hIdef
  have hI0 : 0 ≤ I := integral_nonneg hf0
  have hzero : (∀ᵐ x ∂μ, f x = 0) → ∫ x, f x ^ q ∂μ = 0 := by
    intro h
    rw [integral_eq_zero_of_ae]
    filter_upwards [h] with x hx
    rw [hx, Pi.zero_apply, Real.zero_rpow hq0.ne']
  by_cases hI : I = 0
  · have h := (integral_eq_zero_iff_of_nonneg (fun x => hf0 x) hf).1 hI
    rw [hzero h]
    exact mul_nonneg (Real.rpow_nonneg hI0 _) (Real.rpow_nonneg measureReal_nonneg _)
  have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hI)
  set s := μ.real S with hsdef
  have hs : 0 < s := by
    rcases (measureReal_nonneg (μ := μ) (s := S)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hS0 : μ S = 0 := by
        rw [measureReal_def] at h
        exact (ENNReal.toReal_eq_zero_iff _).1 h.symm |>.resolve_right hSfin.ne
      have hae : ∀ᵐ x ∂μ, f x = 0 := by
        have : ∀ᵐ x ∂μ, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
        filter_upwards [this] with x hx
        exact hfS x hx
      exact hI (integral_eq_zero_of_ae hae)
  set l := I / s with hl
  have hl0 : 0 < l := div_pos hIpos hs
  have hg : Integrable (fun x => l ^ (q - 1) * (q * f x + (1 - q) * S.indicator (fun _ => l) x))
      μ := by
    refine ((hf.const_mul q).add ?_).const_mul _
    exact (integrable_indicator_iff hS).2 (integrableOn_const hSfin.ne) |>.const_mul (1 - q)
  have hpt : ∀ x, f x ^ q ≤
      l ^ (q - 1) * (q * f x + (1 - q) * S.indicator (fun _ => l) x) := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact WU2_rpow_le_tangent (hf0 x) hl0 hq0 hq1
    · rw [Set.indicator_of_notMem hx, hfS x hx, Real.zero_rpow hq0.ne']
      simp
  calc ∫ x, f x ^ q ∂μ ≤ ∫ x, l ^ (q - 1) * (q * f x + (1 - q) * S.indicator (fun _ => l) x) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) _) hg
          (Eventually.of_forall hpt)
    _ = l ^ (q - 1) * (q * I + (1 - q) * (l * s)) := by
        rw [integral_const_mul, integral_add (hf.const_mul q)
          (((integrable_indicator_iff hS).2 (integrableOn_const hSfin.ne)).const_mul (1 - q)),
          integral_const_mul, integral_const_mul, integral_indicator hS, setIntegral_const,
          smul_eq_mul, mul_comm (μ.real S) l]
    _ = I ^ q * s ^ (1 - q) := by
        have e1 : q * I + (1 - q) * (l * s) = I := by
          rw [hl, div_mul_cancel₀ _ hs.ne']
          ring
        rw [e1, hl, Real.div_rpow hI0 hs.le, Real.rpow_sub_one hIpos.ne',
          Real.rpow_sub_one hs.ne', show (1 - q) = -(q - 1) by ring, Real.rpow_neg hs.le,
          Real.rpow_sub_one hs.ne']
        field_simp

end MeasureEstimates

section SobolevJets

theorem WU2_memSobolevLoc_const_mul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {f : (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemSobolevLoc Ω r hr f F) (c : ℝ) :
    MemSobolevLoc Ω r hr (fun x => c * f x) (fun x => c • F x) := by
  obtain ⟨hfL, hFL, hfW⟩ := hf
  refine ⟨fun V hV hVΩ => (hfL V hV hVΩ).const_mul c,
    fun V hV hVΩ => (hFL V hV hVΩ).const_smul c, ?_⟩
  intro i φ hφ hφc hφΩ
  obtain ⟨h1, h2, h3⟩ := hfW i φ hφ hφc hφΩ
  have e1 : (fun x => c * f x * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => c * (f x * fderiv ℝ φ x (Pi.single i 1)) := by
    funext x
    ring
  have e2 : (fun x => (c • F x) i * φ x) = fun x => c * (F x i * φ x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact h1.const_mul c
  · rw [e2]
    exact h2.const_mul c
  · rw [e1, e2, integral_const_mul, integral_const_mul, h3]
    ring

/-- The band function `V = ((v - a)₊ - (v - a')₊)/(a' - a)` is a local jet with gradient
`(1_{v > a} G - 1_{v > a'} G)/(a' - a)`. -/
theorem WU2_band_locJet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr v G) (a a' : ℝ) :
    MemSobolevLoc Ω r hr (fun y => (max (v y - a) 0 - max (v y - a') 0) / (a' - a))
      (fun y => (1 / (a' - a)) • ((if a < v y then G y else 0) -
        (if a' < v y then G y else 0))) := by
  have h1 := WU2_memSobolevLoc_const_mul hr
    (PLaplace.memSobolevLoc_sub hr (PLaplace.posPart_locJet hr h a) (PLaplace.posPart_locJet hr
        h a'))
    (1 / (a' - a))
  have e : (fun y => 1 / (a' - a) * (max (v y - a) 0 - max (v y - a') 0)) =
      fun y => (max (v y - a) 0 - max (v y - a') 0) / (a' - a) := by
    funext y
    ring
  rw [e] at h1
  exact h1

end SobolevJets

end PLaplace

end
