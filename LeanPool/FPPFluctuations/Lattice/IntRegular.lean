/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRUnique
import LeanPool.FPPFluctuations.Lattice.C1.Chart
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intrinsic scale growth and shape regularity

Theorem B of the pinned `intrinsic.tex`, lines 118–125 and 626–634,
conditional on the envelope comparison and the two published scale inputs.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

private theorem intRegular_ratio (μ : PtNorm 1) {C r s t : ℝ} (hC : 0 < C)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hcomp : envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t) :
    C⁻¹ * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t := by
  have hr₀ := zero_lt_one.trans_le hr
  have hdiv : 1 ≤ s / r := (le_div_iff₀ hr₀).2 (by simpa only [one_mul] using hrs)
  have hbase : scaleR μ r t ≤ envelopeB μ (1 / 10) 1 r t := by
    simpa only [scaleRA_one] using
      scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hr t
  have htime := (envelopeB_time μ (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
    zero_lt_one hr hdiv t).1
  rw [div_mul_cancel₀ _ hr₀.ne'] at htime
  have h := (mul_le_mul_of_nonneg_left hbase
    (Real.rpow_nonneg (zero_le_one.trans hdiv) (1 / 10))).trans (htime.trans hcomp)
  rw [mul_assoc, ← div_eq_inv_mul]
  exact (div_le_iff₀ hC).2 (h.trans_eq (mul_comm C _))

private theorem intRegular_quarter_power (μ : PtNorm 1) {C k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hcomp : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (n₀ : ℕ) (hprod : ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      k * n ≤ scaleR μ n t * envelopeB μ (1 / 10) 1 n t ^ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t := by
  let a := (k / C ^ 3) ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hk (pow_pos hC _)) _
  have hnat (n : ℕ) (hn : n₀ ≤ n) (hn₁ : (1 : ℝ) ≤ n) (t : ℝ) (ht : |t| ≤ 1) :
      a * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t := by
    have hR := (scaleR_spec μ (zero_lt_one.trans_le hn₁) t).1.le
    have hB : 0 ≤ envelopeB μ (1 / 10) 1 n t := by
      have h := scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hn₁ t
      rw [scaleRA_one] at h
      exact hR.trans h
    have hfour : k * n ≤ scaleR μ n t ^ 4 * C ^ 3 := calc
      _ ≤ scaleR μ n t * envelopeB μ (1 / 10) 1 n t ^ 3 :=
        hprod n hn t (ht.trans (by norm_num))
      _ ≤ scaleR μ n t * (C * scaleR μ n t) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (hcomp t ht n hn₁) 3) hR
      _ = _ := by ring
    have hscaled : k / C ^ 3 * n ≤ scaleR μ n t ^ 4 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (pow_pos hC 3)).2 hfour
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hroot := (Real.rpow_inv_le_iff_of_pos (mul_nonneg (by positivity) hn₀) hR
      (show (0 : ℝ) < 4 by norm_num)).2 (by simpa only [Real.rpow_ofNat] using hscaled :
        k / C ^ 3 * n ≤ scaleR μ n t ^ (4 : ℝ))
    simpa only [Real.mul_rpow (by positivity : 0 ≤ k / C ^ 3) hn₀, one_div, a] using hroot
  let S : ℝ := max 2 (n₀ : ℝ)
  have hS₂ : 2 ≤ S := le_max_left _ _
  have hS : 0 < S := (by norm_num : (0 : ℝ) < 2).trans_le hS₂
  obtain ⟨b, _, hb, _, hrough⟩ := scaleRA_rough μ
  let c := min (a * (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) (b / S ^ (1 / 4 : ℝ))
  have hc : 0 < c := lt_min (mul_pos ha (by positivity))
    (div_pos hb (Real.rpow_pos_of_pos hS _))
  refine ⟨c, hc, fun t ht s hs => ?_⟩
  have hs₀ := zero_lt_one.trans_le hs
  by_cases hlarge : S ≤ s
  · have hs₂ := hS₂.trans hlarge
    have hfloor : s / 2 ≤ (⌊s⌋₊ : ℝ) := by
      linarith only [Nat.lt_floor_add_one s, hs₂]
    have hn₁ : (1 : ℝ) ≤ (⌊s⌋₊ : ℝ) := by linarith only [hs₂, hfloor]
    have hn : n₀ ≤ ⌊s⌋₊ := Nat.le_floor ((le_max_right (2 : ℝ) (n₀ : ℝ)).trans hlarge)
    calc
      c * s ^ (1 / 4 : ℝ) ≤ (a * (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs₀.le _)
      _ = a * (s / 2) ^ (1 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.mul_rpow (by norm_num) hs₀.le,
          show (1 / 2 : ℝ) * s = s / 2 by ring]
      _ ≤ a * (⌊s⌋₊ : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfloor (by norm_num)) ha.le
      _ ≤ scaleR μ (⌊s⌋₊ : ℝ) t := hnat _ hn hn₁ t ht
      _ ≤ scaleR μ s t := scaleR_mono μ (zero_lt_one.trans_le hn₁) (Nat.floor_le hs₀.le) t
  · have hsmall : b ≤ scaleR μ s t := by
      simpa only [one_pow, mul_one, scaleRA_one] using
        (hrough t (ht.trans (by norm_num)) 1 s le_rfl hs₀).1
    calc
      c * s ^ (1 / 4 : ℝ) ≤ b / S ^ (1 / 4 : ℝ) * S ^ (1 / 4 : ℝ) :=
        mul_le_mul (min_le_right _ _)
          (Real.rpow_le_rpow hs₀.le (le_of_not_ge hlarge) (by norm_num)) (by positivity)
          (div_nonneg hb.le (Real.rpow_nonneg hS.le _))
      _ = b := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS _).ne'
      _ ≤ scaleR μ s t := hsmall

private theorem intRegular_secondDiff_algebra {c u d : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hd : 0 < d) (h : c * (u / d ^ 2) ^ (1 / 4 : ℝ) ≤ u / d) :
    d ≤ (1 / c ^ 2) * u ^ (3 / 2 : ℝ) := by
  have hlen : 0 ≤ u / d ^ 2 := by positivity
  have hfour := Real.rpow_le_rpow
    (mul_nonneg hc.le (Real.rpow_nonneg hlen _)) h (show (0 : ℝ) ≤ 4 by norm_num)
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hlen _), ← Real.rpow_mul hlen] at hfour
  norm_num [Real.rpow_natCast] at hfour
  have hsquare : (d * c ^ 2) ^ 2 ≤ (u ^ (3 / 2 : ℝ)) ^ 2 := calc
    _ = (c ^ 4 * (u / d ^ 2)) * (d ^ 4 / u) := by
      field_simp [hu.ne', hd.ne']
    _ ≤ (u / d) ^ 4 * (d ^ 4 / u) :=
      mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = u ^ 3 := by field_simp [hu.ne', hd.ne']
    _ = _ := by
      rw [← Real.rpow_two (u ^ (3 / 2 : ℝ)), ← Real.rpow_mul hu.le]
      norm_num [Real.rpow_natCast]
  have hroot := (sq_le_sq₀ (by positivity : 0 ≤ d * c ^ 2) (Real.rpow_nonneg hu.le _)).1 hsquare
  rw [one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀ (pow_pos hc 2)).2 hroot

private theorem intRegular_secondDiff (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {c : ℝ} (hc : 0 < c)
    (hgrowth : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ δ →
      secondDiff μ t u ≤ (1 / c ^ 2) * u ^ (3 / 2 : ℝ) := by
  let L : ℝ := max 1 (μ.val (pt2 0 1))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 / L ^ 2, one_div_pos.mpr (pow_pos hL 2), ?_⟩
  intro t ht u hu huδ
  let d := secondDiff μ t u
  have hd : 0 < d := secondDiff_pos_of_strictConvex μ hstrict t hu.ne'
  have hLip : d ≤ L * u := by
    simpa only [abs_of_pos hu] using (secondDiff_le_mul_abs μ t u).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (μ.val (pt2 0 1))) (abs_nonneg u))
  have huL := (le_div_iff₀ (pow_pos hL 2)).1 huδ
  have hs : 1 ≤ u / d ^ 2 := by
    rw [le_div_iff₀ (pow_pos hd 2), one_mul]
    calc
      d ^ 2 ≤ (L * u) ^ 2 := pow_le_pow_left₀ hd.le hLip 2
      _ = (u * L ^ 2) * u := by ring
      _ ≤ 1 * u := mul_le_mul_of_nonneg_right huL hu.le
      _ = u := one_mul _
  have hroot := scaleR_unique μ (div_pos hu (pow_pos hd 2)) t (u / d) (div_pos hu hd)
    (mul_secondDiff_sq_div_eq μ t hu hd)
  have h := hgrowth t ht (u / d ^ 2) hs
  rw [← hroot] at h
  exact intRegular_secondDiff_algebra hc hu hd h

private theorem intRegular_abs_deriv_le (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (apply_nonneg _ _)
  filter_upwards with s
  simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ s t

private theorem intRegular_deriv_holder (μ : PtNorm 1)
    (hd : ∀ t : ℝ, |t| ≤ 1 → DifferentiableAt ℝ (slopeCost μ) t)
    {A δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ δ →
      secondDiff μ t u ≤ A * u ^ (3 / 2 : ℝ)) :
    ∃ C : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ (1 / 2 : ℝ) := by
  let L := μ.val (pt2 0 1)
  let M := max (4 * A) (2 * L / δ ^ (1 / 2 : ℝ))
  have hL : 0 ≤ L := apply_nonneg _ _
  have hM : 0 ≤ M :=
    (div_nonneg (mul_nonneg (by norm_num) hL) (Real.rpow_nonneg hδ.le _)).trans (le_max_right _ _)
  have hordered (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hst : t < s) :
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ M * |s - t| ^ (1 / 2 : ℝ) := by
    let u := s - t
    have hu : 0 < u := sub_pos.mpr hst
    have htu : t + u = s := by dsimp [u]; ring
    rw [abs_of_pos hu]
    by_cases hshort : u ≤ δ
    · have hsec := abs_deriv_sub_deriv_le μ hu (hd t ht) (htu ▸ hd s hs)
      rw [htu] at hsec
      calc
        _ ≤ 2 * (secondDiff μ t u + secondDiff μ s u) / u := hsec
        _ ≤ 2 * (A * u ^ (3 / 2 : ℝ) + A * u ^ (3 / 2 : ℝ)) / u :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (hstep t ht u hu hshort) (hstep s hs u hu hshort)) (by norm_num)) hu.le
        _ = 4 * A * u ^ (1 / 2 : ℝ) := by
          rw [show 2 * (A * u ^ (3 / 2 : ℝ) + A * u ^ (3 / 2 : ℝ)) =
            4 * A * u ^ (3 / 2 : ℝ) by ring, mul_div_assoc, ← Real.rpow_sub_one hu.ne']
          norm_num
        _ ≤ M * u ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _)
    · calc
        _ ≤ |deriv (slopeCost μ) s| + |deriv (slopeCost μ) t| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (deriv (slopeCost μ) s) 0 (deriv (slopeCost μ) t)
        _ ≤ L + L := add_le_add (intRegular_abs_deriv_le μ s) (intRegular_abs_deriv_le μ t)
        _ = (2 * L / δ ^ (1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne', two_mul]
        _ ≤ M * δ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
        _ ≤ M * u ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hδ.le (le_of_not_ge hshort) (by norm_num)) hM
  refine ⟨M, fun s hs t ht => ?_⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact hordered s t (abs_le.mpr hs) (abs_le.mpr ht) hlt
  · simp only [sub_self, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      mul_zero, le_refl]
  · simpa only [abs_sub_comm t s, abs_sub_comm (deriv (slopeCost μ) t) (deriv (slopeCost μ) s)]
      using hordered t s (abs_le.mpr ht) (abs_le.mpr hs) hgt

/-- Intrinsic Theorem B under the envelope comparison and the SC-ASM-B inputs. -/
theorem int_scaleR_growth_and_isC1HolderOnCircle_of_envelope_comparison_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 3),
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
          c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (h_slopeCost_deriv_holder_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hcompare :
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
            envelopeB μ (1 / 10) 1 s t ≤
              C * scaleR μ s t) :
    IsC1HolderOnCircle μ (1 / 2) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t := by
  obtain ⟨C, hC, hcomp⟩ := hcompare
  obtain ⟨k, hk, n₀, hprod⟩ := h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half
    F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨a, ha, hgrowth⟩ := intRegular_quarter_power μ hC hk hcomp n₀ hprod
  have hdiff (t : ℝ) (ht : |t| ≤ 1) : DifferentiableAt ℝ (slopeCost μ) t :=
    (h_slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4)
      (by norm_num) (by norm_num)).1 t (ht.trans (by norm_num))
  have hstrict := h_strictConvex F hexp hatom P hP μ hμ
  obtain ⟨δ, hδ, hstep⟩ := intRegular_secondDiff μ hstrict ha hgrowth
  constructor
  · exact isC1HolderOnCircle_of_slopeCost μ (by norm_num) (by norm_num)
      (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
      (fun t ht => hdiff t (abs_le.mpr ht)) (intRegular_deriv_holder μ hdiff hδ hstep)
  · refine ⟨min C⁻¹ a, lt_min (inv_pos.mpr hC) ha, fun t ht r s hr hrs => ?_⟩
    have hr₀ := zero_lt_one.trans_le hr
    have hs := hr.trans hrs
    refine ⟨?_, scaleR_le_sqrt_mul μ hr₀ hrs t, ?_⟩
    · have hpow := Real.rpow_nonneg (div_nonneg (zero_le_one.trans hs) hr₀.le) (1 / 10)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow) (scaleR_spec μ hr₀ t).1.le).trans
        (intRegular_ratio μ hC hr hrs (hcomp t ht s hs))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (zero_le_one.trans hs) _)).trans (hgrowth t ht s hs)

end FPPLattice
