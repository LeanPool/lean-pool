/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Energy
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Tactic.FieldSimp

/-! # Weak: Distribution -/

public section

open MeasureTheory
open scoped ENNReal

namespace PLaplace.Paper

private theorem measure_norm_ge_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    μ {x | a ≤ ‖f x‖} ≤ ENNReal.ofReal (a ^ (-r) * lpNorm f (ENNReal.ofReal r) μ ^ r) := by
  have h := meas_ge_le_mul_pow_eLpNorm_eNorm (f := f) μ
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal a) (ENNReal.ofReal_pos.2 ha).ne' (by simp)
  have heq : {x | ENNReal.ofReal a ≤ ‖f x‖ₑ} = {x | a ≤ ‖f x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  rw [heq, ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_inv_of_pos ha, ← ofReal_lpNorm hf,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) hr.le,
    ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hr.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.2 ha.le) _),
    Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at h
  exact h

private theorem truncation_gradient {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n)
    {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {w : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    {cw t : ℝ} (ht : 0 < t) (hw : MemSobolev D 1 le_rfl w G)
    (hH : MemSobolev D p (by linarith) (fun x => trunc t ht (w x - cw)) H) :
    ∀ᵐ x ∂volume.restrict (D : Set (Fin n → ℝ)), |w x - cw| < t → H x = G x := by
  have hlocal : MemSobolevLoc D 1 le_rfl w G := by
    refine ⟨?_, ?_, hw.2.2⟩
    · exact fun V _ hV => hw.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl)
    · exact fun V _ hV => hw.2.1.mono_measure
        (Measure.restrict_mono (subset_closure.trans hV) le_rfl)
  have hshift : MemSobolevLoc D 1 le_rfl (fun x => w x - cw) G := by
    simpa only [sub_eq_add_neg] using PC1_memSobolevLoc_add_const hlocal (-cw)
  have htrunc := (((lem_chain D p hp hpn).2.1 _ _ hshift).2 t ht)
  have hHlocal : MemLpLoc D p (by linarith) H := fun V _ hV =>
    hH.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl)
  have heq := ae_eq_of_hasWeakGradient hH.2.2 htrunc.2.2
    (locallyIntegrableOn_of_memLpLoc hHlocal) (locallyIntegrableOn_of_memLpLoc htrunc.2.1)
  rw [inf_idem] at heq
  filter_upwards [heq] with x hx hxt
  simpa [hxt] using hx

private theorem balanced_powers {N p e α C : ℝ} (hp : 2 < p) (hpn : p < N)
    (he : 0 < e) (hα : 0 < α) (hC : 0 ≤ C) :
    let r := N * p / (N - p)
    let t := e ^ (1 / (N - 1)) * α ^ ((N - p) / (N - 1))
    t ^ (-r) * (C * (t * e) ^ p⁻¹) ^ r + α ^ (-p) * (t * e) =
      (C ^ r + 1) * e ^ (N / (N - 1)) * α ^ (-(N * (p - 1) / (N - 1))) := by
  let r := N * p / (N - p)
  let a := 1 / (N - 1)
  let b := (N - p) / (N - 1)
  let t := e ^ a * α ^ b
  let d := N / (N - 1)
  let s := N * (p - 1) / (N - 1)
  change t ^ (-r) * (C * (t * e) ^ p⁻¹) ^ r + α ^ (-p) * (t * e) =
    (C ^ r + 1) * e ^ d * α ^ (-s)
  have hp0 : 0 < p := by linarith
  have hNp : 0 < N - p := sub_pos.2 hpn
  have hN1 : 0 < N - 1 := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have he₁ : a * (-r + p⁻¹ * r) + p⁻¹ * r = d := by
    dsimp [a, r, d]
    field_simp [hp0.ne', hNp.ne', hN1.ne']
    ring
  have hα₁ : b * (-r + p⁻¹ * r) = -s := by
    dsimp [b, r, s]
    field_simp [hp0.ne', hNp.ne', hN1.ne']
    ring
  have he₂ : a + 1 = d := by
    dsimp [a, d]
    field_simp [hN1.ne']
    ring
  have hα₂ : b + -p = -s := by
    dsimp [b, s]
    field_simp [hN1.ne']
    ring
  have hfirst :
      t ^ (-r) * (C * (t * e) ^ p⁻¹) ^ r = C ^ r * e ^ d * α ^ (-s) := by
    rw [Real.mul_rpow hC (Real.rpow_nonneg (mul_nonneg ht.le he.le) _),
      ← Real.rpow_mul (mul_nonneg ht.le he.le), Real.mul_rpow ht.le he.le]
    calc
      _ = C ^ r * (t ^ (-r) * t ^ (p⁻¹ * r)) * e ^ (p⁻¹ * r) := by ring
      _ = C ^ r * t ^ (-r + p⁻¹ * r) * e ^ (p⁻¹ * r) := by rw [Real.rpow_add ht]
      _ = C ^ r * e ^ (a * (-r + p⁻¹ * r) + p⁻¹ * r) *
          α ^ (b * (-r + p⁻¹ * r)) := by
        dsimp only [t]
        rw [Real.mul_rpow (Real.rpow_nonneg he.le _) (Real.rpow_nonneg hα.le _),
          ← Real.rpow_mul he.le, ← Real.rpow_mul hα.le, Real.rpow_add he]
        ring
      _ = _ := by rw [he₁, hα₁]
  have hsecond : α ^ (-p) * (t * e) = e ^ d * α ^ (-s) := by
    dsimp only [t]
    rw [← he₂, ← hα₂, Real.rpow_add he, Real.rpow_one, Real.rpow_add hα]
    ring
  rw [hfirst, hsecond]
  ring

/-- `lem:weak#distribution`.
The two truncation estimates give the weak-type bound for the gradient. -/
theorem lem_weak.distribution (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (C_S : ℝ) (hC_S : 1 ≤ C_S) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (D : TopologicalSpace.Opens (Fin n → ℝ)), Bornology.IsBounded (D : Set (Fin n → ℝ)) →
      ∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev D 1 le_rfl w G →
      ∀ (c_w e : ℝ), 0 ≤ e →
        (∀ (t : ℝ) (ht : 0 < t), ∃ H : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolev D p (by linarith) (fun x => trunc t ht (w x - c_w)) H ∧
          (∫ x in (D : Set (Fin n → ℝ)), len (H x) ^ p) ≤ t * e ∧
          eLpNorm (fun x => trunc t ht (w x - c_w))
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) (volume.restrict (D : Set _)) ≤
            ENNReal.ofReal C_S *
              eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) (volume.restrict (D : Set _))) →
        ∀ α : ℝ, 0 < α →
          volume.restrict (D : Set (Fin n → ℝ)) {x | α < len (G x)} ≤
            ENNReal.ofReal (c * e ^ ((n : ℝ) / ((n : ℝ) - 1)) * α ^ (-sStar n p hp hpn)) := by
  let r := (n : ℝ) * p / ((n : ℝ) - p)
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < (n : ℝ) := hp0.trans hpn
  have hr : 0 < r := div_pos (mul_pos hn0 hp0) (sub_pos.2 hpn)
  have hC : 0 ≤ C_S := by linarith
  refine ⟨C_S ^ r + 1, by positivity, ?_⟩
  intro D _ w G hw c_w e he htrunc α hα
  let μ := volume.restrict (D : Set (Fin n → ℝ))
  have norm_energy (H : (Fin n → ℝ) → (Fin n → ℝ))
      (hH : MemLp H (ENNReal.ofReal p) μ) :
      lpNorm (fun x => len (H x)) (ENNReal.ofReal p) μ =
        (∫ x, len (H x) ^ p ∂μ) ^ p⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (memLp_len hH).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [Real.norm_of_nonneg (len_nonneg _)]
  rcases eq_or_lt_of_le he with rfl | he'
  · have hzero (m : ℕ) : ∀ᵐ x ∂μ, |w x - c_w| < (m : ℝ) + 1 → len (G x) = 0 := by
      let t := (m : ℝ) + 1
      have ht : 0 < t := by dsimp [t]; positivity
      obtain ⟨H, hH, hE, _⟩ := htrunc t ht
      have hlen := memLp_len hH.2.1
      have hE0 : (∫ x, len (H x) ^ p ∂μ) = 0 := by
        refine le_antisymm ?_ (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _)
        simpa [μ] using hE
      have hnorm0 : lpNorm (fun x => len (H x)) (ENNReal.ofReal p) μ = 0 := by
        rw [norm_energy H hH.2.1, hE0, Real.zero_rpow (inv_ne_zero hp0.ne')]
      have hHzero := (lpNorm_eq_zero hlen (ENNReal.ofReal_pos.2 hp0).ne').1 hnorm0
      filter_upwards [truncation_gradient hp hpn ht hw hH, hHzero] with x hx hx0 hxt
      rw [← hx hxt]
      exact hx0
    have hGzero : ∀ᵐ x ∂μ, len (G x) = 0 := by
      filter_upwards [ae_all_iff.2 hzero] with x hx
      obtain ⟨m, hm⟩ := exists_nat_gt |w x - c_w|
      exact hx m (by linarith)
    change μ {x | α < len (G x)} ≤ _
    have hnull : μ {x | α < len (G x)} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hGzero] with x hx
      simpa only [Set.mem_ofPred_eq, hx, not_lt] using hα.le
    rw [hnull]
    exact bot_le
  · let t := e ^ (1 / ((n : ℝ) - 1)) * α ^ (((n : ℝ) - p) / ((n : ℝ) - 1))
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨H, hH, hE, hS⟩ := htrunc t ht
    let u : (Fin n → ℝ) → ℝ := fun x => trunc t ht (w x - c_w)
    let F : (Fin n → ℝ) → ℝ := fun x => len (H x)
    have hF : MemLp F (ENNReal.ofReal p) μ := memLp_len hH.2.1
    change eLpNorm u (ENNReal.ofReal r) μ ≤ ENNReal.ofReal C_S * eLpNorm F (ENNReal.ofReal p) μ
        at hS
    have hu : MemLp u (ENNReal.ofReal r) μ :=
      hS.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top)
    rw [← ofReal_lpNorm hu, ← ofReal_lpNorm hF, ← ENNReal.ofReal_mul hC,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC lpNorm_nonneg)] at hS
    have hFbound : lpNorm F (ENNReal.ofReal p) μ ≤ (t * e) ^ p⁻¹ := by
      rw [norm_energy H hH.2.1]
      exact Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _)
        hE (by positivity)
    have hFp : lpNorm F (ENNReal.ofReal p) μ ^ p ≤ t * e := by
      exact (Real.rpow_le_rpow lpNorm_nonneg hFbound hp0.le).trans_eq
        (Real.rpow_inv_rpow (mul_nonneg ht.le he'.le) hp0.ne')
    let A : Set (Fin n → ℝ) := {x | t ≤ ‖u x‖}
    let B : Set (Fin n → ℝ) := {x | α ≤ ‖F x‖}
    have hsplit : μ {x | α < len (G x)} ≤ μ (A ∪ B) := by
      apply measure_mono_ae
      filter_upwards [truncation_gradient hp hpn ht hw hH] with x hx hxG
      by_cases hxt : |w x - c_w| < t
      · right
        change α ≤ ‖len (H x)‖
        rw [Real.norm_of_nonneg (len_nonneg _), hx hxt]
        exact le_of_lt hxG
      · left
        change t ≤ |trunc t ht (w x - c_w)|
        rcases le_abs.mp (le_of_not_gt hxt) with hpos | hneg
        · rw [trunc, min_eq_right hpos, max_eq_right (by linarith : -t ≤ t), abs_of_pos ht]
        · have hneg' : w x - c_w ≤ -t := by linarith
          rw [trunc, min_eq_left (by linarith : w x - c_w ≤ t), max_eq_left hneg',
            abs_neg, abs_of_pos ht]
    have hA : μ A ≤ ENNReal.ofReal (t ^ (-r) * (C_S * (t * e) ^ p⁻¹) ^ r) :=
      (measure_norm_ge_le hr ht hu).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow lpNorm_nonneg
            (hS.trans (mul_le_mul_of_nonneg_left hFbound hC)) hr.le)
          (Real.rpow_nonneg ht.le _)))
    have hB : μ B ≤ ENNReal.ofReal (α ^ (-p) * (t * e)) :=
      (measure_norm_ge_le hp0 hα hF).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hFp (Real.rpow_nonneg hα.le _)))
    calc
      _ ≤ μ (A ∪ B) := hsplit
      _ ≤ μ A + μ B := measure_union_le _ _
      _ ≤ _ := add_le_add hA hB
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        exact balanced_powers hp hpn he' hα hC

end PLaplace.Paper

end
