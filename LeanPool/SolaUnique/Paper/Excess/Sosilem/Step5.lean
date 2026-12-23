/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # Sosilem: Step5 -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem load_level_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q t A : ℝ} (hq : 0 < q) (ht : 0 < t) (hA : 0 ≤ A) {f : X → ℝ}
    (h : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal A) :
    μ {x | t ≤ |f x|} ≤ ENNReal.ofReal ((A / t) ^ q) := by
  have hh := meas_ge_le_mul_pow_eLpNorm_eNorm (f := f) μ
    (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal t) (ENNReal.ofReal_pos.2 ht).ne'
    (fun e => (ENNReal.ofReal_ne_top e).elim)
  have heq : {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} = {x | t ≤ |f x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [heq, ENNReal.toReal_ofReal hq.le] at hh
  have he : ENNReal.ofReal ((A / t) ^ q) = (ENNReal.ofReal t)⁻¹ ^ q * ENNReal.ofReal A ^ q := by
    calc
      ENNReal.ofReal ((A / t) ^ q) = ENNReal.ofReal (A ^ q) * ENNReal.ofReal (t⁻¹ ^ q) := by
        rw [div_eq_mul_inv, Real.mul_rpow hA (inv_nonneg.mpr ht.le),
          ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
      _ = _ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hA hq.le,
          ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ht.le) hq.le,
          ENNReal.ofReal_inv_of_pos ht, mul_comm]
  rw [he]
  exact hh.trans (mul_le_mul_right (ENNReal.rpow_le_rpow h hq.le) _)

private theorem zero_set_level_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Z : Set X) (hZ : MeasurableSet Z) (u₁ u₂ w v : X → ℝ) (t : ℝ)
    (h₁ : ∀ᵐ x ∂μ.restrict Z, u₁ x ≤ 0) (h₂ : ∀ᵐ x ∂μ.restrict Z, 3 * t ≤ v x) :
    μ Z ≤ μ {x | t ≤ |v x - w x|} + μ {x | t ≤ |u₂ x - w x|} + μ {x | t ≤ |u₁ x - u₂ x|} := by
  let A := {x | t ≤ |v x - w x|}
  let B := {x | t ≤ |u₂ x - w x|}
  let C := {x | t ≤ |u₁ x - u₂ x|}
  have hcover : Z ≤ᵐ[μ] (A ∪ B) ∪ C := by
    have h₁' := (ae_restrict_iff' hZ).mp h₁
    have h₂' := (ae_restrict_iff' hZ).mp h₂
    filter_upwards [h₁', h₂'] with x hx hy hz
    by_contra hn
    simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    have hA := (le_abs_self (v x - w x)).trans_lt hn.1.1
    have hB := (neg_le_abs (u₂ x - w x)).trans_lt hn.1.2
    have hC := (neg_le_abs (u₁ x - u₂ x)).trans_lt hn.2
    linarith only [hx hz, hy hz, hA, hB, hC]
  exact (measure_mono_ae hcover).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))

private theorem raise_inequality {x y a : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ a) : x ^ (1 / a) ≤ y := by
  have h' := Real.rpow_le_rpow hx h (by positivity : 0 ≤ 1 / a)
  rwa [← Real.rpow_mul hy, mul_one_div_cancel ha.ne', Real.rpow_one] at h'

private theorem final_scale_bound {N p ν C c₁ cstar : ℝ}
    (hp : 1 < p) (hpn : p < N) (hν : 0 < ν) (hC : 0 < C) (h₁ : 0 < c₁)
    (hc : 0 < cstar) :
    let a := p - 1
    let d := N - p
    let q := N / d
    let P := N * p / d
    ∃ c > 0, ∀ {r S D F : ℝ}, 0 < r → 0 < S → 0 ≤ D → 0 ≤ F →
      let h := c₁ * (S / r ^ d) ^ (1 / a)
      let t := h / 6
      cstar * r ^ N ≤ C ^ P * (D / (ν * t ^ a)) ^ q +
          ((C * (F / ν) ^ (1 / a)) / t) ^ P →
      S ≤ c * (D + r ^ (d / p) * F) := by
  intro a d q P
  have ha : 0 < a := sub_pos.mpr hp
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hd : 0 < d := sub_pos.mpr hpn
  have hN : 0 < N := hp₀.trans hpn
  have hq : 0 < q := div_pos hN hd
  have hP : 0 < P := div_pos (mul_pos hN hp₀) hd
  let s := d / p
  let A := (cstar / 2) ^ (1 / q)
  let B := (cstar / 2) ^ (1 / P)
  let K := (6 / c₁) ^ a
  let C₁ := C ^ p / (ν * A)
  let C₂ := C ^ a / (ν * B ^ a)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hC₁ : 0 < C₁ := div_pos (Real.rpow_pos_of_pos hC _) (mul_pos hν hA)
  have hC₂ : 0 < C₂ := div_pos (Real.rpow_pos_of_pos hC _) (mul_pos hν (Real.rpow_pos_of_pos hB _))
  refine ⟨K * (C₁ + C₂), mul_pos hK (add_pos hC₁ hC₂), ?_⟩
  intro r S D F hr hS hD hF h t hest
  have hrD : 0 < r ^ d := Real.rpow_pos_of_pos hr _
  have hh : 0 < h := mul_pos h₁ (Real.rpow_pos_of_pos (div_pos hS hrD) _)
  have ht : 0 < t := div_pos hh (by norm_num)
  have htA : 0 < t ^ a := Real.rpow_pos_of_pos ht _
  have htScale : K * (t ^ a * r ^ d) = S := by
    have ht' : 6 / c₁ * t = (S / r ^ d) ^ (1 / a) := by
      change 6 / c₁ * (c₁ * (S / r ^ d) ^ (1 / a) / 6) = _
      field_simp
    calc
      K * (t ^ a * r ^ d) = ((6 / c₁) * t) ^ a * r ^ d := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 6 / c₁) ht.le, ← mul_assoc]
      _ = S := by rw [ht', ← Real.rpow_mul (by positivity : 0 ≤ S / r ^ d),
          one_div_mul_cancel ha.ne', Real.rpow_one, div_mul_cancel₀ _ hrD.ne']
  have hhalf : cstar * r ^ N / 2 ≤ C ^ P * (D / (ν * t ^ a)) ^ q ∨
      cstar * r ^ N / 2 ≤ ((C * (F / ν) ^ (1 / a)) / t) ^ P := by
    by_contra! h
    linarith only [hest, h.1, h.2]
  have hQ : t ^ a * r ^ d ≤ (C₁ + C₂) * (D + r ^ s * F) := by
    rcases hhalf with hD' | hF'
    · have hscale : N * (1 / q) = d := by dsimp [q]; field_simp
      have hCP : p * q = P := by dsimp [P, q]; ring
      rw [← hCP, Real.rpow_mul hC.le, ← Real.mul_rpow (Real.rpow_nonneg hC.le _)
        (div_nonneg hD (mul_nonneg hν.le htA.le))] at hD'
      have h := raise_inequality hq (by positivity : 0 ≤ cstar * r ^ N / 2) (by positivity) hD'
      rw [show cstar * r ^ N / 2 = (cstar / 2) * r ^ N by ring,
        Real.mul_rpow (by positivity : 0 ≤ cstar / 2) (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, hscale] at h
      change A * r ^ d ≤ C ^ p * (D / (ν * t ^ a)) at h
      have h' : t ^ a * r ^ d ≤ C₁ * D := by
        rw [show C₁ * D = (C ^ p * D) / (ν * A) by dsimp [C₁]; ring]
        apply (le_div_iff₀ (mul_pos hν hA)).2
        rw [← mul_div_assoc] at h
        have h'' := (le_div_iff₀ (mul_pos hν htA)).1 h
        convert h'' using 1
        ring
      exact h'.trans (mul_le_mul (le_add_of_nonneg_right hC₂.le)
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hr.le _) hF)) hD
        (add_nonneg hC₁.le hC₂.le))
    · have hscale : N * (1 / P) = s := by dsimp [P, s]; field_simp
      have h := raise_inequality hP (by positivity : 0 ≤ cstar * r ^ N / 2) (by positivity) hF'
      rw [show cstar * r ^ N / 2 = (cstar / 2) * r ^ N by ring,
        Real.mul_rpow (by positivity : 0 ≤ cstar / 2) (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, hscale] at h
      change B * r ^ s ≤ C * (F / ν) ^ (1 / a) / t at h
      have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ B * r ^ s * t)
        ((le_div_iff₀ ht).1 h) ha.le
      rw [Real.mul_rpow (by positivity : 0 ≤ B * r ^ s) ht.le,
        Real.mul_rpow hB.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
        Real.mul_rpow hC.le (Real.rpow_nonneg (div_nonneg hF hν.le) _),
        ← Real.rpow_mul (div_nonneg hF hν.le), one_div_mul_cancel ha.ne', Real.rpow_one] at hpow
      have hsp : s * a + s = d := by dsimp [s, a]; field_simp; ring
      have h' := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le s)
      rw [show B ^ a * r ^ (s * a) * t ^ a * r ^ s =
        B ^ a * (t ^ a * (r ^ (s * a) * r ^ s)) by ring, ← Real.rpow_add hr, hsp] at h'
      have h'' : t ^ a * r ^ d ≤ C₂ * (r ^ s * F) := by
        rw [show C₂ * (r ^ s * F) = C ^ a * (F / ν) * r ^ s / B ^ a by dsimp [C₂]; ring]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hB _)).2 (mul_comm (t ^ a * r ^ d) _ ▸ h')
      exact h''.trans (mul_le_mul (le_add_of_nonneg_left hC₁.le)
        (le_add_of_nonneg_left hD) (mul_nonneg (Real.rpow_nonneg hr.le _) hF)
        (add_nonneg hC₁.le hC₂.le))
  change S ≤ (K * (C₁ + C₂)) * (D + r ^ s * F)
  rw [mul_assoc, ← htScale]
  exact mul_le_mul_of_nonneg_left hQ hK.le

/-- `sosilem#step5`: the zero-set comparison and the uniform stability
and lower estimates imply the source bound. The constant depends on the Sobolev and Wolff
constants, the structural data and the zero-set fraction. -/
theorem sosilem.step5 {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ)
    (hν : 0 < ν) (cstar : ℝ) (hcstar : 0 < cstar) (C c₁ : ℝ) (hC : 0 < C) (hc₁ : 0 < c₁) :
    let a := p - 1
    let d := (n : ℝ) - p
    let q := (n : ℝ) / d
    let P := (n : ℝ) * p / d
    ∃ c > 0, ∀ (x₀ : Fin n → ℝ) (r : ℝ) (_hr : 0 < r),
      let B := euclidBall x₀ r
      let mB := volume.restrict (B : Set (Fin n → ℝ))
      let A : Set B := Subtype.val ⁻¹' (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))
      let W := SobolevSpace B p
      ∀ (Y w' w'' : W) (w v : ℕ → W) (F : (Fin n → ℝ) → (Fin n → ℝ)),
        MemLp F (ENNReal.ofReal (conjExponent n p hp hpn)) mB →
      ∀ (ϖp ϖm : Measure B) [IsFiniteMeasure ϖp] [IsFiniteMeasure ϖm]
        (κp : ℕ → Measure B) (res : ℕ → SignedMeasure B),
        let Z := {x | Y.value x = 0} ∩ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))
        let load := (∫ x, len (F x) ^ conjExponent n p hp hpn ∂mB) ^ (1 / conjExponent n p hp hpn)
        ENNReal.ofReal (cstar * r ^ n) ≤ volume Z →
        (∀ᵐ x ∂volume.restrict Z, w'.value x ≤ 0) →
        (Tendsto (fun m => (κp m).real A) atTop (𝓝 (ϖp.real A))) →
        (Tendsto (fun m => (res m).totalVariation.real Set.univ) atTop (𝓝 0)) →
        (eLpNorm (fun x => w'.value x - w''.value x) (ENNReal.ofReal P) mB ≤
          ENNReal.ofReal (C * (load / ν) ^ (1 / a))) →
        (∀ (m : ℕ) (t : ℝ), 0 < t →
          mB {x | t ≤ |w''.value x - (w m).value x|} ≤
            ENNReal.ofReal (C ^ P * ((res m).totalVariation.real Set.univ / (ν * t ^ a)) ^ q) ∧
          mB {x | t ≤ |(v m).value x - (w m).value x|} ≤
            ENNReal.ofReal (C ^ P * (ϖm.real Set.univ / (ν * t ^ a)) ^ q)) →
        (∀ m, ∀ᵐ x ∂volume.restrict (euclidBall x₀ (r / 16) : Set (Fin n → ℝ)),
          c₁ * ((κp m).real A / r ^ d) ^ (1 / a) ≤ (v m).value x) →
        ϖp.real A ≤ c * (ϖm.real Set.univ + r ^ (d / p) * load) := by
  intro a d q P
  obtain ⟨c, hc, hscale⟩ := final_scale_bound (one_lt_two.trans hp) hpn hν hC hc₁ hcstar
  refine ⟨c, hc, ?_⟩
  intro x₀ r hr B mB A W Y w' w'' w v F _ ϖp ϖm _ _ κp res Z load
    hzero hw' hκp hres hload hlevels hv
  have hload₀ : 0 ≤ load := Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
      (len_nonneg _) _) _
  have hrD : 0 < r ^ d := Real.rpow_pos_of_pos hr _
  have hq : 0 < q := div_pos (zero_lt_two.trans (hp.trans hpn)) (sub_pos.mpr hpn)
  have hP : 0 < P := div_pos (mul_pos (zero_lt_two.trans (hp.trans hpn)) (zero_lt_two.trans hp))
    (sub_pos.mpr hpn)
  let S := ϖp.real A
  let D := ϖm.real Set.univ
  rcases (measureReal_nonneg (μ := ϖp) (s := A)).eq_or_lt with hS | hS
  · rw [← hS]
    exact mul_nonneg hc.le (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (Real.rpow_nonneg hr.le
        _) hload₀))
  let h := c₁ * (S / r ^ d) ^ (1 / a)
  let t := h / 6
  have hh : 0 < h := mul_pos hc₁ (Real.rpow_pos_of_pos (div_pos hS hrD) _)
  have ht : 0 < t := div_pos hh (by norm_num)
  have htA : 0 < ν * t ^ a := mul_pos hν (Real.rpow_pos_of_pos ht _)
  have ha : 0 < a := sub_pos.mpr (one_lt_two.trans hp)
  have hκp' : Tendsto (fun m => c₁ * ((κp m).real A / r ^ d) ^ (1 / a)) atTop (𝓝 h) :=
    ((hκp.div_const _).rpow_const (Or.inr (div_nonneg zero_le_one ha.le))).const_mul _
  have hev : ∀ᶠ m in atTop, 3 * t ≤ c₁ * ((κp m).real A / r ^ d) ^ (1 / a) :=
    (hκp'.eventually (eventually_gt_nhds (show 3 * t < h by
      change 3 * (h / 6) < h
      linarith only [hh]))).mono fun _ hm => hm.le
  have hZsub : Z ⊆ (B : Set (Fin n → ℝ)) :=
    Set.inter_subset_right.trans (euclidBall_mono x₀ (by linarith only [hr]))
  have hZm : MeasurableSet Z :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable Y.value).measurable measurable_const).inter
      (euclidBall x₀ (r / 16)).isOpen.measurableSet
  have hZrestrict : mB.restrict Z = volume.restrict Z := Measure.restrict_restrict_of_subset hZsub
  let A₁ := C ^ P * (D / (ν * t ^ a)) ^ q
  let A₂ := fun m => C ^ P * ((res m).totalVariation.real Set.univ / (ν * t ^ a)) ^ q
  let A₃ := ((C * (load / ν) ^ (1 / a)) / t) ^ P
  have hA₁ : 0 ≤ A₁ := mul_nonneg (Real.rpow_nonneg hC.le _)
    (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg htA.le) _)
  have hA₂ (m : ℕ) : 0 ≤ A₂ m := mul_nonneg (Real.rpow_nonneg hC.le _)
    (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg htA.le) _)
  have hA₃ : 0 ≤ A₃ := Real.rpow_nonneg
    (div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg hload₀ hν.le) _)) ht.le) _
  have hlim : Tendsto (fun m => A₁ + A₂ m + A₃) atTop (𝓝 (A₁ + A₃)) := by
    have hT := ((hres.div_const (ν * t ^ a)).rpow_const (Or.inr hq.le)).const_mul (C ^ P)
    rw [zero_div, Real.zero_rpow hq.ne', mul_zero] at hT
    simpa only [add_zero] using (hT.const_add A₁).add_const A₃
  have hLarge : ∀ᶠ m in atTop, cstar * r ^ (n : ℝ) ≤ A₁ + A₂ m + A₃ := by
    filter_upwards [hev] with m hm
    have hZsmall : Z ⊆ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ)) := Set.inter_subset_right
    have hv' : ∀ᵐ x ∂volume.restrict Z,
        c₁ * ((κp m).real A / r ^ d) ^ (1 / a) ≤ (v m).value x :=
      ae_mono (Measure.restrict_mono hZsmall le_rfl) (hv m)
    have hv'' : ∀ᵐ x ∂volume.restrict Z, 3 * t ≤ (v m).value x :=
      hv'.mono fun _ hx => hm.trans hx
    have hcover := zero_set_level_bound mB Z hZm (⇑w'.value) (⇑w''.value)
      (⇑(w m).value) (⇑(v m).value) t (hZrestrict.symm ▸ hw') (hZrestrict.symm ▸ hv'')
    rw [Measure.restrict_apply hZm, Set.inter_eq_left.mpr hZsub] at hcover
    have hBnd := (hzero.trans hcover).trans (add_le_add
      (add_le_add (hlevels m t ht).2 (hlevels m t ht).1)
      (load_level_bound hP ht (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg hload₀ hν.le) _))
          hload))
    change ENNReal.ofReal (cstar * r ^ n) ≤
      ENNReal.ofReal A₁ + ENNReal.ofReal (A₂ m) + ENNReal.ofReal A₃ at hBnd
    rw [← ENNReal.ofReal_add hA₁ (hA₂ m), ← ENNReal.ofReal_add (add_nonneg hA₁ (hA₂ m)) hA₃] at hBnd
    rw [Real.rpow_natCast]
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hA₁ (hA₂ m)) hA₃)).mp hBnd
  exact hscale hr hS ENNReal.toReal_nonneg hload₀ (ge_of_tendsto hlim hLarge)

end PLaplace.Paper

end
