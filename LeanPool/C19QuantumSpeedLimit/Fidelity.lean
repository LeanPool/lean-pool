/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.Earliest
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # Full Mandelstam–Tamm distinguishability and survival bounds -/

@[expose] public section

namespace C19SpeedLimit

open Complex
noncomputable section

private theorem sine_chord {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 0 < y) (hyπ : y ≤ Real.pi) : (x/y) * Real.sin y ≤ Real.sin x := by
  have hw : 0 ≤ x/y := by positivity
  have hw1 : x/y ≤ 1 := (div_le_one hy).mpr hxy
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show y ∈ Set.Icc 0 Real.pi from ⟨hy.le, hyπ⟩)
    (sub_nonneg.mpr hw1) hw (show 1 - x/y + x/y = 1 by ring)
  simpa [smul_eq_mul, div_mul_cancel₀ _ hy.ne'] using h

/-- The tangent lower support for cosine as a function of squared phase,
with its tangency at a prescribed angle in the first quadrant. -/
theorem cosine_squared_support {a : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (x : ℝ) :
    Real.cos a + (Real.sin a / (2*a)) * (a^2 - x^2) ≤ Real.cos x := by
  let slope := Real.sin a / a
  let f : ℝ → ℝ := fun y => Real.cos y + slope / 2 * y^2
  have hd (y : ℝ) : HasDerivAt f (-Real.sin y + slope * y) y := by
    convert (Real.hasDerivAt_cos y).add (((hasDerivAt_id y).pow 2).const_mul (slope/2))
      using 1
    · rfl
    · simp; ring
  have hc : Continuous f := Real.continuous_cos.add ((continuous_id.pow 2).const_mul _)
  have hdown : AntitoneOn f (Set.Icc 0 a) :=
    antitoneOn_of_deriv_nonpos (convex_Icc ..) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        have hy' := Set.mem_Ioo.mp hy
        have hh := sine_chord hy'.1.le hy'.2.le ha (by linarith [Real.pi_pos])
        unfold slope
        linarith only [hh, show Real.sin a / a * y = y/a * Real.sin a by ring])
  have hup : MonotoneOn f (Set.Ici a) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        have hay := Set.mem_Ioi.mp hy
        by_cases hyπ : y ≤ Real.pi
        · have hh := sine_chord ha.le hay.le (ha.trans hay) hyπ
          rw [div_mul_eq_mul_div, div_le_iff₀ (ha.trans hay)] at hh
          have he : Real.sin y ≤ slope*y := by
            unfold slope
            rwa [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm (Real.sin y) a]
          linarith
        · have hJ := Real.mul_le_sin ha.le haπ
          have h2 : 2 / Real.pi ≤ slope := by unfold slope; rwa [le_div_iff₀ ha]
          have h1 : 1 ≤ 2 / Real.pi * y := by
            rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
            linarith [lt_of_not_ge hyπ, Real.pi_pos]
          linarith [h1, mul_le_mul_of_nonneg_right h2 (ha.trans hay).le, Real.sin_le_one y])
  have hx : f a ≤ f |x| := by
    by_cases hh : |x| ≤ a
    · exact hdown ⟨abs_nonneg _, hh⟩ ⟨ha.le, le_rfl⟩ hh
    · exact hup (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_not_ge hh)) (le_of_not_ge hh)
  dsimp [f] at hx
  rw [Real.cos_abs, sq_abs] at hx
  have he : slope/2 = Real.sin a / (2*a) := by unfold slope; ring
  rw [he] at hx
  nlinarith only [hx]

variable {ι : Type*} [Fintype ι]

private theorem norm_phasor (x : ℝ) : ‖Complex.exp ((x : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem overlap_norm_le_one (p ω : ι → ℝ) (t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1) : ‖overlap p ω t‖ ≤ 1 := by
  unfold overlap
  calc
    _ ≤ ∑ j, ‖(p j : ℂ) * Complex.exp (((t * ω j : ℝ) : ℂ) * I)‖ := norm_sum_le _ _
    _ = 1 := by
      rw [← hn]
      exact Finset.sum_congr rfl fun j _ => by
        rw [norm_mul, norm_phasor, mul_one, Complex.norm_real]
        exact abs_of_nonneg (hp j)

/-- The full projective angle bound. It includes every partially overlapping
state as well as orthogonal states, with no regularity restriction at zero overlap. -/
theorem mandelstam_tamm_angle (p ω : ι → ℝ) (t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1) (ht : 0 ≤ t) :
    Real.arccos ‖overlap p ω t‖ ≤ t * Real.sqrt (variance p ω) := by
  let σ := Real.sqrt (variance p ω)
  let A := Real.arccos ‖overlap p ω t‖
  have hs : σ^2 = variance p ω := Real.sq_sqrt (variance_nonneg p ω hp)
  have ht0 : 0 ≤ t*σ := by unfold σ; positivity
  have hA : A ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (norm_nonneg _)
  change A ≤ t*σ
  by_contra! hh
  let a := (A+t*σ)/2
  have ha : 0 < a := by unfold a; linarith
  have haπ : a ≤ Real.pi / 2 := by unfold a; linarith
  have haA : a < A := by unfold a; linarith
  have htσ : t * σ ≤ a := by unfold a; linarith
  let c := Real.sin a / (2*a)
  have hc : 0 ≤ c := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha.le
    (by linarith [Real.pi_pos])) (by positivity)
  have hsq : t^2 * variance p ω ≤ a^2 := by
    rw [← hs, ← mul_pow]
    exact pow_le_pow_left₀ ht0 htσ 2
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    mul_le_mul_of_nonneg_left (cosine_squared_support ha haπ (t*(ω j-mean p ω))) (hp j))
  have he :
      (∑ j, p j * (Real.cos a + c * (a^2 - (t*(ω j-mean p ω))^2))) =
        Real.cos a + c * (a^2 - t^2 * variance p ω) := by
    have hq : ∑ j, p j * (t*(ω j-mean p ω))^2 = t^2 * variance p ω := by
      unfold variance
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [mul_add, mul_sub, ← mul_assoc (p _) c, mul_comm (p _) c, mul_assoc c]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, one_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hn, one_mul]
    have hq' := hq
    simp only [mul_sub] at hq'
    rw [hq']
  change (∑ j, p j * (Real.cos a + c * (a^2 - (t*(ω j-mean p ω))^2))) ≤ _ at hsum
  rw [he] at hsum
  have hcos : Real.cos a ≤ ‖overlap p ω t‖ := by
    have hR : (overlap p (fun j => ω j - mean p ω) t).re =
        ∑ j, p j * Real.cos (t*(ω j-mean p ω)) := by
      unfold overlap
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [← hR] at hsum
    have hre := Complex.re_le_norm (overlap p (fun j => ω j - mean p ω) t)
    rw [overlap_shift] at hsum
    rw [overlap_shift, norm_mul, norm_phasor, mul_one] at hre
    linarith [mul_nonneg hc (sub_nonneg.mpr hsq)]
  have hh' := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos ha.le (by linarith [Real.pi_pos])] at hh'
  exact (not_le.mpr haA) hh'

/-- Before the orthogonality time, the magnitude of the survival amplitude
is bounded below by the cosine of elapsed time times frequency spread. -/
theorem mandelstam_tamm_survival (p ω : ι → ℝ) (t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1) (ht : 0 ≤ t)
    (hb : t * Real.sqrt (variance p ω) ≤ Real.pi / 2) :
    Real.cos (t * Real.sqrt (variance p ω)) ≤ ‖overlap p ω t‖ := by
  have h := Real.strictAntiOn_cos.antitoneOn
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨by positivity, hb.trans (by linarith [Real.pi_pos])⟩
    (mandelstam_tamm_angle p ω t hp hn ht)
  rw [Real.cos_arccos (by linarith [norm_nonneg (overlap p ω t)])
    (overlap_norm_le_one p ω t hp hn)] at h
  exact h

/-- A bound on every committed step of every normalized periodic packet,
expressed directly in the lattice matter inner product. -/
theorem native_packet_angle (L : ℕ) [NeZero L] {h : ℝ}
    (hs : StableBand h) (a : PacketMode L → ℂ) (hn : ∑ k, normSq (a k) = 1) (n : ℕ) :
    Real.arccos ‖nativeOverlap L (packet L h a 0) (packet L h a n)‖ ≤
      ((n : ℝ)*h) * Real.sqrt (variance (fun k => normSq (a k))
        (fun k => frequency h (packetRates L k))) := by
  have hK (k : PacketMode L) : 0 ≤ packetRates L k := by
    change 0 ≤ modalRate L k.1
    linarith [modalRate_lower L k.1]
  let p : PacketMode L → ℝ := fun k => normSq (a k)
  let ω : PacketMode L → ℝ := fun k => frequency h (packetRates L k)
  let t : ℝ := n * h
  have he : nativeOverlap L (packet L h a 0) (packet L h a n) = overlap p ω t :=
    (packet_native_overlap L h a n).trans
      (tick_overlap_eq h (packetRates L) a n hs.1 hK (stable_packet_modes L hs))
  rw [he]
  exact mandelstam_tamm_angle p ω t (fun _ => normSq_nonneg _) hn
    (mul_nonneg (Nat.cast_nonneg n) hs.1.le)

end

end C19SpeedLimit
