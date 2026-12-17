/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantCutoffRemoval
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Cubic Quadrant Padic Profile -/

@[expose] public section

namespace U1.N5

open Filter
open scoped Topology PadicInt
noncomputable section

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

/-- Native fixed-cutoff value on the first s digits of a 2-adic radius. -/
def quadrantPadicCutoff (s : ℕ) (a : ℤ_[2]) : ℝ :=
  quadrantDigitLimit s (PadicInt.toZModPow s a) u hu hs δ

theorem quadrantPadicCutoff_natCast (s R : ℕ) :
    quadrantPadicCutoff u hu hs δ s (R : ℤ_[2]) =
      quadrantCutoffLimit (2 ^ s) R (2 * R) u hu hs δ :=
  by
  unfold quadrantPadicCutoff
  rw [map_natCast]
  change
    (⨆ n, quadrantDigitDecision s (R : ZMod (2 ^ s)) u hu hs δ n) =
      quadrantCutoffLimit (2 ^ s) R (2 * R) u hu hs δ
  rw [quadrantDigitDecision_natCast]
  rfl

/-- A representative of the finer disk is an exact representative of the
coarser disk as well. This identifies both cutoffs with the same ordinary digits. -/
private theorem toZModPow_val_agrees {s t : ℕ} (hst : s ≤ t) (a : ℤ_[2]) :
    ((PadicInt.toZModPow t a).val : ZMod (2 ^ s)) = PadicInt.toZModPow s a :=
  by
  rw [← ZMod.cast_natCast (pow_dvd_pow 2 hst), ZMod.natCast_zmod_val]
  exact PadicInt.cast_toZModPow s t hst a

theorem quadrantPadicCutoffs_polynomial (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ s t,
          s ≤ t →
            ∀ a : ℤ_[2],
              |quadrantPadicCutoff u hu hs δ t a - quadrantPadicCutoff u hu hs δ s a| ≤
                C / ((2 : ℝ) ^ s) ^ (k + 1) :=
  by
  obtain ⟨C, hC, h⟩ := quadrantCutoffLimit_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨C, hC, ?_⟩
  intro s t hst a
  let R := (PadicInt.toZModPow t a).val
  have hcoarse :
    quadrantPadicCutoff u hu hs δ s (R : ℤ_[2]) = quadrantPadicCutoff u hu hs δ s a :=
    by
    unfold quadrantPadicCutoff
    rw [map_natCast, toZModPow_val_agrees hst a]
  have hfine :
    quadrantPadicCutoff u hu hs δ t (R : ℤ_[2]) = quadrantPadicCutoff u hu hs δ t a :=
    by
    unfold quadrantPadicCutoff
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [← hcoarse, ← hfine, quadrantPadicCutoff_natCast, quadrantPadicCutoff_natCast]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    h (2 ^ s) (2 ^ t) R (2 * R) (by positivity) (Nat.pow_le_pow_right (by decide) hst)

theorem tendsto_quadrantDyadicError (C : ℝ) (k : ℕ) :
    Tendsto (fun s : ℕ => C / ((2 : ℝ) ^ s) ^ (k + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by omega : k + 1 ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)))

private theorem quadrantPadicCutoff_cauchy (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (a : ℤ_[2]) :
    CauchySeq (fun s => quadrantPadicCutoff u hu hs δ s a) :=
  by
  obtain ⟨C, _, h⟩ := quadrantPadicCutoffs_polynomial u hu hs δ hδ₀ hδ₁ 0
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_quadrantDyadicError C 0).eventually (gt_mem_nhds hε))
  refine ⟨N, ?_⟩
  intro s hsN t htN
  rw [Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm]
    exact (h s t hst a).trans_lt (hN s hsN)
  · exact (h t s hts a).trans_lt (hN t htN)

/-- The real limit of the actual finite-law cutoff values. -/
def quadrantPadicDecision (a : ℤ_[2]) : ℝ :=
  limUnder atTop (fun s => quadrantPadicCutoff u hu hs δ s a)

theorem quadrantPadicCutoff_tendsto (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (a : ℤ_[2]) :
    Tendsto (fun s => quadrantPadicCutoff u hu hs δ s a) atTop
      (𝓝 (quadrantPadicDecision u hu hs δ a)) :=
  tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete (quadrantPadicCutoff_cauchy u hu hs δ hδ₀ hδ₁ a))

theorem quadrantPadicDecision_mem_Icc (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (a : ℤ_[2]) :
    quadrantPadicDecision u hu hs δ a ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (quadrantPadicCutoff_tendsto u hu hs δ hδ₀ hδ₁ a)
    (Eventually.of_forall fun s =>
      quadrantDigitLimit_mem_Icc s (PadicInt.toZModPow s a) u hu hs δ hδ₀.le hδ₁)

theorem quadrantPadicDecision_cutoff_error (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (s : ℕ) (a : ℤ_[2]),
          |quadrantPadicDecision u hu hs δ a - quadrantPadicCutoff u hu hs δ s a| ≤
            C / ((2 : ℝ) ^ s) ^ (k + 1) :=
  by
  obtain ⟨C, hC, h⟩ := quadrantPadicCutoffs_polynomial u hu hs δ hδ₀ hδ₁ k
  refine ⟨C, hC, ?_⟩
  intro s a
  have ht :=
    (quadrantPadicCutoff_tendsto u hu hs δ hδ₀ hδ₁ a).sub
      (tendsto_const_nhds (x := quadrantPadicCutoff u hu hs δ s a))
  exact le_of_tendsto ht.abs ((eventually_ge_atTop s).mono fun t hst => h s t hst a)

/-- Cylinder oscillation is smaller than any fixed inverse power of its
dyadic cutoff. -/
theorem quadrantPadicDecision_oscillation (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (a b : ℤ_[2]),
      PadicInt.toZModPow s a = PadicInt.toZModPow s b →
      |quadrantPadicDecision u hu hs δ a - quadrantPadicDecision u hu hs δ b| ≤
        C / ((2 : ℝ)^s)^(k+1) := by
  obtain ⟨C,hC,h⟩ := quadrantPadicDecision_cutoff_error u hu hs δ hδ₀ hδ₁ k
  refine ⟨2*C, by positivity, ?_⟩
  intro s a b hab
  let A := quadrantPadicDecision u hu hs δ a
  let B := quadrantPadicDecision u hu hs δ b
  let D := quadrantPadicCutoff u hu hs δ s a
  have hD : quadrantPadicCutoff u hu hs δ s b = D :=
    congrArg (fun z => quadrantDigitLimit s z u hu hs δ) hab.symm
  have ha : |A-D| ≤ C / ((2 : ℝ)^s)^(k+1) := h s a
  have hb := h s b
  rw [hD, abs_sub_comm] at hb
  change |A-B| ≤ _
  calc
    |A-B| = |(A-D)+(D-B)| := by ring_nf
    _ ≤ |A-D|+|D-B| := abs_add_le _ _
    _ ≤ _ := by rw [mul_div_assoc, two_mul]; exact add_le_add ha hb

/-- Every fixed digit projection is constant in a metric neighborhood. -/
theorem toZModPow_eq_of_dist_le (s : ℕ) (a b : ℤ_[2]) (h : dist a b ≤ (2 : ℝ) ^ (-(s : ℤ))) :
    PadicInt.toZModPow s a = PadicInt.toZModPow s b :=
  by
  have hd := PadicInt.norm_le_pow_iff_mem_span_pow (a - b) s
  have hm := hd.mp (by simpa only [dist_eq_norm, Nat.cast_ofNat] using h)
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hm

theorem quadrantPadicCutoff_continuous (s : ℕ) :
    Continuous (quadrantPadicCutoff u hu hs δ s) :=
  by
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨(2 : ℝ) ^ (-(s : ℤ)), by positivity, ?_⟩
  intro b hb
  have h := toZModPow_eq_of_dist_le s b a hb.le
  have he := congrArg (fun z => quadrantDigitLimit s z u hu hs δ) h
  change
    dist (quadrantDigitLimit s (PadicInt.toZModPow s b) u hu hs δ)
        (quadrantDigitLimit s (PadicInt.toZModPow s a) u hu hs δ) <
      ε
  simpa only [he, dist_self] using hε

theorem quadrantPadicCutoff_tendstoUniformly (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TendstoUniformly (quadrantPadicCutoff u hu hs δ) (quadrantPadicDecision u hu hs δ)
      atTop :=
  by
  obtain ⟨C, _, h⟩ := quadrantPadicDecision_cutoff_error u hu hs δ hδ₀ hδ₁ 0
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_quadrantDyadicError C 0).eventually (gt_mem_nhds hε)] with s hsε a
  rw [Real.dist_eq]
  exact (h s a).trans_lt hsε

theorem quadrantPadicDecision_continuous (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Continuous (quadrantPadicDecision u hu hs δ) :=
  (quadrantPadicCutoff_tendstoUniformly u hu hs δ hδ₀ hδ₁).continuous
    (Frequently.of_forall (quadrantPadicCutoff_continuous u hu hs δ))

end
end U1.N5
