/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.IIToI

/-!
# Theorems C and D (`local-characterizations`): the remaining equivalences

* `i_to_PHI_PE`: (i) ⇒ (PHI) + (PE) up to a radius `r₀ ∈ (0, R₀]`;
* `PHI_PE_to_i`: (PHI) + (PE) up to `r₀ > 0` ⇒ `LY(A, Λ, δ)` (Proposition `hub-LY`(b));
* `localChar_i_iff_a`: **Theorem `local-characterizations`(a)**, (i) ⇔ (PHI) + (PE);
* `CondHG_rescale`: D(b) at a scale `r₀ ≤ R₀` gives D(b) at the scale `R₀` (with `b R₀/r₀`);
* `localChar_i_iff_b`: **Theorem `local-characterizations`(b)**, (i) ⇔ D(b).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace SolClass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (S : SolClass X)

/-- D(b) at the scale `r₀ ≤ R₀` gives D(b) at the scale `R₀` with `b' = b R₀/r₀`. -/
lemma CondHG_rescale {r0 R0 b CH CG η : ℝ} (hr0 : 0 < r0) (hrR : r0 ≤ R0) (hb : 1 ≤ b)
    (h : S.CondHG r0 b CH CG η) : S.CondHG R0 (b * (R0 / r0)) CH CG (η) := by
  intro s z t ht hbt v vt hv hv0
  have hR0 : 0 < R0 := hr0.trans_le hrR
  have hq : 1 ≤ R0 / r0 := by rw [le_div_iff₀ hr0]; linarith
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have h1 : b * Real.sqrt t ≤ r0 := by
    have e : b * Real.sqrt t = b * (R0 / r0) * Real.sqrt t * (r0 / R0) := by field_simp
    rw [e]
    calc b * (R0 / r0) * Real.sqrt t * (r0 / R0) ≤ R0 * (r0 / R0) :=
          mul_le_mul_of_nonneg_right hbt (by positivity)
      _ = r0 := by field_simp
  have hsub : cyl s z (b * Real.sqrt t) ⊆ cyl s z (b * (R0 / r0) * Real.sqrt t) :=
    cyl_mono (by positivity) (by
      have : b * Real.sqrt t * 1 ≤ b * Real.sqrt t * (R0 / r0) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      linarith)
  exact h s z t ht h1 v vt (S.sol_mono hv hsub) (fun q hq => hv0 q (hsub hq))

end SolClass

namespace HeatKernelSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (G : HeatKernelSpace X)

/-- `LY(A, A/R₀², δ)` for every `R₀ > 0` gives `LY(A, 0, δ)`. -/
theorem LY_of_forall_scales' {A δ : ℝ} (hA : 0 ≤ A)
    (h : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ) : G.LY A 0 δ := by
  intro t ht x
  refine ⟨(h 1 one_pos t ht x).1, ?_⟩
  have hall : ∀ᵐ y ∂G.μ, ∀ n : ℕ, G.Γ (G.logp x t) y ≤
      δ * G.logp' x t y + A / ((n : ℝ) + 1) ^ 2 + A / t :=
    ae_all_iff.2 fun n => (h ((n : ℝ) + 1) (by positivity) t ht x).2
  filter_upwards [hall] with y hy
  rw [add_zero]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (A / ε)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have h1 : A / ((n : ℝ) + 1) ^ 2 ≤ ε := by
    calc A / ((n : ℝ) + 1) ^ 2 ≤ A / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left hA (by positivity) (by nlinarith)
      _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε] at hn; nlinarith
  linarith [hy n]

/-- `LY(a, b/R², δ)` for every `R > 0` gives `LY(max a b, 0, δ)`. -/
theorem LY_of_forall_scales_max {a b δ : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (h : ∀ R : ℝ, 0 < R → G.LY a (b / R ^ 2) δ) : G.LY (max a b) 0 δ :=
  G.LY_of_forall_scales' (le_max_of_le_left ha) fun R hR =>
    G.LY_mono (h R hR) (le_max_left _ _)
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end HeatKernelSpace

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : LinkKernel X)

omit [GeodesicSpace X] in
/-- (PHI) + (PE) up to `r₀` give `LY(δK·4, δK/r₀², δ)` with
`δ = max(1, 9(8 C_PE C_PH (1 + θ₀))²)`, `K = 4θ₀ + 144`. -/
theorem PHI_PE_LY {r0 CPH CPE : ℝ} (hr0 : 0 < r0) (hPHI : G.S.PHI r0 CPH)
    (hPE : G.S.PE r0 CPE) (hCPH : 1 ≤ CPH) (hCPE : 0 ≤ CPE) :
    G.LY (max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) *
        (4 * theta0 3 CPH + 16 * 3 ^ 2) * 4)
      (max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) *
        (4 * theta0 3 CPH + 16 * 3 ^ 2) * (1 / r0 ^ 2))
      (max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2)) := by
  set δ := max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  set K := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK
  refine fun t ht x => ⟨G.logp_Floc t ht x, ?_⟩
  have h := G.S.hub_kernel hr0 hPHI hPE hCPH hCPE (p := G.p) (p' := G.p') (x := x)
    (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
  rw [G.S_μ, G.S_Γ] at h
  filter_upwards [h] with y hy
  change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
    δ * K * (1 / r0 ^ 2) + δ * K * 4 / t
  have e : δ * K * (4 / t + 1 / r0 ^ 2) = δ * K * (1 / r0 ^ 2) + δ * K * 4 / t := by ring
  linarith

omit [GeodesicSpace X] in
/-- D(b) at the scale `R₀` gives `LY(δK·4, δK/R₀², δ)` with `δ = max(1, 9C_Γ²)`,
`K = 4θ₀(b, C_H) + 16b²`. -/
theorem HG_LY {R0 b CH CG η : ℝ} (hR0 : 0 < R0) (hVI : G.S.CondHG R0 b CH CG η)
    (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η) :
    G.LY (max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2) * 4)
      (max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2) * (1 / R0 ^ 2))
      (max 1 (9 * CG ^ 2)) := by
  set δ := max 1 (9 * CG ^ 2) with hδ
  set K := 4 * theta0 b CH + 16 * b ^ 2 with hK
  refine fun t ht x => ⟨G.logp_Floc t ht x, ?_⟩
  have h := G.S.HG_kernel hR0 hVI hb hCH hCG hη (p := G.p) (p' := G.p') (x := x)
    (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
  rw [G.S_μ, G.S_Γ] at h
  filter_upwards [h] with y hy
  change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
    δ * K * (1 / R0 ^ 2) + δ * K * 4 / t
  have e : δ * K * (4 / t + 1 / R0 ^ 2) = δ * K * (1 / R0 ^ 2) + δ * K * 4 / t := by ring
  linarith


omit [GeodesicSpace X] in
/-- (PHI) + (PE) up to `r₀ > 0` give the kernel Li–Yau inequality. -/
theorem PHI_PE_to_i {r0 CPH CPE : ℝ} (hr0 : 0 < r0) (hPHI : G.S.PHI r0 CPH)
    (hPE : G.S.PE r0 CPE) (hCPH : 1 ≤ CPH) (hCPE : 0 ≤ CPE) :
    ∃ A Λ δ : ℝ, 0 ≤ A ∧ 0 ≤ Λ ∧ 1 ≤ δ ∧ G.LY A Λ δ := by
  have hθ := theta0_nonneg (b := 3) hCPH
  refine ⟨_, _, _, ?_, ?_, ?_, G.PHI_PE_LY hr0 hPHI hPE hCPH hCPE⟩
  · positivity
  · positivity
  · exact le_max_left _ _

omit [GeodesicSpace X] in
/-- D(b) at a scale `R₀ > 0` gives the kernel Li–Yau inequality. -/
theorem HG_to_LY {R0 b CH CG η : ℝ} (hR0 : 0 < R0) (hVI : G.S.CondHG R0 b CH CG η)
    (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η) :
    ∃ A Λ δ : ℝ, 0 ≤ A ∧ 0 ≤ Λ ∧ 1 ≤ δ ∧ G.LY A Λ δ := by
  have hθ := theta0_nonneg (b := b) hCH
  refine ⟨_, _, _, ?_, ?_, ?_, G.HG_LY hR0 hVI hb hCH hCG hη⟩
  · positivity
  · positivity
  · exact le_max_left _ _

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- From `LY(A, Λ, δ)` to the form `LY(A', A'/R₀², δ)` of (i). -/
lemma LY_to_i {R0 : ℝ} (hR0 : 0 < R0) {A Λ δ : ℝ} (_hA : 0 ≤ A) (_hΛ : 0 ≤ Λ) (hδ : 1 ≤ δ)
    (hLY : G.LY A Λ δ) : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ := by
  set A' := max 1 (max A (Λ * R0 ^ 2)) with hA'
  refine ⟨A', δ, lt_of_lt_of_le one_pos (le_max_left _ _), by linarith, ?_⟩
  refine G.LY_mono hLY ((le_max_left _ _).trans (le_max_right _ _)) ?_
  rw [le_div_iff₀ (by positivity)]
  exact (le_max_right _ _).trans (le_max_right _ _)

variable [BorelSpace X]

/-- (i) ⇒ (PHI) + (PE) up to a radius `r₀ ∈ (0, R₀]`. -/
theorem i_to_PHI_PE {R0 : ℝ} (hR0 : 0 < R0)
    (h : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) :
    ∃ r0 CPH CPE : ℝ, 0 < r0 ∧ r0 ≤ R0 ∧ 1 ≤ CPH ∧ 0 ≤ CPE ∧
      G.S.PHI r0 CPH ∧ G.S.PE r0 CPE := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  obtain ⟨c, Cw, hc, hCw, hD, hwBE⟩ := (G.theoremC_i_iff_iii hR0).1 h
  have hP := G.poincR0_iii hgeo hc hD hCw hwBE hR0
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI_at R0 c _ hR0 hc hD hP
  have hPE := G.PE_iii hgeo hc hD hCw hwBE hR0 (by positivity) hCPH hPHI
  refine ⟨min (c' * R0) R0, CPH, G.CPE c Cw, lt_min (by positivity) hR0, min_le_right _ _,
    hCPH, G.CPE_nonneg hCw, fun s z r hr hrr => hPHI s z r hr (hrr.trans (min_le_left _ _)),
    fun z r hr hrr => hPE z r hr (hrr.trans (min_le_right _ _))⟩

/-- **Theorem `local-characterizations`(a)**: (i) ⇔ (PHI) + (PE) up to some radius
`r₀ ∈ (0, R₀]`, with `C_PH, C_PE ≥ 1` as in Definition `hub`. -/
theorem localChar_i_iff_a {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ r0 CPH CPE : ℝ, 0 < r0 ∧ r0 ≤ R0 ∧ 1 ≤ CPH ∧ 1 ≤ CPE ∧
      G.S.PHI r0 CPH ∧ G.S.PE r0 CPE) := by
  constructor
  · intro h
    obtain ⟨r0, CPH, CPE, hr0, hrR, hCPH, -, hPHI, hPE⟩ := G.i_to_PHI_PE hR0 h
    exact ⟨r0, CPH, max CPE 1, hr0, hrR, hCPH, le_max_right _ _, hPHI,
      G.S.PE_const_mono hPE (le_max_left _ _)⟩
  rintro ⟨r0, CPH, CPE, hr0, -, hCPH, hCPE, hPHI, hPE⟩
  obtain ⟨A, Λ, δ, hA, hΛ, hδ, hLY⟩ := G.PHI_PE_to_i hr0 hPHI hPE hCPH (zero_le_one.trans hCPE)
  exact G.LY_to_i hR0 hA hΛ hδ hLY

/-- **Theorem `local-characterizations`(b)**, (i) ⇔ D(b), at the scale `R₀`, with the paper's ranges
`b, C_H ≥ 1`, `C_Γ > 0`, `0 < η < 1`. -/
theorem localChar_i_iff_b {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ b CH CG η : ℝ, 1 ≤ b ∧ 1 ≤ CH ∧ 0 < CG ∧ 0 < η ∧ η < 1 ∧
      G.S.CondHG R0 b CH CG η) := by
  constructor
  · intro h
    obtain ⟨r0, CPH, CPE, hr0, hrR, hCPH, -, hPHI, hPE⟩ := G.i_to_PHI_PE hR0 h
    have hPE1 := G.S.PE_const_mono hPE (le_max_left CPE 1)
    have hCPE1 : (1 : ℝ) ≤ max CPE 1 := le_max_right _ _
    have hVI := G.S.HG_of_PHI_PE hPHI hPE1 hCPH (zero_le_one.trans hCPE1)
    refine ⟨3 * (R0 / r0), CPH, 8 * max CPE 1 * CPH * (1 + theta0 3 CPH), 1 / 8, ?_, hCPH, ?_,
      by norm_num, by norm_num, G.S.CondHG_rescale hr0 hrR (by norm_num) hVI⟩
    · have : 1 ≤ R0 / r0 := by rw [le_div_iff₀ hr0]; linarith
      linarith
    · have := theta0_nonneg (b := 3) hCPH; positivity
  · rintro ⟨b, CH, CG, η, hb, hCH, hCG, hη, -, hVI⟩
    obtain ⟨A, Λ, δ, hA, hΛ, hδ, hLY⟩ := G.HG_to_LY hR0 hVI hb hCH hCG.le hη
    exact G.LY_to_i hR0 hA hΛ hδ hLY

end LinkKernel

end LiYau
