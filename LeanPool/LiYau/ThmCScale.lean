/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ThmCGeneral

/-!
# Theorems C and D: scale-free constants for (iii), (PHI)+(PE), D(b); scale-invariant forms

With the scale-uniform literature field `local_PHI`, the constants of the implications
(i) ⇒ (iii) ⇒ (PHI)+(PE) ⇒ D(b) ⇒ (i) do not depend on `R₀`:

* `i_to_iii_unif`, `iii_to_i_unif`: (i) ⇔ (iii) at every scale, constants depending only on
  `(A, δ)`, respectively `(c, C_w)`;
* `theoremC_iii_scale_invariant`: `LY(A, 0, δ)` ⇔ global volume doubling and the weak
  Bakry–Émery estimate `√Γ(P_tg) ≤ C_w ‖g‖_∞/√t` for all `t > 0`;
* `localChar_a_scale_invariant`: `LY(A, 0, δ)` ⇔ (PHI) and (PE) at all radii;
* `localChar_b_scale_invariant`: `LY(A, 0, δ)` ⇔ D(b) at all scales with the same constants.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)

omit [BorelSpace X] in
/-- **Theorem C, (i) ⇒ (iii)**, constants depending only on `A`, `δ`. -/
theorem i_to_iii_unif {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c Cw : ℝ, 1 ≤ c ∧ 0 ≤ Cw ∧ ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      (∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
        (∀ y, |g y| ≤ M) → HasCompactSupport g →
        ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
          Cw / Real.sqrt t * M) := by
  set θ := thetaA A with hθ
  obtain ⟨hθ0, hθ4, hθA⟩ := thetaA_spec hA
  refine ⟨max 1 (vg A δ θ 2 (2 * Real.sqrt A)), Real.sqrt (2 * A), le_max_left _ _,
    Real.sqrt_nonneg _, fun R0 hR0 hLY => ⟨fun x r hr hrR => ?_,
      fun t ht htR g hgm M hM hgc => G.toTKernel.i_to_wBE hA hδ hR0 hLY ht htR hgm hM hgc⟩⟩
  exact (G.toTKernel.i_to_VD hA hδ hθ0 hθA hR0 hLY x hr hrR).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

/-- **Theorem C, (iii) ⇒ (i)**, constants depending only on `c`, `C_w`. -/
theorem iii_to_i_unif {c Cw : ℝ} (hc : 1 ≤ c) (hCw : 0 ≤ Cw) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
      (∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
        (∀ y, |g y| ≤ M) → HasCompactSupport g →
        ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
          Cw / Real.sqrt t * M) →
      G.LY A (A / R0 ^ 2) δ := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI c (G.CPoinc c Cw) hc
  set κ := min c' 1 with hκ
  have hκ0 : 0 < κ := lt_min hc' one_pos
  set CP := G.CPE c Cw with hCP
  have hCP0 : 0 ≤ CP := G.CPE_nonneg hCw
  set δ := max 1 (9 * (8 * CP * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  set K := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK
  have hθ := theta0_nonneg (b := 3) hCPH
  have hK0 : 0 ≤ K := by positivity
  have hδ1 : 1 ≤ δ := le_max_left _ _
  refine ⟨max (δ * K * 4) (δ * K / κ ^ 2), δ,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), by linarith,
    fun R0 hR0 hD hwBE => ?_⟩
  have hP := G.poincR0_iii hgeo hc hD hCw hwBE hR0
  have hPHI1 := hPHI R0 hR0 hD hP
  have hPE := G.PE_iii hgeo hc hD hCw hwBE hR0 (by positivity) hCPH hPHI1
  have hr0 : κ * R0 = min (c' * R0) R0 := by
    rw [hκ, min_mul_of_nonneg _ _ hR0.le, one_mul]
  have hLY := G.PHI_PE_LY (mul_pos hκ0 hR0)
    (fun s z r hr hrr => hPHI1 s z r hr (hrr.trans (hr0 ▸ min_le_left _ _)))
    (fun z r hr hrr => hPE z r hr (hrr.trans (hr0 ▸ min_le_right _ _))) hCPH hCP0
  refine G.LY_mono hLY (le_max_left _ _) ?_
  change δ * K * (1 / (κ * R0) ^ 2) ≤ max (δ * K * 4) (δ * K / κ ^ 2) / R0 ^ 2
  have e : δ * K * (1 / (κ * R0) ^ 2) = δ * K / κ ^ 2 / R0 ^ 2 := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Theorem C, (i) ⇔ (iii), scale-invariant form**: `LY(A, 0, δ)` iff volume doubling at all
radii and the weak Bakry–Émery estimate at all times. -/
theorem theoremC_iii_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c Cw : ℝ, 1 ≤ c ∧ 0 ≤ Cw ∧
      (∀ (x : X) (r : ℝ), 0 < r → G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      (∀ t : ℝ, 0 < t → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
        (∀ y, |g y| ≤ M) → HasCompactSupport g →
        ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
          Cw / Real.sqrt t * M)) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, Cw, hc, hCw, h⟩ := G.i_to_iii_unif hA hδ
    have hLYR : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ := fun R0 hR0 =>
      G.LY_mono hLY le_rfl (by positivity)
    refine ⟨c, Cw, hc, hCw, fun x r hr => (h r hr (hLYR r hr)).1 x r hr le_rfl,
      fun t ht => ?_⟩
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    exact (h _ hs (hLYR _ hs)).2 t ht (Real.sq_sqrt ht.le).ge
  · rintro ⟨c, Cw, hc, hCw, hD, hwBE⟩
    obtain ⟨A, δ, hA, hδ, h⟩ := G.iii_to_i_unif hc hCw
    exact ⟨A, δ, hA, hδ, G.LY_of_forall_scales' hA.le fun R0 hR0 =>
      h R0 hR0 (fun x r hr _ => hD x r hr) (fun t ht _ => hwBE t ht)⟩

/-- **Theorem `local-characterizations`(a), scale-invariant form**: `LY(A, 0, δ)` iff (PHI)
and (PE) hold at all radii with the same constants. -/
theorem localChar_a_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ CPH CPE : ℝ, 1 ≤ CPH ∧ 1 ≤ CPE ∧ ∀ r0 : ℝ, 0 < r0 →
      G.S.PHI r0 CPH ∧ G.S.PE r0 CPE) := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, Cw, hc, hCw, h⟩ := G.i_to_iii_unif hA hδ
    obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI c (G.CPoinc c Cw) hc
    have hIII : ∀ R0 : ℝ, 0 < R0 → _ := fun R0 hR0 => h R0 hR0 (G.LY_mono hLY le_rfl
      (by positivity))
    have hPHIR : ∀ R0 : ℝ, 0 < R0 → G.S.PHI (c' * R0) CPH := fun R0 hR0 =>
      let ⟨hD, hwBE⟩ := hIII R0 hR0
      hPHI R0 hR0 hD (G.poincR0_iii hgeo hc hD hCw hwBE hR0)
    refine ⟨CPH, max (G.CPE c Cw) 1, hCPH, le_max_right _ _, fun r0 hr0 => ⟨?_, ?_⟩⟩
    · have := hPHIR (r0 / c') (by positivity)
      rwa [mul_div_cancel₀ _ hc'.ne'] at this
    · obtain ⟨hD, hwBE⟩ := hIII r0 hr0
      exact G.S.PE_const_mono (G.PE_iii hgeo hc hD hCw hwBE hr0 (by positivity) hCPH (hPHIR r0 hr0))
        (le_max_left _ _)
  · rintro ⟨CPH, CPE, hCPH, hCPE', h⟩
    have hCPE : 0 ≤ CPE := zero_le_one.trans hCPE'
    have hθ := theta0_nonneg (b := 3) hCPH
    set δ0 := max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ0
    set K0 := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK0
    have hK0p : 0 < K0 := by rw [hK0]; positivity
    have hδ01 : 1 ≤ δ0 := le_max_left _ _
    have hδK : 0 < δ0 * K0 := mul_pos (by linarith) hK0p
    refine ⟨max (δ0 * K0 * 4) (δ0 * K0), δ0,
      lt_of_lt_of_le (by linarith) (le_max_left _ _), by linarith,
      G.LY_of_forall_scales_max (by linarith) hδK.le fun R hR => ?_⟩
    have := G.PHI_PE_LY hR (h R hR).1 (h R hR).2 hCPH hCPE
    rw [mul_one_div] at this
    exact this

/-- **Theorem `local-characterizations`(b), scale-invariant form**: `LY(A, 0, δ)` iff D(b) holds
at all scales with the same constants. -/
theorem localChar_b_scale_invariant :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ b CH CG η : ℝ, 1 ≤ b ∧ 1 ≤ CH ∧ 0 < CG ∧ 0 < η ∧ η < 1 ∧
      ∀ R0 : ℝ, 0 < R0 → G.S.CondHG R0 b CH CG η) := by
  constructor
  · intro h
    obtain ⟨CPH, CPE, hCPH, -, hPP⟩ := G.localChar_a_scale_invariant.1 h
    have := theta0_nonneg (b := 3) hCPH
    have hCPE1 : (1 : ℝ) ≤ max CPE 1 := le_max_right _ _
    exact ⟨3, CPH, 8 * max CPE 1 * CPH * (1 + theta0 3 CPH), 1 / 8, by norm_num, hCPH,
      by positivity, by norm_num, by norm_num, fun R0 hR0 =>
        G.S.HG_of_PHI_PE (hPP R0 hR0).1 (G.S.PE_const_mono (hPP R0 hR0).2 (le_max_left CPE 1))
          hCPH (zero_le_one.trans hCPE1)⟩
  · rintro ⟨b, CH, CG, η, hb, hCH, hCG', hη, -, h⟩
    have hCG := hCG'.le
    have hθ := theta0_nonneg (b := b) hCH
    set δ0 := max 1 (9 * CG ^ 2) with hδ0
    set K0 := 4 * theta0 b CH + 16 * b ^ 2 with hK0
    have hK0p : 0 < K0 := by rw [hK0]; positivity
    have hδ01 : 1 ≤ δ0 := le_max_left _ _
    have hδK : 0 < δ0 * K0 := mul_pos (by linarith) hK0p
    refine ⟨max (δ0 * K0 * 4) (δ0 * K0), δ0,
      lt_of_lt_of_le (by linarith) (le_max_left _ _), by linarith,
      G.LY_of_forall_scales_max (by linarith) hδK.le fun R hR => ?_⟩
    have := G.HG_LY hR (h R hR) hb hCH hCG hη
    rw [mul_one_div] at this
    exact this

end LinkKernel

end LiYau
