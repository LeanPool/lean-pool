/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.IIToI
public import LeanPool.LiYau.TheoremCFinal

/-!
# Theorem C, (i) ⇔ (ii), with constants independent of the scale; the scale-invariant case

The literature fields `local_PHI` and `local_ndl` give constants depending only on the doubling
and Poincaré constants ([HSC01, Theorem 2.7], [Sturm96, Theorem 3.5]). The proofs of
(i) ⇒ (ii) and (ii) ⇒ (i) then give constants depending only on `(A, δ)`, respectively
`(c, C_P, C)`, and not on `R₀`:

* `i_to_ii_unif`: `LY(A, A/R₀², δ)` ⇒ (ii) at the scale `R₀`, with `c`, `C_P`, `C` depending
  only on `A`, `δ`;
* `ii_to_i_unif`: on an unbounded space, (ii) at the scale `R₀` ⇒ `LY(A, A/R₀², δ)` with `A`, `δ`
  depending only on `c`, `C_P`, `C` (unboundedness replaces Step 6 of Proposition
  `local-poisson`, the case of large radii on a compact space);
* `LY_of_forall_scales`: `LY(A, A/R₀², δ)` for all `R₀` gives `LY(A, 0, δ)`;
* `theoremC_scale_invariant`: on an unbounded space, the scale-invariant Li–Yau inequality
  `LY(A, 0, δ)` holds iff (ii) holds at every scale with the same constants.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace IIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  {scope : PoissonScope} (G : IIKernel X scope)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X]
  [GeodesicSpace X] [BorelSpace X] in
/-- `LY(A, A/R₀², δ)` for every `R₀ > 0` gives `LY(A, 0, δ)`. -/
theorem LY_of_forall_scales {A δ : ℝ} (hA : 0 ≤ A)
    (h : ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ) : G.LY A 0 δ := by
  exact G.toHeatKernelSpace.LY_of_forall_scales' hA h

/-- **Theorem C, (i) ⇒ (ii)**, with constants depending only on `A` and `δ`. -/
theorem i_to_ii_unif {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c CP C : ℝ, 1 ≤ c ∧ 0 ≤ C ∧ ∀ R0 : ℝ, 0 < R0 → G.LY A (A / R0 ^ 2) δ →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      PoincR0 G.μ G.Γ G.Floc R0 CP ∧ G.CY R0 C := by
  have hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0 :=
    fun y x t ht => geo_step y x t ht
  set θ := thetaA A with hθ
  obtain ⟨hθ0, hθ4, hθA⟩ := thetaA_spec hA
  set c := max 1 (vg A δ θ 2 (2 * Real.sqrt A)) with hcdef
  have hc : 1 ≤ c := le_max_left _ _
  set Cw := Real.sqrt (2 * A) with hCwdef
  have hCw : 0 ≤ Cw := Real.sqrt_nonneg _
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI c (G.CPoinc c Cw) hc
  refine ⟨c, G.CPoinc c Cw, G.CCY c Cw CPH 1 c', hc, ?_, fun R0 hR0 hLY => ?_⟩
  · have he := G.toLinkKernel.eta2_pos (c := c) hCw
    have := G.cutC_nonneg c Cw
    unfold CYKernel.CCY; positivity
  have hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r) := fun x r hr hrR =>
    (G.toTKernel.i_to_VD hA hδ hθ0 hθA hR0 hLY x hr hrR).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
  have hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M := fun t ht htR g hgm M hM hgc =>
    G.toTKernel.i_to_wBE hA hδ hR0 hLY ht htR hgm hM hgc
  have hP := G.toLinkKernel.poincR0_iii hgeo hc hD hCw hwBE hR0
  have hCY := G.toCYKernel.cheng_yau hgeo hc hD hCw hwBE hR0 (by positivity : 0 < c' * R0)
    hCPH (hPHI R0 hR0 hD hP)
  have e : G.CCY c Cw CPH R0 (c' * R0) = G.CCY c Cw CPH 1 c' := by
    unfold CYKernel.CCY
    rw [show R0 / (c' * R0) = 1 / c' by field_simp]
  refine ⟨hD, hP, ?_⟩
  rw [← e]; exact hCY

/-- **Theorem C, (ii) ⇒ (i)** on an unbounded space, with constants depending only on `c`,
`C_P`, `C`. -/
theorem ii_to_i_unif (hunb : ∀ (x : X) (ρ : ℝ), ∃ y, ρ ≤ dist x y) {c CP C : ℝ}
    (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) →
      PoincR0 G.μ G.Γ G.Floc R0 CP → G.CY R0 C → G.LY A (A / R0 ^ 2) δ := by
  obtain ⟨cn, hcn, hndl⟩ := G.local_ndl c CP hc
  obtain ⟨c', CPH, hc', hCPH, hPHI⟩ := G.local_PHI c CP hc
  set κ := min (min cn (1 / 2)) c' with hκ
  have hκ0 : 0 < κ := lt_min (lt_min hcn (by norm_num)) hc'
  set CPE := 4 * C + 24 * C * (c ^ 3 / cn) + 18 * (c ^ 3 / cn) with hCPE
  have hCPE0 : 0 ≤ CPE := by positivity
  set δ := max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  set K := 4 * theta0 3 CPH + 16 * 3 ^ 2 with hK
  have hθ := theta0_nonneg (b := 3) hCPH
  have hδ1 : 1 ≤ δ := le_max_left _ _
  have hK0 : 0 < K := by positivity
  set A := max (δ * K * 4) (δ * K / κ ^ 2) with hAdef
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨A, δ, hA, by linarith, fun R0 hR0 hD hP hCY => ?_⟩
  have hcont := G.harm_cont R0 c CP hR0 hc hD hP
  set rr := min (cn * R0) (1 / 2 * R0) with hrr
  have hrr0 : 0 < rr := lt_min (by positivity) (by positivity)
  have hrrc : rr ≤ cn * R0 := min_le_left _ _
  have hrrR : 2 * rr ≤ R0 := by have := min_le_right (cn * R0) (1 / 2 * R0); linarith
  have hfar' : ∀ x : X, ∃ y, 2 * rr ≤ dist x y := fun x => hunb x (2 * rr)
  have hPE := G.PE_ii hc hD hC hCY hcn (hndl R0 hR0 hD hP) hcont hrr0 hrrc hrrR hfar'
  set r0 := min rr (c' * R0) with hr0
  have hr00 : 0 < r0 := lt_min hrr0 (by positivity)
  have hr0κ : r0 = κ * R0 := by
    rw [hr0, hrr, hκ, min_mul_of_nonneg _ _ hR0.le, min_mul_of_nonneg _ _ hR0.le]
  have hPHI0 : G.S.PHI r0 CPH := fun s z r hr hrr' =>
    hPHI R0 hR0 hD hP s z r hr (hrr'.trans (min_le_right _ _))
  have hPE0 : G.S.PE r0 CPE := fun z r hr hrr' =>
    hPE z r hr (hrr'.trans (min_le_left _ _))
  have hLY : G.LY (δ * K * 4) (δ * K * (1 / r0 ^ 2)) δ := by
    refine fun t ht x => ⟨G.logp_Floc t ht x, ?_⟩
    have h := G.S.hub_kernel hr00 hPHI0 hPE0 hCPH hCPE0 (p := G.p) (p' := G.p') (x := x)
      (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
    rw [G.S_μ, G.S_Γ] at h
    filter_upwards [h] with y hy
    change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
      δ * K * (1 / r0 ^ 2) + δ * K * 4 / t
    have e : δ * K * (4 / t + 1 / r0 ^ 2) = δ * K * (1 / r0 ^ 2) + δ * K * 4 / t := by ring
    linarith
  refine G.LY_mono hLY (le_max_left _ _) ?_
  rw [hr0κ, mul_pow, mul_one_div, ← div_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Theorem C, (i) ⇔ (ii), scale-invariant form** (unbounded `X`): `LY(A, 0, δ)` holds for
some `A`, `δ` iff (ii) holds at every scale `R₀` with constants independent of `R₀`. -/
theorem theoremC_scale_invariant (hunb : ∀ (x : X) (ρ : ℝ), ∃ y, ρ ≤ dist x y) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ c CP C : ℝ, 1 ≤ c ∧ 0 ≤ C ∧ ∀ R0 : ℝ, 0 < R0 →
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
        G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r)) ∧
      PoincR0 G.μ G.Γ G.Floc R0 CP ∧ G.CY R0 C) := by
  constructor
  · rintro ⟨A, δ, hA, hδ, hLY⟩
    obtain ⟨c, CP, C, hc, hC, h⟩ := G.i_to_ii_unif hA hδ
    exact ⟨c, CP, C, hc, hC, fun R0 hR0 =>
      h R0 hR0 (G.LY_mono hLY le_rfl (by positivity))⟩
  · rintro ⟨c, CP, C, hc, hC, h⟩
    obtain ⟨A, δ, hA, hδ, hLY⟩ := G.ii_to_i_unif hunb hc hC
    exact ⟨A, δ, hA, hδ, G.LY_of_forall_scales hA.le fun R0 hR0 =>
      let ⟨hD, hP, hCY⟩ := h R0 hR0; hLY R0 hR0 hD hP hCY⟩

end IIKernel

end LiYau
