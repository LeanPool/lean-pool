/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ProductPhysicalLower

/-! C149/C003-B DRE44: actual qubit physical profile lower bound by literal H.
Sources: DRE39 (39.1), (39.14), and section 5; DRE41 sections 2.4--2.5;
DRE44 Proposition 44.2. This joins the accepted product and max-over-angle
lower bounds for exactly the same helper, source noise and requested input path.
The expression on the left is literal H from (39.1); no new H is defined.
Both exact and budget modes use the actual full coherent supported physical
profile. No matching upper, xi=0 endpoint, repeated-helper all-input theorem,
finite-time maximizer or manuscript equality is assumed or asserted. -/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.LiteralHPhysicalLower
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE44.QubitFaithfulExactLower
open C149.DRE44.ProductPhysicalLower
open C149.DRE41.FixedOutputUmegaki

/-- The actual normalized qubit exact/budget profile has extended-real liminf
at least the complete literal H(xi) of DRE39 (39.1), for xi>0 and every
real-time requested input path x(T)/T tending to xi. The same source noise,
parameters, helper and requested path are used by both accepted lower families.
The lower bound adds no convergence or boundedness assumption on the profile. -/
theorem literalH_physical_profile_liminf
    (p q c alpha beta xi : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha < beta) (hxi : 0 < xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    ((max ((1-c^2)*min xi beta) (angleMaximum p q c alpha beta xi):ℝ):EReal) ≤
      Filter.liminf
        (fun T => (noisyProfile (sigma0 T) (sigma1 T)
          (C149.DRE44OnePlane.tau p q) mode (x T)/T:EReal)) atTop := by
  obtain ⟨htau,htauTrace⟩ := tau_faithful p q hp hq hpq
  have hproduct := product_physical_profile_liminf
    (C149.DRE44OnePlane.tau p q) htau htauTrace c alpha beta xi
    hc hc1 ha hab.le hxi sigma0 sigma1 hkappa hK hnoise x hx mode
  have hangle := angleMaximum_physical_profile_liminf p q c alpha beta xi
    hp hq hqp hpq hc hc1 ha hab hxi sigma0 sigma1 hkappa hK hnoise x hx mode
  by_cases h : (1-c^2)*min xi beta ≤ angleMaximum p q c alpha beta xi
  · rw [max_eq_right h]
    exact hangle
  · rw [max_eq_left (le_of_not_ge h)]
    exact hproduct

end C149.DRE44.LiteralHPhysicalLower
