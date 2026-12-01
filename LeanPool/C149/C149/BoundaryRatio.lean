/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryGeometry
public import LeanPool.C149.C149.FixedBoundaryLog
public import LeanPool.C149.C149.PhysicalHS

/-! # Logarithmic boundary ratios for pinched binary outputs -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.BoundaryRatio
open C003B.QuantumEntropy

/-- The filter for approaching zero through positive regularization parameters. -/
def nearZero : Filter ℝ := 𝓝[Set.Ioi 0] 0

/-- The ratio of two logarithmically divergent quantities has the ratio of
their coefficients whenever the denominator coefficient is positive. -/
theorem ratio_of_log_coefficients (f g : ℝ → ℝ) (βf βg : ℝ)
    (hβg : 0 < βg)
    (hf : Tendsto (fun ε => f ε / Real.log (1 / ε)) nearZero (𝓝 βf))
    (hg : Tendsto (fun ε => g ε / Real.log (1 / ε)) nearZero (𝓝 βg)) :
    Tendsto (fun ε => f ε / g ε) nearZero (𝓝 (βf / βg)) := by
  let L (ε : ℝ) : ℝ := Real.log (1 / ε)
  have hL : Tendsto L nearZero atTop := by
    simpa only [L, nearZero, one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hLp : ∀ᶠ ε in nearZero, 0 < L ε := hL.eventually_gt_atTop 0
  have hgp : ∀ᶠ ε in nearZero, 0 < g ε / L ε :=
    hg.eventually (eventually_gt_nhds hβg)
  have hrat : Tendsto (fun ε => (f ε / L ε) / (g ε / L ε))
      nearZero (𝓝 (βf / βg)) := hf.div hg (ne_of_gt hβg)
  apply hrat.congr'
  filter_upwards [hLp, hgp] with ε hle hge
  have hg0 : g ε ≠ 0 := by
    intro hz
    simp [hz] at hge
  dsimp only [L]
  field_simp [ne_of_gt hle, hg0]
  change f ε * Real.log (1 / ε) * (Real.log (1 / ε))⁻¹ = f ε
  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hle), mul_one]


variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- DRE23's sharp fixed-endpoint logarithmic upper bound for the actual
pinched binary pure-output CQ matrices. Both numerator and denominator use
the same convex regularization parameter and the same faithful input noise.
The helper upper and lower spectral bounds enter only through the pinched
reference `A+B`; a common helper marginal is a specialization. -/
theorem pinched_physical_boundary_ratio
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (A B C D : Matrix k k ℂ) (N : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC : C.PosSemidef) (hD : D.PosSemidef) (hN : N.PosDef)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ))
    (hβin : 0 < (trace (C149.PhysicalHS.reference C D *
      C149.SchurGraph.K
        (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian)).re) :
    let R := C149.PhysicalHS.reference C D
    let S := C149.PhysicalHS.reference A B
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    let βout := (trace ((Z*R*Zᴴ) * C149.SchurGraph.K
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian)).re
    let βin := (trace (R * C149.SchurGraph.K
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian)).re
    Tendsto (fun ε : ℝ =>
      quantumRelEntropy ((1-ε) • (Z*R*Zᴴ)+ε • (Z*N*Zᴴ))
        ((1-ε) • (Z*S*Zᴴ)+ε • (Z*N*Zᴴ)) /
      quantumRelEntropy ((1-ε) • R+ε • N) ((1-ε) • S+ε • N))
      nearZero (𝓝 (βout / βin)) ∧
    βout / βin ≤ (1-c^2)/(1-c^2*((M-m)/(M+m))^2) := by
  intro R S Z βout βin
  have hS : S.PosSemidef := C149.PhysicalHS.reference_posSemidef hA hB
  have hR : R.PosSemidef := C149.PhysicalHS.reference_posSemidef hC hD
  have hSO : (Z*S*Zᴴ).PosSemidef := hS.mul_mul_conjTranspose_same Z
  have hRO : (Z*R*Zᴴ).PosSemidef := hR.mul_mul_conjTranspose_same Z
  have hNO : (Z*N*Zᴴ).PosDef :=
    C149.PhysicalHS.cqOutput_posDef hN hc.le hc1
  have hβ : 0 < βin := hβin
  have hinput := C149.FixedBoundaryLog.fixed_convex_log_coefficient hS hR hN
  have houtput := C149.FixedBoundaryLog.fixed_convex_log_coefficient hSO hRO hNO
  have hratio := ratio_of_log_coefficients
    (fun ε => quantumRelEntropy ((1-ε) • (Z*R*Zᴴ)+ε • (Z*N*Zᴴ))
      ((1-ε) • (Z*S*Zᴴ)+ε • (Z*N*Zᴴ)))
    (fun ε => quantumRelEntropy ((1-ε) • R+ε • N) ((1-ε) • S+ε • N))
    βout βin hβ houtput hinput
  have hle := C149.BoundaryGeometry.pinched_kernel_leakage_upper
    c m M hc hc1 hm hmM A B C D hA hB hC hD hlo hhi
  exact ⟨hratio, (div_le_iff₀ hβ).mpr hle⟩


end C149.BoundaryRatio
