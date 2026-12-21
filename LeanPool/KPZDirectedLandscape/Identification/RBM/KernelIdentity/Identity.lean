/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.HittingFromBiorthogonal
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelIdentity.HeatConvolution
import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelIdentity.WalkHeat

/-!
# The kernel identity: NQR's biorthogonal kernel (5.1) equals the hitting kernel (2.2)

For ordered data and `t > 0`, `K^RBM_t` of NQR Thm 5.1 and of NQR Thm 2.1 agree at every pair of
points (`rbmKernelIdentity`). By step (ii) (`rbmHitExpect_eq_sum`) the hitting expectation is,
for `η ≠ X₀(1)`, the finite sum `∑_k ∂^{−(n_j−k)}(η, X₀(n_j−k)) Φ^{n_j}_k(z_j)`; the barrier point
`η = X₀(1)`, where Prop. 5.7 fails, is Lebesgue-null. Integrating term by term against
`ψ_{n_i}(t, η − z_i)` gives the modes `Ψ^{n_i}_{n_i−k}` by step (i). Fubini (step (v)) reduces to
this finite sum. Hence NQR Thm 2.1 follows from Thm 5.1 alone
(`rbmGapHitting_of_rbmGapBiorthogonal`).
-/

public section

open MeasureTheory Polynomial
open scoped BigOperators

namespace KPZIdentification.RBM.KernelIdentity

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

universe u

/-- The corrected NQR (5.8) in hitting form:
`∫ ψ_n(t, η − x) E_η[…] dη = ∑_{k=1}^{m} Ψ^n_{n−k}(x) Φ^m_{m−k}(z)`. -/
theorem integral_rbmHermitePsi_mul_rbmHitExpect {X0 : ℕ → ℝ} {m : ℕ}
    (hX : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t) (n : ℕ) (x z : ℝ) :
    ∫ η, rbmHermitePsi t n (η - x) * rbmHitExpect X0 t m η z =
      ∑ k ∈ Finset.Icc 1 m,
        rbmPsiInt X0 t n ((n : ℤ) - k) x * (rbmPhi X0 t m (m - k)).eval z := by
  have hne : ∀ᵐ η : ℝ, η ≠ X0 1 := by
    simpa using (Set.countable_singleton (X0 1)).ae_notMem volume
  have hae : (fun η => rbmHermitePsi t n (η - x) * rbmHitExpect X0 t m η z) =ᵐ[volume]
      fun η => ∑ k ∈ Finset.Icc 1 m, rbmHermitePsi t n (η - x) * rbmInvDeriv k η (X0 k) *
        (rbmPhi X0 t m (m - k)).eval z := by
    filter_upwards [hne] with η hη
    rw [rbmHitExpect_eq_sum hX ht hη, Finset.mul_sum]
    refine Finset.sum_bij' (fun k _ => m - k) (fun k _ => m - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr (by omega)
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      exact Nat.sub_sub_self (Finset.mem_range.mp hk).le
    · intro k hk
      exact Nat.sub_sub_self (Finset.mem_Icc.mp hk).2
    · intro k hk
      rw [Nat.sub_sub_self (Finset.mem_range.mp hk).le, mul_assoc]
  rw [integral_congr_ae hae, integral_finsetSum _ fun k hk =>
    (integrable_rbmHermitePsi_sub_mul_rbmInvDeriv ht n (Finset.mem_Icc.mp hk).1 x _).mul_const _]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_mul_const, integral_rbmHermitePsi_mul_rbmInvDeriv_eq_rbmPsiInt X0 ht n
    (Finset.mem_Icc.mp hk).1]

/-- **The kernel identity** of the M2 assembly (NQR §5.4): for ordered data the biorthogonal
kernel (5.1) equals the hitting kernel (2.2). -/
theorem rbmKernelIdentity : RbmKernelIdentity := by
  intro X0 hX0 t ht p q _ _
  rw [rbmBiorthogonalKernelAt, rbmHitKernelAt,
    integral_rbmHermitePsi_mul_rbmHitExpect (fun i j hi hij _ => hX0 i j hi hij) ht]

/-- **M2 from M2b**: NQR Thm 2.1 follows from NQR Thm 5.1. -/
theorem rbmGapHitting_of_rbmGapBiorthogonal (h2b : RbmGapBiorthogonal.{u}) :
    RbmGapHitting.{u} :=
  rbmGapHitting_of_biorthogonal h2b rbmKernelIdentity

end KPZIdentification.RBM.KernelIdentity

end
