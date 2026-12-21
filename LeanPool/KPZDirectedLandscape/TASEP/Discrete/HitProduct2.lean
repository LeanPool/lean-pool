/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Kernel
public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Transfer2
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Kernel2
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Pairing
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Pairing2
import LeanPool.KPZDirectedLandscape.TASEP.Discrete.HitProduct
import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.BarR
import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Support
import LeanPool.KPZDirectedLandscape.TASEP.PolyHit.Identity2

/-! Factor the signed boundary evolution through the strict hit, as in MQR
(2.26)–(2.32). -/

public section

open Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem discrete_evolved_boundary_eq_hit {N : ℕ} (t : ℝ) (y : Config N)
    (n : Fin N) (x z : ℤ) :
    (∑ j : Finset.Iic n, qPower (j.val.val + 1) x (y.val j.val) *
        phiMode t y n j.val (Finset.mem_Iic.mp j.property) z) =
      Real.exp (t / 2) *
        strictHitSum (y.val n) (fun m w => discreteSBar t m w z) (particlePrefix y n) x := by
  apply (discrete_hasSum_boundaryKernel_mul_rKernel t y n x z).unique
  rw [← discrete_strictHitSum_mul_left]
  refine (discrete_hasSum_strictHitSum_mul
    (fun m w => hasSum_qBar_mul_rKernel t m w z) (y.val n) (particlePrefix y n) x).congr_fun ?_
  intro w
  rw [boundary_kernel_eq_hit y n x w]

open Classical in
/-- The product in MQR (2.32) is supported on the interval used by the kernel. -/
theorem discrete_hasSum_hitProduct {N : ℕ} (t : ℝ) (y : Config N)
    (i n : Fin N) (x z : ℤ) :
    HasSum (fun w : ℤ =>
      discreteS t ⟨i.val + 1, Nat.succ_pos _⟩ w x *
        strictHitSum (y.val n) (fun m u => discreteSBar t m u z) (particlePrefix y n) w)
      (∑ w ∈ Finset.Ioc (y.val n) (x + i.val + 1),
        discreteS t ⟨i.val + 1, Nat.succ_pos _⟩ w x *
          strictHitSum (y.val n) (fun m u => discreteSBar t m u z) (particlePrefix y n) w) := by
  refine hasSum_sum_of_ne_finset_zero fun w hw => ?_
  rw [Finset.mem_Ioc] at hw
  rcases not_and_or.mp hw with hl | hu
  · rw [discrete_strictHitSum_particlePrefix_eq_zero y n _ w (le_of_not_gt hl), mul_zero]
  · have hs := discreteS_eq_zero_of_lt t ⟨i.val + 1, Nat.succ_pos _⟩ w x (by
      change x + ((i.val + 1 : ℕ) : ℤ) < w
      omega)
    exact mul_eq_zero_of_left hs _

open Classical in
theorem biorthogonal_kernel_eq_hitting {N : ℕ} (t : ℝ≥0) (y : Config N) :
    biorthogonalKernel t y = hittingKernel t y := by
  funext a b
  rw [biorthogonalKernel, hittingKernel]
  congr 1
  rw [← discrete_sum_psi_boundary_modes t y a.1 b.1 a.2
    (fun j => phiMode t y b.1 j.val (Finset.mem_Iic.mp j.property) b.2)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [discrete_evolved_boundary_eq_hit]
  let p := psiMode t ((a.1.val : ℤ) + 1) w a.2
  let c := Real.exp ((t : ℝ) / 2)
  change p * (c * _) = (c * p) * _
  rw [mul_left_comm p c, mul_assoc]

end KPZDirectedLandscape.TASEP
