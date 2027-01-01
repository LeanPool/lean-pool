/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
import all LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
import all LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.ConvergenceTarget

/-!
# Equation lemmas for NQR's approximate narrow wedges

The definitions of `RBM/TasepLimit/KernelConvergenceOn.lean` (rows, blocks, data and rescaled kernel
of Nica–Quastel–Remenik §3) are not exposed. This file states their defining equations, which the
assembly of statement M uses.
-/

public section

open Set

namespace KPZIdentification.Existence.Assembly

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

theorem nqrWedgeHeight_of_mem (h : FiniteWedge) (s : h.sites) :
    nqrWedgeHeight h s = h.height s := by
  unfold nqrWedgeHeight
  exact dite_eq_left s.property

theorem nqrWedgeRow_eq (ε : TASEP.Positive) (s : ℝ) :
    nqrWedgeRow ε s = (⌈-2 * ε.val⁻¹ * s⌉).toNat := by rfl

theorem nqrWedgeFirstRow_eq (h : FiniteWedge) (ε : TASEP.Positive) :
    nqrWedgeFirstRow h ε = nqrWedgeRow ε (nqrRightmostSite h) := by rfl

theorem nqrWedgeActiveSite_eq (h : FiniteWedge) (ε : TASEP.Positive) (i : ℕ) :
    nqrWedgeActiveSite h ε i = sInf {s : ℝ | s ∈ h.sites ∧ nqrWedgeRow ε s ≤ i} := by rfl

theorem nqrWedgeData_eq (h : FiniteWedge) (ε : TASEP.Positive) (r : ℕ) :
    nqrWedgeData h ε r =
      2 * ε.val⁻¹ * nqrWedgeActiveSite h ε (r - 1 + nqrWedgeFirstRow h ε) -
        ε.val ^ (-(1 / 2) : ℝ) *
          nqrWedgeHeight h (nqrWedgeActiveSite h ε (r - 1 + nqrWedgeFirstRow h ε)) := by rfl

theorem nqrWedgeRows_eq {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (i : Fin m) :
    nqrWedgeRows h t x ε i = (⌈ε.val ^ (-(3 / 2) : ℝ) * t.val - 2 * ε.val⁻¹ * x i⌉).toNat + 1 -
      nqrWedgeFirstRow h ε := by rfl

/-- The rescaled kernel is the RBM hitting kernel at time `ε^{−3/2} t`, conjugated, read in the
affine coordinates `z = −2ε^{−3/2} t + 2ε^{−1} x_i + ε^{−1/2} u`, times the Jacobian. -/
theorem nqrRbmScaledKernel_eq {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (p q : Fin m × ℝ) :
    nqrRbmScaledKernel h t x ε p q =
      ε.val ^ (-(1 / 2) : ℝ) *
        (Real.exp ((-2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x q.1 +
            ε.val ^ (-(1 / 2) : ℝ) * q.2) -
          (-2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x p.1 +
            ε.val ^ (-(1 / 2) : ℝ) * p.2)) *
        rbmHitKernelAt (nqrWedgeData h ε) (ε.val ^ (-(3 / 2) : ℝ) * t.val)
          (nqrWedgeRows h t x ε p.1, -2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x p.1 +
            ε.val ^ (-(1 / 2) : ℝ) * p.2)
          (nqrWedgeRows h t x ε q.1, -2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x q.1 +
            ε.val ^ (-(1 / 2) : ℝ) * q.2)) := by rfl

end KPZIdentification.Existence.Assembly

end
