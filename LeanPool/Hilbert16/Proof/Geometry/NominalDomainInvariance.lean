/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.ODE.ScalarCofactorSign
public import LeanPool.Hilbert16.Proof.Geometry.NominalFactorCofactors
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives

/-! # The nominal host preserves its strict source domain

Source: §2.2, line 209, and §2.4, lines 269–280. The result applies to a supplied
finite trajectory, including both endpoints; it requires no global flow.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- Every finite nominal trajectory starting in the source domain stays there.
Source: §2.2, line 209, used for the incoming orientation in §2.4.

Proof: Absorb the polynomial time factor into each of the three weights and apply
the exact three-factor cofactor identity. Evaluation and the polynomial derivative
formula give the scalar cofactor ODE for every defining factor along the supplied
trajectory. Its coefficient is continuous, since polynomial evaluation and the
trajectory are continuous. Apply closed-interval strict sign preservation to all
three negative initial factors. This works for arbitrary T, without dividing by
any factor or extending the solution beyond its stated interval. -/
theorem nominalDomainInvariance {s : ℕ} (d : Data s) (T : ℝ)
    {b : ℝ} {path : ℝ → Plane}
    (hpath : IsIntegralCurveOn path (fun _ ↦ parameterField d T 0) (Icc 0 b))
    (h0 : (finTwoArrowEquiv ℝ) (path 0) ∈ ChebyshevData.domain s) :
    ∀ t ∈ Icc 0 b, (finTwoArrowEquiv ℝ) (path t) ∈ ChebyshevData.domain s := by
  obtain ⟨K, hKcont, hK⟩ := nominalFactorCofactors d T
  have hcont : ContinuousOn path (Icc 0 b) :=
    fun t ht ↦ (hpath t ht).continuousWithinAt
  have hsmooth (i : Fin 3) : ContDiff ℝ ∞
      (fun z : Plane ↦ ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) z)) := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    have he := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).contDiff (n := ∞)
    fin_cases i
    · exact hA.comp he
    · exact hB.comp he
    · exact hC.comp he
  have hsign (i : Fin 3)
      (hi : ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path 0)) < 0) :
      ∀ t ∈ Icc 0 b, ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path t)) < 0 := by
    apply scalarCofactorSign ((hKcont i).comp_continuousOn hcont) _ hi
    intro t ht
    have hd := ((hsmooth i).differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivWithinAt
      t (hpath t ht)
    simpa only [Function.comp_def, hK] using hd
  intro t ht
  exact ⟨hsign 0 h0.1 t ht, hsign 1 h0.2.1 t ht, hsign 2 h0.2.2 t ht⟩

end Hilbert16.HostSourceFamily
