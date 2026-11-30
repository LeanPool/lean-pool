/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.ODE.ScalarCofactorSignOn
public import LeanPool.Hilbert16.Proof.Geometry.NominalFactorCofactors
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives

/-! # Two-sided nominal source-domain preservation
Source: manuscript §2.2, line 209, and §2.4, lines 269–280.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- A nominal orbit is interior throughout a closed time interval if it is interior
at any one time in that interval. Source: §2.2, line 209. Compose the three defining
factors with the orbit and apply their homogeneous cofactor identities. Each scalar
factor remains negative in both directions by scalarCofactorSignOn. No positivity
of the time factor or completeness of the field is required.
DAG: G05_NominalDomainInvarianceOn. -/
theorem nominalDomainInvarianceOn {s : ℕ} (d : Data s) (T : ℝ)
    {a b c : ℝ} {path : ℝ → Plane}
    (hpath : IsIntegralCurveOn path (fun _ ↦ parameterField d T 0) (Icc a b))
    (hc : c ∈ Icc a b)
    (h0 : (finTwoArrowEquiv ℝ) (path c) ∈ ChebyshevData.domain s) :
    ∀ t ∈ Icc a b, (finTwoArrowEquiv ℝ) (path t) ∈ ChebyshevData.domain s := by
  obtain ⟨K, hKcont, hK⟩ := nominalFactorCofactors d T
  have hcont : ContinuousOn path (Icc a b) :=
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
      (hi : ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path c)) < 0) :
      ∀ t ∈ Icc a b, ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path t)) < 0 := by
    apply scalarCofactorSignOn ((hKcont i).comp_continuousOn hcont) _ hc hi
    intro t ht
    have hd := ((hsmooth i).differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivWithinAt
      t (hpath t ht)
    simpa only [Function.comp_def, hK] using hd
  intro t ht
  exact ⟨hsign 0 h0.1 t ht, hsign 1 h0.2.1 t ht, hsign 2 h0.2.2 t ht⟩

end Hilbert16.HostSourceFamily
