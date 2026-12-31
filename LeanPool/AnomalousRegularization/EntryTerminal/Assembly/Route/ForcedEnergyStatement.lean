/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.EntryTerminal.Assembly.Route.Ingredients

/-! The forced-energy contract between the reserve estimate and the terminal assembly. -/

@[expose] public noncomputable section

open MeasureTheory Homogenization AVRegularity.Sobolev AVenhance

namespace AVRegularity.EntryTerminal.Route

/-- **Forced energy on the weak stage.** For the weak stage at level `M`, any regularized
solution at the reserve `k₀` on `[t_p, a + T₀]` with measurable forcing `(F, g)` whose residual
norms at `r_*` are at most `X ≥ 0` has strong energy at most `C_a (‖e₀‖ + X)`. The constant comes
after the weak constants and before `j₀`. -/
def TerminalForcedEnergyStatement : Prop :=
  ∀ X : TermConstruction, ∃ Λ₀ : ℕ, 128 ≤ Λ₀ ∧ ∀ A : TermArgs X, Λ₀ ≤ A.Λ → A.Valid →
  ∀ (nW : ℕ+) (cK CL Cχ : ℝ) (kW : InvConsts), 0 < cK → kW.c₀ = cK → A.k₀ ≤ kW.Ks →
    kW.G0 ≤ kW.Hprod + 1 →
  ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ j₀ : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ D : OCData, IsTermData X A.Λ M D →
  ∀ (a : ℝ) (lawW : BirthLaw) (PW : ProvParams) (Gw : GenStage D ScalarH A.Dt A.bw j₀) (aM : ℝ),
    IsWeakStage lawW PW A.φ₀ A.hφ₀ M (M + A.Jw) A.Jw A.dW A.DW nW kW a A.T₀ A.σw CL Cχ A.χw
      Gw aM →
  ∀ tp : ℝ, aM ≤ tp → tp ≤ a + A.T₀ →
  ∀ (e₀ : ∀ v : CompIn Gw.comps, TorusHk A.k₀ (ScalarH v.val.root))
    (F : ∀ v : CompIn Gw.comps, ℝ → TorusHk A.k₀ (PiLp 2 (fun _ : Fin 2 => ScalarH v.val.root)))
    (g U : ∀ v : CompIn Gw.comps, ℝ → TorusHk A.k₀ (ScalarH v.val.root))
    (W : ∀ v : CompIn Gw.comps, ℝ → TorusHk (A.k₀ + 1) (ScalarH v.val.root))
    (Y : ∀ v u (_ : Gw.fam.Γ v u), ℝ → TorusHk (A.k₀ + A.Dt - 1) (ScalarH u.val.root)),
    (∀ v, AEStronglyMeasurable (F v) (volume.restrict (Set.Icc tp (a + A.T₀)))) →
    (∀ v, AEStronglyMeasurable (g v) (volume.restrict (Set.Icc tp (a + A.T₀)))) →
    Gw.IsRegSolution PW (A.Kw_ D M nW) (A.Kw_ D M nW) A.φ₀ A.hφ₀ (D.κ M) (streamVel (D.Φ M))
      A.k₀ tp (a + A.T₀) e₀ F g U W Y →
  ∀ Xr : ℝ, 0 ≤ Xr →
    (∀ j, j ≤ A.k₀ → ∀ β : DerivativeWord2 j,
      residualNorm (D.κ M) (Gw.mass lawW) (Set.Icc tp (a + A.T₀))
          (fun t x i v => D.termRStar cK M ^ j • (torusJetOrder (F v t) j β x) i)
          (fun t x v => D.termRStar cK M ^ j • torusJetOrder (g v t) j β x) ≤
        ENNReal.ofReal Xr) →
    strongEnergy (D.termRStar cK M) (D.κ M) (Gw.mass lawW) tp (a + A.T₀) U W ≤
      ENNReal.ofReal (Ca * (weightedNorm (D.termRStar cK M) (Gw.mass lawW) (fun _ => 1) e₀ + Xr))

end AVRegularity.EntryTerminal.Route
