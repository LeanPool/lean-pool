/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149CohenHormanderProjection
public import LeanPool.C149.C149ActualGraphQEConsequences

/-! Unconditional Appendix-D graph and algebraic-value conclusions.
The proved Cohen-Hormander projection theorem supplies the generic logical
input internally. Public statements retain only the literal physical domain
and algebraic input-data hypotheses. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ActualGraphComplete
open C149.FirstOrderPolynomialFormula C149.FirstOrderElimination
open C149.PolynomialCoordinates C149.PhysicalDomainFormula

/-- The actual proved one-coordinate projection theorem instantiates the
compositional first-order elimination interface. -/
theorem rationalQFProjection : RationalQFProjection := by
  intro σ _ f
  exact C149.CohenHormander.project_exists f

/-- Every genuine finite-variable first-order rational polynomial formula over
R has an equivalent finite Boolean rational polynomial formula. Negations and
all finite tuple quantifiers are covered by the structural elimination proof. -/
theorem firstOrder_eliminate {σ : Type} [Finite σ]
    (f : FirstOrderPolynomialFormula.Formula σ) :
    ∃ g : QF.Formula σ, ∀ x : σ → ℝ, g.Holds x ↔ f.Holds x :=
  FirstOrderElimination.eliminate rationalQFProjection f

/-- The actual global physical-domain optimum graph is rational semialgebraic
on all public real assignments in arbitrary finite positive dimension. -/
theorem graph_isRationalSemialgebraic {H : Type} [Fintype H]
    [DecidableEq H] [Nonempty H] :
    RealPolynomialMatrixEncoding.IsRationalSemialgebraic
      {x : Public H → ℝ | Valid (decodePublic x) ∧
        (decodePublic x).output=GeneralRateProfile.profile (decodePublic x).tau
          (decodePublic x).c (decodePublic x).alpha (decodePublic x).beta
          (decodePublic x).xi} :=
  ActualGraphQEConsequences.graph_isRationalSemialgebraic rationalQFProjection

/-- Actual native profile values are algebraic for algebraic helper entries
and controls on the source faithful trace-one physical domain. The output
coordinate is internal and fixed to zero; no output algebraicity or optimizer
witness is assumed. -/
theorem profile_isAlgebraic {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (htau : tau.PosDef) (htrace : Matrix.trace tau = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi)
    (htau_re : ∀ i j, IsAlgebraic ℚ (tau i j).re)
    (htau_im : ∀ i j, IsAlgebraic ℚ (tau i j).im)
    (hc_alg : IsAlgebraic ℚ c) (ha_alg : IsAlgebraic ℚ alpha)
    (hb_alg : IsAlgebraic ℚ beta) (hxi_alg : IsAlgebraic ℚ xi) :
    IsAlgebraic ℚ (GeneralRateProfile.profile tau c alpha beta xi) := by
  let p : Parameters H := ⟨tau,c,alpha,beta,xi,0⟩
  exact ActualGraphQEConsequences.profile_isAlgebraic rationalQFProjection p
    ⟨htau,htrace,hc,hc1,ha,hab,hxi⟩ htau_re htau_im hc_alg ha_alg hb_alg hxi_alg

end C149.ActualGraphComplete
