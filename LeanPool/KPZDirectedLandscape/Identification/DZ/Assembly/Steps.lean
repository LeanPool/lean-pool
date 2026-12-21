/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Identification
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Interp

import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Exchange
public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact

/-!
# The Dauvergne–Zhang §3 chain: intermediate statements and the uniqueness skeleton

Dauvergne–Zhang (arXiv:2412.13032, §3.2–3.4) identify a pre-landscape `M` (here: a field law
`μ` with `IsDLLaw μ`) with the directed landscape `L` (here: `dovFieldLaw P`) slab by slab:

* (23) the interpolation `M_u = R ◇ L_{0,u} ◇ M_{u,1}` (`interpVec`), `R` the stationary
  horizon, `R, L, M` independent;
* Proposition 3.9 (`ExchangeCoupling`): couplings with `P[M_s ≠ M_t] ≤ C (t - s)^{2/3+δ}`;
* Lemma 3.10 (`InterpTail`): tails of `M_s - M_t` under every coupling;
* Proposition 3.8 (`StationaryAgree`): `(R, R ◇ M_{0,1}(y)) =d (R, R ◇ L_{0,1}(y))`, proved
  here from Proposition 3.9 and Lemma 3.10 (`stationaryAgree_of_exchangeCoupling`);
* Proposition 3.7 (`SlabFddAgree … 0 1`): the finite-dimensional laws of `M_{0,1}` and `L_{0,1}`
  agree;
* §3.2 first paragraph (U12, `uniqueness_of_slabFddAgree`, proved): all slabs agreeing gives
  `μ = dovFieldLaw P`.

The implications between consecutive items are the `…StepStatement`s, each a theorem quantified
over all `P` and `μ` that a later packet proves (node in brackets):
`BranchingStepStatement` [U10: Thm 2.9 + Dau24 ⇒ Prop 3.11],
`CouplingStepStatement` [U9: Thm 2.9 + Prop 3.11 ⇒ Prop 3.9],
`InterpTailStepStatement` [U8, Lemma 3.10; the Lindeberg exchange itself is proved],
`TiltStepStatement` [U11: Prop 3.8 ⇒ Prop 3.7 on `[0, 1]`],
`RescaleStepStatement` [DZ's "without loss of generality `s = 0`, `t = 1`": the unit slab for
every pre-landscape gives every slab, by time shift and 1:2:3 rescaling of pre-landscapes].
`uniqueness_of_inputs_of_steps` assembles them with the literature inputs of `Inputs.lean`.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL.Draft

/-- [U10] Proposition 3.11 from Theorem 2.9 and Dauvergne 2024 (DZ §4). -/
@[expose] def BranchingStepStatement : Prop :=
  ∀ P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P →
    MarginalFact P → StationaryHorizonInvarianceStatement P → AiryBrownianDensityStatement P →
      BranchingEstimateStatement P

/-- [U9] Proposition 3.9 from Theorem 2.9 and Proposition 3.11 (DZ §3.3, Lemma 3.12, (25)). -/
@[expose] def CouplingStepStatement : Prop :=
  ∀ P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P →
    MarginalFact P → StationaryHorizonInvarianceStatement P → BranchingEstimateStatement P →
      ∀ μ : FieldLaw, IsDLLaw μ → ExchangeCoupling μ P

/-- [U8, first half] DZ Lemma 3.10: the tail bound on `M_s - M_t` under every coupling (DZ §3.2,
from the shape theorem Proposition 2.5 / Corollary 3.6 for pre-landscapes and the linear growth
of the stationary horizon). The rest of U8, Proposition 3.8 from Proposition 3.9 and Lemma 3.10,
is proved here (`stationaryAgree_of_exchangeCoupling`). -/
@[expose] def InterpTailStepStatement : Prop :=
  ∀ P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P →
    MarginalFact P → ∀ μ : FieldLaw, IsDLLaw μ → InterpTail μ P

/-- [U11] Proposition 3.7 on `[0, 1]` from Proposition 3.8 (DZ §3.4, Cameron–Martin tilts). -/
@[expose] def TiltStepStatement : Prop :=
  ∀ P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P →
    MarginalFact P → ∀ μ : FieldLaw, IsDLLaw μ → StationaryAgree μ P →
      SlabFddAgree μ (dovFieldLaw P) 0 1 zero_lt_one

/-- DZ's "without loss of generality `s = 0`, `t = 1`": Proposition 3.7 on the unit slab for
every pre-landscape gives it on every slab. -/
@[expose] def RescaleStepStatement : Prop :=
  ∀ P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P →
    MarginalFact P → (∀ μ : FieldLaw, IsDLLaw μ → SlabFddAgree μ (dovFieldLaw P) 0 1 zero_lt_one) →
      ∀ μ : FieldLaw, IsDLLaw μ → ∀ (s t : ℝ) (hst : s < t), SlabFddAgree μ (dovFieldLaw P) s t hst

/-- **Uniqueness skeleton (DZ Theorem 1.1 for the host's `IsDLLaw`).** Given statement M, the
literature inputs DZ Theorem 2.9 and Dauvergne 2024, and the five DZ step statements (each a
theorem for later packets), every law satisfying `IsDLLaw` is the transported DOV law. -/
theorem uniqueness_of_inputs_of_steps
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P)
    (hM : MarginalFact P) (hSH : StationaryHorizonInvarianceStatement P)
    (hDau : AiryBrownianDensityStatement P) (hU10 : BranchingStepStatement)
    (hU9 : CouplingStepStatement) (hU8 : InterpTailStepStatement) (hU11 : TiltStepStatement)
    (hRescale : RescaleStepStatement) (μ : FieldLaw) (hμ : IsDLLaw μ) :
    μ = dovFieldLaw P := by
  have hBr := hU10 P hP hM hSH hDau
  have hunit : ∀ ν : FieldLaw, IsDLLaw ν → SlabFddAgree ν (dovFieldLaw P) 0 1 zero_lt_one :=
    fun ν hν => hU11 P hP hM ν hν
      (stationaryAgree_of_exchangeCoupling (hU9 P hP hM hSH hBr ν hν) (hU8 P hP hM ν hν))
  exact uniqueness_of_slabFddAgree hμ P hP (hRescale P hP hM hunit μ hμ)

end KPZIdentification.DZ

end
