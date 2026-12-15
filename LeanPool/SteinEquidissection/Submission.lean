/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SteinEquidissection.FlowTheorem
public import LeanPool.SteinEquidissection.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_stein_equidissection_proved :
    ∀ {P : Set (ℝ × ℝ)},
      SteinEquidissection.BalancedPolygon P →
        ∀ {n : ℕ} (T : Fin n → Fin 3 → ℝ × ℝ),
          SteinEquidissection.IsEquidissection P T → Even n :=
  _root_.SteinEquidissection.stein_equidissection_proved

public theorem problem_flow_cancellation_dvr_proved.{u_1, u_2, u_3} :
    ∀ {K : Type u_1} [Field K] (O : ValuationSubring K)
      [IsDiscreteValuationRing.{u_1} ↥O] [CharP.{u_1} (IsLocalRing.ResidueField ↥O) 2]
      {V : Type u_2} {E : Type u_3} [Fintype V] [Fintype E]
      [DecidableEq V] {src dst : E → V},
      SteinEquidissection.IsTrivalent src dst →
        ∀ {f : E × Bool → K × K},
          SteinEquidissection.IsFlow src dst f →
            ∀ {A : V → K},
              SteinEquidissection.IsVertexArea src dst f A →
                ∀ (v₀ : V),
                  A v₀ ≠ 0 →
                    (∀ (v : V),
                        LE.le (α := O.ValueGroup)
                          ((O.valuation : K → O.ValueGroup) (A v) : O.ValueGroup)
                          ((O.valuation : K → O.ValueGroup) (A v₀) : O.ValueGroup)) →
                      LT.lt (α := O.ValueGroup)
                        ((O.valuation : K → O.ValueGroup)
                            (∑ v : V with
                              Eq (α := O.ValueGroup)
                                ((O.valuation : K → O.ValueGroup) (A v) : O.ValueGroup)
                                ((O.valuation : K → O.ValueGroup) (A v₀) : O.ValueGroup),
                              A v) :
                          O.ValueGroup)
                        ((O.valuation : K → O.ValueGroup) (A v₀) : O.ValueGroup) :=
  _root_.SteinEquidissection.flow_cancellation_dvr_proved

public theorem problem_flow_cancellation_numberField_proved.{u_2, u_3, u_4} :
    ∀ {K : Type u_2} [Field K] [NumberField K]
      (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
      2 ∈ p.asIdeal →
        ∀ {V : Type u_3} {E : Type u_4} [Fintype V] [Fintype E]
          [DecidableEq V] {src dst : E → V},
          SteinEquidissection.IsTrivalent src dst →
            ∀ {f : E × Bool → K × K},
              SteinEquidissection.IsFlow src dst f →
                ∀ {A : V → K},
                  SteinEquidissection.IsVertexArea src dst f A →
                    ∀ (v₀ : V),
                      A v₀ ≠ 0 →
                        (∀ (v : V),
                            LE.le (α := WithZero (Multiplicative ℤ))
                              (((IsDedekindDomain.HeightOneSpectrum.valuation K p :
                                      Valuation K (WithZero (Multiplicative ℤ))) :
                                    K → WithZero (Multiplicative ℤ))
                                  (A v) :
                                WithZero (Multiplicative ℤ))
                              (((IsDedekindDomain.HeightOneSpectrum.valuation K p :
                                      Valuation K (WithZero (Multiplicative ℤ))) :
                                    K → WithZero (Multiplicative ℤ))
                                  (A v₀) :
                                WithZero (Multiplicative ℤ))) →
                          LT.lt (α := WithZero (Multiplicative ℤ))
                            (((IsDedekindDomain.HeightOneSpectrum.valuation K p :
                                    Valuation K (WithZero (Multiplicative ℤ))) :
                                  K → WithZero (Multiplicative ℤ))
                                (∑ v : V with
                                  Eq (α := WithZero (Multiplicative ℤ))
                                    (((IsDedekindDomain.HeightOneSpectrum.valuation K p :
                                            Valuation K (WithZero (Multiplicative ℤ))) :
                                          K → WithZero (Multiplicative ℤ))
                                        (A v) :
                                      WithZero (Multiplicative ℤ))
                                    (((IsDedekindDomain.HeightOneSpectrum.valuation K p :
                                            Valuation K (WithZero (Multiplicative ℤ))) :
                                          K → WithZero (Multiplicative ℤ))
                                        (A v₀) :
                                      WithZero (Multiplicative ℤ)),
                                  A v) :
                              WithZero (Multiplicative ℤ))
                            (((IsDedekindDomain.HeightOneSpectrum.valuation K p :
                                    Valuation K (WithZero (Multiplicative ℤ))) :
                                  K → WithZero (Multiplicative ℤ))
                                (A v₀) :
                              WithZero (Multiplicative ℤ)) :=
  _root_.SteinEquidissection.flow_cancellation_numberField_proved
