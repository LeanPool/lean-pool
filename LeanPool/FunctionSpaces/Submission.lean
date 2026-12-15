/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FunctionSpaces.ApproximationSpaces.Interpolation.Reiteration
public import LeanPool.FunctionSpaces.Rd.Atoms.AtomAnalysis
public import LeanPool.FunctionSpaces.Rd.BesselPotentials.BesselPotentialDistributions
public import LeanPool.FunctionSpaces.Rd.TriebelLizorkin.TriebelLizorkinAtoms
public import LeanPool.FunctionSpaces.Wavelets.Examples.Daubechies.D4Besov
public import LeanPool.FunctionSpaces.Wavelets.Examples.DyadicStepsQuasiBanach
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_besov_iff_atomic.{u_1} :
    ∀ {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (_b : Rd.LocalMeansBump V) {p : ENNReal} [Fact (1 ≤ p)],
      p ≠ ⊤ →
        ∀ {L : ℕ},
          1 ≤ L →
            ∀ {s : ℝ},
              0 < s →
                s < (↑L : ℝ) →
                  ∀ {q : ENNReal},
                    1 ≤ q →
                      ∀ (F : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)),
                        (‖F‖ₑ +
                              q.lqNorm fun (k : ℕ) ↦
                                ENNReal.dyadicWeight s k * Rd.lpModulus p L F k) <
                            ⊤ ↔
                          ∃ (d : ℝ) (C : ENNReal) (N : ℕ) (c :
                            ℕ → (Fin (Module.finrank ℝ V) → ℤ) → V) (a :
                            ℕ → (Fin (Module.finrank ℝ V) → ℤ) → V → ℂ) (coef :
                            ℕ → (Fin (Module.finrank ℝ V) → ℤ) → ℂ) (f :
                            ℕ → ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)),
                            C ≠ ⊤ ∧
                              (∀ (j : ℕ) (m : Fin (Module.finrank ℝ V) → ℤ),
                                  Rd.IsRegularAtom p (↑L : ℝ) L d C j (c j m) (a j m)) ∧
                                (∀ (j : ℕ) (x : V)
                                    (S : Finset (Fin (Module.finrank ℝ V) → ℤ)),
                                    (∀ m ∈ S,
                                        coef j m ≠ 0 ∧
                                          ‖x - c j m‖ ≤ (d + (↑L : ℝ)) / 2 ^ j) →
                                      S.card ≤ N) ∧
                                  (∀ (j : ℕ),
                                      ∀ᵐ (x : V),
                                        (f j)
                                            x =
                                          ∑' (m : Fin (Module.finrank ℝ V) → ℤ),
                                            coef j m * a j m x) ∧
                                    Filter.Tendsto
                                        (fun (J : ℕ) ↦ ∑ j ∈ Finset.range (J + 1), f j)
                                        Filter.atTop (nhds F) ∧
                                      Rd.coeffNorm p (Module.finrank ℝ V) s q coef < ⊤ :=
  _root_.Rd.LocalMeansBump.besov_iff_atomic

public theorem problem_memTriebelLizorkin_iff_atomic.{u_1} :
    ∀ {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      {p : ENNReal} [Fact (1 ≤ p)],
      1 < p →
        p ≠ ⊤ →
          ∀ {q : ENNReal},
            1 < q →
              ∀ {s : ℝ},
                0 < s →
                  ∀ {L : ℕ},
                    s < (↑L : ℝ) →
                      ∀ (F : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)),
                        Rd.MemTriebelLizorkin s q F ↔
                          ∃ (d : ℝ) (A : ℝ) (coef : ℕ → (Fin (Module.finrank ℝ V) → ℤ) → ℂ)
                            (a : ℕ → (Fin (Module.finrank ℝ V) → ℤ) → V → ℂ) (f :
                            ℕ → ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)),
                            0 ≤ d ∧
                              (∀ (j : ℕ) (m : Fin (Module.finrank ℝ V) → ℤ),
                                  Rd.IsSmoothAtom Set.univ L d A j (Rd.cellCenter j m)
                                    (a j m)) ∧
                                (∀ (j : ℕ),
                                    ∀ᵐ (x : V),
                                      (f j)
                                          x =
                                        ∑' (m : Fin (Module.finrank ℝ V) → ℤ),
                                          coef j m * a j m x) ∧
                                  Filter.Tendsto
                                      (fun (J : ℕ) ↦ ∑ j ∈ Finset.range (J + 1), f j)
                                      Filter.atTop (nhds F) ∧
                                    Rd.tlCoeffNorm p s q coef < ⊤ :=
  _root_.Rd.memTriebelLizorkin_iff_atomic

public theorem problem_memSobolev_bessel_iff_memTriebelLizorkinDistr.{u_1} :
    ∀ {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      {p : ENNReal} [Fact (1 ≤ p)] [Nontrivial V],
      1 < p →
        p ≠ ⊤ →
          ∀ (s : ℝ) (u : TemperedDistribution V ℂ),
            TemperedDistribution.MemSobolev s p u ↔ Rd.MemTriebelLizorkinDistr p s 2 u :=
  _root_.Rd.memSobolev_bessel_iff_memTriebelLizorkinDistr

public theorem problem_besov_iff_coeff_d4 :
    ∀ {p : ENNReal} [Fact (1 ≤ p)],
      p ≠ ⊤ →
        ∀ {s : ℝ},
          0 < s →
            s < 2 - Real.logb 2 (1 + √3) →
              ∀ {q : ENNReal},
                1 ≤ q →
                  ∀ (f : ↥(MeasureTheory.Lp ℂ p MeasureTheory.MeasureSpace.volume)),
                    (‖f‖ₑ +
                          q.lqNorm fun (k : ℕ) ↦
                            ENNReal.dyadicWeight s k * Rd.lpModulus p 2 f k) <
                        ⊤ ↔
                      Daubechies.coeffNorm Daubechies.d4 p s q
                          f <
                        ⊤ :=
  _root_.Daubechies.besov_iff_coeff_d4

public theorem problem_memEMethod_stepCouple_iff_modulus :
    ∀ {p : ENNReal} {s : ℝ} {q : ENNReal},
      p ≠ 0 →
        p ≤ 1 →
          q ≠ 0 →
            0 < s →
              s < 1 / p.toReal →
                ∀ (f : ↥(MeasureTheory.Lp ℂ p Haar.vol)),
                  (Haar.stepCouple p).MemEMethod s q f ↔
                    (‖f‖ₑ +
                        q.lqNorm fun (k : ℕ) ↦
                          ENNReal.dyadicWeight s k * Interval.lpModulus p 1 f k) <
                      ⊤ :=
  _root_.Haar.memEMethod_stepCouple_iff_modulus

public theorem problem_memKMethod_reiteration.{u_1, u_2} :
    ∀ {X : Type u_1} {Y : Type u_2} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Y →L[ℝ] X}
      {θ₀ θ₁ η : ℝ} {q₀ q₁ q : ENNReal},
      0 < θ₀ →
        θ₀ < θ₁ →
          θ₁ < 1 →
            0 < η →
              η < 1 →
                1 ≤ q₀ →
                  1 ≤ q₁ →
                    1 ≤ q →
                      ∀ {f : X},
                        InterpCouple.MemKMethod
                            { norm0 := ApproximationScheme.kMethodNorm ι θ₀ q₀,
                              norm1 := ApproximationScheme.kMethodNorm ι θ₁ q₁ }
                            η q f ↔
                          ApproximationScheme.MemKMethod ι ((1 - η) * θ₀ + η * θ₁) q f :=
  _root_.ApproximationScheme.memKMethod_reiteration
