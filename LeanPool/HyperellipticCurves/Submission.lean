/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HyperellipticCurves.Count.Arithmetic
public import LeanPool.HyperellipticCurves.Count.NumberField
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_affine_rat_of_rank_le :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {F : Polynomial ℤ} {d : ℤ}
      (C : HyperellipticCurve ℚ) [C.IsOdd],
      ¬(↑p : ℤ) ∣ d →
        Polynomial.map (Int.castRingHom ℚ) F =
            (Polynomial.C : ℚ → Polynomial ℚ) (↑d : ℚ) * C.f →
          Squarefree (R := Polynomial (ZMod p))
              (Polynomial.map (Int.castRingHom (ZMod p)) F) →
            ∀ {r : ℕ},
              2 * r + 2 < p →
                ChabautyColeman.HypJac.rank ℚ C.f ≤ (↑r : Cardinal) →
                  r < C.genus →
                    Set.encard (α := ℚ × ℚ)
                          {q : ℚ × ℚ | q.2 ^ 2 = Polynomial.eval q.1 C.f} +
                        1 ≤
                      Set.encard (α := ZMod p × ZMod p)
                            {q : ZMod p × ZMod p |
                              (↑d : ZMod p) * q.2 ^ 2 =
                                Polynomial.eval q.1
                                  (Polynomial.map (Int.castRingHom (ZMod p)) F)} +
                          1 +
                        2 * (↑r : ℕ∞) :=
  _root_.ChabautyColeman.main_affine_rat_of_rank_le

public theorem problem_main_affine_numberField.{u_1, u_2} :
    ∀ {K : Type u_1} [Field K] {A : Type u_2} [CommRing A]
      [Algebra A K] [IsFractionRing A K] [IsDedekindDomain A]
      {v : IsDedekindDomain.HeightOneSpectrum A} [Module.Free ℤ A] [Module.Finite ℤ A]
      [CharZero K] (C : HyperellipticCurve K) [C.IsOdd]
      {fA : Polynomial ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v)},
      Polynomial.map
            (Algebra.algebraMap
              (↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v)) K)
            fA =
          C.f →
        Squarefree (R :=
            Polynomial
              (IsLocalRing.ResidueField
                ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v)))
            (Polynomial.map
              (IsLocalRing.residue
                ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v))
              fA) →
          ∀ {r : ℕ},
            2 * r + Ideal.ramificationIdx' (Ideal.under ℤ v.asIdeal) v.asIdeal + 1 <
                ringChar.{u_1}
                  (IsLocalRing.ResidueField
                    ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v)) →
              ChabautyColeman.HypJac.rank K C.f ≤ (↑r : Cardinal) →
                r < C.genus →
                  Set.encard.{u_1} (α := K × K)
                        {q : K × K | q.2 ^ 2 = Polynomial.eval q.1 C.f} +
                      1 ≤
                    Set.encard.{u_1} (α :=
                          IsLocalRing.ResidueField
                              ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K
                                  v) ×
                            IsLocalRing.ResidueField
                              ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K
                                  v))
                          {q :
                            IsLocalRing.ResidueField
                                ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
                                    K v) ×
                              IsLocalRing.ResidueField
                                ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
                                    K v) |
                            q.2 ^ 2 =
                              Polynomial.eval q.1
                                (Polynomial.map
                                  (IsLocalRing.residue
                                    ↥(IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
                                        K v))
                                  fA)} +
                        1 +
                      2 * (↑r : ℕ∞) :=
  _root_.ChabautyColeman.NumberFieldBase.main_affine_numberField

public theorem problem_ratPoints_finite_numberField.{u_1, u_2} :
    ∀ {K : Type u_1} [Field K] (A : Type u_2) [CommRing A]
      [Algebra A K] [IsFractionRing A K] [IsDedekindDomain A] [Module.Free ℤ A]
      [Module.Finite ℤ A] [CharZero K] (C : HyperellipticCurve K)
      [C.IsOdd],
      ChabautyColeman.HypJac.rank K C.f < (↑C.genus : Cardinal) →
        Set.Finite.{u_1} (α := K × K) {q : K × K | q.2 ^ 2 = Polynomial.eval q.1 C.f} :=
  _root_.ChabautyColeman.NumberFieldBase.ratPoints_finite_numberField
