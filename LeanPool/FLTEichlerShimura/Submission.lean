/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FLTEichlerShimura.Theorems.Thm_HeckeEis_exists_eichlerShimura_heckeEquivariant
public import LeanPool.FLTEichlerShimura.Theorems.Thm_ModularCurve_explicitFunctionFieldModels
public import LeanPool.FLTEichlerShimura.Theorems.Thm_ModularCurve_twelve_mul_genusFF_laurentBaseChange_gamma1_add_six_mul_natCard_doubleCoset_eq_index_add_twelve_of_isAlgClosed
public import LeanPool.FLTEichlerShimura.Theorems.Thm_WeierstrassCurve_isogenyEnd_eq_zsmul_of_transcendental_j
public import LeanPool.FLTEichlerShimura.Theorems.Thm_WeierstrassCurve_tateModuleRep_charpoly_frobenius
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_eichlerShimura_heckeEquivariant :
    ∀ (N : Nat) [NeZero N] (n : Nat),
      Exists
        fun
          (ES :
            LinearMap (RingHom.id Complex)
              (CuspForm
                (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                  (CongruenceSubgroup.Gamma0 N))
                (HAdd.hAdd (↑n : Int) 2))
              (HeckeEis.coeffH1par
                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))) ↦
        Exists
          fun
            (ESbar :
              LinearMap (starRingEnd Complex)
                (CuspForm
                  (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                    (CongruenceSubgroup.Gamma0 N))
                  (HAdd.hAdd (↑n : Int) 2))
                (HeckeEis.coeffH1par
                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))) ↦
          Exists
            fun
              (T :
                (ℓ : Nat) →
                  Nat.Prime ℓ →
                    LinearMap (RingHom.id Complex)
                      (HeckeEis.coeffH1par
                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                      (HeckeEis.coeffH1par
                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))) ↦
            And
              (Function.Injective (α :=
                CuspForm
                  (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                    (CongruenceSubgroup.Gamma0 N))
                  (HAdd.hAdd (↑n : Int) 2))
                (β :=
                HeckeEis.coeffH1par
                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                (⇑ES :
                  CuspForm
                      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                        (CongruenceSubgroup.Gamma0 N))
                      (HAdd.hAdd (↑n : Int) 2) →
                    HeckeEis.coeffH1par
                      (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                        (Subgroup.subtype (CongruenceSubgroup.Gamma0 N)))))
              (And
                (Function.Injective (α :=
                  CuspForm
                    (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                      (CongruenceSubgroup.Gamma0 N))
                    (HAdd.hAdd (↑n : Int) 2))
                  (β :=
                  HeckeEis.coeffH1par
                    (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                      (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                  (⇑ESbar :
                    CuspForm
                        (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                          (CongruenceSubgroup.Gamma0 N))
                        (HAdd.hAdd (↑n : Int) 2) →
                      HeckeEis.coeffH1par
                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N)))))
                (And (IsCompl (LinearMap.range ES) (LinearMap.range ESbar))
                  (And
                    (∀ (ℓ : Nat) (hℓ : Nat.Prime ℓ)
                      (z :
                        Subtype
                          fun
                            (x :
                              (Subtype fun (x : Matrix.SpecialLinearGroup (Fin 2) Int) ↦
                                  Membership.mem (CongruenceSubgroup.Gamma0 N) x) →
                                Subtype fun (x : MvPolynomial (Fin 2) Complex) ↦
                                  Membership.mem (γ :=
                                    Submodule Complex (MvPolynomial (Fin 2) Complex))
                                    (HeckeEis.BinaryForm Complex n) x) ↦
                          Membership.mem
                            (HeckeEis.coeffParabolicCocycles
                              (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                            x),
                      Exists
                        fun
                          (w :
                            Subtype
                              fun
                                (x :
                                  (Subtype fun (x : Matrix.SpecialLinearGroup (Fin 2) Int) ↦
                                      Membership.mem (CongruenceSubgroup.Gamma0 N) x) →
                                    Subtype fun (x : MvPolynomial (Fin 2) Complex) ↦
                                      Membership.mem (γ :=
                                        Submodule Complex (MvPolynomial (Fin 2) Complex))
                                        (HeckeEis.BinaryForm Complex n) x) ↦
                              Membership.mem
                                (HeckeEis.coeffParabolicCocycles
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                x) ↦
                        And
                          (Eq
                            (↑w :
                              (Subtype fun (x : Matrix.SpecialLinearGroup (Fin 2) Int) ↦
                                  Membership.mem (CongruenceSubgroup.Gamma0 N) x) →
                                Subtype fun (x : MvPolynomial (Fin 2) Complex) ↦
                                  Membership.mem (HeckeEis.BinaryForm Complex n) x)
                            (@HeckeEis.coeffHeckeFun N ℓ { out := Nat.Prime.ne_zero hℓ } _ _ _ _ _
                              (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                (Subgroup.subtype (CongruenceSubgroup.Gamma0 N)))
                              (HeckeEis.binaryFormAlphaAdj Complex n ℓ)
                              (↑z :
                                (Subtype fun (x : Matrix.SpecialLinearGroup (Fin 2) Int) ↦
                                    Membership.mem (CongruenceSubgroup.Gamma0 N) x) →
                                  Subtype fun (x : MvPolynomial (Fin 2) Complex) ↦
                                    Membership.mem (HeckeEis.BinaryForm Complex n) x)))
                          (Eq (α :=
                            HeckeEis.coeffH1par
                              (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                            ((T ℓ hℓ :
                                  HeckeEis.coeffH1par
                                      (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                        (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) →
                                    HeckeEis.coeffH1par
                                      (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                        (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                ((HeckeEis.coeffH1parMk
                                      (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                        (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) :
                                    (Subtype
                                        fun
                                          (x :
                                            (Subtype
                                                fun (x : Matrix.SpecialLinearGroup (Fin 2) Int) ↦
                                                Membership.mem (CongruenceSubgroup.Gamma0 N) x) →
                                              Subtype fun (x : MvPolynomial (Fin 2) Complex) ↦
                                                Membership.mem (HeckeEis.BinaryForm Complex n)
                                                  x) ↦
                                        Membership.mem
                                          (HeckeEis.coeffParabolicCocycles
                                            (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                              (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                          x) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  z) :
                              HeckeEis.coeffH1par
                                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                            ((HeckeEis.coeffH1parMk
                                    (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                      (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) :
                                  (Subtype
                                      fun
                                        (x :
                                          (Subtype
                                              fun (x : Matrix.SpecialLinearGroup (Fin 2) Int) ↦
                                              Membership.mem (CongruenceSubgroup.Gamma0 N) x) →
                                            Subtype fun (x : MvPolynomial (Fin 2) Complex) ↦
                                              Membership.mem (HeckeEis.BinaryForm Complex n) x) ↦
                                      Membership.mem
                                        (HeckeEis.coeffParabolicCocycles
                                          (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                            (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                        x) →
                                    HeckeEis.coeffH1par
                                      (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                        (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                w :
                              HeckeEis.coeffH1par
                                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))))
                    (And
                      (∀ (ℓ : Nat) (hℓ : Nat.Prime ℓ) (hℓN : Not (Dvd.dvd ℓ N)),
                        And
                          (∀
                            (f :
                              CuspForm
                                (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                  (CongruenceSubgroup.Gamma0 N))
                                (HAdd.hAdd (↑n : Int) 2)),
                            Eq (α :=
                              HeckeEis.coeffH1par
                                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((T ℓ hℓ :
                                    HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((ES :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        HeckeEis.coeffH1par
                                          (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                            (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((ES :
                                    CuspForm
                                        (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                          (CongruenceSubgroup.Gamma0 N))
                                        (HAdd.hAdd (↑n : Int) 2) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((CuspForm.heckeTLin (HAdd.hAdd (↑n : Int) 2) hℓ hℓN :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N)))))
                          (∀
                            (f :
                              CuspForm
                                (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                  (CongruenceSubgroup.Gamma0 N))
                                (HAdd.hAdd (↑n : Int) 2)),
                            Eq (α :=
                              HeckeEis.coeffH1par
                                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((T ℓ hℓ :
                                    HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((ESbar :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        HeckeEis.coeffH1par
                                          (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                            (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((ESbar :
                                    CuspForm
                                        (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                          (CongruenceSubgroup.Gamma0 N))
                                        (HAdd.hAdd (↑n : Int) 2) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((CuspForm.heckeTLin (HAdd.hAdd (↑n : Int) 2) hℓ hℓN :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))))
                      (∀ (ℓ : Nat) (hℓ : Nat.Prime ℓ) (hℓN : Dvd.dvd ℓ N),
                        And
                          (∀
                            (f :
                              CuspForm
                                (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                  (CongruenceSubgroup.Gamma0 N))
                                (HAdd.hAdd (↑n : Int) 2)),
                            Eq (α :=
                              HeckeEis.coeffH1par
                                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((T ℓ hℓ :
                                    HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((ES :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        HeckeEis.coeffH1par
                                          (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                            (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((ES :
                                    CuspForm
                                        (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                          (CongruenceSubgroup.Gamma0 N))
                                        (HAdd.hAdd (↑n : Int) 2) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((CuspForm.heckeULin (HAdd.hAdd (↑n : Int) 2) hℓN :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N)))))
                          (∀
                            (f :
                              CuspForm
                                (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                  (CongruenceSubgroup.Gamma0 N))
                                (HAdd.hAdd (↑n : Int) 2)),
                            Eq (α :=
                              HeckeEis.coeffH1par
                                (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                  (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((T ℓ hℓ :
                                    HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((ESbar :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        HeckeEis.coeffH1par
                                          (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                            (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                              ((ESbar :
                                    CuspForm
                                        (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                          (CongruenceSubgroup.Gamma0 N))
                                        (HAdd.hAdd (↑n : Int) 2) →
                                      HeckeEis.coeffH1par
                                        (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                          (Subgroup.subtype (CongruenceSubgroup.Gamma0 N))))
                                  ((CuspForm.heckeULin (HAdd.hAdd (↑n : Int) 2) hℓN :
                                      CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2) →
                                        CuspForm
                                          (Subgroup.map (Matrix.SpecialLinearGroup.mapGL Real)
                                            (CongruenceSubgroup.Gamma0 N))
                                          (HAdd.hAdd (↑n : Int) 2))
                                    f) :
                                HeckeEis.coeffH1par
                                  (MonoidHom.comp (HeckeEis.binaryFormRepSL Complex n)
                                    (Subgroup.subtype (CongruenceSubgroup.Gamma0 N)))))))))) :=
  _root_.HeckeEis.exists_eichlerShimura_heckeEquivariant

public theorem problem_tateModuleRep_charpoly_frobenius :
    ∀ (W : WeierstrassCurve Int) (p : Nat) [Fact (Nat.Prime p)]
      (hcard :
        ∀ (n : Nat),
          Eq
            (Nat.card
              (Subtype
                fun
                  (x :
                    WeierstrassCurve.Affine.Point (R := AlgebraicClosure Rat)
                      (WeierstrassCurve.Affine.baseChange
                        (WeierstrassCurve.map W (Int.castRingHom Rat)) (AlgebraicClosure Rat))) ↦
                Membership.mem (γ :=
                  Submodule Int
                    (WeierstrassCurve.Affine.Point (R := AlgebraicClosure Rat)
                      (WeierstrassCurve.Affine.baseChange
                        (WeierstrassCurve.map W (Int.castRingHom Rat)) (AlgebraicClosure Rat))))
                  (Submodule.torsionBy Int
                    (WeierstrassCurve.Affine.Point (R := AlgebraicClosure Rat)
                      (WeierstrassCurve.Affine.baseChange
                        (WeierstrassCurve.map W (Int.castRingHom Rat)) (AlgebraicClosure Rat)))
                    (↑(HPow.hPow p n) : Int))
                  x))
            (HPow.hPow (HPow.hPow p n) 2))
      (ℓ : Nat),
      Nat.Prime ℓ →
        WeierstrassCurve.IsGoodPrimeFor W ℓ →
          Ne ℓ p →
            ∀ (A : ValuationSubring (AlgebraicClosure Rat)),
              ValuationSubring.LiesOverPrime A ℓ →
                ∀ (σ : AlgEquiv Rat (AlgebraicClosure Rat) (AlgebraicClosure Rat)),
                  ValuationSubring.IsFrobeniusAt A σ ℓ →
                    Eq
                      (LinearMap.charpoly (M :=
                        GaloisRepAdic.V (A := PadicInt p)
                          (WeierstrassCurve.tateModuleRep
                            (WeierstrassCurve.map W (Int.castRingHom Rat)) p hcard))
                        ((GaloisRepAdic.ρ
                              (WeierstrassCurve.tateModuleRep
                                (WeierstrassCurve.map W (Int.castRingHom Rat)) p hcard) :
                            AlgEquiv Rat (AlgebraicClosure Rat) (AlgebraicClosure Rat) →
                              Module.End (PadicInt p)
                                (GaloisRepAdic.V
                                  (WeierstrassCurve.tateModuleRep
                                    (WeierstrassCurve.map W (Int.castRingHom Rat)) p hcard)))
                          σ))
                      (HAdd.hAdd
                        (HSub.hSub (HPow.hPow (α := Polynomial (PadicInt p)) Polynomial.X 2)
                          (HMul.hMul (α := Polynomial (PadicInt p))
                            ((Polynomial.C : PadicInt p → Polynomial (PadicInt p))
                              (↑(WeierstrassCurve.apOfModel W ℓ) : PadicInt p))
                            Polynomial.X))
                        ((Polynomial.C : PadicInt p → Polynomial (PadicInt p)) (↑ℓ : PadicInt
                          p))) :=
  _root_.WeierstrassCurve.tateModuleRep_charpoly_frobenius

public theorem problem_isogenyEnd_eq_zsmul_of_transcendental_j.{u_1} :
    ∀ {F : Type u_1} [Field F] [DecidableEq F] [IsAlgClosed F]
      [CharZero F] (W : WeierstrassCurve F) [WeierstrassCurve.IsElliptic W],
      Transcendental Rat (WeierstrassCurve.j W) →
        ∀ (D : WeierstrassCurve.Affine.IsogenyEndDatum (WeierstrassCurve.toAffine W)),
          Exists fun (m : Int) ↦
            ∀ (P : WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine W)),
              Eq
                ((WeierstrassCurve.isogenyPointEnd W D :
                    WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine W) →
                      WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine W))
                  P)
                (HSMul.hSMul m P) :=
  _root_.WeierstrassCurve.isogenyEnd_eq_zsmul_of_transcendental_j

public theorem problem_x0_modularPolynomialPresentation :
    ∀ (N : Nat) [NeZero N],
      Exists fun (data : ModularCurve.ModularPolynomialData N) ↦
        And (ModularCurve.PhiIrreducible data)
          (Exists
            fun
              (e :
                AlgEquiv Rat (AdjoinRoot (ModularCurve.ModularPolynomialData.toRatFunc data))
                  (Subtype fun (x : LaurentSeries Rat) ↦
                    Membership.mem (γ := IntermediateField Rat (LaurentSeries Rat))
                      (ModularCurve.qExpFunctionFieldC Rat (CongruenceSubgroup.Gamma0 N)) x)) ↦
            And
              (Eq
                (↑((e :
                        AdjoinRoot (ModularCurve.ModularPolynomialData.toRatFunc data) →
                          Subtype fun (x : LaurentSeries Rat) ↦
                            Membership.mem
                              (ModularCurve.qExpFunctionFieldC Rat (CongruenceSubgroup.Gamma0 N))
                              x)
                      ((Algebra.algebraMap (RatFunc Rat)
                            (AdjoinRoot (ModularCurve.ModularPolynomialData.toRatFunc data)) :
                          RatFunc Rat →
                            AdjoinRoot (ModularCurve.ModularPolynomialData.toRatFunc data))
                        RatFunc.X)) :
                  LaurentSeries Rat)
                ModularCurve.jq)
              (Eq
                (↑((e :
                        AdjoinRoot (ModularCurve.ModularPolynomialData.toRatFunc data) →
                          Subtype fun (x : LaurentSeries Rat) ↦
                            Membership.mem
                              (ModularCurve.qExpFunctionFieldC Rat (CongruenceSubgroup.Gamma0 N))
                              x)
                      (AdjoinRoot.root (ModularCurve.ModularPolynomialData.toRatFunc data))) :
                  LaurentSeries Rat)
                (ModularCurve.jqN N))) :=
  _root_.ModularCurve.x0_modularPolynomialPresentation

public theorem problem_frickeFunctionFieldModel.{u_1} :
    ∀ (N : Nat) [NeZero N] (K : Type u_1) [Field K] [Algebra Complex K]
      [
        Algebra
          (Subtype fun (x : UpperHalfPlane → Complex) ↦
            Membership.mem (ModularCurve.LevelN.ring N) x)
          K]
      [IsScalarTower Complex
          (Subtype fun (x : UpperHalfPlane → Complex) ↦
            Membership.mem (ModularCurve.LevelN.ring N) x)
          K]
      [IsFractionRing
          (Subtype fun (x : UpperHalfPlane → Complex) ↦
            Membership.mem (ModularCurve.LevelN.ring N) x)
          K],
      And (ModularCurve.LevelN.FrickeGeneration N)
        (Exists
          fun
            (hst :
              ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) Int) (f : UpperHalfPlane → Complex),
                Membership.mem (ModularCurve.LevelN.ring N) f →
                  Membership.mem (ModularCurve.LevelN.ring N) fun (τ : UpperHalfPlane) ↦
                    f (HSMul.hSMul γ τ)) ↦
          Exists
            fun (σ : MonoidHom (Matrix.SpecialLinearGroup (Fin 2) Int) (AlgEquiv Complex K K)) ↦
            And
              (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) Int) (f : UpperHalfPlane → Complex)
                (hf : Membership.mem (ModularCurve.LevelN.ring N) f),
                Eq (α := K)
                  ((((σ : Matrix.SpecialLinearGroup (Fin 2) Int → AlgEquiv Complex K K) γ :
                          AlgEquiv Complex K K) :
                        K → K)
                      ((Algebra.algebraMap
                              (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                Membership.mem (ModularCurve.LevelN.ring N) x)
                              K :
                            (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                Membership.mem (ModularCurve.LevelN.ring N) x) →
                              K)
                          (⟨f, hf⟩ :
                            Subtype fun (x : UpperHalfPlane → Complex) ↦
                              Membership.mem (ModularCurve.LevelN.ring N) x) :
                        K) :
                    K)
                  ((Algebra.algebraMap
                          (Subtype fun (x : UpperHalfPlane → Complex) ↦
                            Membership.mem (ModularCurve.LevelN.ring N) x)
                          K :
                        (Subtype fun (x : UpperHalfPlane → Complex) ↦
                            Membership.mem (ModularCurve.LevelN.ring N) x) →
                          K)
                      (⟨fun (τ : UpperHalfPlane) ↦ f (HSMul.hSMul (Inv.inv γ) τ),
                          hst (Inv.inv γ) f hf⟩ :
                        Subtype fun (x : UpperHalfPlane → Complex) ↦
                          Membership.mem (ModularCurve.LevelN.ring N) x) :
                    K))
              (And
                (Eq (MonoidHom.ker σ)
                  (Max.max (CongruenceSubgroup.Gamma N) (Subgroup.zpowers (-1))))
                (And
                  (Eq (IntermediateField.fixedField (MonoidHom.range σ))
                    (IntermediateField.adjoin Complex
                      (Singleton.singleton (α := K)
                        ((Algebra.algebraMap
                                (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                  Membership.mem (ModularCurve.LevelN.ring N) x)
                                K :
                              (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                  Membership.mem (ModularCurve.LevelN.ring N) x) →
                                K)
                            (ModularCurve.LevelN.jGen N) :
                          K))))
                  (And
                    (Transcendental Complex (A := K)
                      ((Algebra.algebraMap
                              (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                Membership.mem (ModularCurve.LevelN.ring N) x)
                              K :
                            (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                Membership.mem (ModularCurve.LevelN.ring N) x) →
                              K)
                          (ModularCurve.LevelN.jGen N) :
                        K))
                    (And
                      (FiniteDimensional
                        (Subtype fun (x : K) ↦
                          Membership.mem (γ := IntermediateField Complex K)
                            (IntermediateField.adjoin Complex
                              (Singleton.singleton (α := K)
                                ((Algebra.algebraMap
                                        (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                          Membership.mem (ModularCurve.LevelN.ring N) x)
                                        K :
                                      (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                          Membership.mem (ModularCurve.LevelN.ring N) x) →
                                        K)
                                    (ModularCurve.LevelN.jGen N) :
                                  K)))
                            x)
                        K)
                      (And
                        (Eq
                          (Module.finrank
                            (Subtype fun (x : K) ↦
                              Membership.mem (γ := IntermediateField Complex K)
                                (IntermediateField.adjoin Complex
                                  (Singleton.singleton (α := K)
                                    ((Algebra.algebraMap
                                            (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                              Membership.mem (ModularCurve.LevelN.ring N) x)
                                            K :
                                          (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                              Membership.mem (ModularCurve.LevelN.ring N) x) →
                                            K)
                                        (ModularCurve.LevelN.jGen N) :
                                      K)))
                                x)
                            K)
                          (Subgroup.index
                            (Max.max (CongruenceSubgroup.Gamma N) (Subgroup.zpowers (-1)))))
                        (IsGalois
                          (Subtype fun (x : K) ↦
                            Membership.mem (γ := IntermediateField Complex K)
                              (IntermediateField.adjoin Complex
                                (Singleton.singleton (α := K)
                                  ((Algebra.algebraMap
                                          (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                            Membership.mem (ModularCurve.LevelN.ring N) x)
                                          K :
                                        (Subtype fun (x : UpperHalfPlane → Complex) ↦
                                            Membership.mem (ModularCurve.LevelN.ring N) x) →
                                          K)
                                      (ModularCurve.LevelN.jGen N) :
                                    K)))
                              x)
                          K))))))) :=
  _root_.ModularCurve.LevelN.frickeFunctionFieldModel

public theorem problem_genusFF_gamma1_formula_of_isAlgClosed.{u_1} :
    ∀ (K : Type u_1) [Field K] [Algebra Rat K] [IsAlgClosed K] (M : Nat)
      [NeZero M],
      LE.le 5 M →
        Eq
          (HAdd.hAdd
            (HMul.hMul 12
              (AlgebraicCurve.genusFF K
                (Subtype fun (x : LaurentSeries K) ↦
                  Membership.mem (γ := IntermediateField K (LaurentSeries K))
                    (ModularCurve.laurentBaseChange K
                      (ModularCurve.qExpFunctionFieldC Rat (CongruenceSubgroup.Gamma1 M)))
                    x)))
            (HMul.hMul 6
              (Nat.card
                (DoubleCoset.Quotient
                  (↑(CongruenceSubgroup.Gamma1 M) : Set (Matrix.SpecialLinearGroup (Fin 2) Int))
                  (↑(Max.max (Subgroup.zpowers ModularGroup.T) (Subgroup.zpowers (-1))) :
                    Set (Matrix.SpecialLinearGroup (Fin 2) Int))))))
          (HAdd.hAdd
            (Subgroup.index (Max.max (CongruenceSubgroup.Gamma1 M) (Subgroup.zpowers (-1)))) 12) :=
  _root_.ModularCurve.genusFF_gamma1_formula_of_isAlgClosed
