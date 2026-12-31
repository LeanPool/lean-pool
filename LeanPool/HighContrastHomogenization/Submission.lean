/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HighContrastHomogenization.MainResults
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open HCPolySupport MeasureTheory HCPolySupport.HighContrast

public theorem problem_polynomial_homogenization :
    ∀ (d : ℕ), 2 ≤ d →
    ∃ (cd : ℝ) (C₀ : ℝ → ℝ → ℝ → ℝ), 0 < cd ∧
      (∀ s₀ ρ Rad : ℝ, 0 < C₀ s₀ ρ Rad) ∧
      ∀ g : ℝ, g ∈ Set.Ico (0 : ℝ) 1 →
        ∃ (C cSrc κ : ℝ) (C₁ : ℝ → ℝ),
          0 < C ∧ 0 < cSrc ∧ 0 < κ ∧ (∀ ϑ : ℝ, 0 < C₁ ϑ) ∧
          ∀ (P : Measure (CoeffSpace d)) (E : BlockMat d) (Ψ : ℝ → ℝ) (K : ℝ)
            (S : CoeffSpace d → ℝ),
            IsProbabilityMeasure P →
            IsStationaryLaw P →
            IsUnitRangeLaw P →
            CoarseEllipticityDagger P g E Ψ K S →
            ∃ (abar : Mat d) (Lpoly : ℝ) (X : CoeffSpace d → ℝ)
              (Phi : Vec d → CoeffSpace d → Vec d → ℝ)
              (gradPhi : Vec d → CoeffSpace d → Vec d → Vec d),
              1 ≤ Lpoly ∧
              Measurable X ∧
              (∀ a, 1 ≤ X a) ∧
              -- the family is linear in the slope
              (∀ (c : ℝ) (e e' : Vec d) (a : CoeffSpace d),
                gradPhi (c • e + e') a
                  =ᵐ[volume] fun x => c • gradPhi e a x + gradPhi e' a x) ∧
              -- and stationary under integer translations
              (∀ (z : Fin d → ℤ) (e : Vec d) (a : CoeffSpace d),
                gradPhi e (translateCoeff z a)
                  =ᵐ[volume] fun x =>
                    gradPhi e a (x + Source.AKL.intTranslation z)) ∧
              -- the polynomial length of `e.random.scale.tail`
              Lpoly ≤ (2 + aspectRatio E * K) ^ C ∧
              -- and its two-part tail `e.random.scale.tail`
              (∀ t : ℝ, 1 ≤ t →
                P.real {a | C * Lpoly * t ≤ X a} ≤
                  Real.exp (-cd * t ^ ((d : ℝ) - 2 * g)) + (Ψ (cSrc * t))⁻¹) ∧
              -- the symmetric part of the homogenized matrix is positive definite
              (∀ x : Vec d, x ≠ 0 →
                0 < vecDot x (matVecMul (symmPart abar) x)) ∧
              ∃ Ωend : Set (CoeffSpace d),
                MeasurableSet Ωend ∧
                P.real Ωend = 1 ∧
                (∀ z : Fin d → ℤ, translateCoeff z ⁻¹' Ωend = Ωend) ∧
                -- (1) Dirichlet homogenization, `e.random.dirichlet`
                (∀ s₀ : ℝ, s₀ ∈ Set.Ico ((1 + g) / 4) (1 / 2 : ℝ) →
                    ∀ (ρ Rad : ℝ) (U : Set (Vec d)),
                      (∃ j : ℤ, ∃ z : Vec d,
                        U = (fun x : Vec d =>
                          z + matVecMul (matSqrt (symmPart abar)) x) ''
                            openCubeSet (originCube d j)) →
                      HasBallSandwich
                        (matImage ((matSqrt (symmPart abar))⁻¹) U) ρ Rad →
                      U ⊆ ellipsoid abar 1 →
                      ellipsoid abar (1 / (3 * Real.sqrt (d : ℝ))) ⊆ U →
                        ∀ a ∈ Ωend, ∀ ε : ℝ, 0 < ε → X a ≤ ε⁻¹ →
                          ∀ g₀ : H1Function U,
                            (∃ Lg : ℝ, ∀ᵐ x ∂volume.restrict U,
                              |g₀.toFun x| +
                                Real.sqrt (vecNormSq (g₀.grad x)) ≤ Lg) →
                            hsNormSq U s₀ g₀.grad ≠ ⊤ →
                            ∀ h : H1Function U,
                              MemAffineH10 U g₀ h →
                              IsWeakSolutionOn (fun _ => abar) U h.grad →
                              ∀ (uFun : Vec d → ℝ) (uGrad : Vec d → Vec d),
                                MemH1a0 (scaledCoeff ε a) U
                                  (fun x => uFun x - g₀.toFun x)
                                  (fun x => uGrad x - g₀.grad x) →
                                IsWeakSolutionOn (scaledCoeff ε a) U uGrad →
                                negSobolevNorm U s₀
                                    (fun x => matVecMul (matSqrt (symmPart abar))
                                      (uGrad x - h.grad x)) +
                                  negSobolevNorm U s₀
                                    (fun x => matVecMul (matSqrt (symmPart abar))⁻¹
                                      (matVecMul (scaledCoeff ε a x - skewPart abar)
                                          (uGrad x) -
                                        matVecMul (symmPart abar) (h.grad x))) ≤
                                  ENNReal.ofReal (C₀ s₀ ρ Rad * (ε * X a) ^ κ) *
                                    hsNormSq U s₀
                                        (fun x => matVecMul
                                          (matSqrt (symmPart abar)) (g₀.grad x)) ^
                                      (1 / 2 : ℝ)) ∧
                -- (2a) the corrector equation of `e.random.corrector`
                (∀ a ∈ Ωend, ∀ e : Vec d,
                  HasWeakGradientOn Set.univ (Phi e a) (gradPhi e a) ∧
                    IsWeakSolutionOn (fun x => a.val x) Set.univ
                      (fun x => e + gradPhi e a x)) ∧
                -- (2b) the corrector estimate `e.random.corrector`, with the
                -- inverse-radius factor written on each summand rather than
                -- absorbed into the constant
                (∀ a ∈ Ωend, ∀ e : Vec d, ∀ r : ℝ, X a ≤ r →
                  ENNReal.ofReal r⁻¹ *
                      negOneNorm (ellipsoid abar r)
                        (fun x => matVecMul (matSqrt (symmPart abar))
                          (gradPhi e a x)) +
                    ENNReal.ofReal r⁻¹ *
                      negOneNorm (ellipsoid abar r)
                        (fun x => matVecMul (matSqrt (symmPart abar))⁻¹
                          (matVecMul (a.val x - skewPart abar)
                              (e + gradPhi e a x) -
                            matVecMul (symmPart abar) e)) ≤
                    ENNReal.ofReal
                      (C * Real.sqrt (vecDot e (matVecMul (symmPart abar) e)) *
                        (r / X a) ^ (-κ))) ∧
                -- (3) the Liouville classification for the growth condition
                -- `e.random.liouville.growth`, as a double inclusion
                (∀ a ∈ Ωend, ∀ ϑ : ℝ, ϑ ∈ Set.Ioo (0 : ℝ) 1 →
                  (∀ (v : Vec d → ℝ) (Dv : Vec d → Vec d),
                    MemLiouvilleClass (fun x => a.val x) ϑ v Dv →
                    ∃ (e : Vec d) (c : ℝ),
                      v =ᵐ[volume] fun x => vecDot e x + Phi e a x + c) ∧
                  (∀ (e : Vec d) (c : ℝ),
                    MemLiouvilleClass (fun x => a.val x) ϑ
                      (fun x => vecDot e x + Phi e a x + c)
                      (fun x => e + gradPhi e a x))) ∧
                -- (4) the large-scale energy estimate `e.random.energy` and
                -- (5) the large-scale regularity estimate `e.random.regularity`
                (∀ a ∈ Ωend, ∀ R : ℝ, X a ≤ R →
                  ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d),
                    MemH1a (fun x => a.val x) (ellipsoid abar R) u Du →
                    IsWeakSolutionOn (fun x => a.val x) (ellipsoid abar R) Du →
                    (∀ r : ℝ, r ∈ Set.Icc (X a) R →
                      weightedGradNorm (fun x => a.val x) (ellipsoid abar r) Du ≤
                        ENNReal.ofReal C *
                          weightedGradNorm (fun x => a.val x)
                            (ellipsoid abar R) Du) ∧
                    (∀ ϑ : ℝ, ϑ ∈ Set.Ioo (0 : ℝ) 1 →
                      ∃ e : Vec d, ∀ r : ℝ, r ∈ Set.Icc (X a) R →
                        weightedGradNorm (fun x => a.val x) (ellipsoid abar r)
                            (fun x => Du x - (e + gradPhi e a x)) ≤
                          ENNReal.ofReal (C₁ ϑ * (r / R) ^ ϑ) *
                            weightedGradNorm (fun x => a.val x)
                              (ellipsoid abar R) Du)) :=
  _root_.HCPoly.polynomial_homogenization
