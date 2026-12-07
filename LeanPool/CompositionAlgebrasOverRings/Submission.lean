/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CompositionAlgebrasOverRings.Composition.RankOneTwoFourEight
public import LeanPool.CompositionAlgebrasOverRings.QuadraticForm.WittCancellation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rankAtStalk_classification.{u, v} :
    ∀ {k : Type u} {A : Type v} [CommRing.{u} k] [NonAssocRing.{v} A]
      [Module.{u, v} k A] [SMulCommClass.{u, v, v} k A A]
      [IsScalarTower.{u, v, v} k A A] [Module.Finite.{u, v} k A]
      [Module.Projective.{u, v} k A] {C : ConicAlgebra.{u, v} k A}
      [Nontrivial.{u} k],
      ConicAlgebra.IsComposition.{u, v, u} C →
        ∀ {r : ℕ},
          (Eq.{u + 1} (α := PrimeSpectrum.{u} k → ℕ) (Module.rankAtStalk.{u, v} A)
              fun (_x : PrimeSpectrum.{u} k) ↦ r) →
            (Eq.{1} r 1 ∧
                ∃ (e : LinearEquiv.{u, u, v, u} (RingHom.id.{u} k) A k),
                  Eq.{u + 1} ((e : A → k) 1) 1 ∧
                    ∀ (x y : A),
                      Eq.{u + 1} ((e : A → k) (HMul.hMul.{v, v, v} x y))
                        (HMul.hMul.{u, u, u} (α := k) (β := k) ((e : A → k) x : k)
                          ((e : A → k) y : k))) ∨
              (Eq.{1} r 2 ∧
                  (∀ (x y : A),
                      Eq.{v + 1} (HMul.hMul.{v, v, v} x y) (HMul.hMul.{v, v, v} y x)) ∧
                    (∀ (x y z : A),
                        Eq.{v + 1} (HMul.hMul.{v, v, v} (HMul.hMul.{v, v, v} x y) z)
                          (HMul.hMul.{v, v, v} x (HMul.hMul.{v, v, v} y z))) ∧
                      ∃ (x : A), Ne.{v + 1} ((ConicAlgebra.conj.{u, v} C : A → A) x) x) ∨
                (Eq.{1} r 4 ∧
                    (∀ (x y z : A),
                        Eq.{v + 1} (HMul.hMul.{v, v, v} (HMul.hMul.{v, v, v} x y) z)
                          (HMul.hMul.{v, v, v} x (HMul.hMul.{v, v, v} y z))) ∧
                      ¬∀ (x y : A),
                          Eq.{v + 1} (HMul.hMul.{v, v, v} x y) (HMul.hMul.{v, v, v} y x)) ∨
                  Eq.{1} r 8 ∧
                    IsAlternative.{v} A ∧
                      ¬∀ (x y z : A),
                          Eq.{v + 1} (HMul.hMul.{v, v, v} (HMul.hMul.{v, v, v} x y) z)
                            (HMul.hMul.{v, v, v} x (HMul.hMul.{v, v, v} y z)) :=
  _root_.ConicAlgebra.IsComposition.rankAtStalk_classification

public theorem problem_cancel.{u, v₁, v₂, v₃} :
    ∀ {R : Type u} [CommRing.{u} R] {M₁ : Type v₁} [AddCommGroup.{v₁} M₁]
      [Module.{u, v₁} R M₁] {M₂ : Type v₂} [AddCommGroup.{v₂} M₂]
      [Module.{u, v₂} R M₂],
      IsLGRing.{u} R →
        ∀ {M₃ : Type v₃} [AddCommGroup.{v₃} M₃] [Module.{u, v₃} R M₃]
          [Module.Finite.{u, v₃} R M₃] [Module.Projective.{u, v₃} R M₃]
          [Module.Finite.{u, v₂} R M₂] [Module.Projective.{u, v₂} R M₂]
          {q₁ : QuadraticForm.{u, v₁} R M₁} {q₂ : QuadraticForm.{u, v₂} R M₂}
          {q₃ : QuadraticForm.{u, v₃} R M₃},
          QuadraticForm.IsGPRNonsingular.{u, v₂, u} q₂ →
            QuadraticForm.IsGPRRegular.{u, v₃} q₃ →
              Nonempty.{max (max (v₁ + 1) (v₃ + 1)) ((max v₂ v₃) + 1)}
                  (QuadraticMap.IsometryEquiv.{u, max v₁ v₃, max v₂ v₃, u}
                    (QuadraticMap.prod.{u, v₁, v₃, u} q₁ q₃)
                    (QuadraticMap.prod.{u, v₂, v₃, u} q₂ q₃)) →
                Nonempty.{max (v₁ + 1) (v₂ + 1)}
                  (QuadraticMap.IsometryEquiv.{u, v₁, v₂, u} q₁ q₂) :=
  _root_.QuadraticForm.cancel
