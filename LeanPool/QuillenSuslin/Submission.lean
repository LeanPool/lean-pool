/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuillenSuslin.Bass
public import LeanPool.QuillenSuslin.Dilation
public import LeanPool.QuillenSuslin.Extended
public import LeanPool.QuillenSuslin.FreeMvPolynomial
public import LeanPool.QuillenSuslin.Glue
public import LeanPool.QuillenSuslin.Horrocks
public import LeanPool.QuillenSuslin.HorrocksLocal
public import LeanPool.QuillenSuslin.LittleHorrocks
public import LeanPool.QuillenSuslin.MonicLocalization
public import LeanPool.QuillenSuslin.QuillenIdeal
public import LeanPool.QuillenSuslin.QuillenLemmaTwo
public import LeanPool.QuillenSuslin.QuillenPatching
public import LeanPool.QuillenSuslin.QuillenPatchingMv
public import LeanPool.QuillenSuslin.SuslinFactorial
public import LeanPool.QuillenSuslin.Unimodular
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isPrincipalIdealRing_monicLocalization.{u} :
    ∀ (k : Type u) [CommRing k] [IsDomain k] [IsPrincipalIdealRing k],
      IsDomain.{u} (Localization (LeanPool.QuillenSuslin.monicSubmonoid k)) ∧
        IsPrincipalIdealRing.{u} (Localization (LeanPool.QuillenSuslin.monicSubmonoid k)) :=
  _root_.LeanPool.QuillenSuslin.isPrincipalIdealRing_monicLocalization

public theorem problem_isField_monicLocalization.{u} :
    ∀ (k : Type u) [Field k],
      IsField.{u} (Localization (LeanPool.QuillenSuslin.monicSubmonoid k)) :=
  _root_.LeanPool.QuillenSuslin.isField_monicLocalization

public theorem problem_isExtendedFrom_iff_evalZero.{u, v} :
    ∀ {A : Type u} [CommRing A] [Algebra (Polynomial A) A],
      Algebra.algebraMap (Polynomial A) A = Polynomial.evalRingHom 0 →
        ∀ (M : Type v) [AddCommGroup M] [Module.{u, v} (Polynomial A) M],
          LeanPool.QuillenSuslin.IsExtendedFrom A (Polynomial A) M ↔
            Nonempty
              (M ≃ₗ[Polynomial A]
                TensorProduct A (Polynomial A) (TensorProduct (Polynomial A) A M)) :=
  _root_.LeanPool.QuillenSuslin.isExtendedFrom_iff_evalZero

public theorem problem_exists_unit_lift_dilation.{u, w} :
    ∀ {A : Type u} [CommRing A] (R : Type w) [Ring R] [Algebra A R]
      (f : A) (θ : (Polynomial (TensorProduct A (Localization.Away f) R))ˣ),
      ∃ (k : ℕ),
        ∀ (g₁ g₂ : A),
          Membership.mem (γ := Ideal A) (Ideal.span {f ^ k}) (g₁ - g₂) →
            ∃ (ψ : (Polynomial R)ˣ),
              ((↑ψ : Polynomial R).coeff : ℕ → R) 0 = 1 ∧
                Polynomial.map
                      (Algebra.TensorProduct.includeRight : R →ₐ[A] TensorProduct A
                        (Localization.Away f) R)
                      (↑ψ : Polynomial R) *
                    Polynomial.eval₂ Polynomial.C
                      (HSMul.hSMul (β :=
                        Polynomial (TensorProduct A (Localization.Away f) R)) g₂
                        Polynomial.X)
                      (↑θ : Polynomial (TensorProduct A (Localization.Away f) R)) =
                  Polynomial.eval₂ Polynomial.C
                    (HSMul.hSMul (β := Polynomial (TensorProduct A (Localization.Away f) R))
                      g₁ Polynomial.X)
                    (↑θ : Polynomial (TensorProduct A (Localization.Away f) R)) :=
  _root_.LeanPool.QuillenSuslin.exists_unit_lift_dilation

public theorem problem_exists_finite_projective_glue.{u, v, w} :
    ∀ {R : Type u} [CommRing R] {f g : R} {Rf Rg Rfg : Type w} [CommRing Rf]
      [CommRing Rg] [CommRing Rfg] [Algebra R Rf]
      [Algebra R Rg] [Algebra R Rfg] [IsLocalization.Away f Rf]
      [IsLocalization.Away g Rg] [IsLocalization.Away (f * g) Rfg]
      [Algebra Rf Rfg] [Algebra Rg Rfg] [IsScalarTower R Rf Rfg]
      [IsScalarTower R Rg Rfg],
      IsCoprime f g →
        ∀ (M₁ M₂ : Type v) [AddCommGroup M₁] [Module Rf M₁]
          [Module.Finite Rf M₁] [Module.Projective Rf M₁] [AddCommGroup M₂]
          [Module Rg M₂] [Module.Finite Rg M₂] [Module.Projective Rg M₂]
          (_α : TensorProduct Rf Rfg M₁ ≃ₗ[Rfg] TensorProduct Rg Rfg M₂),
          ∃ (M : Type v) (_x : AddCommGroup M) (_x_1 : Module R M),
            Module.Finite R M ∧
              Module.Projective R M ∧
                Nonempty (TensorProduct R Rf M ≃ₗ[Rf] M₁) ∧
                  Nonempty (TensorProduct R Rg M ≃ₗ[Rg] M₂) :=
  _root_.LeanPool.QuillenSuslin.exists_finite_projective_glue

public theorem problem_exists_ideal_isExtendedAfter_away.{u, v} :
    ∀ {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M]
      [Module.{u, v} (Polynomial A) M]
      [Module.FinitePresentation.{u, v} (Polynomial A) M],
      ∃ (I : Ideal A),
        ∀ (a : A), a ∈ I ↔ LeanPool.QuillenSuslin.IsExtendedAfter A (Localization.Away a) M :=
  _root_.LeanPool.QuillenSuslin.exists_ideal_isExtendedAfter_away

public theorem problem_isExtendedFrom_of_forall_isMaximal.{u, v} :
    ∀ {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M]
      [Module.{u, v} (Polynomial A) M]
      [Module.FinitePresentation.{u, v} (Polynomial A) M],
      (∀ (m : Ideal A) [m.IsMaximal],
          LeanPool.QuillenSuslin.IsExtendedAfter A (Localization.AtPrime m) M) →
        LeanPool.QuillenSuslin.IsExtendedFrom A (Polynomial A) M :=
  _root_.LeanPool.QuillenSuslin.isExtendedFrom_of_forall_isMaximal

public theorem problem_isExtendedFrom_mvPolynomial_of_forall_isMaximal.{u, v} :
    ∀ {A : Type u} [CommRing A] (n : ℕ) (M : Type v) [AddCommGroup M]
      [Module.{u, v} (MvPolynomial (Fin n) A) M]
      [Module.FinitePresentation.{u, v} (MvPolynomial (Fin n) A) M],
      (∀ (m : Ideal A) [m.IsMaximal],
          LeanPool.QuillenSuslin.IsExtendedAfterMv A (Localization.AtPrime m) n M) →
        LeanPool.QuillenSuslin.IsExtendedFrom A (MvPolynomial (Fin n) A) M :=
  _root_.LeanPool.QuillenSuslin.isExtendedFrom_mvPolynomial_of_forall_isMaximal

public theorem problem_free_of_free_monicLocalization_of_isLocalRing.{u, v} :
    ∀ {A : Type u} [CommRing A] [IsLocalRing A] (P : Type v)
      [AddCommGroup P] [Module.{u, v} (Polynomial A) P]
      [Module.Finite.{u, v} (Polynomial A) P] [Module.Projective.{u, v} (Polynomial A) P],
      Module.Free (Localization (LeanPool.QuillenSuslin.monicSubmonoid A))
          (TensorProduct.{u, u, v} (Polynomial A)
            (Localization (LeanPool.QuillenSuslin.monicSubmonoid A)) P) →
        Module.Free.{u, v} (Polynomial A) P :=
  _root_.LeanPool.QuillenSuslin.free_of_free_monicLocalization_of_isLocalRing

public theorem problem_isExtendedFrom_of_isExtendedFrom_monicLocalization.{u, v} :
    ∀ {A : Type u} [CommRing A] (P : Type v) [AddCommGroup P]
      [Module.{u, v} (Polynomial A) P] [Module.Finite.{u, v} (Polynomial A) P]
      [Module.Projective.{u, v} (Polynomial A) P],
      LeanPool.QuillenSuslin.IsExtendedFrom A
          (Localization (LeanPool.QuillenSuslin.monicSubmonoid A))
          (TensorProduct.{u, u, v} (Polynomial A)
            (Localization (LeanPool.QuillenSuslin.monicSubmonoid A)) P) →
        LeanPool.QuillenSuslin.IsExtendedFrom A (Polynomial A) P :=
  _root_.LeanPool.QuillenSuslin.isExtendedFrom_of_isExtendedFrom_monicLocalization

public theorem problem_nonempty_linearEquiv_of_monicLocalization.{u, v} :
    ∀ {A : Type u} [CommRing A] (P Q : Type v) [AddCommGroup P]
      [Module A P] [Module.Finite A P] [Module.Projective A P]
      [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
      [Module.Projective A Q],
      Nonempty
          (TensorProduct A (Localization (LeanPool.QuillenSuslin.monicSubmonoid A))
              P ≃ₗ[Localization (LeanPool.QuillenSuslin.monicSubmonoid A)]
            TensorProduct A (Localization (LeanPool.QuillenSuslin.monicSubmonoid A)) Q) →
        Nonempty.{v + 1} (P ≃ₗ[A] Q) :=
  _root_.LeanPool.QuillenSuslin.nonempty_linearEquiv_of_monicLocalization

public theorem problem_free_of_free_monicLocalization.{u, v} :
    ∀ {A : Type u} [CommRing A] (P : Type v) [AddCommGroup P]
      [Module.{u, v} (Polynomial A) P] [Module.Finite.{u, v} (Polynomial A) P]
      [Module.Projective.{u, v} (Polynomial A) P],
      Module.Free (Localization (LeanPool.QuillenSuslin.monicSubmonoid A))
          (TensorProduct.{u, u, v} (Polynomial A)
            (Localization (LeanPool.QuillenSuslin.monicSubmonoid A)) P) →
        Module.Free.{u, v} (Polynomial A) P :=
  _root_.LeanPool.QuillenSuslin.free_of_free_monicLocalization

public theorem problem_free_mvPolynomial.{u, v} :
    ∀ (k : Type u) [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] (n : ℕ)
      (P : Type v) [AddCommGroup P]
      [Module.{u, v} (MvPolynomial (Fin n) k) P]
      [Module.Finite.{u, v} (MvPolynomial (Fin n) k) P]
      [Module.Projective.{u, v} (MvPolynomial (Fin n) k) P],
      Module.Free.{u, v} (MvPolynomial (Fin n) k) P :=
  _root_.LeanPool.QuillenSuslin.free_mvPolynomial

public theorem problem_isExtendedFrom_mvPolynomial.{u, v} :
    ∀ (B : Type u) [CommRing B] [IsDedekindDomain B] (n : ℕ) (P : Type v)
      [AddCommGroup P] [Module.{u, v} (MvPolynomial (Fin n) B) P]
      [Module.Finite.{u, v} (MvPolynomial (Fin n) B) P]
      [Module.Projective.{u, v} (MvPolynomial (Fin n) B) P],
      LeanPool.QuillenSuslin.IsExtendedFrom B (MvPolynomial (Fin n) B) P :=
  _root_.LeanPool.QuillenSuslin.isExtendedFrom_mvPolynomial

public theorem problem_exists_generalLinearGroup_col_eq_of_isUnimodular.{u} :
    ∀ (k : Type u) [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] (n m : ℕ)
      (v : Fin (m + 1) → MvPolynomial (Fin n) k),
      Module.IsUnimodular (MvPolynomial (Fin n) k) v →
        ∃ (g : GL (Fin (m + 1)) (MvPolynomial (Fin n) k)),
          ∀ (i : Fin (m + 1)),
            (↑g : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) k)) i 0 = v i :=
  _root_.LeanPool.QuillenSuslin.exists_generalLinearGroup_col_eq_of_isUnimodular

public theorem problem_exists_mulVec_eq_eval_zero.{u} :
    ∀ {A : Type u} [CommRing A] {n : ℕ} (f : Fin n → Polynomial A),
      Eq (α := Ideal (Polynomial A)) (Ideal.span (Set.range f)) ⊤ →
        ∀ (d : Fin n → ℕ),
          (∀ (i : Fin n), (f i).natDegree ≤ d i) →
            Eq.{u + 1} (α := Ideal A)
                (Ideal.span (Set.range fun (i : Fin n) ↦ ((f i).coeff : ℕ → A) (d i))) ⊤ →
              ∃ (g : GL (Fin n) (Polynomial A)),
                (↑g : Matrix (Fin n) (Fin n) (Polynomial A)).mulVec f = fun (i : Fin n) ↦
                  (Polynomial.C : A → Polynomial A) (Polynomial.eval 0 (f i)) :=
  _root_.LeanPool.QuillenSuslin.exists_mulVec_eq_eval_zero

public theorem problem_exists_specialLinearGroup_row_pow_of_perm.{u_1} :
    ∀ {R : Type u_1} [CommRing R] {r : ℕ},
      r ≠ 0 →
        ∀ (a : Fin (r + 1) → R),
          Eq (α := Ideal R) (Ideal.span (Set.range a)) ⊤ →
            ∀ (m : Fin (r + 1) → ℕ) (σ : Equiv.Perm (Fin (r + 1))),
              (∀ (i : Fin (r + 1)),
                  Max.max (r - (↑i : ℕ)) 1 ∣ m ((σ : Fin (r + 1) → Fin (r + 1)) i)) →
                ∃ (α : Matrix.SpecialLinearGroup (Fin (r + 1)) R),
                  ∀ (i : Fin (r + 1)),
                    (↑α : Matrix (Fin (r + 1)) (Fin (r + 1)) R) 0 i = a i ^ m i :=
  _root_.LeanPool.QuillenSuslin.exists_specialLinearGroup_row_pow_of_perm

public theorem problem_exists_specialLinearGroup_row_pow_of_le_two.{u_1} :
    ∀ {R : Type u_1} [CommRing R] {r : ℕ},
      r ≠ 0 →
        r ≤ 2 →
          ∀ (a : Fin (r + 1) → R),
            Eq (α := Ideal R) (Ideal.span (Set.range a)) ⊤ →
              ∀ (m : Fin (r + 1) → ℕ),
                r.factorial ∣ ∏ i : Fin (r + 1), m i →
                  ∃ (α : Matrix.SpecialLinearGroup (Fin (r + 1)) R),
                    ∀ (i : Fin (r + 1)),
                      (↑α : Matrix (Fin (r + 1)) (Fin (r + 1)) R) 0 i = a i ^ m i :=
  _root_.LeanPool.QuillenSuslin.exists_specialLinearGroup_row_pow_of_le_two
