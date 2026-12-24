/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CommutativeAlgebraToolkit.CartierDescent
public import LeanPool.CommutativeAlgebraToolkit.FinitePresentationPiRightHomBijective
public import LeanPool.CommutativeAlgebraToolkit.FlatAssociatedPrimes
public import LeanPool.CommutativeAlgebraToolkit.HasseDerivXPowMul
public import LeanPool.CommutativeAlgebraToolkit.InjectiveIffDivisible
public import LeanPool.CommutativeAlgebraToolkit.IsNoetherianRingIffFinitePresentation
public import LeanPool.CommutativeAlgebraToolkit.IsSimpleModuleTrace
public import LeanPool.CommutativeAlgebraToolkit.JacobsonFormula
public import LeanPool.CommutativeAlgebraToolkit.LocalSplitExact
public import LeanPool.CommutativeAlgebraToolkit.PCurvature
public import LeanPool.CommutativeAlgebraToolkit.PolynomialIntegerValued
public import LeanPool.CommutativeAlgebraToolkit.ProjectiveSameRange
public import LeanPool.CommutativeAlgebraToolkit.UnimodularPresentation
public import LeanPool.CommutativeAlgebraToolkit.VandermondeIrreducible
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_eq_sum_intCast_smul_choose :
    ∀ {P : Polynomial.{0} ℚ},
      (∀ (m : ℕ),
          Membership.mem.{0, 0} (γ := Set.{0} ℚ) (Set.range.{0, 1} Int.cast.{0})
            (Polynomial.eval.{0} (↑m : ℚ) P)) →
        ∃ (c : ℕ → ℤ),
          Eq.{1} P
            (∑ k ∈ Finset.range (HAdd.hAdd.{0, 0, 0} (Polynomial.natDegree.{0} P) 1),
              HSMul.hSMul.{0, 0, 0} (α := ℚ) (β := Polynomial.{0} ℚ) (↑(c k) : ℚ)
                (Ring.choose.{0} Polynomial.X.{0} k)) :=
  _root_.Polynomial.exists_eq_sum_intCast_smul_choose

public theorem problem_isNoetherianRing_iff_forall_finitePresentation.{v, u_1} :
    ∀ (R : Type u_1) [Ring.{u_1} R] [Small.{v, u_1} R],
      IsNoetherianRing.{u_1} R ↔
        ∀ (M : Type v) [AddCommGroup.{v} M] [Module.{u_1, v} R M]
          [Module.Finite.{u_1, v} R M], Module.FinitePresentation.{u_1, v} R M :=
  _root_.isNoetherianRing_iff_forall_finitePresentation

public theorem problem_injective_iff_smul_surjective.{u, v} :
    ∀ {R : Type u} [CommRing.{u} R] {Q : Type v} [AddCommGroup.{v} Q]
      [Module.{u, v} R Q] [IsDomain.{u} R] [IsPrincipalIdealRing.{u} R]
      [Small.{v, u} R],
      Module.Injective.{u, v} R Q ↔
        ∀ (r : R),
          Ne.{u + 1} r 0 →
            Function.Surjective.{v + 1, v + 1} (β := Q) fun (q : Q) ↦
              HSMul.hSMul.{u, v, v} r q :=
  _root_.Module.injective_iff_smul_surjective

public theorem problem_nonempty_linearEquiv_of_trace_eq.{u_1, u_2, u_3, u_4} :
    ∀ {k : Type u_1} {A : Type u_2} {S : Type u_3} {T : Type u_4} [Field.{u_1} k]
      [Ring.{u_2} A] [Algebra.{u_1, u_2} k A]
      [AddCommGroup.{u_3} S] [Module.{u_2, u_3} A S]
      [Module.{u_1, u_3} k S] [IsScalarTower.{u_1, u_2, u_3} k A S]
      [IsSimpleModule.{u_2, u_3} A S] [AddCommGroup.{u_4} T]
      [Module.{u_2, u_4} A T] [Module.{u_1, u_4} k T]
      [IsScalarTower.{u_1, u_2, u_4} k A T] [IsSimpleModule.{u_2, u_4} A T]
      [IsAlgClosed.{u_1} k] [FiniteDimensional.{u_1, u_3} k S]
      [FiniteDimensional.{u_1, u_4} k T],
      (∀ (a : A),
          Eq.{u_1 + 1} (α := k)
            ((LinearMap.trace.{u_1, u_3} k S :
                  LinearMap.{u_1, u_1, u_3, u_3} (RingHom.id.{u_1} k) S S → k)
                ((Module.toModuleEnd.{u_1, u_2, u_3} k S : A → Module.End.{u_1, u_3} k S)
                    a :
                  Module.End.{u_1, u_3} k S) :
              k)
            ((LinearMap.trace.{u_1, u_4} k T :
                  LinearMap.{u_1, u_1, u_4, u_4} (RingHom.id.{u_1} k) T T → k)
                ((Module.toModuleEnd.{u_1, u_2, u_4} k T : A → Module.End.{u_1, u_4} k T)
                    a :
                  Module.End.{u_1, u_4} k T) :
              k)) →
        Nonempty.{max (u_4 + 1) (u_3 + 1)}
          (LinearEquiv.{u_2, u_2, u_3, u_4} (RingHom.id.{u_2} A) S T) :=
  _root_.IsSimpleModule.nonempty_linearEquiv_of_trace_eq

public theorem problem_forall_hasseDeriv_eq_zero_iff_exists_expand.{u_1} :
    ∀ {R : Type u_1} (p : ℕ) [_hp : Fact (Nat.Prime p)] [CommRing.{u_1} R]
      [CharP.{u_1} R p] {e : ℕ} {f : Polynomial.{u_1} R},
      (∀ (k : ℕ),
          LT.lt.{0} 0 k →
            LT.lt.{0} k (HPow.hPow.{0, 0, 0} p e) →
              Eq.{u_1 + 1}
                ((Polynomial.hasseDeriv.{u_1} k : Polynomial.{u_1} R → Polynomial.{u_1} R)
                  f)
                0) ↔
        ∃ (g : Polynomial.{u_1} R),
          Eq.{u_1 + 1}
            ((Polynomial.expand.{u_1} R (HPow.hPow.{0, 0, 0} p e) :
                Polynomial.{u_1} R → Polynomial.{u_1} R)
              g)
            f :=
  _root_.Polynomial.forall_hasseDeriv_eq_zero_iff_exists_expand

public theorem problem_piRightHom_bijective.{u_1, u_2, u_3, u_4} :
    ∀ (R : Type u_1) (M : Type u_2) [CommRing.{u_1} R]
      [AddCommGroup.{u_2} M] [Module.{u_1, u_2} R M] {ι : Type u_3}
      (P : ι → Type u_4) [(i : ι) → AddCommGroup.{u_4} (P i)]
      [(i : ι) → Module.{u_1, u_4} R (P i)]
      [Module.FinitePresentation.{u_1, u_2} R M],
      Function.Bijective.{max (max (u_2 + 1) (u_3 + 1)) (u_4 + 1),
          max (max (u_2 + 1) (u_3 + 1)) (u_4 + 1)}
        (α := TensorProduct.{u_1, u_2, max u_3 u_4} R M ((i : ι) → P i)) (β :=
        (i : ι) → TensorProduct.{u_1, u_2, u_4} R M (P i))
        (⇑(TensorProduct.piRightHom.{u_1, u_1, u_2, u_3, u_4} R R M P :
              LinearMap.{u_1, u_1, max (max u_3 u_4) u_2, max (max u_2 u_3) u_4}
                (RingHom.id.{u_1} R)
                (TensorProduct.{u_1, u_2, max u_3 u_4} R M ((i : ι) → P i))
                ((i : ι) → TensorProduct.{u_1, u_2, u_4} R M (P i))) :
          TensorProduct.{u_1, u_2, max u_3 u_4} R M ((i : ι) → P i) →
            (i : ι) → TensorProduct.{u_1, u_2, u_4} R M (P i)) :=
  _root_.Module.FinitePresentation.piRightHom_bijective

public theorem problem_comap_eq_of_flat.{u_1, u_2, u_3} :
    ∀ {A : Type u_1} [CommRing.{u_1} A] {F : Type u_2}
      [AddCommGroup.{u_2} F] [Module.{u_1, u_2} A F] {B : Type u_3}
      [CommRing.{u_3} B] [Algebra.{u_1, u_3} A B]
      [Module.{u_3, u_2} B F] [IsScalarTower.{u_1, u_3, u_2} A B F]
      [Module.Flat.{u_1, u_2} A F] {p : Ideal.{u_1} A} [_hp : Ideal.IsPrime.{u_1} p]
      {N : Submodule.{u_3, u_2} B F} {P : Ideal.{u_3} B},
      Submodule.IsAssociatedPrime.{u_3, u_2} N P →
        Eq.{u_2 + 1} (Submodule.restrictScalars.{u_1, u_3, u_2} A N)
            (HSMul.hSMul.{u_1, u_2, u_2} (β := Submodule.{u_1, u_2} A F) p Top.top.{u_2}) →
          Eq.{u_1 + 1}
            (Ideal.comap.{u_1, u_3, max u_1 u_3} (F := RingHom.{u_1, u_3} A B)
              (Algebra.algebraMap.{u_1, u_3} A B) P)
            p :=
  _root_.Submodule.IsAssociatedPrime.comap_eq_of_flat

public theorem problem_irreducible_esymmAlgEquiv_symm_vandermonde_sq.{u_1} :
    ∀ {m : ℕ} {K : Type u_1} [CommRing K] [IsDomain K],
      (2 : K) ≠ 0 → 2 ≤ m →
      Irreducible ((MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
        ⟨MvPolynomial.vandermonde m K ^ 2, MvPolynomial.isSymmetric_vandermonde_sq m K⟩) :=
  _root_.MvPolynomial.irreducible_esymmAlgEquiv_symm_vandermonde_sq

public theorem problem_irreducible_esymmAlgEquiv_symm_vandermonde.{u_1} :
    ∀ {m : ℕ} {K : Type u_1} [CommRing K] [IsDomain K] (h2 : (2 : K) = 0),
      2 ≤ m →
      Irreducible ((MvPolynomial.esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
        ⟨MvPolynomial.vandermonde m K, MvPolynomial.isSymmetric_vandermonde m K h2⟩) :=
  _root_.MvPolynomial.irreducible_esymmAlgEquiv_symm_vandermonde

public theorem problem_ker_sum_int :
    (Unimodular.sum ℤ).ker = Unimodular.relations ℤ :=
  _root_.Unimodular.ker_sum_int

public theorem problem_ker_sum_zmod :
    ∀ (n : ℕ) [NeZero n], (Unimodular.sum (ZMod n)).ker = Unimodular.relations (ZMod n) :=
  _root_.Unimodular.ker_sum_zmod

public theorem problem_ker_sum_field.{u_1} :
    ∀ (K : Type u_1) [Field K], (Unimodular.sum K).ker = Unimodular.relations K :=
  _root_.Unimodular.ker_sum_field

public theorem problem_exists_comp_fst_comp_prodShearSwap_eq_of_range_eq.{u_1, u_2, u_3} :
    ∀ {R : Type u_1} {P : Type u_2} {X : Type u_3} [Semiring R] [AddCommGroup P]
      [Module R P] [AddCommMonoid X] [Module R X]
      [Module.Projective R P] {g h : P →ₗ[R] X},
      LinearMap.range g = LinearMap.range h →
        ∃ B C : P →ₗ[R] P,
          (g ∘ₗ LinearMap.fst R P P) ∘ₗ (LinearEquiv.prodShearSwap B C).toLinearMap =
            h ∘ₗ LinearMap.fst R P P :=
  _root_.LinearMap.exists_comp_fst_comp_prodShearSwap_eq_of_range_eq

public theorem problem_add_pow_eq_add_sum_lieTerm.{u_1} :
    ∀ {R : Type u_1} [Ring R] (p : ℕ) [Fact p.Prime], (p : R) = 0 →
      ∀ (a b : R),
        (a + b) ^ p = a ^ p + b ^ p + ∑ i ∈ Finset.Ico 1 p, JacobsonFormula.lieTerm p a b i :=
  _root_.JacobsonFormula.add_pow_eq_add_sum_lieTerm

public theorem problem_powChar_add.{u_1, u_2} :
    ∀ {R : Type u_1} [CommRing R] {A : Type u_2} [CommRing A] [Algebra R A] (p : ℕ)
      [Fact p.Prime] [CharP A p] (D D' : Derivation R A A),
      (D + D').powChar p =
        D.powChar p + D'.powChar p + ∑ i ∈ Finset.Ico 1 p, JacobsonFormula.lieTerm p D D' i :=
  _root_.Derivation.powChar_add

public theorem problem_exact_lTensor_of_exact_lTensor_residueField.{u_1, u_2, u_3, u_4, u_5} :
    ∀ {R : Type u_1} [CommRing R] {P₁ : Type u_2} {P₂ : Type u_3} {P₃ : Type u_4}
      [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₃]
      [Module R P₃] (f : P₁ →ₗ[R] P₂) (g : P₂ →ₗ[R] P₃) [IsLocalRing R] [Module.Finite R P₂]
      [Module.Finite R P₃] [Module.Free R P₃],
      g ∘ₗ f = 0 →
        Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
            (g.lTensor (IsLocalRing.ResidueField R)) →
          ∀ (M : Type u_5) [AddCommGroup M] [Module R M],
            Function.Exact (f.lTensor M) (g.lTensor M) :=
  _root_.IsLocalRing.exact_lTensor_of_exact_lTensor_residueField

public theorem problem_exists_isCompl_of_exact_lTensor_residueField.{u_1, u_2, u_3, u_4} :
    ∀ {R : Type u_1} [CommRing R] {P₁ : Type u_2} {P₂ : Type u_3} {P₃ : Type u_4}
      [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂] [AddCommGroup P₃]
      [Module R P₃] (f : P₁ →ₗ[R] P₂) (g : P₂ →ₗ[R] P₃) [IsLocalRing R] [Module.Finite R P₂]
      [Module.Finite R P₃] [Module.Free R P₃] [Module.Free R P₂],
      g ∘ₗ f = 0 →
        Function.Exact (f.lTensor (IsLocalRing.ResidueField R))
            (g.lTensor (IsLocalRing.ResidueField R)) →
          ∃ J : Submodule R P₂, IsCompl (LinearMap.range f) J ∧
            Module.Free R (LinearMap.range f) ∧ Module.Free R J ∧
            (∃ s : LinearMap.range f →ₗ[R] P₁, f.rangeRestrict ∘ₗ s = LinearMap.id) ∧
            ∃ r : P₃ →ₗ[R] J, r ∘ₗ g.domRestrict J = LinearMap.id :=
  _root_.IsLocalRing.exists_isCompl_of_exact_lTensor_residueField

public theorem problem_mul_pow_char.{u_1, u_2} :
    ∀ {A : Type u_1} [CommRing A] (f : A) (D : Derivation ℤ A A) (p : ℕ) [Fact p.Prime]
      [CharP A p] {R : Type u_2} [Ring R] (S : A →+* R) (N : R),
      (∀ c, N * S c = S c * N + S (D c)) →
        (S f * N) ^ p = S (f ^ p) * N ^ p + S ((fun c => f * D c)^[p - 1] f) * N :=
  _root_.HochschildFormula.mul_pow_char

public theorem problem_powChar_smul.{u_1} :
    ∀ {A : Type u_1} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (f : A)
      (D : Derivation ℤ A A),
      (f • D).powChar p = f ^ p • D.powChar p + ((fun x => f * D x)^[p - 1] f) • D :=
  _root_.Derivation.powChar_smul

public theorem problem_pCurvature_apply_smul.{u_1, u_2} :
    ∀ {A : Type u_1} [CommRing A] {M : Type u_2} [AddCommGroup M] [Module A M]
      (nabla : Connection A M) (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A)
      (c : A) (m : M),
      nabla.pCurvature p D (c • m) = c • nabla.pCurvature p D m :=
  _root_.Connection.pCurvature_apply_smul

public theorem problem_pCurvature_smul.{u_1, u_2} :
    ∀ {A : Type u_1} [CommRing A] {M : Type u_2} [AddCommGroup M] [Module A M]
      (nabla : Connection A M) (p : ℕ) [Fact p.Prime] [CharP A p] (f : A)
      (D : Derivation ℤ A A),
      nabla.pCurvature p (f • D) =
        Module.toModuleEnd ℤ (S := A) M (f ^ p) * nabla.pCurvature p D :=
  _root_.Connection.pCurvature_smul

public theorem problem_pCurvature_add.{u_1, u_2} :
    ∀ {A : Type u_1} [CommRing A] {M : Type u_2} [AddCommGroup M] [Module A M]
      (nabla : Connection A M) (p : ℕ) [Fact p.Prime] [CharP A p],
      nabla.IsIntegrable →
        ∀ (D D' : Derivation ℤ A A),
          nabla.pCurvature p (D + D') = nabla.pCurvature p D + nabla.pCurvature p D' :=
  _root_.Connection.pCurvature_add

public theorem problem_span_horizontal_eq_top_iff.{u_1, u_2, u_3} :
    ∀ {A : Type u_1} [CommRing A] {M : Type u_2} [AddCommGroup M] [Module A M] (p : ℕ)
      [Fact p.Prime] [CharP A p] {ι : Type u_3} [DecidableEq ι] (D : ι → Derivation ℤ A A)
      (x : ι → A),
      (∀ i j, D i (x j) = if j = i then 1 else 0) →
        ∀ (N : ι → Module.End ℤ M),
          (∀ i, Connection.IsAlong (D i) (N i)) →
            (∀ i j, Commute (N i) (N j)) →
              ∀ [Finite ι],
                (∀ i y, (D i)^[p] y = 0) →
                  ((∀ i, N i ^ p = 0) ↔ Submodule.span A {m : M | ∀ i, N i m = 0} = ⊤) :=
  _root_.Connection.span_horizontal_eq_top_iff

public theorem problem_pCurvature_eq_zero_iff_span_horizontal_eq_top.{u_1, u_2, u_3} :
    ∀ {A : Type u_1} [CommRing A] {M : Type u_2} [AddCommGroup M] [Module A M] (p : ℕ)
      [Fact p.Prime] [CharP A p] {ι : Type u_3} [DecidableEq ι] [Finite ι]
      (nabla : Connection A M),
      nabla.IsIntegrable →
        ∀ (D : ι → Derivation ℤ A A) (x : ι → A),
          (∀ i j, D i (x j) = if j = i then 1 else 0) →
            (∀ i y, (D i)^[p] y = 0) →
              (∀ i j, ⁅D i, D j⁆ = 0) →
                ((∀ i, nabla.pCurvature p (D i) = 0) ↔
                  Submodule.span A {m : M | ∀ i, nabla (D i) m = 0} = ⊤) :=
  _root_.Connection.pCurvature_eq_zero_iff_span_horizontal_eq_top
