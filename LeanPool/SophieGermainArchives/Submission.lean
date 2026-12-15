/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SophieGermainArchives.Algebra.BigOperators.Naf4073PowerSums
public import LeanPool.SophieGermainArchives.Fr9118
public import LeanPool.SophieGermainArchives.Geometry.Fr9115Curvature
public import LeanPool.SophieGermainArchives.Mechanics.Fr9115Elasticity
public import LeanPool.SophieGermainArchives.NumberTheory.Fr9115Arithmetic
public import LeanPool.SophieGermainArchives.NumberTheory.Naf4073Gersonides
public import LeanPool.SophieGermainArchives.NumberTheory.Naf4073Note
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_triangular_of_square :
    ∀ (n : ℕ),
      LeanPool.SophieGermainArchives.Naf4073.T n ^ 2 +
          LeanPool.SophieGermainArchives.Naf4073.T (n + 1) ^ 2 =
        LeanPool.SophieGermainArchives.Naf4073.T ((n + 1) ^ 2) :=
  _root_.LeanPool.SophieGermainArchives.Naf4073.triangular_of_square

public theorem problem_lagrange_unique :
    ∀ (p q : ℕ),
      1 ≤ p →
        1 ≤ q →
          (∀ (n : ℕ),
              LeanPool.SophieGermainArchives.Naf4073.S p n =
                LeanPool.SophieGermainArchives.Naf4073.T n ^ q) →
            p = 1 ∧ q = 1 ∨ p = 3 ∧ q = 2 :=
  _root_.LeanPool.SophieGermainArchives.Naf4073.lagrange_unique

public theorem problem_S_ten :
    ∀ (n : ℕ),
      33 * (↑(LeanPool.SophieGermainArchives.Naf4073.S 10 n) : ℚ) =
        (2 * (↑n : ℚ) + 1) * (↑(LeanPool.SophieGermainArchives.Naf4073.T n) : ℚ) *
          (48 * HPow.hPow (α := ℚ) (↑(LeanPool.SophieGermainArchives.Naf4073.T n) : ℚ) 4 -
                  80 *
                    HPow.hPow (α := ℚ) (↑(LeanPool.SophieGermainArchives.Naf4073.T n) : ℚ)
                      3 +
                68 *
                  HPow.hPow (α := ℚ) (↑(LeanPool.SophieGermainArchives.Naf4073.T n) : ℚ) 2 -
              30 * (↑(LeanPool.SophieGermainArchives.Naf4073.T n) : ℚ) +
            5) :=
  _root_.LeanPool.SophieGermainArchives.Naf4073.S_ten

public theorem problem_S_even_eq_S_two_mul :
    ∀ (k : ℕ),
      1 ≤ k →
        ∃ (R : Polynomial ℚ),
          ∀ (n : ℕ),
            (↑(LeanPool.SophieGermainArchives.Naf4073.S (2 * k) n) : ℚ) =
              (↑(LeanPool.SophieGermainArchives.Naf4073.S 2 n) : ℚ) *
                Polynomial.eval (↑(LeanPool.SophieGermainArchives.Naf4073.T n) : ℚ) R :=
  _root_.LeanPool.SophieGermainArchives.Naf4073.S_even_eq_S_two_mul

public theorem problem_manuscriptC_odd :
    ∀ {n : ℕ},
      1 ≤ n →
        ∀ {x y z : ℤ},
          IsCoprime x y →
            x ^ (2 * n) + y ^ (2 * n) = 2 * z ^ (2 * n) → Odd x ∧ Odd y ∧ Odd z :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Arithmetic.manuscriptC_odd

public theorem problem_dvd_n_of_dvd_both :
    ∀ {n : ℕ},
      Odd n →
        ∀ {x y : ℤ},
          IsCoprime x y →
            ∀ {d : ℤ},
              d ∣ x ^ 2 + y ^ 2 →
                d ∣ LeanPool.SophieGermainArchives.Fr9115Arithmetic.Phi n x y → d ∣ (↑n : ℤ) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Arithmetic.dvd_n_of_dvd_both

public theorem problem_exists_prime_nonresidue :
    ∀ {a : ℤ},
      ¬IsSquare a →
        ∃ (p : ℕ), Nat.Prime p ∧ ¬(↑p : ℤ) ∣ a ∧ ¬IsSquare (α := ZMod p) (↑a : ZMod p) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Arithmetic.exists_prime_nonresidue

public theorem problem_three_primitive_root :
    ∀ {n : ℕ},
      Nat.Prime (3 * n + 1) → Nat.Prime (12 * n + 5) → IsPrimitiveRoot (3 : ZMod (12 * n +
        5)) (12 * n + 4) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Arithmetic.three_primitive_root

public theorem problem_fermat_primitive_root :
    ∀ {k : ℕ},
      Nat.Prime k.fermatNumber →
        ∀ {a : ZMod k.fermatNumber}, ¬IsSquare a → IsPrimitiveRoot a (k.fermatNumber - 1) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Arithmetic.fermat_primitive_root

public theorem problem_generalisation :
    ∀ (n : ℕ) (k : ℤ) (Y Z : Polynomial ℤ),
      4 * LeanPool.SophieGermainArchives.Fr9118.G n =
          Y ^ 2 -
            HMul.hMul (α := Polynomial ℤ)
              ((Polynomial.C : ℤ → Polynomial ℤ) (2 * k + 1) : Polynomial ℤ) (Z ^ 2) →
        ∀ (s : ℕ),
          ∃ (Y' : Polynomial ℤ) (Z' : Polynomial ℤ),
            4 * LeanPool.SophieGermainArchives.Fr9118.G (n ^ s) =
              Y' ^ 2 -
                HMul.hMul (α := Polynomial ℤ)
                  ((Polynomial.C : ℤ → Polynomial ℤ) (2 * k + 1) : Polynomial ℤ) (Z' ^ 2) :=
  _root_.LeanPool.SophieGermainArchives.Fr9118.generalisation

public theorem problem_p4_add_four_prime_iff :
    ∀ (p : ℕ), Nat.Prime (p ^ 4 + 4) ↔ p = 1 :=
  _root_.LeanPool.SophieGermainArchives.Fr9118.p4_add_four_prime_iff

public theorem problem_exists_mode_iff :
    ∀ {ω : ℝ},
      ω ≠ 0 →
        ∀ (e₀ e₁ : LeanPool.SophieGermainArchives.Fr9115Elasticity.EndKind),
          (∃ (v : Fin 4 → ℝ),
              v ≠ 0 ∧
                LeanPool.SophieGermainArchives.Fr9115Elasticity.BC e₀ e₁
                  (LeanPool.SophieGermainArchives.Fr9115Elasticity.modeV ω v)) ↔
            (LeanPool.SophieGermainArchives.Fr9115Elasticity.bcMatrix e₀ e₁ ω).det = 0 :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Elasticity.exists_mode_iff

public theorem problem_first_root_free_free :
    ∃ (ω₁ : ℝ),
      3 * Real.pi / 2 < ω₁ ∧
        ω₁ < 3 * Real.pi / 2 + 1 / 50 ∧
          Real.cos ω₁ * Real.cosh ω₁ = 1 ∧
            ∀ (x : ℝ), 0 < x → x < 2 * Real.pi → Real.cos x * Real.cosh x = 1 → x = ω₁ :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Elasticity.first_root_free_free

public theorem problem_second_family_is_mode :
    ∀ {ω : ℝ},
      0 < ω →
        Real.sin (ω / 2) * Real.cosh (ω / 2) = Real.cos (ω / 2) * Real.sinh (ω / 2) →
          LeanPool.SophieGermainArchives.Fr9115Elasticity.SupportedStylet (1 / 2)
              (LeanPool.SophieGermainArchives.Fr9115Elasticity.secondY₁ ω)
              (LeanPool.SophieGermainArchives.Fr9115Elasticity.secondY₂ ω) ∧
            LeanPool.SophieGermainArchives.Fr9115Elasticity.secondY₁ ω ≠ 0 ∧
              iteratedDeriv 3 (LeanPool.SophieGermainArchives.Fr9115Elasticity.secondY₁ ω)
                  (1 / 2) ≠
                iteratedDeriv 3 (LeanPool.SophieGermainArchives.Fr9115Elasticity.secondY₂ ω)
                  (1 / 2) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Elasticity.second_family_is_mode

public theorem problem_free_stylet_iff :
    ∀ {ω l : ℝ},
      0 < ω →
        0 < l →
          l < 1 →
            ((∃ (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (a' : ℝ) (b' : ℝ) (c' : ℝ) (d' : ℝ),
                (LeanPool.SophieGermainArchives.Fr9115Elasticity.modeY ω a b c d ≠ 0 ∨
                    LeanPool.SophieGermainArchives.Fr9115Elasticity.reflY ω a' b' c' d' 1 ≠
                      0) ∧
                  LeanPool.SophieGermainArchives.Fr9115Elasticity.FreeStylet l
                    (LeanPool.SophieGermainArchives.Fr9115Elasticity.modeY ω a b c d)
                    (LeanPool.SophieGermainArchives.Fr9115Elasticity.reflY ω a' b' c' d'
                      1)) ↔
              LeanPool.SophieGermainArchives.Fr9115Elasticity.Cplus (ω * (1 - l)) *
                    LeanPool.SophieGermainArchives.Fr9115Elasticity.Pf (ω * l) +
                  LeanPool.SophieGermainArchives.Fr9115Elasticity.Cplus (ω * l) *
                    LeanPool.SophieGermainArchives.Fr9115Elasticity.Pf (ω * (1 - l)) =
                0) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Elasticity.free_stylet_iff

public theorem problem_euler_principal :
    ∀ (r s t : ℝ),
      ∃ (θ₀ : ℝ) (κ₁ : ℝ) (κ₂ : ℝ),
        κ₁ + κ₂ = r + t ∧
          κ₁ * κ₂ = r * t - s ^ 2 ∧
            κ₂ ≤ κ₁ ∧
              ∀ (A : ℝ),
                LeanPool.SophieGermainArchives.Fr9115Curvature.kq r s t A =
                  κ₁ * Real.cos (A - θ₀) ^ 2 + κ₂ * Real.sin (A - θ₀) ^ 2 :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Curvature.euler_principal

public theorem problem_integral_kappa :
    ∀ (k₁ k₂ : ℝ),
      ∫ (φ : ℝ) in 0..2 * Real.pi,
          LeanPool.SophieGermainArchives.Fr9115Curvature.kappa k₁ k₂ φ =
        2 * Real.pi * ((k₁ + k₂) / 2) :=
  _root_.LeanPool.SophieGermainArchives.Fr9115Curvature.integral_kappa
