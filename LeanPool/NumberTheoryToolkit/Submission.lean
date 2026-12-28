/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NumberTheoryToolkit.ChebotarevFourierMinors
public import LeanPool.NumberTheoryToolkit.DiagonalTernaryForms
public import LeanPool.NumberTheoryToolkit.IrrationalLambertSeries
public import LeanPool.NumberTheoryToolkit.LegendreSymbolThree
public import LeanPool.NumberTheoryToolkit.MinpolyTwoCos
public import LeanPool.NumberTheoryToolkit.OddReciprocalPowers
public import LeanPool.NumberTheoryToolkit.OrderOfTraceMatrix
public import LeanPool.NumberTheoryToolkit.PerfectPowerSeries
public import LeanPool.NumberTheoryToolkit.RationalDigitsPeriodic
public import LeanPool.NumberTheoryToolkit.SigmaRatio
public import LeanPool.NumberTheoryToolkit.SquareRootsOfOne
public import LeanPool.NumberTheoryToolkit.SquarefreePowers
public import LeanPool.NumberTheoryToolkit.ToriInApposition
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mul_sigma_one_lt_sigma_one_mul :
    ∀ {d k : ℕ},
      0 < d →
        2 ≤ k →
          HMul.hMul (β := ℕ) k ((ArithmeticFunction.sigma 1 : ℕ → ℕ) d : ℕ) <
            (ArithmeticFunction.sigma 1 : ℕ → ℕ) (d * k) :=
  _root_.ArithmeticFunction.mul_sigma_one_lt_sigma_one_mul

public theorem problem_eq_of_mul_sigma_one_eq :
    ∀ {n m b : ℕ},
      0 < n →
        0 < b →
          n.Coprime m →
            (ArithmeticFunction.sigma 1 : ℕ → ℕ) n = m →
              HMul.hMul (β := ℕ) n ((ArithmeticFunction.sigma 1 : ℕ → ℕ) b : ℕ) = m * b →
                b = n :=
  _root_.ArithmeticFunction.eq_of_mul_sigma_one_eq

public theorem problem_at_three_eq_one :
    ∀ {n : ℕ} [Fact (Nat.Prime (2 * n + 1))],
      n % 6 = 0 ∨ n % 6 = 5 → legendreSym (2 * n + 1) 3 = 1 :=
  _root_.legendreSym.at_three_eq_one

public theorem problem_at_three_eq_neg_one :
    ∀ {n : ℕ} [Fact (Nat.Prime (2 * n + 1))],
      n % 6 = 2 ∨ n % 6 = 3 → legendreSym (2 * n + 1) 3 = -1 :=
  _root_.legendreSym.at_three_eq_neg_one

public theorem problem_eq_of_pow_eq_pow_of_not_isPerfectPower :
    ∀ {n n' e e' : ℕ},
      2 ≤ n →
        ¬n.IsPerfectPower →
          ¬n'.IsPerfectPower → 1 ≤ e → 1 ≤ e' → n ^ e = n' ^ e' → n = n' ∧ e = e' :=
  _root_.Nat.eq_of_pow_eq_pow_of_not_isPerfectPower

public theorem problem_hasSum_one_div_sub_one_isPerfectPower :
    HasSum (fun (m : { m : ℕ // m.IsPerfectPower }) ↦ 1 / ((↑(↑m : ℕ) : ℝ) - 1)) 1 :=
  _root_.Nat.hasSum_one_div_sub_one_isPerfectPower

public theorem problem_hasSum_one_div_two_mul_add_one_pow.{u_1} :
    ∀ {K : Type u_1} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
      {m : ℕ} {z : K},
      HasSum (fun (n : ℕ) ↦ 1 / HPow.hPow (α := K) (↑n : K) m) z →
        HasSum (fun (k : ℕ) ↦ 1 / (2 * (↑k : K) + 1) ^ m) (z - z / 2 ^ m) :=
  _root_.hasSum_one_div_two_mul_add_one_pow

public theorem problem_exists_ratCast_eq_iff_digits_eventually_periodic :
    ∀ {b : ℕ} [NeZero b],
      1 < b →
        ∀ {x : ℝ},
          0 ≤ x →
            ((∃ (q : ℚ), (↑q : ℝ) = x) ↔
              ∃ (N : ℕ) (c : ℕ),
                0 < c ∧ Function.Periodic (β := Fin b) (fun (d : ℕ) ↦ x.digits b (N + d)) c) :=
  _root_.Real.exists_ratCast_eq_iff_digits_eventually_periodic

public theorem problem_zmod_pow_mul_carmichael_add_one :
    ∀ {n : ℕ},
      Squarefree n →
        ∀ (k : ℕ) (a : ZMod n),
          a ^ (HMul.hMul (β := ℕ) k ((ArithmeticFunction.carmichael : ℕ → ℕ) n : ℕ) + 1) = a :=
  _root_.Squarefree.zmod_pow_mul_carmichael_add_one

public theorem problem_compAddInv_minpoly_two_mul_cos :
    ∀ {n : ℕ},
      3 ≤ n →
        Polynomial.compAddInv (minpoly ℤ (2 * Real.cos (2 * Real.pi / (↑n : ℝ)))) =
          Polynomial.cyclotomic n ℤ :=
  _root_.Polynomial.compAddInv_minpoly_two_mul_cos

public theorem problem_map_minpoly_two_mul_cos_prime :
    ∀ {p : ℕ} [_hp : Fact (Nat.Prime p)],
      p ≠ 2 →
        Polynomial.map (Int.castRingHom (ZMod p))
            (minpoly ℤ (2 * Real.cos (2 * Real.pi / (↑p : ℝ)))) =
          HSub.hSub (α := Polynomial (ZMod p)) (β := Polynomial (ZMod p)) Polynomial.X
              ((Polynomial.C : ZMod p → Polynomial (ZMod p)) 2 : Polynomial (ZMod p)) ^
            ((p - 1) / 2) :=
  _root_.Polynomial.map_minpoly_two_mul_cos_prime

public theorem problem_orderOf_of_aeval_minpoly_two_mul_cos_of_two_lt.{u_1} :
    ∀ {k : Type u_1} [Field k] {p : ℕ} [_hp : Fact (Nat.Prime p)] [CharP k p]
      {n r m : ℕ},
      3 ≤ n →
        n = p ^ r * m →
          ¬p ∣ m →
            2 < m →
              ∀ {α : k},
                (Polynomial.aeval α : Polynomial ℤ → k)
                      (minpoly ℤ (2 * Real.cos (2 * Real.pi / (↑n : ℝ)))) =
                    0 →
                  orderOf (G := Matrix (Fin 2) (Fin 2) k)
                      (!![α, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k) =
                    m :=
  _root_.Polynomial.orderOf_of_aeval_minpoly_two_mul_cos_of_two_lt

public theorem problem_natCard_sq_eq_one_of_odd :
    ∀ {N : ℕ},
      Odd N → Nat.card {u : ZMod N // u ^ 2 = 1} = 2 ^ ArithmeticFunction.cardDistinctFactors N :=
  _root_.ZMod.natCard_sq_eq_one_of_odd

public theorem problem_natCard_isIdempotentElem_of_odd :
    ∀ {N : ℕ},
      Odd N →
        Nat.card {e : ZMod N // IsIdempotentElem e} =
          2 ^ ArithmeticFunction.cardDistinctFactors N :=
  _root_.ZMod.natCard_isIdempotentElem_of_odd

public theorem problem_det_pow_mul_ne_zero.{u_1} :
    ∀ {p : ℕ} [Fact p.Prime] {K : Type u_1} [Field K] [CharZero K] {ζ : K},
      IsPrimitiveRoot ζ p → ∀ {n : ℕ} {a b : Fin n → Fin p},
        Function.Injective a → Function.Injective b →
          (Matrix.of fun i j => ζ ^ ((a i : ℕ) * (b j : ℕ))).det ≠ 0 :=
  _root_.IsPrimitiveRoot.det_pow_mul_ne_zero

public theorem problem_inf_coordinateFlag_eq_bot_iff_prime.{u_1} :
    ∀ {K : Type u_1} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ},
      2 ≤ n →
        ((∀ c : Fin n → K, (∀ i, c i ≠ 0) → ∀ π : Equiv.Perm (Fin n),
          ∀ V : Fin (n + 1) → Submodule K (Fin n → K),
            Matrix.GeneralLinearGroup.IsCompleteFlag V →
              (∀ k, ∀ v ∈ V k, (Matrix.weightedCyclicShift n c).mulVec v ∈ V k) →
                ∀ k : Fin (n + 1),
                  V k ⊓ Matrix.GeneralLinearGroup.coordinateFlag π (n - k) = ⊥) ↔
          n.Prime) :=
  _root_.Matrix.GeneralLinearGroup.inf_coordinateFlag_eq_bot_iff_prime

public theorem problem_areOppositeBorels_of_cyclicTorus_le_iff_prime.{u_1} :
    ∀ {K : Type u_1} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ},
      2 ≤ n →
        ((∀ c : Fin n → K, (∀ i, c i ≠ 0) → ∀ π : Equiv.Perm (Fin n),
          ∀ V : Fin (n + 1) → Submodule K (Fin n → K),
            Matrix.GeneralLinearGroup.IsCompleteFlag V →
              Matrix.GeneralLinearGroup.cyclicTorus c ≤
                  Matrix.GeneralLinearGroup.flagStabilizer V →
                Matrix.GeneralLinearGroup.AreOppositeBorels
                  (Matrix.GeneralLinearGroup.flagStabilizer fun k : Fin (n + 1) =>
                    Matrix.GeneralLinearGroup.coordinateFlag π k)
                  (Matrix.GeneralLinearGroup.flagStabilizer V)) ↔
          n.Prime) :=
  _root_.Matrix.GeneralLinearGroup.areOppositeBorels_of_cyclicTorus_le_iff_prime

public theorem problem_forall_exists_ne_zero_sum_mul_sq_eq_zero_iff.{u_1} :
    ∀ {F : Type u_1} [Field F] [Fintype F],
      (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) ↔
      Fintype.card F ≠ 2 ∧ Fintype.card F ≠ 3 ∧ Fintype.card F ≠ 5 :=
  _root_.FiniteField.forall_exists_ne_zero_sum_mul_sq_eq_zero_iff

public theorem problem_irrational_tsum_one_div_pow_sub_one :
    ∀ {q : ℕ}, 2 ≤ q → Irrational (∑' k : ℕ, 1 / ((q : ℝ) ^ (k + 1) - 1)) :=
  _root_.irrational_tsum_one_div_pow_sub_one
