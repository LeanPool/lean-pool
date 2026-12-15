/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PolynomialMethodRestrictedSums.ANRPolynomialMethod
public import LeanPool.PolynomialMethodRestrictedSums.CauchyDavenportTheorem
public import LeanPool.PolynomialMethodRestrictedSums.DiasDaSilvaHamidoune
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ANR_polynomial_method :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {k : ℕ} (h : MvPolynomial (Fin (k + 1)) (ZMod p))
      (A : Fin (k + 1) → Finset (ZMod p)) (c : Fin (k + 1) → ℕ),
      (∀ (i : Fin (k + 1)), (A i).card = c i + 1) →
        ∀ (m : ℕ),
          m + h.totalDegree = ∑ i : Fin (k + 1), c i →
            ((HPow.hPow (α := MvPolynomial (Fin (k + 1)) (ZMod p))
                          (∑ i : Fin (k + 1), MvPolynomial.X i) m *
                        h).coeff :
                    (Fin (k + 1) →₀ ℕ) → ZMod p)
                  ((Equiv.symm Finsupp.equivFunOnFinite :
                      (Fin (k + 1) → ℕ) → Fin (k + 1) →₀ ℕ)
                    c) ≠
                0 →
              have S : Finset (ZMod p) :=
                Finset.image (fun (f : Fin (k + 1) → ZMod p) ↦ ∑ i : Fin (k + 1), f i)
                  ({f ∈ Fintype.piFinset (δ := fun (_a : Fin (k + 1)) ↦ ZMod p) A |
                    (MvPolynomial.eval f : MvPolynomial (Fin (k + 1)) (ZMod p) → ZMod p) h ≠
                      0});
              S.card ≥ m + 1 ∧ m < p :=
  _root_.ANR_polynomial_method

public theorem problem_cauchy_davenport :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (A B S : Finset (ZMod p)),
      Nat.Prime p →
        A.Nonempty → B.Nonempty → S = sumset A B → Min.min p (A.card + B.card - 1) ≤ S.card :=
  _root_.cauchy_davenport

public theorem problem_dias_da_silva_hamidoune :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (A : Finset (ZMod p)) (s : ℕ),
      A.Nonempty →
        s ≤ A.card → (distinctSumSet A s).card ≥ Min.min p (s * A.card - s ^ 2 + 1) :=
  _root_.dias_da_silva_hamidoune
