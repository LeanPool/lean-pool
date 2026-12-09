/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LargePrimeGaps.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremA :
    ∀ {ε : ℝ},
      0 < ε →
        ε ≤ 1 / 10 →
          ∀ {m l : ℕ},
            16 ≤ m →
              2 ≤ l →
                l < m →
                  4 * Real.log (↑m : ℝ) ^ 2 * Real.log (Real.log (↑m : ℝ)) / ε ≤ (↑l : ℝ) →
                    2 ≤ LargePrimeGaps.nodeCount m l →
                      (↑(LargePrimeGaps.exponentCutoff m l ε) : ℝ) ≤
                          6 +
                            LargePrimeGaps.logRatio m l *
                              (4 * LargePrimeGaps.logLogRatio m l + 1 / Real.log (↑l : ℝ) +
                                √(2 * LargePrimeGaps.lambdaParam m ε / Real.log (↑l : ℝ))) ∧
                        (1 - 3 * ε - 1 / LargePrimeGaps.logRatio m l -
                                  4 / Real.log (↑l : ℝ)) *
                                (↑l : ℝ) *
                              Real.log (↑m : ℝ) /
                            ((↑(LargePrimeGaps.exponentCutoff m l ε) : ℝ) * Real.log 4) <
                          (↑(LargePrimeGaps.blockLargestPrime m l) : ℝ) :=
  _root_.LargePrimeGaps.theoremA

public theorem problem_corollary_1_3 :
    ∃ (c₀ : ℝ),
      0 < c₀ ∧
        ∀ (m l : ℕ),
          60 ≤ Real.log (↑l : ℝ) →
            5 * Real.log (Real.log (↑m : ℝ)) ≤ Real.log (↑l : ℝ) →
              HPow.hPow (α := ℝ) (↑l : ℝ) 3 ≤ (↑m : ℝ) →
                c₀ *
                    Min.min ((↑l : ℝ) * Real.log (↑m : ℝ))
                      ((↑l : ℝ) * Real.log (↑l : ℝ) ^ ((3 : ℝ) / 2) /
                        √(Real.log (Real.log (↑m : ℝ)))) ≤
                  (↑(LargePrimeGaps.blockLargestPrime m l) : ℝ) :=
  _root_.LargePrimeGaps.corollary_1_3

public theorem problem_lemma_3_1 :
    ∀ (n : ℕ) (x : Fin n → ℝ) (e : Fin n → ℕ) (lo hi : ℝ),
      0 < lo →
        Function.Injective x →
          Function.Injective e →
            (∀ (i : Fin n), lo ≤ x i ∧ x i ≤ hi) →
              LargePrimeGaps.sigma (Finset.image e Finset.univ) *
                      lo ^ LargePrimeGaps.muSize (Finset.image e Finset.univ) *
                    LargePrimeGaps.vandermondeProd x ≤
                  |(LargePrimeGaps.genVandermonde x e).det| ∧
                |(LargePrimeGaps.genVandermonde x e).det| ≤
                  LargePrimeGaps.sigma (Finset.image e Finset.univ) *
                      hi ^ LargePrimeGaps.muSize (Finset.image e Finset.univ) *
                    LargePrimeGaps.vandermondeProd x :=
  _root_.LargePrimeGaps.lemma_3_1

public theorem problem_theorem_3_3 :
    ∀ {r0 r1 κ m δ vlo vhi : ℕ},
      1 ≤ r0 →
        1 ≤ r1 →
          r1 ≤ κ →
            ∀ (v a d : Fin (r0 + r1) → ℕ),
              0 < vlo →
                StrictMono v →
                  (∀ (i : Fin (r0 + r1)), vlo ≤ v i ∧ v i ≤ vhi) →
                    1 ≤ m →
                      (∀ (i : Fin (r0 + r1)), d i ≤ δ) →
                        (∀ (i : Fin (r0 + r1)), a i * v i ^ κ + d i = m) →
                          (1 + HDiv.hDiv (α := ℝ) (↑vhi : ℝ) (↑vlo : ℝ) ^ (r0 * (κ - r1))) *
                                        (↑r1 : ℝ) *
                                      (↑(r0 + r1) : ℝ) *
                                    HPow.hPow (α := ℝ) (↑(r0 + r1 - 1) : ℝ) (r1 - 1) *
                                  (↑δ : ℝ) *
                                HPow.hPow (α := ℝ) (↑vhi : ℝ) (r0 + r1 - 1) <
                              (↑m : ℝ) →
                            (LargePrimeGaps.interpMat r0 r1
                                    (fun (i : Fin (r0 + r1)) ↦ (↑(v i) : ℤ))
                                    fun (i : Fin (r0 + r1)) ↦ (↑(a i) : ℤ)).det ≠
                                0 ∧
                              (↑(LargePrimeGaps.superfactorial (r0 + r1 - 1)) : ℝ) *
                                  HPow.hPow (α := ℝ) (↑vlo : ℝ) (r1 * (κ + r0)) <
                                (2 *
                                      LargePrimeGaps.vandermondeProd (n := r0 + r1)
                                        fun (i : Fin (r0 + r1)) ↦ (↑(v i) : ℝ)) *
                                    HPow.hPow (α := ℝ) (↑m : ℝ) r1 *
                                  (↑(LargePrimeGaps.piProd κ r0 r1) : ℝ) :=
  _root_.LargePrimeGaps.theorem_3_3

public theorem problem_theorem_1_1 :
    LargePrimeGaps.BHP →
      LargePrimeGaps.Sander →
        LargePrimeGaps.ST76 →
          ∃ c > 0,
            ∃ (h₀ : ℕ),
              ∀ (h : ℕ),
                h₀ ≤ h →
                  ∀ (x : ℕ),
                    h < x →
                      Min.min (↑x : ℝ)
                          (c * (↑h : ℝ) * Real.log (↑h : ℝ) ^ ((4 : ℝ) / 3) /
                            Real.log (Real.log (↑h : ℝ)) ^ ((1 : ℝ) / 3)) ≤
                        (↑(LargePrimeGaps.runLargestPrime x h) : ℝ) :=
  _root_.LargePrimeGaps.theorem_1_1

public theorem problem_corollary_1_2 :
    LargePrimeGaps.BHP →
      LargePrimeGaps.Sander →
        LargePrimeGaps.ST76 →
          ∃ C > 0,
            ∃ c > 0,
              ∃ (k₀ : ℕ),
                ∀ (k : ℕ),
                  k₀ ≤ k →
                    (∀ (x : ℕ),
                        k < x →
                          ∃
                            i <
                              ⌈C * (↑k : ℝ) * Real.log (Real.log (↑k : ℝ)) ^ ((1 : ℝ) / 3) /
                                  Real.log (↑k : ℝ) ^ ((4 : ℝ) / 3)⌉₊,
                            ∃ (p : ℕ), Nat.Prime p ∧ k < p ∧ p ∣ x + i) ∧
                      (LargePrimeGaps.shoreyGap k ≠ ⊤ ∧
                          (↑(LargePrimeGaps.shoreyGap k).toNat : ℝ) ≤
                            2 * C *
                              ((↑k : ℝ) * Real.log (Real.log (↑k : ℝ)) ^ ((1 : ℝ) / 3) /
                                Real.log (↑k : ℝ) ^ ((4 : ℝ) / 3))) ∧
                        (LargePrimeGaps.erdosGap k ≠ ⊤ ∧
                            (↑(LargePrimeGaps.erdosGap k).toNat : ℝ) ≤
                              2 * C *
                                ((↑k : ℝ) * Real.log (Real.log (↑k : ℝ)) ^ ((1 : ℝ) / 3) /
                                  Real.log (↑k : ℝ) ^ ((4 : ℝ) / 3))) ∧
                          ∀ (n : ℕ),
                            2 * k ≤ n →
                              Min.min (↑(n - k + 1) : ℝ)
                                  (c * (↑k : ℝ) * Real.log (↑k : ℝ) ^ ((4 : ℝ) / 3) /
                                    Real.log (Real.log (↑k : ℝ)) ^ ((1 : ℝ) / 3)) ≤
                                (↑(LargePrimeGaps.largestPrimeFactor (n.choose k)) : ℝ) :=
  _root_.LargePrimeGaps.corollary_1_2
