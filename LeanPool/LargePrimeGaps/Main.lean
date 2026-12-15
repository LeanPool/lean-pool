/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

public import LeanPool.LargePrimeGaps.Section6
public import LeanPool.LargePrimeGaps.Section5.PaperConstant
public import LeanPool.LargePrimeGaps.Section4.Corollary13

/-!
# Main theorems

The numbered statements of the paper *Gaps between integers with a large prime factor*,
restated under the paper's numbering. Each statement is written out in full and proved by the
corresponding theorem of the section files. The definitions are in `LargePrimeGaps.Defs`, the
three published theorems used by Theorem 1.1 and Corollary 1.2 in `LargePrimeGaps.Inputs`.

* Sections 2–4 (Theorem A and the lemmas it rests on) need no hypotheses.
* Theorem 1.1 and Corollary 1.2 take the published theorems `BHP`, `Sander`, `ST76` as
  hypotheses.

The statements of §5.3, Remark 5.5 and §1.1 keep their names in their files
(`Section5/ExplicitValues.lean`, `Section5/Hypotheses23.lean`, `Section5/Remark55.lean`,
`Section5/Crossing.lean`, `Intro.lean`); `docs/PAPER_MAP.md` lists all of them.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Chebyshev

/-- **Proposition 2.3** (mass inequality). Let `2 ≤ l < m`, `Y ≥ l` and `J` an integer, and let
`Nbar_κ ≥ N_κ^{≤ Y}` for `J < κ < K = log m / log l`. If
`J (θ(Y) - θ(l)) + log Y Σ_{J < κ < K} Nbar_κ < log C(m, l) - π(l) log m`, then `P(B) > Y`. The
sum over `J < κ < K` is written as a sum over `κ ∈ (J, ⌈K⌉)`. -/
theorem proposition_2_3 {m l J : ℕ} {Y : ℝ} (hl : 2 ≤ l) (hlm : l < m) (hY : (l : ℝ) ≤ Y)
    (Nbar : ℕ → ℝ)
    (hN : ∀ κ : ℕ, J < κ → (κ : ℝ) < log m / log l → (powDvdBlockCount m l κ Y : ℝ) ≤ Nbar κ)
    (h : J * (θ Y - θ l) + log Y * ∑ κ ∈ Ioo J ⌈log m / log l⌉₊, Nbar κ <
      log (m.choose l) - Nat.primeCounting l * log m) :
    Y < blockLargestPrime m l :=
  mass_inequality hl hlm hY Nbar hN h

/-- **Lemma 3.1** (the two-sided inequality). For distinct reals `x_i ∈ [lo, hi]` with `lo > 0`
and distinct exponents `e_j` with exponent set `E`,
`σ(E) lo ^ |μ(E)| V(x) ≤ |det [x_i ^ e_j]| ≤ σ(E) hi ^ |μ(E)| V(x)`. -/
theorem lemma_3_1 (n : ℕ) (x : Fin n → ℝ) (e : Fin n → ℕ) (lo hi : ℝ) (hlo : 0 < lo)
    (hx : Function.Injective x) (he : Function.Injective e) (hb : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    sigma (univ.image e) * lo ^ muSize (univ.image e) *
        vandermondeProd x ≤ |(genVandermonde x e).det| ∧
      |(genVandermonde x e).det| ≤ sigma (univ.image e) * hi ^ muSize (univ.image e) *
          vandermondeProd x :=
  gen_vandermonde_bounds n x e lo hi hlo hx he hb

/-- **Lemma 3.2** (integrality). For integers `v_i`, `a_i`, if the rational interpolation
determinant `Δ = det [v_i ^ α (α < r₀) | a_i v_i ^ γ (γ < r₁)]` does not vanish, then
`G = sf(r₀ - 1) sf(r₁ - 1) ≤ |Δ|`. -/
theorem lemma_3_2 {r0 r1 : ℕ} (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (v a : Fin (r0 + r1) → ℤ)
    (h : (interpMat r0 r1 v a).det ≠ 0) :
    ((superfactorial (r0 - 1) * superfactorial (r1 - 1) : ℕ) : ℤ) ≤ |(interpMat r0 r1 v a).det| :=
  superfactorial_mul_le_abs_det_interpMat hr0 hr1 v a h

/-- **Theorem 3.3.** Let `κ ≥ r₁ ≥ 1`, `r₀ ≥ 1`, `N = r₀ + r₁`, integer nodes
`0 < v_lo ≤ v_0 < ⋯ < v_{N-1} ≤ v_hi`, and `a_i v_i ^ κ + d_i = m` with `0 ≤ d_i ≤ δ`. Under (NV),
`(1 + τ) r₁ N (N - 1) ^ (r₁ - 1) δ v_hi ^ (N - 1) < m` with `τ = (v_hi / v_lo) ^ (r₀ (κ - r₁))`,
the determinant `Δ` does not vanish and (R) `sf(N - 1) v_lo ^ (r₁ (κ + r₀)) < 2 V(v) m ^ r₁ Π`
holds. -/
theorem theorem_3_3 {r0 r1 κ m δ vlo vhi : ℕ} (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hκ : r1 ≤ κ)
    (v a d : Fin (r0 + r1) → ℕ) (hlo : 0 < vlo) (hv : StrictMono v)
    (hvb : ∀ i, vlo ≤ v i ∧ v i ≤ vhi) (hm : 1 ≤ m) (hd : ∀ i, d i ≤ δ)
    (had : ∀ i, a i * v i ^ κ + d i = m)
    (hNV : (1 + ((vhi : ℝ) / vlo) ^ (r0 * (κ - r1))) * r1 * ((r0 + r1 : ℕ) : ℝ) *
      ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) * δ * (vhi : ℝ) ^ (r0 + r1 - 1) < m) :
    (interpMat r0 r1 (fun i => (v i : ℤ)) (fun i => (a i : ℤ))).det ≠ 0 ∧
      (superfactorial (r0 + r1 - 1) : ℝ) * (vlo : ℝ) ^ (r1 * (κ + r0)) <
        2 * vandermondeProd (fun i => (v i : ℝ)) * (m : ℝ) ^ r1 * piProd κ r0 r1 :=
  interpolation_det_bound hr0 hr1 hκ v a d hlo hv hvb hm hd had hNV

/-- **Theorem 4.1.** Let `2 ≤ l < m`, `Y ≥ l`, `κ ≥ 2`, `r₀, r₁ ≥ 1` with `r₁ ≤ κ`,
`N = r₀ + r₁`. Under (NV*), `(1 + e^{r₀}) r₁ N (N - 1) ^ (r₁ - 1) (l - 1) Y ^ (N - 1) < m`,
`N_κ^{≤ Y} ≤ (N - 1)(Y - l) / T₀ + N (1 + (κ + 1) log (Y / l))`. -/
theorem theorem_4_1 {m l κ r0 r1 : ℕ} {Y : ℝ} (hl : 2 ≤ l) (hlm : l < m)
    (hY : (l : ℝ) ≤ Y) (hκ2 : 2 ≤ κ) (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr1κ : r1 ≤ κ)
    (hNV : (1 + exp r0) * r1 * ((r0 + r1 : ℕ) : ℝ) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) *
      ((l : ℝ) - 1) * Y ^ (r0 + r1 - 1) < m) :
    (powDvdBlockCount m l κ Y : ℝ) ≤ (((r0 + r1 : ℕ) : ℝ) - 1) * (Y - l) /
        spacingThreshold m l κ r0 r1 +
      ((r0 + r1 : ℕ) : ℝ) * (1 + (κ + 1) * log (Y / l)) :=
  prime_power_count_bound hl hlm hY hκ2 hr0 hr1 hr1κ hNV

/-- **Theorem A.** Let `0 < ε ≤ 1/10` and let `m ≥ 16`, `2 ≤ l < m` be integers. If
`l ≥ 4 (log m)² log₂ m / ε` and `N ≥ 2`, then
`J* ≤ 6 + K (4β + 1/log l + (2Λ / log l) ^ (1/2))` and
`P(B) > (1 - 3ε - 1/K - 4/log l) l log m / (J* log 4)`. -/
theorem theoremA {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ} (hm : 16 ≤ m) (hl2 : 2 ≤ l)
    (hlm : l < m) (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l) (hN : 2 ≤ nodeCount m l) :
    (exponentCutoff m l ε : ℝ) ≤
        6 + logRatio m l * (4 * logLogRatio m l + 1 / log l + √(2 * lambdaParam m ε / log l)) ∧
      (1 - 3 * ε - 1 / logRatio m l - 4 / log l) * l * log m / (exponentCutoff m l ε * log 4) <
          blockLargestPrime m l :=
  blockLargestPrime_lower_bound hε0 hε hm hl2 hlm hl hN

/-- **Corollary 1.3.** There is `c₀ > 0` such that `log l ≥ 60`, `log l ≥ 5 log₂ m` and
`l ≤ m^{1/3}` imply `P(B) ≥ c₀ min (l log m, l (log l)^{3/2} / (log₂ m)^{1/2})`. -/
theorem corollary_1_3 : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m l : ℕ, 60 ≤ log (l : ℝ) →
    5 * log (log (m : ℝ)) ≤ log l → (l : ℝ) ^ 3 ≤ m →
    c₀ * min (l * log m) (l * log l ^ ((3 : ℝ) / 2) / √(log (log m))) ≤ blockLargestPrime m l :=
  blockLargestPrime_asymp_lower_bound

/-- **Theorem 1.1**, from the published theorems 5.1–5.3. There are `c > 0` and `h₀` such that
for all integers `h ≥ h₀` and `x > h`, `P(x, h) ≥ min (x, c h (log h)^{4/3} / (log₂ h)^{1/3})`. -/
theorem theorem_1_1 (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ c > (0 : ℝ), ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      min (x : ℝ) (c * h * log h ^ ((4 : ℝ) / 3) / log (log h) ^ ((1 : ℝ) / 3)) ≤
          runLargestPrime x h :=
  runLargestPrime_lower_bound hB hS hT

/-- **Theorem 1.1 with the constant of §5.2**, `c = min (1, 0.35, (3/2) c_ST(3))`, where
`c_ST(3)` is a constant for which Theorem 5.3 holds with `A = 3`. -/
theorem theorem_1_1_paper_constant (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ cST > (0 : ℝ), ST76A 3 cST ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      min (x : ℝ) (min 1 (min (35 / 100) (3 / 2 * cST)) * h * log h ^ ((4 : ℝ) / 3) /
        log (log h) ^ ((1 : ℝ) / 3)) ≤ runLargestPrime x h :=
  runLargestPrime_lower_bound_paper_constant hB hS hT

/-- **Corollary 1.2**, from the published theorems 5.1–5.3. There are `C, c > 0` and `k₀` such
that for `k ≥ k₀`: (a) every `⌈C k (log₂ k)^{1/3} (log k)^{-4/3}⌉` consecutive integers `> k`
include a multiple of a prime `> k`, and `f_Sh(k)`, `f_E(k)` are finite and at most
`2C k (log₂ k)^{1/3} / (log k)^{4/3}`; (b) `P(C(n, k)) ≥ min (n - k + 1,
c k (log k)^{4/3} (log₂ k)^{-1/3})` for every `n ≥ 2k`. -/
theorem corollary_1_2 (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∀ x : ℕ, k < x →
        ∃ i < ⌈C * k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3)⌉₊,
          ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ x + i) ∧
      (shoreyGap k ≠ ⊤ ∧ ((shoreyGap k).toNat : ℝ) ≤
        2 * C * (k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3))) ∧
      (erdosGap k ≠ ⊤ ∧ ((erdosGap k).toNat : ℝ) ≤
        2 * C * (k * log (log k) ^ ((1 : ℝ) / 3) / log k ^ ((4 : ℝ) / 3))) ∧
      ∀ n : ℕ, 2 * k ≤ n → min ((n - k + 1 : ℕ) : ℝ)
        (c * k * log k ^ ((4 : ℝ) / 3) / log (log k) ^ ((1 : ℝ) / 3)) ≤
            largestPrimeFactor (n.choose k) :=
  gap_function_upper_bound hB hS hT

end LargePrimeGaps
