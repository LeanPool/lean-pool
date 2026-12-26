/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Tight

public import LeanPool.LonelyRunnerTen.LonelyRunner.PrimePolynomial

/-!
# Lemma 11 (`ZMod 17` polynomial method) and unconditional `Tight 16 257`

Specializes Sungkawichai and Trakulthongchai's Proposition 4.1
(https://arxiv.org/abs/2604.23906v3) to `K + 1 = 17` via the polynomial indicator method, closing
`Lemma11ForSixteen` and `Tight 16 257` unconditionally with zero hypotheses:

* `lemma11_16_zmod`: for any `u : Fin 16 → ZMod 17` with both a zero coordinate and a nonzero
  coordinate, there exist nonzero `s, n : ZMod 17` such that `s * u i + n * (i + 1) ∉ {0, -1}`
  for all `i : Fin 16`.
* `lemma11_16_bounded`: integer lift with `1 ≤ s, n ≤ 16`.
* `lemma11_16 : Lemma11ForSixteen`: closes the hypothesis of `tight16_of_lemma11`.
* `tight_16_257 : Tight 16 257` (and `tight_16_of_ge` for any `Q0 ≥ 257`).
* `criterion_16`, `criterion_fold_16`: specializations of `criterion` and `criterion_fold` at
  `K = 16`, `Q0 = 257` with the `Tight` hypothesis discharged.
-/

@[expose] public section

namespace LonelyRunner

section Lemma11

private instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- **Lemma 11 over `ZMod 17`** (Sungkawichai and Trakulthongchai, Proposition 4.1, https://arxiv.org/abs/2604.23906v3).
If `u : Fin 16 → ZMod 17` has at least one zero coordinate and at least one nonzero coordinate,
then there exist `s, n : ZMod 17` with `s ≠ 0`, `n ≠ 0`, and
`s * u i + n * (i + 1) ∉ {0, -1}` for every `i : Fin 16`. -/
theorem lemma11_16_zmod (u : Fin 16 → ZMod 17)
    (hu0 : ∃ i, u i = 0) (hunz : ∃ i, u i ≠ 0) :
    ∃ s n : ZMod 17, s ≠ 0 ∧ n ≠ 0 ∧ ∀ i : Fin 16,
      s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ 0 ∧
      s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ -1 :=
  @lemma11_zmod_prime 16 (by decide) fact_prime_17 u hu0 hunz

/-- **Bounded integer form of Lemma 11**: produces `1 ≤ s, n ≤ 16` in `ℤ`. -/
theorem lemma11_16_bounded (u : Fin 16 → ZMod 17)
    (hu0 : ∃ i, u i = 0) (hunz : ∃ i, u i ≠ 0) :
    ∃ s n : ℤ, 1 ≤ s ∧ s ≤ 16 ∧ 1 ≤ n ∧ n ≤ 16 ∧
      ∀ i : Fin 16,
        (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ 0 ∧
        (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ -1 := by
  obtain ⟨s, n, hs0, hn0, hsn⟩ := lemma11_16_zmod u hu0 hunz
  have hs_ne : s.val ≠ 0 := fun h => hs0 (by rw [← ZMod.natCast_zmod_val s, h, Nat.cast_zero])
  have hs_lt : s.val < 17 := s.val_lt
  have hn_ne : n.val ≠ 0 := fun h => hn0 (by rw [← ZMod.natCast_zmod_val n, h, Nat.cast_zero])
  have hn_lt : n.val < 17 := n.val_lt
  refine ⟨(s.val : ℤ), (n.val : ℤ), by omega, by omega, by omega, by omega, fun i => ?_⟩
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hsn i

/-- **Lemma 11 (`Lemma11ForSixteen`)**, proved unconditionally with zero hypotheses. -/
theorem lemma11_16 : Lemma11ForSixteen := by
  intro u hu0 hunz
  obtain ⟨s, n, -, -, -, -, hsn⟩ := lemma11_16_bounded u hu0 hunz
  exact ⟨s, n, hsn⟩

end Lemma11

/-! ### Unconditional `Tight 16 257` and `K = 16` divisibility criteria -/

/-- **`Tight 16 257` holds unconditionally** (zero hypotheses). -/
theorem tight_16_257 : Tight 16 257 :=
  tight16_of_lemma11 lemma11_16

/-- Monotonicity wrapper: `Tight 16 Q0` holds unconditionally for every `Q0 ≥ 257`
(in particular for `Q0 = 273` as used by conservative `lq > 272` thresholds). -/
theorem tight_16_of_ge {Q0 : ℕ} (hQ0 : 257 ≤ Q0) : Tight 16 Q0 :=
  fun Q hQ => tight_16_257 Q (le_trans hQ0 hQ)

/-- **Divisibility criterion (`criterion`) specialized to `K = 16`, `Q0 = 257`** with the
`Tight 16 257` hypothesis discharged unconditionally. -/
theorem criterion_16 {q : ℕ} (hq : q.Prime) (hq17 : 17 < q) (H : HypH 16)
    {α : Type*} (cls : (Fin 16 → ℤ) → α)
    (hcls : ∀ w w' : Fin 16 → ℤ, (∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) → cls w = cls w')
    (R : Set α)
    (hR : ∀ c : Fin 16 → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree 16 q c →
      ∃ a : ℤ, cls (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin 16 → ℤ,
      WitnessFree 16 (2 ^ e * q) w → cls w = r → Alt 16 q 257 e w)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion hq hq17 H 257 tight_16_257 cls hcls R hR hcert v hv hprim

/-- **Folded-class divisibility criterion (`criterion_fold`) specialized to `K = 16`, `Q0 = 257`**
with the `Tight 16 257` hypothesis discharged unconditionally. -/
theorem criterion_fold_16 {q : ℕ} (hq : q.Prime) (hq17 : 17 < q) (H : HypH 16)
    (R : Set (Multiset ℕ))
    (hR : ∀ c : Fin 16 → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree 16 q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin 16 → ℤ,
      WitnessFree 16 (2 ^ e * q) w → foldClasses q w = r → Alt 16 q 257 e w)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion_fold hq hq17 H 257 tight_16_257 R hR hcert v hv hprim

end LonelyRunner
