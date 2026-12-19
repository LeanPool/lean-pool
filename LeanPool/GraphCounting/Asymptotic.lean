/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.GraphCounting.Rankin
public import LeanPool.GraphCounting.Runtime

/-!
# Tier 3, stage R2: the running time is `2^{O(√n / log n)}`

We choose the parameters as explicit functions of `n`: with `ℓ = ⌊log₂ n⌋` and `s = ⌊√n⌋`,

  `A = ⌊s / ℓ²⌋`,  `Y = ℓ⁴`,  `U = A · Y`,

and prove (`opCount_r2`) that for all large `n` the step count of stage R1 satisfies

  `log opCount ≤ 23 √n / log n`,

hence (`opCount_subexp`) `opCount ≤ exp(ε √n)` eventually, for every `ε > 0`.

**Assumptions.**  None beyond Lean's standard axioms.  The one number-theoretic input, the
smooth-number bound `Ψ(x, (log x)^a) ≤ x^{1 - 1/a + ε}` (for fixed `a > 1`, `ε > 0`, `x` large;
the upper half of de Bruijn's `Ψ(x, (log x)^a) = x^{1 - 1/a + o(1)}`), is proved by Rankin's
method in `GraphProof/Rankin.lean` (`psi_polylog_upper`).  It is used once, with `a = 5`,
`ε = 1/10`.

No bound on the partition function is assumed: the rough block tables are bounded by the
elementary `card_boundedMS_Icc_le_pow` (`(T+1)^{2⌊√T⌋}`) instead.

The rate is weaker than the `√n · exp(-(1/4 - o(1))√(log n log log n))` claimed in Section 4
of the paper, which needs `log Y ≈ ½√(log n log log n)` and de Bruijn's upper bound
`Ψ(x, y) ≤ x · u^{-(1+o(1))u}` uniformly in `y`; the qualitative statement
`opCount = 2^{o(√n)}` is the same.
-/

@[expose] public section

open Finset Filter
open scoped Nat Topology

namespace GraphProof

/-! ### An elementary split bound (replaces the partition-function bound) -/

/-- **Split bound**: parts `≤ L` contribute at most `(N+1)^L` choices of multiplicities, parts
`> L` at most `(|S|+1)^{⌊N/(L+1)⌋}`. -/
theorem card_boundedMS_le_split (S : Finset ℕ) (hS : 0 ∉ S) (N L : ℕ) :
    (boundedMS S N).card ≤ (N + 1) ^ L * (S.card + 1) ^ (N / (L + 1)) := by
  have h1 : 0 ∉ S.filter (· ≤ L) := fun h => hS (mem_filter.mp h).1
  have h2 : 0 ∉ S.filter (fun k => ¬ k ≤ L) := fun h => hS (mem_filter.mp h).1
  calc (boundedMS S N).card
      ≤ (boundedMS (S.filter (· ≤ L)) N ×ˢ boundedMS (S.filter (fun k => ¬ k ≤ L)) N).card := by
        refine card_le_card_of_injOn
          (fun μ => (μ.filter (· ≤ L), μ.filter (fun k => ¬ k ≤ L))) ?_ ?_
        · intro μ hμ
          rw [mem_coe, mem_boundedMS hS] at hμ
          rw [mem_coe, mem_product, mem_boundedMS h1, mem_boundedMS h2]
          refine ⟨⟨fun x hx => ?_, (sum_filter_le_sum μ _).trans hμ.2⟩,
            ⟨fun x hx => ?_, (sum_filter_le_sum μ _).trans hμ.2⟩⟩
          · rw [Multiset.mem_filter] at hx
            exact mem_filter.mpr ⟨hμ.1 x hx.1, hx.2⟩
          · rw [Multiset.mem_filter] at hx
            exact mem_filter.mpr ⟨hμ.1 x hx.1, hx.2⟩
        · intro μ _ ν _ h
          simp only [Prod.mk.injEq] at h
          calc μ = μ.filter (· ≤ L) + μ.filter (fun k => ¬ k ≤ L) :=
                (Multiset.filter_add_not _ μ).symm
            _ = ν.filter (· ≤ L) + ν.filter (fun k => ¬ k ≤ L) := by rw [h.1, h.2]
            _ = ν := Multiset.filter_add_not _ ν
    _ = (boundedMS (S.filter (· ≤ L)) N).card *
          (boundedMS (S.filter (fun k => ¬ k ≤ L)) N).card := card_product _ _
    _ ≤ (N + 1) ^ L * (S.card + 1) ^ (N / (L + 1)) := by
        apply Nat.mul_le_mul
        · refine (card_boundedMS_le_prod _ h1 N).trans
            ((prod_le_pow_card _ _ (N + 1) fun k _ => ?_).trans ?_)
          · have := Nat.div_le_self N k
            omega
          · apply Nat.pow_le_pow_right (by omega)
            have hsub : S.filter (· ≤ L) ⊆ Icc 1 L := by
              intro k hk
              rw [mem_filter] at hk
              have hk0 : k ≠ 0 := fun h => hS (h ▸ hk.1)
              rw [mem_Icc]
              omega
            simpa using card_le_card hsub
        · refine (card_boundedMS_le_pow _ L (fun k hk => ?_) N).trans ?_
          · rw [mem_filter] at hk
            omega
          · apply Nat.pow_le_pow_left
            have := card_le_card (filter_subset (fun k => ¬ k ≤ L) S)
            omega

/-- `|{μ ⊆ [1,T], Σμ ≤ T}| ≤ (T+1)^{2⌊√T⌋}`: the elementary estimate
`∑_{t ≤ T} p(t) ≤ e^{O(√T log T)}`, enough for the running time. -/
theorem card_boundedMS_Icc_le_pow (T : ℕ) :
    (boundedMS (Icc 1 T) T).card ≤ (T + 1) ^ (2 * Nat.sqrt T) := by
  refine (card_boundedMS_le_split _ (by simp) T (Nat.sqrt T)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, two_mul, pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  have h : T < (Nat.sqrt T + 1) * (Nat.sqrt T + 1) := Nat.lt_succ_sqrt T
  have : T / (Nat.sqrt T + 1) < Nat.sqrt T + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h
  omega

/-! ### Smooth numbers

`Psi` and the bound `psi_polylog_upper` (`Ψ(x, y) ≤ x^{1 - 1/a + ε}` for `y ≤ (log x)^a`) are
proved by Rankin's method in `GraphProof/Rankin.lean`. -/

namespace AlgParams

variable (P : AlgParams)

/-- The smooth block `C_1` consists of `Y`-smooth integers `≤ U`. -/
theorem card_block_one_le_Psi : (P.block 1).card ≤ Psi P.U P.Y := by
  unfold Psi
  apply card_le_card
  intro k hk
  rw [mem_block, mem_middle] at hk
  have hA := P.hA2
  rw [mem_filter, mem_Icc]
  refine ⟨⟨by omega, hk.1.2⟩, fun p hp => ?_⟩
  by_contra hYp
  push Not at hYp
  have hpk := Nat.mem_primeFactors.mp hp
  have hpos : 0 < k.factorization p := hpk.1.factorization_pos_of_dvd hpk.2.2 hpk.2.1
  have h1 := congrArg (fun m => m.factorization p) hk.2
  simp only [factorization_roughPart, Finsupp.filter_apply, Nat.factorization_one,
    Finsupp.zero_apply] at h1
  split_ifs at h1 <;> omega

/-- **The step count is a single power of `n + 1`**:
`opCount ≤ (n+1)^{⌊n/(U+1)⌋ + Ψ(U,Y) + A + 2⌊√⌊n/(Y+1)⌋⌋ + 4}`.  Axiom-free. -/
theorem opCount_le_pow :
    P.opCount ≤ (P.n + 1) ^ (P.n / (P.U + 1) + Psi P.U P.Y + P.A +
      2 * Nat.sqrt (P.n / (P.Y + 1)) + 4) := by
  have hn : 2 ≤ P.n := P.hA2.trans (P.hAU.trans P.hUn)
  have hBlock : ∀ r ∈ P.roughs, r ≠ 1 → ∀ N ≤ P.n, (boundedMS (P.block r) N).card ≤
      (P.n / (P.Y + 1) + 1) ^ (2 * Nat.sqrt (P.n / (P.Y + 1))) := fun r hr hr1 N hN =>
    (P.card_boundedMS_block_le_Icc hr hr1 hN).trans (card_boundedMS_Icc_le_pow _)
  refine (P.opCount_le_of_block hBlock).trans ?_
  have hTn : P.n / (P.Y + 1) ≤ P.n := Nat.div_le_self _ _
  have hc := P.card_block_one_le_Psi
  have hAn : P.A ≤ P.n := P.hAU.trans P.hUn
  have hUn := P.hUn
  set X := P.n + 1 with hX
  set T := P.n / (P.Y + 1) with hT
  set L := Nat.sqrt T with hL
  set c := Psi P.U P.Y with hcdef
  have hX3 : 3 ≤ X := by omega
  have hX0 : 0 < X := by omega
  set M := c + P.A + 2 * L + 3 with hM
  have e1 : X ^ (P.block 1).card ≤ X ^ M := Nat.pow_le_pow_right hX0 (by omega)
  have e2 : P.U * (X ^ (P.A + 1) + 1) * (T + 1) ^ (2 * L) ≤ X ^ M := by
    have hU : P.U ≤ X := by omega
    have hS : X ^ (P.A + 1) + 1 ≤ X ^ (P.A + 2) := by
      have : 1 ≤ X ^ (P.A + 1) := Nat.one_le_pow _ _ hX0
      rw [pow_succ X (P.A + 1)]
      nlinarith
    have hB : (T + 1) ^ (2 * L) ≤ X ^ (2 * L) := Nat.pow_le_pow_left (by omega) _
    calc P.U * (X ^ (P.A + 1) + 1) * (T + 1) ^ (2 * L)
        ≤ X * X ^ (P.A + 2) * X ^ (2 * L) := Nat.mul_le_mul (Nat.mul_le_mul hU hS) hB
      _ = X ^ (P.A + 2 * L + 3) := by ring
      _ ≤ X ^ M := Nat.pow_le_pow_right hX0 (by omega)
  have e3 : X ^ (P.A + 1) * (P.A * X + 1) ≤ X ^ M := by
    have hA : P.A * X + 1 ≤ X ^ 2 := by
      have h1 : P.A * X ≤ P.n * X := Nat.mul_le_mul_right _ hAn
      have hXX : X ^ 2 = P.n * X + X := by rw [hX]; ring
      rw [hXX]
      omega
    calc X ^ (P.A + 1) * (P.A * X + 1) ≤ X ^ (P.A + 1) * X ^ 2 := Nat.mul_le_mul_left _ hA
      _ = X ^ (P.A + 3) := by ring
      _ ≤ X ^ M := Nat.pow_le_pow_right hX0 (by omega)
  have e4 : 3 * X ^ M ≤ X * X ^ M := Nat.mul_le_mul_right _ hX3
  calc X ^ (P.n / (P.U + 1)) * (X ^ (P.block 1).card +
        P.U * (X ^ (P.A + 1) + 1) * (T + 1) ^ (2 * L) + X ^ (P.A + 1) * (P.A * X + 1))
      ≤ X ^ (P.n / (P.U + 1)) * (X * X ^ M) := by
        apply Nat.mul_le_mul_left
        linarith
    _ = X ^ (P.n / (P.U + 1) + c + P.A + 2 * L + 4) := by
        rw [hM]
        ring

/-- **Exponent arithmetic** for the R2 parameters (`A = ⌊s/ℓ²⌋`, `Y = ℓ⁴`, `U = A·Y`,
`s = ⌊√n⌋`): if `16ℓ² ≤ s` and `4Ψ(U,Y)ℓ² ≤ s`, the exponent `E` of `opCount_le_pow` satisfies
`2Eℓ² ≤ 23 s`. -/
theorem exponent_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hA : P.A = Nat.sqrt P.n / ℓ ^ 2)
    (hY : P.Y = ℓ ^ 4) (hU : P.U = P.A * P.Y) (h16 : 16 * ℓ ^ 2 ≤ Nat.sqrt P.n)
    (hΨ : 4 * Psi P.U P.Y * ℓ ^ 2 ≤ Nat.sqrt P.n) :
    2 * (P.n / (P.U + 1) + Psi P.U P.Y + P.A + 2 * Nat.sqrt (P.n / (P.Y + 1)) + 4) * ℓ ^ 2 ≤
      23 * Nat.sqrt P.n := by
  have hq1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  have hY' : P.Y = ℓ ^ 2 * ℓ ^ 2 := by rw [hY, ← pow_add]
  have hAq : P.A * ℓ ^ 2 ≤ Nat.sqrt P.n := by rw [hA]; exact Nat.div_mul_le_self _ _
  have hAq' : Nat.sqrt P.n < P.A * ℓ ^ 2 + ℓ ^ 2 := by
    rw [hA]; exact Nat.lt_div_mul_add (by omega)
  have h2U : Nat.sqrt P.n * ℓ ^ 2 ≤ 2 * P.U := by
    have h : Nat.sqrt P.n ≤ 2 * (P.A * ℓ ^ 2) := by linarith
    calc Nat.sqrt P.n * ℓ ^ 2 ≤ 2 * (P.A * ℓ ^ 2) * ℓ ^ 2 := Nat.mul_le_mul_right _ h
      _ = 2 * P.U := by rw [hU, hY']; ring
  have hn4 : P.n ≤ 4 * (Nat.sqrt P.n * Nat.sqrt P.n) := by
    have h : P.n < (Nat.sqrt P.n + 1) * (Nat.sqrt P.n + 1) := Nat.lt_succ_sqrt P.n
    have hs1 : 1 ≤ Nat.sqrt P.n := by omega
    have hss : 1 * Nat.sqrt P.n ≤ Nat.sqrt P.n * Nat.sqrt P.n := Nat.mul_le_mul_right _ hs1
    nlinarith
  have ht1 : P.n / (P.U + 1) * ℓ ^ 2 ≤ 8 * Nat.sqrt P.n := by
    have hd : P.n / (P.U + 1) * (P.U + 1) ≤ P.n := Nat.div_mul_le_self _ _
    have key : P.n / (P.U + 1) * ℓ ^ 2 * Nat.sqrt P.n ≤ 8 * Nat.sqrt P.n * Nat.sqrt P.n := by
      calc P.n / (P.U + 1) * ℓ ^ 2 * Nat.sqrt P.n
          = P.n / (P.U + 1) * (Nat.sqrt P.n * ℓ ^ 2) := by ring
        _ ≤ P.n / (P.U + 1) * (2 * (P.U + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (P.n / (P.U + 1) * (P.U + 1)) := by ring
        _ ≤ 2 * P.n := Nat.mul_le_mul_left _ hd
        _ ≤ 8 * Nat.sqrt P.n * Nat.sqrt P.n := by linarith
    exact Nat.le_of_mul_le_mul_right key (by omega)
  have ht3 : Nat.sqrt (P.n / (P.Y + 1)) * ℓ ^ 2 ≤ Nat.sqrt P.n := by
    rw [Nat.le_sqrt]
    have hL : Nat.sqrt (P.n / (P.Y + 1)) * Nat.sqrt (P.n / (P.Y + 1)) ≤ P.n / (P.Y + 1) :=
      Nat.sqrt_le _
    have hT : P.n / (P.Y + 1) * (P.Y + 1) ≤ P.n := Nat.div_mul_le_self _ _
    calc Nat.sqrt (P.n / (P.Y + 1)) * ℓ ^ 2 * (Nat.sqrt (P.n / (P.Y + 1)) * ℓ ^ 2)
        = Nat.sqrt (P.n / (P.Y + 1)) * Nat.sqrt (P.n / (P.Y + 1)) * (ℓ ^ 2 * ℓ ^ 2) := by ring
      _ ≤ P.n / (P.Y + 1) * (P.Y + 1) := by
          rw [← hY']
          exact Nat.mul_le_mul hL (Nat.le_succ _)
      _ ≤ P.n := hT
  linarith

end AlgParams

/-! ### From the exponent to `log opCount` -/

/-- If `C ≤ (n+1)^E` and `2Eℓ² ≤ 23⌊√n⌋` with `ℓ = ⌊log₂ n⌋ ≥ 3`, then
`log C ≤ 23 √n / log n`. -/
theorem log_le_of_pow_bound {n E C : ℕ} (hℓ3 : 3 ≤ Nat.log 2 n)
    (hC : C ≤ (n + 1) ^ E) (hE : 2 * E * Nat.log 2 n ^ 2 ≤ 23 * Nat.sqrt n) :
    Real.log C ≤ 23 * Real.sqrt n / Real.log n := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hℓ3
  set ℓ := Nat.log 2 n with hℓdef
  have hℓ3' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hpow : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlogpow : Real.log ((2 : ℝ) ^ (ℓ + 1)) = (ℓ + 1) * Real.log 2 := by
    rw [Real.log_pow]
    push_cast
    ring
  have hmul : (ℓ + 1 : ℝ) * Real.log 2 ≤ (ℓ + 1) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have hlogn1 : Real.log (n + 1) ≤ ℓ + 1 := by
    have h1 : ((n : ℝ) + 1) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hpow
    calc Real.log (n + 1) ≤ Real.log (2 ^ (ℓ + 1)) := Real.log_le_log (by positivity) h1
      _ = (ℓ + 1) * Real.log 2 := hlogpow
      _ ≤ ℓ + 1 := by linarith
  have hn1 : (1 : ℝ) < n := by
    have : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 hn
    have : 2 ≤ n := le_trans (Nat.le_self_pow (by omega) 2) this
    exact_mod_cast this
  have hlogn : Real.log n ≤ ℓ := by
    have h1 : (n : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hpow.le
    calc Real.log n ≤ Real.log (2 ^ (ℓ + 1)) := Real.log_le_log (by linarith) h1
      _ = (ℓ + 1) * Real.log 2 := hlogpow
      _ ≤ ℓ := by linarith
  have hlognpos : 0 < Real.log n := Real.log_pos hn1
  have hlogC : Real.log C ≤ E * Real.log (n + 1) := by
    rcases Nat.eq_zero_or_pos C with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    · have : (C : ℝ) ≤ ((n : ℝ) + 1) ^ E := by exact_mod_cast hC
      calc Real.log C ≤ Real.log (((n : ℝ) + 1) ^ E) :=
            Real.log_le_log (by exact_mod_cast hpos) this
        _ = E * Real.log (n + 1) := Real.log_pow _ _
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hE' : (2 * E * ℓ ^ 2 : ℝ) ≤ 23 * Nat.sqrt n := by exact_mod_cast hE
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  calc Real.log C ≤ E * Real.log (n + 1) := hlogC
    _ ≤ E * (ℓ + 1) := mul_le_mul_of_nonneg_left hlogn1 hE0
    _ ≤ 23 * Nat.sqrt n / ℓ := by
        rw [le_div_iff₀ hℓpos]
        have : (0 : ℝ) ≤ E * ℓ * (ℓ - 1) := by
          apply mul_nonneg (mul_nonneg hE0 hℓpos.le)
          linarith
        nlinarith
    _ ≤ 23 * Real.sqrt n / ℓ := by gcongr
    _ ≤ 23 * Real.sqrt n / Real.log n :=
        div_le_div_of_nonneg_left (by positivity) hlognpos hlogn

/-! ### Growth lemmas -/

/-- Polynomials are eventually below exponentials. -/
theorem eventually_mul_pow_le_two_pow (c k : ℕ) :
    ∀ᶠ m : ℕ in atTop, c * (2 * m + 1) ^ k ≤ 2 ^ m := by
  have hpos : (0 : ℝ) < (c + 1) * 3 ^ k := by positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) one_lt_two).eventually
    (gt_mem_nhds (inv_pos.mpr hpos))
  filter_upwards [h, eventually_ge_atTop 1] with m hm hm1
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_lt_iff₀ h2] at hm
  have key : (m : ℝ) ^ k * ((c + 1) * 3 ^ k) < 2 ^ m := by
    calc (m : ℝ) ^ k * ((c + 1) * 3 ^ k)
        < (((c : ℝ) + 1) * 3 ^ k)⁻¹ * 2 ^ m * ((c + 1) * 3 ^ k) :=
          mul_lt_mul_of_pos_right hm hpos
      _ = 2 ^ m := by
          rw [mul_comm _ ((2 : ℝ) ^ m), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hb : (2 * m + 1) ^ k ≤ 3 ^ k * m ^ k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  have hb' : ((2 * m + 1 : ℕ) : ℝ) ^ k ≤ 3 ^ k * (m : ℝ) ^ k := by exact_mod_cast hb
  have : ((c * (2 * m + 1) ^ k : ℕ) : ℝ) < 2 ^ m := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc (c : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ k ≤ (c + 1) * (3 ^ k * m ^ k) :=
          mul_le_mul (by linarith) hb' (by positivity) (by positivity)
      _ = (m : ℝ) ^ k * ((c + 1) * 3 ^ k) := by ring
      _ < 2 ^ m := key
  exact_mod_cast this.le

theorem tendsto_log_div_two : Tendsto (fun n => Nat.log 2 n / 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨2 ^ (2 * b), fun n hn => by
    have := Nat.le_log_of_pow_le one_lt_two hn
    omega⟩

theorem two_pow_half_log_le_sqrt {n : ℕ} (hn : n ≠ 0) : 2 ^ (Nat.log 2 n / 2) ≤ Nat.sqrt n := by
  rw [Nat.le_sqrt, ← pow_add]
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hn)

/-- `c · (log₂ n)^k ≤ √n` for all large `n`. -/
theorem eventually_mul_log_pow_le_sqrt (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * Nat.log 2 n ^ k ≤ Nat.sqrt n := by
  filter_upwards [tendsto_log_div_two.eventually (eventually_mul_pow_le_two_pow c k),
    eventually_ge_atTop 1] with n hn hn1
  have hl : Nat.log 2 n ≤ 2 * (Nat.log 2 n / 2) + 1 := by omega
  exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl k)).trans
    (hn.trans (two_pow_half_log_le_sqrt (by omega)))

/-! ### The parameters and the main theorem -/

/-- The R2 parameters: with `ℓ = ⌊log₂ n⌋` and `s = ⌊√n⌋`, `A = ⌊s/ℓ²⌋`, `Y = ℓ⁴`, `U = A·Y`. -/
def r2Params (n : ℕ) (hA : 2 ≤ Nat.sqrt n / Nat.log 2 n ^ 2) (hℓ : 1 ≤ Nat.log 2 n)
    (hU : Nat.sqrt n / Nat.log 2 n ^ 2 * Nat.log 2 n ^ 4 ≤ n) : AlgParams where
  n := n
  Y := Nat.log 2 n ^ 4
  U := Nat.sqrt n / Nat.log 2 n ^ 2 * Nat.log 2 n ^ 4
  A := Nat.sqrt n / Nat.log 2 n ^ 2
  hA2 := hA
  hAU := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 4)
  hUn := hU
  hAY := le_refl _

/-- **Stage R2, main theorem.**  For all large `n`, the algorithm with the R2 parameters
(`A = ⌊⌊√n⌋/ℓ²⌋`, `Y = ℓ⁴`, `U = A·Y`, `ℓ = ⌊log₂ n⌋`) makes `opCount ≤ e^{23√n / log n}`
steps.  Uses the smooth-number bound `psi_polylog_upper` (Rankin) once. -/
theorem opCount_r2 :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      Real.log P.opCount ≤ 23 * Real.sqrt n / Real.log n := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (psi_polylog_upper 5 (1 / 10) (by norm_num) (by norm_num))
  filter_upwards [tendsto_log_div_two.eventually (eventually_ge_atTop 4000),
    eventually_mul_log_pow_le_sqrt (4 ^ 10) 38, eventually_mul_log_pow_le_sqrt (2 * x₀) 0,
    eventually_ge_atTop 2] with n hℓ8 hgrow hx hn2
  have hpow2 := two_pow_half_log_le_sqrt (n := n) (by omega)
  have hss : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  set ℓ := Nat.log 2 n with hℓdef
  set s := Nat.sqrt n with hsdef
  have hℓ : 8000 ≤ ℓ := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hq : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ1
  have h16 : 16 * ℓ ^ 2 ≤ s :=
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hℓ1 (by norm_num))).trans hgrow
  have hx' : 2 * x₀ ≤ s := by simpa using hx
  set A := s / ℓ ^ 2 with hAdef
  have hA2 : 2 ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hAq : A * ℓ ^ 2 ≤ s := Nat.div_mul_le_self s _
  have hUs : A * ℓ ^ 4 ≤ s * ℓ ^ 2 := by
    calc A * ℓ ^ 4 = A * ℓ ^ 2 * ℓ ^ 2 := by ring
      _ ≤ s * ℓ ^ 2 := Nat.mul_le_mul_right _ hAq
  have hUn : A * ℓ ^ 4 ≤ n :=
    hUs.trans ((Nat.mul_le_mul_left s (by omega : ℓ ^ 2 ≤ s)).trans hss)
  refine ⟨r2Params n hA2 hℓ1 hUn, rfl, rfl, rfl, rfl, ?_⟩
  set P := r2Params n hA2 hℓ1 hUn with hPdef
  set U := A * ℓ ^ 4 with hUdef
  -- the smooth block is small (the only use of `psi_polylog_upper`)
  have hAq' : s < A * ℓ ^ 2 + ℓ ^ 2 := Nat.lt_div_mul_add (by omega)
  have hU2 : s ≤ 2 * U := by
    have h4 : A * ℓ ^ 2 ≤ U := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hℓ1 (by norm_num))
    linarith
  have hUx : x₀ ≤ U := by omega
  have hUm : 2 ^ (ℓ / 2 - 1) ≤ U := by
    have e : 2 ^ (ℓ / 2) = 2 * 2 ^ (ℓ / 2 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have : 2 * 2 ^ (ℓ / 2 - 1) ≤ 2 * U := by
      rw [← e]
      exact hpow2.trans hU2
    omega
  have hlog2 := Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlogU : (ℓ : ℝ) / 4 * Real.log 2 ≤ Real.log U := by
    have h1 : Real.log ((2 : ℝ) ^ (ℓ / 2 - 1)) ≤ Real.log U :=
      Real.log_le_log (by positivity) (by exact_mod_cast hUm)
    rw [Real.log_pow] at h1
    have h2 : (ℓ : ℝ) ≤ 4 * ((ℓ / 2 - 1 : ℕ) : ℝ) := by
      have : ℓ ≤ 4 * (ℓ / 2 - 1) := by omega
      exact_mod_cast this
    nlinarith
  have hbase : (1 : ℝ) ≤ ℓ * (Real.log 2 / 4) ^ 5 := by
    have h1 : ((0.6931471803 : ℝ) / 4) ^ 5 ≤ (Real.log 2 / 4) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h8 : (8000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have h3 : (1 : ℝ) ≤ 8000 * ((0.6931471803 : ℝ) / 4) ^ 5 := by norm_num
    have h4 : (8000 : ℝ) * ((0.6931471803 : ℝ) / 4) ^ 5 ≤ ℓ * (Real.log 2 / 4) ^ 5 :=
      mul_le_mul h8 h1 (by positivity) (by positivity)
    linarith
  have hYlog : ((ℓ ^ 4 : ℕ) : ℝ) ≤ Real.log U ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    have h0 : (0 : ℝ) ≤ ℓ / 4 * Real.log 2 := by positivity
    calc (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 4 * (ℓ * (Real.log 2 / 4) ^ 5) :=
          le_mul_of_one_le_right (by positivity) hbase
      _ = (ℓ / 4 * Real.log 2) ^ 5 := by ring
      _ ≤ Real.log U ^ 5 := pow_le_pow_left₀ h0 hlogU 5
  have hΨr : (Psi U (ℓ ^ 4) : ℝ) ≤ (U : ℝ) ^ ((9 : ℝ) / 10) := by
    have h := hx₀ U hUx (ℓ ^ 4) hYlog
    rwa [show (1 : ℝ) - 1 / 5 + 1 / 10 = 9 / 10 by norm_num] at h
  have hΨ10 : Psi U (ℓ ^ 4) ^ 10 ≤ U ^ 9 := by
    have h1 : (Psi U (ℓ ^ 4) : ℝ) ^ 10 ≤ ((U : ℝ) ^ ((9 : ℝ) / 10)) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hΨr 10
    have e : ((U : ℝ) ^ ((9 : ℝ) / 10)) ^ 10 = (U : ℝ) ^ 9 := by
      rw [← Real.rpow_natCast ((U : ℝ) ^ ((9 : ℝ) / 10)) 10,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast (U : ℝ) 9]
      norm_num
    rw [e] at h1
    exact_mod_cast h1
  have hΨs : 4 * Psi U (ℓ ^ 4) * ℓ ^ 2 ≤ s := by
    have h : (4 * Psi U (ℓ ^ 4) * ℓ ^ 2) ^ 10 ≤ s ^ 10 := by
      calc (4 * Psi U (ℓ ^ 4) * ℓ ^ 2) ^ 10 = 4 ^ 10 * Psi U (ℓ ^ 4) ^ 10 * ℓ ^ 20 := by ring
        _ ≤ 4 ^ 10 * U ^ 9 * ℓ ^ 20 := by gcongr
        _ ≤ 4 ^ 10 * (s * ℓ ^ 2) ^ 9 * ℓ ^ 20 := by gcongr
        _ = s ^ 9 * (4 ^ 10 * ℓ ^ 38) := by ring
        _ ≤ s ^ 9 * s := by gcongr
        _ = s ^ 10 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h
  -- assemble
  have hE := P.exponent_bound hℓ1 rfl rfl rfl h16 hΨs
  exact log_le_of_pow_bound (n := n) (le_trans (by norm_num : 3 ≤ 8000) hℓ) P.opCount_le_pow hE

/-- **Corollary: `opCount = 2^{o(√n)}`.**  For every `ε > 0`, eventually
`opCount ≤ exp(ε √n)` with the R2 parameters. -/
theorem opCount_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      (P.opCount : ℝ) ≤ Real.exp (ε * Real.sqrt n) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 23 / ε ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [opCount_r2, hlog] with n hP hl
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := hP
  refine ⟨P, h1, h2, h3, h4, ?_⟩
  have hlpos : 0 < Real.log n := lt_of_lt_of_le (div_pos (by norm_num) hε) hl
  have h23 : 23 ≤ ε * Real.log n := by
    rw [div_le_iff₀ hε] at hl
    linarith
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hlogle : Real.log P.opCount ≤ ε * Real.sqrt n := by
    refine h5.trans ?_
    rw [div_le_iff₀ hlpos]
    nlinarith
  rcases Nat.eq_zero_or_pos P.opCount with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  · calc (P.opCount : ℝ) = Real.exp (Real.log P.opCount) :=
          (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (ε * Real.sqrt n) := Real.exp_le_exp.mpr hlogle

/-! ## Log-cost RAM bit complexity and peak space (R3)

The bit-cost model `totalBitCost` and the space model `spaceBits` are defined in `Runtime.lean`;
their polynomial bridges to `opCount` / `(n+1)^(A+8)` feed the same
`log_le_of_pow_bound` machinery. -/

/-- `log_le_of_pow_bound` with a general constant `K`. -/
theorem log_le_of_pow_bound_gen {n E C K : ℕ} (hℓ3 : 3 ≤ Nat.log 2 n)
    (hC : C ≤ (n + 1) ^ E) (hE : 2 * E * Nat.log 2 n ^ 2 ≤ K * Nat.sqrt n) :
    Real.log C ≤ K * Real.sqrt n / Real.log n := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hℓ3
  set ℓ := Nat.log 2 n with hℓdef
  have hℓ3' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hpow : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlogpow : Real.log ((2 : ℝ) ^ (ℓ + 1)) = (ℓ + 1) * Real.log 2 := by
    rw [Real.log_pow]
    push_cast
    ring
  have hmul : (ℓ + 1 : ℝ) * Real.log 2 ≤ (ℓ + 1) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have hlogn1 : Real.log (n + 1) ≤ ℓ + 1 := by
    have h1 : ((n : ℝ) + 1) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hpow
    calc Real.log (n + 1) ≤ Real.log (2 ^ (ℓ + 1)) := Real.log_le_log (by positivity) h1
      _ = (ℓ + 1) * Real.log 2 := hlogpow
      _ ≤ ℓ + 1 := by linarith
  have hn1 : (1 : ℝ) < n := by
    have : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 hn
    have : 2 ≤ n := le_trans (Nat.le_self_pow (by omega) 2) this
    exact_mod_cast this
  have hlogn : Real.log n ≤ ℓ := by
    have h1 : (n : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hpow.le
    calc Real.log n ≤ Real.log (2 ^ (ℓ + 1)) := Real.log_le_log (by linarith) h1
      _ = (ℓ + 1) * Real.log 2 := hlogpow
      _ ≤ ℓ := by linarith
  have hlognpos : 0 < Real.log n := Real.log_pos hn1
  have hlogC : Real.log C ≤ E * Real.log (n + 1) := by
    rcases Nat.eq_zero_or_pos C with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    · have : (C : ℝ) ≤ ((n : ℝ) + 1) ^ E := by exact_mod_cast hC
      calc Real.log C ≤ Real.log (((n : ℝ) + 1) ^ E) :=
            Real.log_le_log (by exact_mod_cast hpos) this
        _ = E * Real.log (n + 1) := Real.log_pow _ _
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hE' : (2 * E * ℓ ^ 2 : ℝ) ≤ (K : ℝ) * Nat.sqrt n := by exact_mod_cast hE
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  calc Real.log C ≤ E * Real.log (n + 1) := hlogC
    _ ≤ E * (ℓ + 1) := mul_le_mul_of_nonneg_left hlogn1 hE0
    _ ≤ K * Nat.sqrt n / ℓ := by
        rw [le_div_iff₀ hℓpos]
        have : (0 : ℝ) ≤ E * ℓ * (ℓ - 1) := by
          apply mul_nonneg (mul_nonneg hE0 hℓpos.le)
          linarith
        nlinarith
    _ ≤ K * Real.sqrt n / ℓ := by gcongr
    _ ≤ K * Real.sqrt n / Real.log n :=
        div_le_div_of_nonneg_left (by positivity) hlognpos hlogn

/-- Single-power bound for `totalBitCost`: the exponent of `opCount_le_pow` shifted by `16`. -/
theorem totalBitCost_le_pow (P : AlgParams) :
    P.totalBitCost ≤
      (P.n + 1) ^ (P.n / (P.U + 1) + Psi P.U P.Y + P.A +
        2 * Nat.sqrt (P.n / (P.Y + 1)) + 20) := by
  have hn : 2 ≤ P.n := P.hA2.trans (P.hAU.trans P.hUn)
  have h1 := P.totalBitCost_le_poly_mul_opCount hn
  have h2 := P.opCount_le_pow
  set X := P.n + 1 with hX
  set E := P.n / (P.U + 1) + Psi P.U P.Y + P.A + 2 * Nat.sqrt (P.n / (P.Y + 1)) + 4 with hE
  have hX3 : 3 ≤ X := by omega
  have h3 : P.opCount + 1 ≤ X * X ^ E := by
    have : 1 ≤ X ^ E := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc P.totalBitCost ≤ X ^ 15 * (P.opCount + 1) := h1
    _ ≤ X ^ 15 * (X * X ^ E) := Nat.mul_le_mul_left _ h3
    _ = X ^ (E + 16) := by ring
    _ = _ := by rw [hE]

/-- Parameter existence shared by the R3 theorems: the R2 parameters with the three size
inequalities needed for `exponent_bound`. -/
theorem r2_good :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧ 8000 ≤ Nat.log 2 n ∧
      16 * Nat.log 2 n ^ 2 ≤ Nat.sqrt n ∧ 4 * Psi P.U P.Y * Nat.log 2 n ^ 2 ≤ Nat.sqrt n := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (psi_polylog_upper 5 (1 / 10) (by norm_num) (by norm_num))
  filter_upwards [tendsto_log_div_two.eventually (eventually_ge_atTop 4000),
    eventually_mul_log_pow_le_sqrt (4 ^ 10) 38, eventually_mul_log_pow_le_sqrt (2 * x₀) 0,
    eventually_ge_atTop 2] with n hℓ8 hgrow hx hn2
  have hpow2 := two_pow_half_log_le_sqrt (n := n) (by omega)
  have hss : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  set ℓ := Nat.log 2 n with hℓdef
  set s := Nat.sqrt n with hsdef
  have hℓ : 8000 ≤ ℓ := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hq : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ1
  have h16 : 16 * ℓ ^ 2 ≤ s :=
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hℓ1 (by norm_num))).trans hgrow
  have hx' : 2 * x₀ ≤ s := by simpa using hx
  set A := s / ℓ ^ 2 with hAdef
  have hA2 : 2 ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hAq : A * ℓ ^ 2 ≤ s := Nat.div_mul_le_self s _
  have hUs : A * ℓ ^ 4 ≤ s * ℓ ^ 2 := by
    calc A * ℓ ^ 4 = A * ℓ ^ 2 * ℓ ^ 2 := by ring
      _ ≤ s * ℓ ^ 2 := Nat.mul_le_mul_right _ hAq
  have hUn : A * ℓ ^ 4 ≤ n :=
    hUs.trans ((Nat.mul_le_mul_left s (by omega : ℓ ^ 2 ≤ s)).trans hss)
  refine ⟨r2Params n hA2 hℓ1 hUn, rfl, rfl, rfl, rfl, ?_⟩
  set P := r2Params n hA2 hℓ1 hUn with hPdef
  set U := A * ℓ ^ 4 with hUdef
  -- the smooth block is small (the only use of `psi_polylog_upper`)
  have hAq' : s < A * ℓ ^ 2 + ℓ ^ 2 := Nat.lt_div_mul_add (by omega)
  have hU2 : s ≤ 2 * U := by
    have h4 : A * ℓ ^ 2 ≤ U := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hℓ1 (by norm_num))
    linarith
  have hUx : x₀ ≤ U := by omega
  have hUm : 2 ^ (ℓ / 2 - 1) ≤ U := by
    have e : 2 ^ (ℓ / 2) = 2 * 2 ^ (ℓ / 2 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have : 2 * 2 ^ (ℓ / 2 - 1) ≤ 2 * U := by
      rw [← e]
      exact hpow2.trans hU2
    omega
  have hlog2 := Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlogU : (ℓ : ℝ) / 4 * Real.log 2 ≤ Real.log U := by
    have h1 : Real.log ((2 : ℝ) ^ (ℓ / 2 - 1)) ≤ Real.log U :=
      Real.log_le_log (by positivity) (by exact_mod_cast hUm)
    rw [Real.log_pow] at h1
    have h2 : (ℓ : ℝ) ≤ 4 * ((ℓ / 2 - 1 : ℕ) : ℝ) := by
      have : ℓ ≤ 4 * (ℓ / 2 - 1) := by omega
      exact_mod_cast this
    nlinarith
  have hbase : (1 : ℝ) ≤ ℓ * (Real.log 2 / 4) ^ 5 := by
    have h1 : ((0.6931471803 : ℝ) / 4) ^ 5 ≤ (Real.log 2 / 4) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h8 : (8000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have h3 : (1 : ℝ) ≤ 8000 * ((0.6931471803 : ℝ) / 4) ^ 5 := by norm_num
    have h4 : (8000 : ℝ) * ((0.6931471803 : ℝ) / 4) ^ 5 ≤ ℓ * (Real.log 2 / 4) ^ 5 :=
      mul_le_mul h8 h1 (by positivity) (by positivity)
    linarith
  have hYlog : ((ℓ ^ 4 : ℕ) : ℝ) ≤ Real.log U ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    have h0 : (0 : ℝ) ≤ ℓ / 4 * Real.log 2 := by positivity
    calc (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 4 * (ℓ * (Real.log 2 / 4) ^ 5) :=
          le_mul_of_one_le_right (by positivity) hbase
      _ = (ℓ / 4 * Real.log 2) ^ 5 := by ring
      _ ≤ Real.log U ^ 5 := pow_le_pow_left₀ h0 hlogU 5
  have hΨr : (Psi U (ℓ ^ 4) : ℝ) ≤ (U : ℝ) ^ ((9 : ℝ) / 10) := by
    have h := hx₀ U hUx (ℓ ^ 4) hYlog
    rwa [show (1 : ℝ) - 1 / 5 + 1 / 10 = 9 / 10 by norm_num] at h
  have hΨ10 : Psi U (ℓ ^ 4) ^ 10 ≤ U ^ 9 := by
    have h1 : (Psi U (ℓ ^ 4) : ℝ) ^ 10 ≤ ((U : ℝ) ^ ((9 : ℝ) / 10)) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hΨr 10
    have e : ((U : ℝ) ^ ((9 : ℝ) / 10)) ^ 10 = (U : ℝ) ^ 9 := by
      rw [← Real.rpow_natCast ((U : ℝ) ^ ((9 : ℝ) / 10)) 10,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast (U : ℝ) 9]
      norm_num
    rw [e] at h1
    exact_mod_cast h1
  have hΨs : 4 * Psi U (ℓ ^ 4) * ℓ ^ 2 ≤ s := by
    have h : (4 * Psi U (ℓ ^ 4) * ℓ ^ 2) ^ 10 ≤ s ^ 10 := by
      calc (4 * Psi U (ℓ ^ 4) * ℓ ^ 2) ^ 10 = 4 ^ 10 * Psi U (ℓ ^ 4) ^ 10 * ℓ ^ 20 := by ring
        _ ≤ 4 ^ 10 * U ^ 9 * ℓ ^ 20 := by gcongr
        _ ≤ 4 ^ 10 * (s * ℓ ^ 2) ^ 9 * ℓ ^ 20 := by gcongr
        _ = s ^ 9 * (4 ^ 10 * ℓ ^ 38) := by ring
        _ ≤ s ^ 9 * s := by gcongr
        _ = s ^ 10 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h
  exact ⟨hℓ, h16, hΨs⟩

/-- **R3 bit-complexity theorem.** With the R2 parameters, eventually
`ln(totalBitCost) ≤ 25 √n / ln n`. -/
theorem totalBitCost_r2 :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      Real.log P.totalBitCost ≤ 25 * Real.sqrt n / Real.log n := by
  filter_upwards [r2_good] with n hP
  obtain ⟨P, h1, h2, h3, h4, hℓ, h16, hΨ⟩ := hP
  refine ⟨P, h1, h2, h3, h4, ?_⟩
  have hℓ1 : 1 ≤ Nat.log 2 n := by omega
  have hE := P.exponent_bound hℓ1 (h1 ▸ h2) h3 h4 (h1 ▸ h16) (h1 ▸ hΨ)
  rw [h1] at hE
  have hE' : 2 * (P.n / (P.U + 1) + Psi P.U P.Y + P.A + 2 * Nat.sqrt (P.n / (P.Y + 1)) + 20) *
      Nat.log 2 n ^ 2 ≤ 25 * Nat.sqrt n := by
    rw [h1]
    nlinarith
  have hC := totalBitCost_le_pow P
  rw [h1] at hC hE'
  exact log_le_of_pow_bound_gen (K := 25) (by omega) hC hE'

/-- **Bit complexity is `2^{o(√n)}`.** -/
theorem totalBitCost_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      (P.totalBitCost : ℝ) ≤ Real.exp (ε * Real.sqrt n) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 25 / ε ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [totalBitCost_r2, hlog] with n hP hl
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := hP
  refine ⟨P, h1, h2, h3, h4, ?_⟩
  have hlpos : 0 < Real.log n := lt_of_lt_of_le (div_pos (by norm_num) hε) hl
  have h23 : 25 ≤ ε * Real.log n := by
    rw [div_le_iff₀ hε] at hl
    linarith
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hlogle : Real.log P.totalBitCost ≤ ε * Real.sqrt n := by
    refine h5.trans ?_
    rw [div_le_iff₀ hlpos]
    nlinarith
  rcases Nat.eq_zero_or_pos P.totalBitCost with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  · calc (P.totalBitCost : ℝ) = Real.exp (Real.log P.totalBitCost) :=
          (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (ε * Real.sqrt n) := Real.exp_le_exp.mpr hlogle

/-- **R3 peak-space theorem.** With the R2 parameters, eventually
`ln(spaceBits) ≤ 3 √n / ln n`. -/
theorem spaceBits_r2 :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      Real.log P.spaceBits ≤ 3 * Real.sqrt n / Real.log n := by
  filter_upwards [r2_good] with n hP
  obtain ⟨P, h1, h2, h3, h4, hℓ, h16, hΨ⟩ := hP
  refine ⟨P, h1, h2, h3, h4, ?_⟩
  have hn := P.spaceBits_le_pow (P.hA2.trans (P.hAU.trans P.hUn))
  have hAq : P.A * Nat.log 2 n ^ 2 ≤ Nat.sqrt n := by rw [h2]; exact Nat.div_mul_le_self _ _
  rw [h1] at hn
  exact log_le_of_pow_bound_gen (K := 3) (by omega) hn (by nlinarith)

/-- **Peak space is `2^{o(√n)}` bits.** -/
theorem spaceBits_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ P : AlgParams, P.n = n ∧ P.A = Nat.sqrt n / Nat.log 2 n ^ 2 ∧
      P.Y = Nat.log 2 n ^ 4 ∧ P.U = P.A * P.Y ∧
      (P.spaceBits : ℝ) ≤ Real.exp (ε * Real.sqrt n) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 3 / ε ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [spaceBits_r2, hlog] with n hP hl
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := hP
  refine ⟨P, h1, h2, h3, h4, ?_⟩
  have hlpos : 0 < Real.log n := lt_of_lt_of_le (div_pos (by norm_num) hε) hl
  have h23 : 3 ≤ ε * Real.log n := by
    rw [div_le_iff₀ hε] at hl
    linarith
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hlogle : Real.log P.spaceBits ≤ ε * Real.sqrt n := by
    refine h5.trans ?_
    rw [div_le_iff₀ hlpos]
    nlinarith
  rcases Nat.eq_zero_or_pos P.spaceBits with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  · calc (P.spaceBits : ℝ) = Real.exp (Real.log P.spaceBits) :=
          (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (ε * Real.sqrt n) := Real.exp_le_exp.mpr hlogle

end GraphProof
