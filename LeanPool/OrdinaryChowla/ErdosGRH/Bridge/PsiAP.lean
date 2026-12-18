/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Zeta
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Orthogonality

/-!
# The uniform bridge: `ψ(x; q, a) = x/φ(q) + O(√x (log qx)^4)` under GRH

Sandwich with `h = φ(q) √x` when `φ(q) ≤ √x/4` (so `h ≤ x/4` and the lower base point `x - h ≥ 1`),
`δ = 1/log x`; then `(x+h)/h ≤ √x + 1`, `log(4q((x+h)/h+5)) ≤ 2 log(qx)`, and the main-term slack
is `(1 + h/2)/φ(q) ≤ 1 + √x/2`. When `φ(q) > √x/4` the trivial bound
`ψ(x;q,a) ≤ log x · (x/q + 1)` and `x/φ(q) < 4√x` suffice; `x < 16` is trivial too.
-/

@[expose] public noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

/-- The engine for one character mod `q`, constant uniform in `q` and `χ`. -/
theorem psi1_char_diff_bound (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) ⦃x h δ : ℝ⦄,
      1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
      ‖(psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h) - psi1 (fun n ↦ χ n * (Λ n : ℂ)) x) / h
          - (if χ = 1 then 1 else 0) * ((x - 1 + h / 2 : ℝ) : ℂ)‖ ≤
        C / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
          Real.log ((x + h) / h + 5) := by
  obtain ⟨C, hC, hE⟩ := engine
  exact ⟨C, hC, fun q _ χ x h δ hx hh hδ hδ2 ↦
    hE (bridgeInput_entireL χ (fun s hs ↦ entireL_ne_zero_of_GRH hGRH χ hs)) hx hh hδ hδ2⟩

/-- Averaged sums in a reduced residue class. -/
theorem psi1R_residueClass_diff_bound (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
        |(psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
            - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
            - (x - 1 + h / 2) / q.totient| ≤
          C / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
            Real.log ((x + h) / h + 5) := by
  obtain ⟨C, hC, hB⟩ := psi1_char_diff_bound hGRH
  refine ⟨C, hC, fun q _ a ha x h δ hx hh hδ hδ2 ↦ ?_⟩
  set z : DirichletCharacter ℂ q → ℂ := fun χ ↦
    (psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h) - psi1 (fun n ↦ χ n * (Λ n : ℂ)) x) / h -
      (if χ = 1 then 1 else 0) * ((x - 1 + h / 2 : ℝ) : ℂ) with hz_def
  have hz := norm_average_le a z (fun χ ↦ hB q χ hx hh hδ hδ2)
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ =
      ((∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) (x + h)) -
        (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psi1 (fun n ↦ χ n * (Λ n : ℂ)) x)) / h -
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0)) *
        ((x - 1 + h / 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun χ _ ↦ ?_)
    simp only [hz_def]
    ring
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hkey : (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * z χ =
      (((psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
          - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
          - (x - 1 + h / 2) / q.totient : ℝ) : ℂ) := by
    rw [hsum, sum_char_inv_mul_ite_one ha]
    push_cast
    rw [psi1R_residueClass_eq ha, psi1R_residueClass_eq ha]
    field_simp
  rw [hkey, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hz

/-- Trivial range. -/
theorem psiR_residueClass_le {q : ℕ} [NeZero q] (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    psiR (ArithmeticFunction.vonMangoldt.residueClass a) x ≤ Real.log x * (x / q + 1) := by
  have hx0 : 0 < x := by linarith
  have hq : 0 < q := NeZero.pos q
  set S := Finset.filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a) (Finset.Icc 1 ⌊x⌋₊) with hS
  have hsum : psiR (ArithmeticFunction.vonMangoldt.residueClass a) x =
      ∑ n ∈ S, Λ n := by
    unfold psiR
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
  have hterm : ∀ n ∈ S, Λ n ≤ Real.log x := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 hn.1.2
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnx)
  have hcard : (S.card : ℝ) ≤ x / q + 1 := by
    have hc : S.card ≤ (Finset.range (⌊x⌋₊ / q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n ↦ n / q) ?_ ?_
      · intro n hn
        simp only [Finset.coe_range, Set.mem_Iio]
        rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_Icc] at hn
        have := Nat.div_le_div_right (c := q) hn.1.2
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_coe, hS, Finset.mem_filter] at hn₁ hn₂
        have hmod : n₁ % q = n₂ % q := by
          have h1 : (n₁ : ZMod q) = (n₂ : ZMod q) := hn₁.2.trans hn₂.2.symm
          exact (ZMod.natCast_eq_natCast_iff' n₁ n₂ q).1 h1
        simp only at heq
        rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, heq, hmod]
    rw [Finset.card_range] at hc
    have h1 : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / q := Nat.cast_div_le
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have h3 : (⌊x⌋₊ : ℝ) / q ≤ x / q := div_le_div_of_nonneg_right h2 (by positivity)
    calc (S.card : ℝ) ≤ ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ x / q + 1 := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [hsum]
  calc ∑ n ∈ S, Λ n ≤ ∑ _n ∈ S, Real.log x := Finset.sum_le_sum hterm
    _ = S.card * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x / q + 1) * Real.log x := by gcongr
    _ = Real.log x * (x / q + 1) := by ring

/-- The error term in the AP bridge. -/
theorem err_le_AP {C₀ x X h : ℝ} {q : ℕ} (hq : (1 : ℝ) ≤ q) (hC₀ : 0 < C₀) (hx : 16 ≤ x)
    (hh0 : 0 < h) (hX0 : 0 < X) (hX : X ≤ 2 * x) (hXh : X / h ≤ Real.sqrt x + 1) :
    C₀ / (1 / Real.log x) ^ 2 * X ^ (1 / 2 + 1 / Real.log x) * Real.log (4 * q * (X / h + 5)) *
      Real.log (X / h + 5) ≤ 32 * C₀ * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set L := Real.log x with hL
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hx0 : 0 < x := by linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ L := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hLpos : 0 < L := by linarith
  have hLLq : L ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hpow : X ^ (1 / 2 + 1 / L) ≤ 16 * Real.sqrt x := rpow_half_add_inv_log_le hx hX0 hX
  have hXh5 : X / h + 5 ≤ x := by
    have : Real.sqrt x ≤ x / 4 := by
      have hsq := Real.sq_sqrt hx0.le
      have hsx : 4 ≤ Real.sqrt x := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hx
      nlinarith
    linarith
  have hXhnn : 0 ≤ X / h := div_nonneg hX0.le hh0.le
  have hXh0 : 0 < X / h + 5 := by linarith
  have hlogA : Real.log (4 * q * (X / h + 5)) ≤ 2 * Lq := by
    have e : 2 * Lq = Real.log (((q : ℝ) * x) ^ 2) := by rw [Real.log_pow, hLq]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    have h4 : 4 * (q : ℝ) * (X / h + 5) ≤ 4 * q * x := by
      have : (0 : ℝ) ≤ 4 * q := by positivity
      nlinarith
    have hqx : (16 : ℝ) ≤ q * x := by nlinarith
    have h5 : 4 * (q : ℝ) * x ≤ ((q : ℝ) * x) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q * x) (by linarith : (0 : ℝ) ≤ q * x - 4)]
    linarith
  have hlogB : Real.log (X / h + 5) ≤ L := Real.log_le_log hXh0 hXh5
  have hlogA0 : 0 ≤ Real.log (4 * q * (X / h + 5)) := by
    apply Real.log_nonneg
    have h5 : (5 : ℝ) ≤ X / h + 5 := by linarith
    nlinarith
  have hlogB0 : 0 ≤ Real.log (X / h + 5) := Real.log_nonneg (by linarith)
  have hinv : C₀ / (1 / L) ^ 2 = C₀ * L ^ 2 := by field_simp
  rw [hinv]
  have hpow0 : 0 ≤ X ^ (1 / 2 + 1 / L) := by positivity
  have hL2' : L ^ 2 ≤ Lq ^ 2 := pow_le_pow_left₀ hLpos.le hLLq 2
  have hLq0 : 0 ≤ Lq := by linarith
  have hB' : Real.log (X / h + 5) ≤ Lq := hlogB.trans hLLq
  calc C₀ * L ^ 2 * X ^ (1 / 2 + 1 / L) * Real.log (4 * q * (X / h + 5)) * Real.log (X / h + 5)
      ≤ C₀ * Lq ^ 2 * (16 * Real.sqrt x) * (2 * Lq) * Lq := by
        apply mul_le_mul _ hB' hlogB0 (by positivity)
        apply mul_le_mul _ hlogA hlogA0 (by positivity)
        apply mul_le_mul _ hpow hpow0 (by positivity)
        exact mul_le_mul_of_nonneg_left hL2' hC₀.le
    _ = 32 * C₀ * Real.sqrt x * Lq ^ 4 := by ring

/-- `x < 16`: trivial. -/
theorem psi_AP_small {q : ℕ} [NeZero q] (a : ZMod q) {C₀ x : ℝ} (hC₀ : 0 < C₀) (hx : 2 ≤ x)
    (hsmall : x < 16) :
    |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / (q.totient : ℝ)| ≤
      (32 * C₀ + 400) * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set rc := ArithmeticFunction.vonMangoldt.residueClass a with hrc_def
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hx0 : 0 < x := by linarith
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hLLq : Real.log x ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL0 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hrc : ∀ n, 0 ≤ rc n := fun n ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hpsi0 : 0 ≤ psiR rc x := Finset.sum_nonneg (fun n _ ↦ hrc n)
  have htriv := psiR_residueClass_le a (by linarith : (1 : ℝ) ≤ x)
  have hxφ0 : 0 ≤ x / q.totient := by positivity
  have hxφ : x / q.totient ≤ x := div_le_self hx0.le hφ1
  have hlogx : Real.log x ≤ 3 := by
    have h16 : Real.log x ≤ Real.log 16 := Real.log_le_log hx0 hsmall.le
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hpsi : psiR rc x ≤ 51 := by
    have : x / q + 1 ≤ 17 := by
      have : x / q ≤ x := div_le_self hx0.le hq1
      linarith
    calc psiR rc x ≤ Real.log x * (x / q + 1) := htriv
      _ ≤ 3 * 17 := mul_le_mul hlogx this (by positivity) (by norm_num)
      _ = 51 := by norm_num
  have habs : |psiR rc x - x / q.totient| ≤ 67 := by
    rw [abs_le]
    constructor <;> linarith
  have hsx : 1.4 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    norm_num
    linarith
  have hL4' : 0.22 ≤ Lq ^ 4 := by
    have h1 : 0.69 ≤ Lq := by linarith
    have h2 : (0.69 : ℝ) ^ 4 ≤ Lq ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    norm_num at h2 ⊢
    linarith
  have hprod : 0.308 ≤ Real.sqrt x * Lq ^ 4 := by nlinarith
  have hC0 : 0 ≤ 32 * C₀ * (Real.sqrt x * Lq ^ 4) := by positivity
  calc |psiR rc x - x / q.totient| ≤ 67 := habs
    _ ≤ 400 * (Real.sqrt x * Lq ^ 4) := by linarith
    _ ≤ (32 * C₀ + 400) * Real.sqrt x * Lq ^ 4 := by linarith

/-- `x ≥ 16`, `φ(q) > √x/4`: trivial, since `x/φ(q) < 4√x`. -/
theorem psi_AP_large {q : ℕ} [NeZero q] (a : ZMod q) {C₀ x : ℝ} (hC₀ : 0 < C₀)
    (hlarge : 16 ≤ x) (hφx : Real.sqrt x / 4 < q.totient) :
    |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / (q.totient : ℝ)| ≤
      (32 * C₀ + 400) * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set rc := ArithmeticFunction.vonMangoldt.residueClass a with hrc_def
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hx0 : 0 < x := by linarith
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hLLq : Real.log x ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsx4 : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlarge
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ Real.log x := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hlarge
    linarith
  have hLq4 : 1 ≤ Lq ^ 4 := one_le_pow₀ (by linarith)
  have hLqLq4 : Lq ≤ Lq ^ 4 := by
    calc Lq = Lq ^ 1 := (pow_one Lq).symm
      _ ≤ Lq ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hrc : ∀ n, 0 ≤ rc n := fun n ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hpsi0 : 0 ≤ psiR rc x := Finset.sum_nonneg (fun n _ ↦ hrc n)
  have htriv := psiR_residueClass_le a (by linarith : (1 : ℝ) ≤ x)
  have hxφ0 : 0 ≤ x / q.totient := by positivity
  have hxq : x / q ≤ x / q.totient := div_le_div_of_nonneg_left hx0.le hφpos hφq
  have hxφ4 : x / q.totient ≤ 4 * Real.sqrt x := by
    rw [div_le_iff₀ hφpos]
    have : x = Real.sqrt x * Real.sqrt x := by rw [← sq, hsq]
    nlinarith
  have hpsi : psiR rc x ≤ 5 * Real.sqrt x * Real.log x := by
    have hlogx0 : 0 ≤ Real.log x := by linarith
    calc psiR rc x ≤ Real.log x * (x / q + 1) := htriv
      _ ≤ Real.log x * (4 * Real.sqrt x + Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left _ hlogx0
        linarith
      _ = 5 * Real.sqrt x * Real.log x := by ring
  have habs : |psiR rc x - x / q.totient| ≤ 5 * Real.sqrt x * Real.log x + 4 * Real.sqrt x := by
    have h0 : 0 ≤ Real.sqrt x * Real.log x := mul_nonneg hsx0.le (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have h1 : Real.sqrt x * Real.log x ≤ Real.sqrt x * Lq ^ 4 :=
    mul_le_mul_of_nonneg_left (hLLq.trans hLqLq4) hsx0.le
  have h2 : Real.sqrt x ≤ Real.sqrt x * Lq ^ 4 := le_mul_of_one_le_right hsx0.le hLq4
  have hC0 : 0 ≤ C₀ * (Real.sqrt x * Lq ^ 4) := by positivity
  calc |psiR rc x - x / q.totient| ≤ 5 * Real.sqrt x * Real.log x + 4 * Real.sqrt x := habs
    _ ≤ (32 * C₀ + 400) * Real.sqrt x * Lq ^ 4 := by nlinarith

/-- `x ≥ 16`, `φ(q) ≤ √x/4`: the sandwich with `h = φ(q) √x`. -/
theorem psi_AP_main {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hB : ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ ⦃x h δ : ℝ⦄, 1 ≤ x → 0 < h → 0 < δ → δ ≤ 1 / 2 →
        |(psi1R (ArithmeticFunction.vonMangoldt.residueClass a) (x + h)
            - psi1R (ArithmeticFunction.vonMangoldt.residueClass a) x) / h
            - (x - 1 + h / 2) / q.totient| ≤
          C₀ / δ ^ 2 * (x + h) ^ (1 / 2 + δ) * Real.log (4 * q * ((x + h) / h + 5)) *
            Real.log ((x + h) / h + 5))
    {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) {x : ℝ}
    (hlarge : 16 ≤ x) (hφx : (q.totient : ℝ) ≤ Real.sqrt x / 4) :
    |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / (q.totient : ℝ)| ≤
      (32 * C₀ + 400) * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  set rc := ArithmeticFunction.vonMangoldt.residueClass a with hrc_def
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hx0 : 0 < x := by linarith
  set Lq := Real.log ((q : ℝ) * x) with hLq
  have hLLq : Real.log x ≤ Lq := Real.log_le_log hx0 (by nlinarith)
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsx4 : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlarge
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : 2 ≤ Real.log x := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hlarge
    linarith
  have hLq4 : 1 ≤ Lq ^ 4 := one_le_pow₀ (by linarith)
  have hrc : ∀ n, 0 ≤ rc n := fun n ↦ ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  set h := (q.totient : ℝ) * Real.sqrt x with hh_def
  set δ := 1 / Real.log x with hδ_def
  have hh0 : 0 < h := by positivity
  have hhx : h ≤ x / 4 := by
    have : h ≤ Real.sqrt x / 4 * Real.sqrt x := by
      rw [hh_def]
      exact mul_le_mul_of_nonneg_right hφx hsx0.le
    nlinarith
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδ_def, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hxh_div : x / h = Real.sqrt x / q.totient := by
    rw [hh_def, div_eq_div_iff hh0.ne' hφpos.ne']
    linear_combination (-(q.totient : ℝ)) * hsq
  have hsqφ : Real.sqrt x / q.totient ≤ Real.sqrt x := div_le_self hsx0.le hφ1
  -- upper bound
  have hup := hB q a ha (x := x) (h := h) (by linarith) hh0 hδ0 hδ2
  have herr1 := err_le_AP (q := q) (X := x + h) hq1 hC₀ hlarge hh0 (by linarith)
    (by linarith) (by rw [add_div, div_self hh0.ne', hxh_div]; linarith)
  have hsand1 := psiR_le_psi1R_diff hrc hx0.le hh0
  -- lower bound
  have hxh1 : 1 ≤ x - h := by linarith
  have hlow := hB q a ha (x := x - h) (h := h) hxh1 hh0 hδ0 hδ2
  rw [sub_add_cancel] at hlow
  have herr2 := err_le_AP (q := q) (X := x) hq1 hC₀ hlarge hh0 hx0 (by linarith)
    (by rw [hxh_div]; linarith)
  have hsand2 := psi1R_diff_le_psiR hrc (by linarith : 0 ≤ x - h) hh0
  rw [sub_add_cancel] at hsand2
  have hE1 := abs_le.1 (hup.trans herr1)
  have hE2 := abs_le.1 (hlow.trans herr2)
  have e1 : (x - 1 + h / 2) / q.totient =
      x / q.totient - 1 / q.totient + Real.sqrt x / 2 := by
    rw [hh_def]
    field_simp
  have e2 : (x - h - 1 + h / 2) / q.totient =
      x / q.totient - 1 / q.totient - Real.sqrt x / 2 := by
    rw [hh_def]
    field_simp
    ring
  have hinvφ : 0 < 1 / (q.totient : ℝ) := by positivity
  have hinvφ1 : 1 / (q.totient : ℝ) ≤ 1 := by
    rw [div_le_one hφpos]
    exact hφ1
  rw [e1] at hE1
  rw [e2] at hE2
  have hmain : |psiR rc x - x / q.totient| ≤
      1 + Real.sqrt x / 2 + 32 * C₀ * Real.sqrt x * Lq ^ 4 := by
    rw [abs_le]
    constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2]
  have hsL : Real.sqrt x ≤ Real.sqrt x * Lq ^ 4 := le_mul_of_one_le_right hsx0.le hLq4
  calc |psiR rc x - x / q.totient| ≤ 1 + Real.sqrt x / 2 + 32 * C₀ * Real.sqrt x * Lq ^ 4 :=
        hmain
    _ ≤ (32 * C₀ + 400) * Real.sqrt x * Lq ^ 4 := by linarith

/-- **The uniform bridge**, with the exponent `4`. -/
theorem psi_AP_of_GRH_four (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 4 := by
  obtain ⟨C₀, hC₀, hB⟩ := psi1R_residueClass_diff_bound hGRH
  refine ⟨32 * C₀ + 400, fun q _ a ha x hx ↦ ?_⟩
  change |psiR (ArithmeticFunction.vonMangoldt.residueClass a) x - x / q.totient| ≤ _
  rcases lt_or_ge x 16 with hsmall | hlarge
  · exact psi_AP_small a hC₀ hx hsmall
  · rcases le_or_gt (q.totient : ℝ) (Real.sqrt x / 4) with hφx | hφx
    · exact psi_AP_main hC₀ hB a ha hlarge hφx
    · exact psi_AP_large a hC₀ hlarge hφx

/-- **The uniform bridge** (proved with `A = 4`, see `psi_AP_of_GRH_four`). -/
theorem psi_AP_of_GRH (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∃ C A : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n)
          - x / (q.totient : ℝ)| ≤ C * Real.sqrt x * Real.log (q * x) ^ A := by
  obtain ⟨C, hC⟩ := psi_AP_of_GRH_four hGRH
  refine ⟨C, 4, fun q _ a ha x hx ↦ ?_⟩
  have e : Real.log ((q : ℝ) * x) ^ (4 : ℝ) = Real.log ((q : ℝ) * x) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e]
  exact hC q a ha x hx

end ErdosGRH
