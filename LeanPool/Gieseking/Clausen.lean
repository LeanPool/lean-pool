/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.CharacterSeries
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Clausen and dilogarithm series

The Clausen sine series and the dilogarithm on the closed unit disk.
This file proves the value at the sixth root of unity, identities at other roots of unity,
continuity of the series, and the integral representation on the open disk.
-/

@[expose] public section

open Real
open SerieDoTres (chi3 L3 G L3_converge)

namespace BibliotecaDoG

/-! ## 1. A função de Clausen -/

/-- **A função de Clausen** Cl₂(θ) = Σ sen(nθ)/n² (o termo n = 0 vale 0). -/
noncomputable def Cl2 (θ : ℝ) : ℝ := ∑' n : ℕ, sin (n * θ) / (n : ℝ) ^ 2

/-- Uma série f(n)/n² com |f(n)| ≤ C converge. -/
lemma somavel_de_cota {f : ℕ → ℝ} (C : ℝ) (h : ∀ n, |f n| ≤ C) :
    Summable fun n : ℕ => f n / (n : ℝ) ^ 2 :=
  SerieDoTres.summable_div_nat_sq_of_abs_le C h

lemma Cl2_somavel (θ : ℝ) : Summable fun n : ℕ => sin (n * θ) / (n : ℝ) ^ 2 :=
  somavel_de_cota 1 fun _ => abs_sin_le_one _

theorem Cl2_zero : Cl2 0 = 0 := by simp [Cl2]

theorem Cl2_neg (θ : ℝ) : Cl2 (-θ) = -Cl2 θ := by
  unfold Cl2
  rw [← tsum_neg]
  congr 1
  funext n
  rw [mul_neg, sin_neg, neg_div]

theorem Cl2_pi : Cl2 π = 0 := by
  unfold Cl2
  have h : ∀ n : ℕ, sin (n * π) / (n : ℝ) ^ 2 = 0 := fun n => by rw [sin_nat_mul_pi, zero_div]
  simp only [h, tsum_zero]

theorem Cl2_periodo (θ : ℝ) : Cl2 (θ + 2 * π) = Cl2 θ := by
  unfold Cl2
  exact tsum_congr fun n => by rw [mul_add, sin_add_nat_mul_two_pi]

lemma sin_par (k : ℕ) (θ : ℝ) :
    sin (((2 * k : ℕ) : ℝ) * (π - θ)) = -sin (((2 * k : ℕ) : ℝ) * θ) := by
  have e : ((2 * k : ℕ) : ℝ) * (π - θ) = -(((2 * k : ℕ) : ℝ) * θ) + k * (2 * π) := by
    push_cast
    ring
  rw [e, sin_add_nat_mul_two_pi, sin_neg]

lemma sin_impar (k : ℕ) (θ : ℝ) :
    sin (((2 * k + 1 : ℕ) : ℝ) * (π - θ)) = sin (((2 * k + 1 : ℕ) : ℝ) * θ) := by
  have e : ((2 * k + 1 : ℕ) : ℝ) * (π - θ) = (π - ((2 * k + 1 : ℕ) : ℝ) * θ) + k * (2 * π) := by
    push_cast; ring
  rw [e, sin_add_nat_mul_two_pi, sin_pi_sub]

/-- **A duplicação**: Cl₂(2θ) = 2·Cl₂(θ) − 2·Cl₂(π − θ). -/
theorem Cl2_duplicacao (θ : ℝ) : Cl2 (2 * θ) = 2 * Cl2 θ - 2 * Cl2 (π - θ) := by
  let f : ℕ → ℝ := fun n => (sin (n * θ) - sin (n * (π - θ))) / (n : ℝ) ^ 2
  have hfs : Summable f := by
    refine somavel_de_cota (f := fun n : ℕ => sin (n * θ) - sin (n * (π - θ))) 2 fun n => ?_
    calc |sin (n * θ) - sin (n * (π - θ))| ≤ |sin (n * θ)| + |sin (n * (π - θ))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_sin_le_one _) (abs_sin_le_one _)
      _ = 2 := by norm_num
  have hpar : ∀ k : ℕ, f (2 * k) = 1 / 2 * (sin (k * (2 * θ)) / (k : ℝ) ^ 2) := by
    intro k
    have e1 : ((2 * k : ℕ) : ℝ) * θ = (k : ℝ) * (2 * θ) := by push_cast; ring
    change (sin (((2 * k : ℕ) : ℝ) * θ) - sin (((2 * k : ℕ) : ℝ) * (π - θ))) / ((2 * k : ℕ) : ℝ) ^
      2 = _
    rw [sin_par, e1]
    push_cast
    ring
  have himpar : ∀ k : ℕ, f (2 * k + 1) = 0 := by
    intro k
    change (sin (((2 * k + 1 : ℕ) : ℝ) * θ) - sin (((2 * k + 1 : ℕ) : ℝ) * (π - θ))) / ((2 * k + 1
      : ℕ) : ℝ) ^ 2 = 0
    rw [sin_impar, sub_self, zero_div]
  have he : Summable fun k : ℕ => f (2 * k) := hfs.comp_injective fun a b (h : 2 * a = 2 * b) =>
    by omega
  have ho : Summable fun k : ℕ => f (2 * k + 1) :=
    hfs.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega
  have hsplit := tsum_even_add_odd he ho
  have hodd : ∑' k : ℕ, f (2 * k + 1) = 0 := by simp [himpar]
  have heven : ∑' k : ℕ, f (2 * k) = 1 / 2 * Cl2 (2 * θ) := by
    rw [show (fun k : ℕ => f (2 * k)) = fun k : ℕ => 1 / 2 * (sin (k * (2 * θ)) / (k : ℝ) ^ 2)
      from funext hpar,
      tsum_mul_left]
    rfl
  have hsum : ∑' n, f n = 1 / 2 * Cl2 (2 * θ) := by rw [← hsplit, heven, hodd, add_zero]
  have hdiff : ∑' n, f n = Cl2 θ - Cl2 (π - θ) := by
    simp only [f, sub_div]
    rw [(Cl2_somavel θ).tsum_sub (Cl2_somavel (π - θ))]
    rfl
  linarith

/-! ## 2. O G é a Clausen em 60° -/

/-- O padrão de 6 em 6 do seno de n·60°: 1, 1, 0, −1, −1, 0 (vezes √3/2). -/
noncomputable def psi (n : ℕ) : ℝ :=
  if n % 6 = 1 ∨ n % 6 = 2 then 1 else if n % 6 = 4 ∨ n % 6 = 5 then -1 else 0

lemma sin_sessenta (n : ℕ) : sin (n * (π / 3)) = √3 / 2 * psi n := by
  obtain ⟨r, hr6, hr⟩ : ∃ r, r < 6 ∧ n % 6 = r := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  have hn : (n : ℝ) * (π / 3) = (r : ℝ) * (π / 3) + ((n / 6 : ℕ) : ℝ) * (2 * π) := by
    have h1 := Nat.mod_add_div n 6
    rw [hr] at h1
    have h2 : (n : ℝ) = (r : ℝ) + 6 * ((n / 6 : ℕ) : ℝ) := by exact_mod_cast h1.symm
    rw [h2]
    ring
  rw [hn, sin_add_nat_mul_two_pi]
  simp only [psi, hr]
  interval_cases r
  · simp
  · simp [sin_pi_div_three]
  · rw [show ((2 : ℕ) : ℝ) * (π / 3) = π - π / 3 by push_cast; ring, sin_pi_sub, sin_pi_div_three]
    norm_num
  · rw [show ((3 : ℕ) : ℝ) * (π / 3) = π by push_cast; ring, sin_pi]
    norm_num
  · rw [show ((4 : ℕ) : ℝ) * (π / 3) = π / 3 + π by push_cast; ring, sin_add_pi, sin_pi_div_three]
    norm_num
  · rw [show ((5 : ℕ) : ℝ) * (π / 3) = 2 * π - π / 3 by push_cast; ring, sin_two_pi_sub,
    sin_pi_div_three]
    norm_num

lemma abs_psi (n : ℕ) : |psi n| ≤ 1 := by
  unfold psi
  split_ifs <;> simp

lemma psi_par (k : ℕ) : psi (2 * k) = chi3 k := by
  unfold psi chi3
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · have h6 : 2 * k % 6 = 0 := by omega
    simp [h, h6]
  · have h6 : 2 * k % 6 = 2 := by omega
    simp [h, h6]
  · have h6 : 2 * k % 6 = 4 := by omega
    simp [h, h6]

lemma psi_impar (k : ℕ) : psi (2 * k + 1) = chi3 (2 * k + 1) := by
  unfold psi chi3
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · have h6 : (2 * k + 1) % 6 = 1 := by omega
    have h3 : (2 * k + 1) % 3 = 1 := by omega
    simp [h6, h3]
  · have h6 : (2 * k + 1) % 6 = 3 := by omega
    have h3 : (2 * k + 1) % 3 = 0 := by omega
    simp [h6, h3]
  · have h6 : (2 * k + 1) % 6 = 5 := by omega
    have h3 : (2 * k + 1) % 3 = 2 := by omega
    simp [h6, h3]

lemma chi3_dobro (k : ℕ) : chi3 (2 * k) = -chi3 k := by
  unfold chi3
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · have h2 : 2 * k % 3 = 0 := by omega
    simp [h, h2]
  · have h2 : 2 * k % 3 = 2 := by omega
    simp [h, h2]
  · have h2 : 2 * k % 3 = 1 := by omega
    simp [h, h2]

/-- A soma do padrão de 6 em 6 é 3/2 da série do 3. -/
theorem soma_psi : ∑' n : ℕ, psi n / (n : ℝ) ^ 2 = 3 / 2 * L3 := by
  have hps : Summable fun n : ℕ => psi n / (n : ℝ) ^ 2 := somavel_de_cota 1 abs_psi
  have hcs : Summable fun n : ℕ => chi3 n / (n : ℝ) ^ 2 := L3_converge
  have sp := tsum_even_add_odd (f := fun n : ℕ => psi n / (n : ℝ) ^ 2)
    (hps.comp_injective fun a b (h : 2 * a = 2 * b) => by omega)
    (hps.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  have sc := tsum_even_add_odd (f := fun n : ℕ => chi3 n / (n : ℝ) ^ 2)
    (hcs.comp_injective fun a b (h : 2 * a = 2 * b) => by omega)
    (hcs.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  have par_psi : ∑' k : ℕ, psi (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2 = 1 / 4 * L3 := by
    have e : (fun k : ℕ => psi (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => 1 / 4 * (chi3 k / (k : ℝ) ^ 2) := by
      funext k
      rw [psi_par]
      push_cast
      ring
    rw [e, tsum_mul_left]
    rfl
  have par_chi : ∑' k : ℕ, chi3 (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2 = -(1 / 4) * L3 := by
    have e : (fun k : ℕ => chi3 (2 * k) / ((2 * k : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => -(1 / 4) * (chi3 k / (k : ℝ) ^ 2) := by
      funext k
      rw [chi3_dobro]
      push_cast
      ring
    rw [e, tsum_mul_left]
    rfl
  have impar : ∑' k : ℕ, psi (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      ∑' k : ℕ, chi3 (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    congr 1
    funext k
    rw [psi_impar]
  have hL : ∑' n : ℕ, chi3 n / (n : ℝ) ^ 2 = L3 := rfl
  rw [par_psi, impar] at sp
  rw [par_chi, hL] at sc
  linarith

/-- **O G é a Clausen em 60°.** -/
theorem G_e_Clausen : Cl2 (π / 3) = G := by
  have h : Cl2 (π / 3) = √3 / 2 * ∑' n : ℕ, psi n / (n : ℝ) ^ 2 := by
    unfold Cl2
    rw [← tsum_mul_left]
    congr 1
    funext n
    rw [sin_sessenta]
    ring
  rw [h, soma_psi]
  unfold SerieDoTres.G
  ring

/-- Cl₂(120°) = (2/3)·G. -/
theorem Cl2_cento_e_vinte : Cl2 (2 * π / 3) = 2 / 3 * G := by
  have h := Cl2_duplicacao (π / 3)
  rw [show 2 * (π / 3) = 2 * π / 3 by ring, show π - π / 3 = 2 * π / 3 by ring, G_e_Clausen] at h
  linarith

/-- Cl₂(300°) = −G: o espelho de 60° do outro lado do círculo. -/
theorem Cl2_trezentos : Cl2 (5 * π / 3) = -G := by
  rw [show 5 * π / 3 = -(π / 3) + 2 * π by ring, Cl2_periodo, Cl2_neg, G_e_Clausen]

/-- **A diferença do par do espelho** (30° e 150°) é metade do G. -/
theorem par_do_espelho : Cl2 (π / 6) - Cl2 (5 * π / 6) = G / 2 := by
  have h := Cl2_duplicacao (π / 6)
  rw [show 2 * (π / 6) = π / 3 by ring, show π - π / 6 = 5 * π / 6 by ring, G_e_Clausen] at h
  linarith

/-! ## 3. A parte real em 60° -/

/-- Σ cos(n·π/3)/n² = π²/36, pela série de Fourier do polinômio de Bernoulli B₂. -/
theorem parte_real_sessenta : HasSum (fun n : ℕ => cos (n * (π / 3)) / (n : ℝ) ^ 2) (π ^ 2 / 36)
  := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 1 / 6) ⟨by norm_num, by
    norm_num⟩
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (1 / 6 : ℝ) =
      bernoulliFun 2 (1 / 6) := rfl
  rw [hB, bernoulliFun_two] at h
  convert h using 1
  · funext n
    rw [show 2 * π * (n : ℝ) * (1 / 6) = n * (π / 3) by ring]
    norm_num
    ring
  · norm_num [Nat.factorial]
    ring

/-! ## 4. O dilogaritmo no círculo e a fórmula de Euler do G -/

/-- **O dilogaritmo no círculo**: Li₂(e^(iθ)) = Σ e^(inθ)/n². -/
noncomputable def Li2circ (θ : ℝ) : ℂ :=
  ∑' n : ℕ, Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) / ((n : ℂ) ^ 2)

/-- O dilogaritmo no círculo é a soma dos cossenos mais i vezes a Clausen. -/
theorem Li2circ_partes (θ : ℝ) :
    Li2circ θ = ((∑' n : ℕ, cos (n * θ) / (n : ℝ) ^ 2 : ℝ) : ℂ) + (Cl2 θ : ℂ) * Complex.I := by
  have hc : Summable fun n : ℕ => cos (n * θ) / (n : ℝ) ^ 2 := somavel_de_cota 1 fun _ =>
    abs_cos_le_one _
  have hs := Cl2_somavel θ
  have hA : Summable fun n : ℕ => ((cos (n * θ) / (n : ℝ) ^ 2 : ℝ) : ℂ) :=
    Complex.summable_ofReal.mpr hc
  have hB : Summable fun n : ℕ => ((sin (n * θ) / (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I :=
    (Complex.summable_ofReal.mpr hs).mul_right _
  unfold Li2circ Cl2
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_right, ← hA.tsum_add hB]
  congr 1
  funext n
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- **A fórmula de Euler do G**: Li₂(e^(iπ/3)) = π²/36 + i·G. -/
theorem formula_de_euler_do_G :
    Li2circ (π / 3) = ((π ^ 2 / 36 : ℝ) : ℂ) + (G : ℂ) * Complex.I := by
  rw [Li2circ_partes, parte_real_sessenta.tsum_eq, G_e_Clausen]

/-! ## 5. A parte real em qualquer ângulo, os pontos 1 e −1, e a continuidade -/

/-- Σ cos(nθ)/n² = π²/6 − θ(2π − θ)/4, para 0 ≤ θ ≤ 2π (o polinômio de Bernoulli B₂). -/
theorem parte_real (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * π) :
    HasSum (fun n : ℕ => cos (n * θ) / (n : ℝ) ^ 2) (π ^ 2 / 6 - θ * (2 * π - θ) / 4) := by
  have hπ : (0 : ℝ) < π := pi_pos
  have hπ0 : π ≠ 0 := pi_ne_zero
  have hx : θ / (2 * π) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 (by positivity), by rw [div_le_one (by positivity)]; exact h1⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (θ / (2 * π)) =
      bernoulliFun 2 (θ / (2 * π)) := rfl
  rw [hB, bernoulliFun_two] at h
  convert h using 1
  · funext n
    have e : 2 * π * (n : ℝ) * (θ / (2 * π)) = n * θ := by
      calc 2 * π * (n : ℝ) * (θ / (2 * π)) = n * θ * ((2 * π) / (2 * π)) := by ring
        _ = n * θ := by rw [div_self (by positivity), mul_one]
    rw [e]
    norm_num
    ring
  · norm_num [Nat.factorial]
    field_simp
    ring

/-- Li₂(1) = π²/6 = ζ(2). -/
theorem Li2_em_um : Li2circ 0 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  rw [Li2circ_partes, (parte_real 0 le_rfl (by positivity)).tsum_eq, Cl2_zero]
  push_cast
  ring

/-- Li₂(−1) = −π²/12: o ponto de Euler, e^(iπ) = −1, no dilogaritmo. -/
theorem Li2_em_menos_um : Li2circ π = ((-(π ^ 2 / 12) : ℝ) : ℂ) := by
  rw [Li2circ_partes, (parte_real π pi_pos.le (by linarith [pi_pos])).tsum_eq, Cl2_pi]
  push_cast
  ring

/-- A Clausen é contínua (a série converge por igual, pela cota 1/n²). -/
theorem Cl2_continua : Continuous Cl2 := by
  unfold Cl2
  refine continuous_tsum (fun n => ?_) (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n θ => ?_
  · fun_prop
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
    gcongr
    exact abs_sin_le_one _

/-! ## 6. Etapa 1 do roteiro: o dilogaritmo no disco fechado -/

/-- **O dilogaritmo** no disco fechado: Li₂(z) = Σ zⁿ/n². -/
noncomputable def Li2 (z : ℂ) : ℂ := ∑' n : ℕ, z ^ n / (n : ℂ) ^ 2

lemma Li2_cota (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖z ^ n / (n : ℂ) ^ 2‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  gcongr
  exact pow_le_one₀ (norm_nonneg z) hz

/-- No disco fechado, a série do dilogaritmo converge. -/
theorem Li2_somavel (z : ℂ) (hz : ‖z‖ ≤ 1) : Summable fun n : ℕ => z ^ n / (n : ℂ) ^ 2 :=
  Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) (Li2_cota z hz)

/-- **O dilogaritmo é contínuo no disco fechado** (a série converge por igual, pela cota 1/n²). -/
theorem Li2_continuo : ContinuousOn Li2 (Metric.closedBall 0 1) := by
  unfold Li2
  refine continuousOn_tsum (fun n => ?_) (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n z hz
    => ?_
  · exact (by fun_prop : Continuous fun z : ℂ => z ^ n / (n : ℂ) ^ 2).continuousOn
  · exact Li2_cota z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) n

/-- A ponte com o círculo: Li₂(e^(iθ)) é o dilogaritmo no círculo. -/
theorem Li2circ_e_Li2 (θ : ℝ) : Li2circ θ = Li2 (Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold Li2circ Li2
  exact tsum_congr fun n => by
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring

/-- Li₂(1) = π²/6. -/
theorem Li2_um : Li2 1 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  rw [show (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) by simp, ← Li2circ_e_Li2, Li2_em_um]

/-- Li₂(−1) = −π²/12: o −1 de Euler dentro do dilogaritmo. -/
theorem Li2_menos_um : Li2 (-1) = ((-(π ^ 2 / 12) : ℝ) : ℂ) := by
  rw [← Complex.exp_pi_mul_I, ← Li2circ_e_Li2, Li2_em_menos_um]

/-- **A fórmula de Euler do G, com o Li₂ de verdade**: Li₂(e^(iπ/3)) = π²/36 + i·G. -/
theorem Li2_no_ponto_do_G :
    Li2 (Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I)) = ((π ^ 2 / 36 : ℝ) : ℂ) + (G : ℂ) *
      Complex.I := by
  rw [← Li2circ_e_Li2, formula_de_euler_do_G]

/-! ## 7. Os polígonos do G: o hexágono, o quadrado e o dodecágono (A101) -/

theorem Cl2_duzentos_e_quarenta : Cl2 (4 * π / 3) = -(2 / 3 * G) := by
  rw [show 4 * π / 3 = -(2 * π / 3) + 2 * π by ring, Cl2_periodo, Cl2_neg, Cl2_cento_e_vinte]

/-- **O hexágono do G**: nos pontos e^(ikπ/3), a parte real é π² vezes uma fração, e a imaginária,
G vezes uma
fração (os pontos 60° e 180° já estão acima: π²/36 + i·G e −π²/12). -/
theorem hexagono_do_G :
    Li2circ (2 * π / 3) = ((-(π ^ 2 / 18) : ℝ) : ℂ) + ((2 / 3 * G : ℝ) : ℂ) * Complex.I ∧
    Li2circ (4 * π / 3) = ((-(π ^ 2 / 18) : ℝ) : ℂ) + ((-(2 / 3 * G) : ℝ) : ℂ) * Complex.I ∧
    Li2circ (5 * π / 3) = ((π ^ 2 / 36 : ℝ) : ℂ) + ((-G : ℝ) : ℂ) * Complex.I := by
  have hπ := pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [Li2circ_partes, (parte_real (2 * π / 3) (by positivity) (by linarith)).tsum_eq,
    Cl2_cento_e_vinte]
    push_cast
    ring
  · rw [Li2circ_partes, (parte_real (4 * π / 3) (by positivity) (by linarith)).tsum_eq,
      Cl2_duzentos_e_quarenta]
    push_cast
    ring
  · rw [Li2circ_partes, (parte_real (5 * π / 3) (by positivity) (by linarith)).tsum_eq,
    Cl2_trezentos]
    push_cast
    ring

/-- **A constante de Catalan**, como a Clausen em 90° (o tijolo aberto do quadrado, A86). -/
noncomputable def catalanK : ℝ := Cl2 (π / 2)

/-- **O quadrado**: Li₂(i) = −π²/48 + i·K. -/
theorem quadrado_de_Catalan : Li2circ (π / 2) = ((-(π ^ 2 / 48) : ℝ) : ℂ) + (catalanK : ℂ) *
  Complex.I := by
  rw [Li2circ_partes, (parte_real (π / 2) (by positivity) (by linarith [pi_pos])).tsum_eq]
  unfold catalanK
  push_cast
  ring

/-- 1 + 2·cos(n·120°) vale 3 quando n é múltiplo de 3, e 0 nos outros casos. -/
lemma cos_terco (n : ℕ) : 1 + 2 * cos (n * (2 * π / 3)) = if n % 3 = 0 then 3 else 0 := by
  obtain ⟨r, hr3, hr⟩ : ∃ r, r < 3 ∧ n % 3 = r := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  have hn : (n : ℝ) * (2 * π / 3) = (r : ℝ) * (2 * π / 3) + ((n / 3 : ℕ) : ℝ) * (2 * π) := by
    have h1 := Nat.mod_add_div n 3
    rw [hr] at h1
    have h2 : (n : ℝ) = (r : ℝ) + 3 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast h1.symm
    rw [h2]
    ring
  rw [hn, cos_add_nat_mul_two_pi, hr]
  interval_cases r
  · norm_num
  · rw [show ((1 : ℕ) : ℝ) * (2 * π / 3) = π - π / 3 by push_cast; ring, cos_pi_sub,
    cos_pi_div_three]
    norm_num
  · rw [show ((2 : ℕ) : ℝ) * (2 * π / 3) = π / 3 + π by push_cast; ring, cos_add_pi,
    cos_pi_div_three]
    norm_num

/-- A soma de três senos defasados de 120°. -/
lemma soma_tres_senos (n : ℕ) (θ : ℝ) :
    sin (n * θ) + sin (n * (θ + 2 * π / 3)) + sin (n * (θ + 4 * π / 3)) =
      sin (n * θ) * (1 + 2 * cos (n * (2 * π / 3))) := by
  have e1 : (n : ℝ) * (θ + 2 * π / 3) = n * θ + n * (2 * π / 3) := by ring
  have e2 : (n : ℝ) * (θ + 4 * π / 3) = (n * θ - n * (2 * π / 3)) + n * (2 * π) := by ring
  rw [e1, e2, sin_add_nat_mul_two_pi, sin_add, sin_sub]
  ring

/-- **A triplicação**: Cl₂(3θ) = 3·(Cl₂(θ) + Cl₂(θ + 120°) + Cl₂(θ + 240°)). -/
theorem Cl2_triplicacao (θ : ℝ) :
    Cl2 (3 * θ) = 3 * (Cl2 θ + Cl2 (θ + 2 * π / 3) + Cl2 (θ + 4 * π / 3)) := by
  let g : ℕ → ℝ := fun n => sin (n * θ) * (1 + 2 * cos (n * (2 * π / 3))) / (n : ℝ) ^ 2
  have hsum : Cl2 θ + Cl2 (θ + 2 * π / 3) + Cl2 (θ + 4 * π / 3) = ∑' n, g n := by
    unfold Cl2
    rw [← (Cl2_somavel θ).tsum_add (Cl2_somavel _),
      ← ((Cl2_somavel θ).add (Cl2_somavel _)).tsum_add (Cl2_somavel _)]
    exact tsum_congr fun n => by
      simp only [g]
      rw [← soma_tres_senos]
      ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => 3 * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have h3 : n % 3 ≠ 0 := fun h => hnot ⟨n / 3, show 3 * (n / 3) = n by omega⟩
    simp only [g]
    rw [cos_terco, ite_eq_right h3]
    simp
  have hinj : Function.Injective (fun m : ℕ => 3 * m) := fun a b (h : 3 * a = 3 * b) => by omega
  rw [hsum, ← hinj.tsum_eq hsupp]
  unfold Cl2
  rw [← tsum_mul_left]
  exact tsum_congr fun m => by
    simp only [g]
    have h0 : (3 * m) % 3 = 0 := by omega
    rw [cos_terco, ite_eq_left h0]
    have e : ((3 * m : ℕ) : ℝ) * θ = (m : ℝ) * (3 * θ) := by push_cast; ring
    rw [e]
    push_cast
    ring

/-- No dodecágono, a soma do par do espelho é 4/3 da Catalan. -/
theorem dodecagono_soma : Cl2 (π / 6) + Cl2 (5 * π / 6) = 4 / 3 * catalanK := by
  have h := Cl2_triplicacao (π / 6)
  rw [show 3 * (π / 6) = π / 2 by ring, show π / 6 + 2 * π / 3 = 5 * π / 6 by ring,
    show π / 6 + 4 * π / 3 = -(π / 2) + 2 * π by ring, Cl2_periodo, Cl2_neg] at h
  unfold catalanK
  linarith

/-- **A porta do dodecágono** (A93): Cl₂(30°) = G/4 + 2K/3. -/
theorem dodecagono_trinta : Cl2 (π / 6) = G / 4 + 2 / 3 * catalanK := by
  have h1 := dodecagono_soma
  have h2 := par_do_espelho
  linarith

/-- E o espelho dela: Cl₂(150°) = −G/4 + 2K/3. A troca √3 → −√3 muda o sinal do G e deixa a
Catalan. -/
theorem dodecagono_cento_e_cinquenta : Cl2 (5 * π / 6) = -(G / 4) + 2 / 3 * catalanK := by
  have h1 := dodecagono_soma
  have h2 := par_do_espelho
  linarith

/-- Li₂(e^(iπ/6)) = 13π²/144 + i·(G/4 + 2K/3): o G e a Catalan juntos, no dodecágono. -/
theorem Li2_no_dodecagono :
    Li2circ (π / 6) = ((13 * π ^ 2 / 144 : ℝ) : ℂ) + ((G / 4 + 2 / 3 * catalanK : ℝ) : ℂ) *
      Complex.I := by
  rw [Li2circ_partes, (parte_real (π / 6) (by positivity) (by linarith [pi_pos])).tsum_eq,
    dodecagono_trinta]
  push_cast
  ring

/-! ## 8. Etapa 2 do roteiro: o dilogaritmo como integral, dentro do disco (A103) -/

/-- Os termos da série de −log(1 − zt)/t: zⁿ⁺¹·tⁿ/(n + 1). -/
lemma termo_log (z : ℂ) (t : ℝ) (ht : t ≠ 0) (hz : ‖z‖ * |t| < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) + 1)) (-Complex.log (1 - z * t) / t)
      := by
  have hw : ‖z * (t : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have h := (Complex.hasSum_taylorSeries_neg_log' hw).div_const (t : ℂ)
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  convert h using 1
  funext n
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_pow, pow_succ (t : ℂ) n]
  field_simp

/-- **O dilogaritmo como integral** (a etapa 2): para |z| < 1, Li₂(z) = ∫₀¹ −log(1 − z·t)/t dt. -/
theorem Li2_integral (z : ℂ) (hz : ‖z‖ < 1) :
    Li2 z = ∫ t in (0 : ℝ)..1, -Complex.log (1 - z * t) / t := by
  have h01 : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (0 :
    ℝ) 1 →
      ‖z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) + 1)‖ ≤ ‖z‖ ^ (n + 1) := by
    intro n
    refine MeasureTheory.ae_of_all _ fun t ht => ?_
    rw [h01] at ht
    have hn : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      ht.1]
    calc ‖z‖ ^ (n + 1) * t ^ n / ‖(n : ℂ) + 1‖ ≤ ‖z‖ ^ (n + 1) * 1 / 1 := by
          gcongr
          exact pow_le_one₀ ht.1.le ht.2
      _ = ‖z‖ ^ (n + 1) := by ring
  have hsum : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
      Summable fun n : ℕ => ‖z‖ ^ (n + 1) :=
    MeasureTheory.ae_of_all _ fun _ _ =>
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖).congr fun n => by ring
  have hlim : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun n : ℕ => z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) + 1)) (-Complex.log (1 - z * t) /
        t) := by
    refine MeasureTheory.ae_of_all _ fun t ht => ?_
    rw [h01] at ht
    refine termo_log z t ht.1.ne' ?_
    rw [abs_of_pos ht.1]
    calc ‖z‖ * t ≤ ‖z‖ * 1 := by gcongr; exact ht.2
      _ < 1 := by rw [mul_one]; exact hz
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) (_ : ℝ) => ‖z‖ ^ (n + 1))
    (fun n => (by fun_prop : Continuous fun t : ℝ => z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) +
      1)).aestronglyMeasurable)
    hbound hsum intervalIntegrable_const hlim
  have hterm : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) + 1) =
      z ^ (n + 1) / ((n : ℂ) + 1) ^ 2 := by
    intro n
    have e : (fun t : ℝ => z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) + 1)) =
        fun t : ℝ => (z ^ (n + 1) / ((n : ℂ) + 1)) * ((t ^ n : ℝ) : ℂ) := by
      funext t
      push_cast
      ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow]
    rw [show ((1 : ℝ) ^ (n + 1) - 0 ^ (n + 1)) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) by simp]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    rw [div_mul_div_comm, mul_one, ← sq]
  rw [show (fun n : ℕ => ∫ t in (0 : ℝ)..1, z ^ (n + 1) * (t : ℂ) ^ n / ((n : ℂ) + 1)) =
      fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ 2 from funext hterm] at hmain
  rw [← hmain.tsum_eq]
  unfold Li2
  rw [(Li2_somavel z hz.le).tsum_eq_zero_add]
  simp

end BibliotecaDoG
