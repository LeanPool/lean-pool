/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.PhiDecay
public import LeanPool.DeBruijnNewman.Hurwitz
public import LeanPool.DeBruijnNewman.Laguerre
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# De Bruijn's theorem (milestone A8)

De Bruijn (1950), via Pólya's universal factors: if `H_0` is a locally uniform limit
of polynomials with only real zeros, then `H_t` has only real zeros for every `t ≥ 0`.

Outline:
* the class `IsRealRootedLimit` is closed under `f ↦ f − a f''` (`a ≥ 0`): Laguerre (A7) for the
  polynomials, and the derivatives converge locally uniformly;
* multiplying the kernel by `1 + a u²` applies `1 − a D²` to the transform (`cosT_add_mul_sq`);
* `(1 + t u²/(n+1))^{n+1} ↑ e^{t u²}`, dominated by `e^{t u²} Φ(u)`; Hurwitz (A5) concludes.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric Polynomial

noncomputable section

namespace DBN

/-- `f` is a locally uniform limit of polynomials with only real zeros. -/
def IsRealRootedLimit (f : ℂ → ℂ) : Prop :=
  ∃ P : ℕ → ℂ[X], (∀ n, OnlyRealZeros (fun z ↦ (P n).eval z)) ∧
    TendstoLocallyUniformly (fun n z ↦ (P n).eval z) f atTop

theorem IsRealRootedLimit.onlyRealZeros {f : ℂ → ℂ} (hf : IsRealRootedLimit f) (h0 : f 0 ≠ 0) :
    OnlyRealZeros f := by
  obtain ⟨P, hP, hlim⟩ := hf
  exact onlyRealZeros_of_tendstoLocallyUniformly (fun n ↦ (P n).differentiable)
    hP hlim (fun h ↦ h0 (congrFun h 0))

lemma tendstoLocallyUniformly_sub_mul {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : TendstoLocallyUniformly F f atTop) (hG : TendstoLocallyUniformly G g atTop) (c : ℂ) :
    TendstoLocallyUniformly (fun n z ↦ F n z - c * G n z) (fun z ↦ f z - c * g z) atTop := by
  set L : ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ - c • ContinuousLinearMap.snd ℂ ℂ ℂ
    with hL
  have h := L.uniformContinuous.comp_tendstoLocallyUniformly (hF.prodMk hG)
  have e1 : (fun n z ↦ F n z - c * G n z) = fun n ↦ L ∘ (fun z ↦ (F n z, G n z)) := by
    funext n z
    simp [hL]
  have e2 : (fun z ↦ f z - c * g z) = L ∘ (fun z ↦ (f z, g z)) := by
    funext z
    simp [hL]
  rw [e1, e2]
  exact h

lemma tendstoLocallyUniformly_derivative {Q : ℕ → ℂ[X]} {q : ℂ → ℂ}
    (hQ : TendstoLocallyUniformly (fun n z ↦ (Q n).eval z) q atTop) :
    TendstoLocallyUniformly (fun n z ↦ (derivative (Q n)).eval z) (deriv q) atTop := by
  have h := (tendstoLocallyUniformlyOn_univ.mpr hQ).deriv
    (Eventually.of_forall fun n ↦ (Q n).differentiableOn) isOpen_univ
  rw [tendstoLocallyUniformlyOn_univ] at h
  have e : (deriv ∘ fun n z ↦ (Q n).eval z) = fun n z ↦ (derivative (Q n)).eval z := by
    funext n z
    simp only [Function.comp_apply]
    exact Polynomial.deriv (Q n)
  rwa [e] at h

/-- **Closure under `1 − a D²`.** -/
theorem IsRealRootedLimit.sub_mul_deriv_deriv {f : ℂ → ℂ} (hf : IsRealRootedLimit f) {a : ℝ}
    (ha : 0 ≤ a) : IsRealRootedLimit (fun z ↦ f z - a * deriv (deriv f) z) := by
  obtain ⟨P, hP, hlim⟩ := hf
  refine ⟨fun n ↦ P n - (a : ℂ) • derivative (derivative (P n)),
    fun n ↦ onlyRealZeros_sub_smul_derivative_two (P n) ha (hP n), ?_⟩
  have h1 := tendstoLocallyUniformly_derivative hlim
  have h2 := tendstoLocallyUniformly_derivative (Q := fun n ↦ derivative (P n)) h1
  have h3 := tendstoLocallyUniformly_sub_mul hlim h2 (a : ℂ)
  have e : (fun n z ↦ (P n - (a : ℂ) • derivative (derivative (P n))).eval z) =
      fun n z ↦ (P n).eval z - (a : ℂ) * (derivative (derivative (P n))).eval z := by
    funext n z
    simp [eval_sub, eval_smul]
  rw [e]
  exact h3

/-! ### De Bruijn's theorem -/

lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (1 + x) ^ k ≤ Real.exp (k * x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k

/-- A real-rooted polynomial approximation at time zero gives real zeros at nonnegative time. -/
theorem deBruijn_of_isRealRootedLimit {t : ℝ} (ht : 0 ≤ t) (h0 : IsRealRootedLimit (H 0)) :
    OnlyRealZeros (H t) := by
  set K : ℕ → ℕ → ℝ → ℝ := fun n k u ↦ (1 + t / ((n : ℝ) + 1) * u ^ 2) ^ k * Φ u with hK_def
  have hKm : ∀ n k, Measurable (K n k) := by
    intro n k
    exact ((measurable_const.add (measurable_const.mul (measurable_id.pow_const 2))).pow_const
      k).mul measurable_Φ
  have hKpos : ∀ n k u, 0 < u → 0 < K n k u := by
    intro n k u hu
    have : 0 ≤ t / ((n : ℝ) + 1) * u ^ 2 := by positivity
    exact mul_pos (pow_pos (by linarith) k) (Φ_pos hu.le)
  have hK_le : ∀ n k u, 0 < u →
      |K n k u| ≤ |Real.exp (((k : ℝ) * (t / ((n : ℝ) + 1))) * u ^ 2) * Φ u| := by
    intro n k u hu
    have hx : 0 ≤ t / ((n : ℝ) + 1) * u ^ 2 := by positivity
    rw [abs_of_pos (hKpos n k u hu), abs_of_pos (mul_pos (Real.exp_pos _) (Φ_pos hu.le))]
    have h := one_add_pow_le_exp hx k
    rw [show (k : ℝ) * (t / ((n : ℝ) + 1)) * u ^ 2 = k * (t / ((n : ℝ) + 1) * u ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right h (Φ_pos hu.le).le
  have hKa : ∀ n k, Admissible (K n k) := fun n k ↦
    (admissible_expSq_Φ _).of_abs_le (hKm n k) (hK_le n k)
  -- Pólya's step.
  have hstep : ∀ n k, cosT (K n (k + 1)) = fun z ↦
      cosT (K n k) z - ((t / ((n : ℝ) + 1) : ℝ) : ℂ) * deriv (deriv (cosT (K n k))) z := by
    intro n k
    rw [← cosT_add_mul_sq (hKa n k)]
    congr! 1
    funext u
    simp only [hK_def]
    ring
  have hLP : ∀ n k, IsRealRootedLimit (cosT (K n k)) := by
    intro n k
    induction k with
    | zero =>
      have : cosT (K n 0) = H 0 := by
        rw [H_eq_cosT]
        congr! 1
        funext u
        simp [hK_def]
      rw [this]
      exact h0
    | succ k ih =>
      rw [hstep n k]
      exact ih.sub_mul_deriv_deriv (by positivity)
  have hreal : ∀ n, OnlyRealZeros (cosT (K n (n + 1))) := by
    intro n
    apply (hLP n (n + 1)).onlyRealZeros
    intro h
    have := (cosT_zero_pos (hKa n (n + 1)) (hKpos n (n + 1))).1
    rw [h, zero_re] at this
    exact lt_irrefl 0 this
  -- `(1 + t u²/(n+1))^{n+1} → e^{t u²}`.
  have hlim : TendstoLocallyUniformly (fun n ↦ cosT (K n (n + 1))) (H t) atTop := by
    rw [H_eq_cosT]
    refine tendstoLocallyUniformly_cosT (admissible_expSq_Φ t) (fun n ↦ hKm n (n + 1))
      (admissible_expSq_Φ t).1 ?_ (fun u _ ↦ le_rfl) ?_
    · intro n u hu
      have h := hK_le n (n + 1) u hu
      have e : ((((n + 1 : ℕ) : ℝ)) * (t / ((n : ℝ) + 1))) = t := by
        push_cast
        field_simp
      rwa [e] at h
    · intro u hu
      have h := (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_one_add_div_pow_exp (t * u ^ 2))
      have h2 := h.mul_const (Φ u)
      refine h2.congr (fun n ↦ ?_)
      simp only [hK_def]
      push_cast
      ring_nf
  exact onlyRealZeros_of_tendstoLocallyUniformly (fun n ↦ differentiable_cosT (hKa n (n + 1)))
    hreal hlim (H_ne_zero t)

end DBN
