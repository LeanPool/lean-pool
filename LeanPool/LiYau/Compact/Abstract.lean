/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Gradients

/-!
# Proposition `compact-abstract`(a): from short-time to global `LY(A', 0, δ)` on compact spaces

Paper, Proposition `compact-abstract`, Steps 1–3. `X` compact, the kernel inequality
`LY(A, Λ, δ)` for `0 < t ≤ t₀`.

* Step 1 (spectral gap: compactness of `P_s` on `L²`, simplicity of the eigenvalue `0`, the
  spectral theorem) and Step 2 (the decay `|∂ₜp_t| + ‖√Γ(p_t(x,·))‖_∞ ≤ C e^{-λ₁t}` for
  `t ≥ 3t₀/4`, eq. `abstract-compact-decay`) are operator-theoretic and enter as the hypothesis
  `KernelDecay`; conservativeness `P_t1 = 1` (Step 1) enters as `hmass`.
* Step 3 is proved: `p_t ≥ min_{X×X} p_{t₀/4} > 0` for `t ≥ 3t₀/4` (semigroup identity,
  compactness), the chain rule `Γ(log p) = Γ(p)/p²`, and `e^{-λ₁t} ≤ 1/(λ₁t)`.

`compact_abstract_a`: `LY(A', 0, δ)` with
`A' = max (A + Λt₀) ((C²/m² + δC/m)/λ₁)`, `m = min p_{t₀/4}`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : GradientKernel X)

/-- Eq. `abstract-compact-decay` (Step 2 of Proposition `compact-abstract`). -/
def KernelDecay (T lam C : ℝ) : Prop :=
  ∀ t, T ≤ t → ∀ x : X, (∀ y, |G.p' t x y| ≤ C * Real.exp (-(lam * t))) ∧
    ∀ᵐ y ∂G.μ, Real.sqrt (G.Γ (G.p t x) y) ≤ C * Real.exp (-(lam * t))

/-- Lower bound `p_t ≥ m` for `t > s` from `p_s ≥ m`, `p_s ≤ M`, and conservativeness. -/
lemma p_lower {s t m M : ℝ} (hs : 0 < s) (hst : s < t)
    (hm : ∀ x y, m ≤ G.p s x y) (hM : ∀ x y, G.p s x y ≤ M)
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1) (x y : X) : m ≤ G.p t x y := by
  have hts : 0 < t - s := by linarith
  have e : G.p t x y = ∫ z, G.p s x z * G.p (t - s) z y ∂G.μ := by
    have := G.semigroup s hs (t - s) hts x y
    rwa [show s + (t - s) = t by ring] at this
  have hint : Integrable (fun z => G.p (t - s) z y) G.μ := by
    exact (G.integrable (t - s) hts y).congr (Eventually.of_forall fun z => G.symm _ y z)
  have hprod : Integrable (fun z => G.p s x z * G.p (t - s) z y) G.μ := by
    refine (hint.const_mul M).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hc2 : Continuous (fun z => G.p (t - s) z y) := by
        exact (G.p_cont hts y).congr fun z => G.symm _ y z
      exact ((G.p_cont hs x).mul hc2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos s hs x z).le
        (G.pos _ hts z y).le)]
      exact mul_le_mul_of_nonneg_right (hM x z) (G.pos _ hts z y).le
  have hone : ∫ z, G.p (t - s) z y ∂G.μ = 1 := by
    rw [← hmass (t - s) hts y]
    exact integral_congr_ae (Eventually.of_forall fun z => G.symm _ z y)
  rw [e]
  calc m = ∫ z, m * G.p (t - s) z y ∂G.μ := by rw [integral_const_mul, hone, mul_one]
    _ ≤ ∫ z, G.p s x z * G.p (t - s) z y ∂G.μ := by
      refine integral_mono (hint.const_mul m) hprod fun z => ?_
      exact mul_le_mul_of_nonneg_right (hm x z) (G.pos _ hts z y).le

variable [CompactSpace X]

/-- **Proposition `compact-abstract`(a)**: on a compact space, the kernel inequality for
`0 < t ≤ t₀`, conservativeness and the decay of Step 2 give `LY(A', 0, δ)`. -/
theorem compact_abstract_a {A Λ δ t0 lam C : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ)
    (ht0 : 0 < t0)
    (hsmall : ∀ t, 0 < t → t ≤ t0 → ∀ x : X, G.Floc univ (G.logp x t) ∧
      ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t)
    (hFloc : ∀ t > 0, ∀ x : X, G.Floc univ (G.logp x t))
    (hmass : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    (hlam : 0 < lam) (hC : 0 ≤ C) (hdec : G.KernelDecay (3 * t0 / 4) lam C) :
    ∃ A', 0 ≤ A' ∧ G.LY A' 0 δ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, le_rfl, fun t ht x => isEmptyElim x⟩
  set s := t0 / 4 with hsdef
  have hs : 0 < s := by positivity
  have hcs : Continuous (fun q : X × X => G.p s q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((s, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨hs, mem_univ _⟩)
  obtain ⟨q1, -, hq1⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcs.continuousOn
  obtain ⟨q2, -, hq2⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcs.continuousOn
  set m := G.p s q1.1 q1.2 with hmdef
  have hm : 0 < m := G.pos s hs _ _
  have hmin : ∀ x y, m ≤ G.p s x y := fun x y => hq1 (mem_univ (x, y))
  have hmax : ∀ x y, G.p s x y ≤ G.p s q2.1 q2.2 := fun x y => hq2 (mem_univ (x, y))
  set K := (C ^ 2 / m ^ 2 + δ * C / m) / lam with hKdef
  have hA0 : 0 ≤ A + Λ * t0 := by positivity
  refine ⟨max (A + Λ * t0) K, le_max_of_le_left hA0, fun t ht x => ⟨hFloc t ht x, ?_⟩⟩
  rcases le_or_gt t t0 with htt | htt
  · filter_upwards [(hsmall t ht htt x).2] with y hy
    have hle : Λ + A / t ≤ max (A + Λ * t0) K / t := by
      rw [le_div_iff₀ ht]
      have e : (Λ + A / t) * t = Λ * t + A := by field_simp
      rw [e]
      have := le_max_left (A + Λ * t0) K
      nlinarith
    linarith
  · have hT : 3 * t0 / 4 ≤ t := by linarith
    have hlow : ∀ y, m ≤ G.p t x y := G.p_lower hs (by linarith) hmin hmax hmass x
    obtain ⟨hd1, hd2⟩ := hdec t hT x
    set E := Real.exp (-(lam * t)) with hEdef
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hlt : 0 < lam * t := by positivity
    have hEt : E ≤ 1 / (lam * t) := by
      rw [le_div_iff₀ hlt]
      have h1 := Real.add_one_le_exp (lam * t)
      have h2 : Real.exp (lam * t) * E = 1 := by rw [hEdef, ← Real.exp_add]; simp
      calc E * (lam * t) ≤ E * Real.exp (lam * t) := mul_le_mul_of_nonneg_left (by linarith) hE0
        _ = 1 := by rw [mul_comm, h2]
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    filter_upwards [hd2, G.chain_log t ht x] with y hy hch
    have hp : 0 < G.p t x y := G.pos t ht x y
    have hpm := hlow y
    have hg0 : 0 ≤ G.Γ (G.logp x t) y := G.Γ_nonneg _ _
    have hΓp : G.Γ (G.p t x) y ≤ (C * E) ^ 2 := by
      have h0 := G.Γ_nonneg (G.p t x) y
      calc G.Γ (G.p t x) y = Real.sqrt (G.Γ (G.p t x) y) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ (C * E) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
    have hch' : G.Γ (G.p t x) y = G.p t x y ^ 2 * G.Γ (G.logp x t) y := hch
    have h1 : m ^ 2 * G.Γ (G.logp x t) y ≤ C ^ 2 * E := by
      have hmp : m ^ 2 ≤ G.p t x y ^ 2 := pow_le_pow_left₀ hm.le hpm 2
      have hCE : (C * E) ^ 2 ≤ C ^ 2 * E := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg C)
      nlinarith [mul_le_mul_of_nonneg_right hmp hg0]
    have h1' : G.Γ (G.logp x t) y ≤ C ^ 2 / m ^ 2 * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have hl : G.logp' x t y = G.p' t x y / G.p t x y := rfl
    have h2 : -(δ * G.logp' x t y) ≤ δ * C / m * E := by
      rw [hl]
      have hab := (abs_le.1 (hd1 y)).1
      have h3 : -(G.p' t x y / G.p t x y) ≤ C * E / m := by
        calc -(G.p' t x y / G.p t x y) = (-G.p' t x y) / G.p t x y := by ring
          _ ≤ C * E / G.p t x y := by gcongr; linarith
          _ ≤ C * E / m := by gcongr
      calc -(δ * (G.p' t x y / G.p t x y)) = δ * -(G.p' t x y / G.p t x y) := by ring
        _ ≤ δ * (C * E / m) := mul_le_mul_of_nonneg_left h3 hδ
        _ = δ * C / m * E := by ring
    have h4 : (C ^ 2 / m ^ 2 + δ * C / m) * E ≤ max (A + Λ * t0) K / t := by
      have hc : 0 ≤ C ^ 2 / m ^ 2 + δ * C / m := by positivity
      calc (C ^ 2 / m ^ 2 + δ * C / m) * E
          ≤ (C ^ 2 / m ^ 2 + δ * C / m) * (1 / (lam * t)) := mul_le_mul_of_nonneg_left hEt hc
        _ = K / t := by rw [hKdef]; field_simp
        _ ≤ max (A + Λ * t0) K / t := by gcongr; exact le_max_right _ _
    have e5 : (C ^ 2 / m ^ 2 + δ * C / m) * E = C ^ 2 / m ^ 2 * E + δ * C / m * E := by ring
    linarith

end GradientKernel

end LiYau
