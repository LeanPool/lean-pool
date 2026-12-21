/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Hub

/-!
# Theorem D (`local-characterizations`): the implications through condition (b), (H) + (G)

* `CondHG`: condition (b) of Theorem `local-characterizations` (Theorem D(b)).
  Conditions (H) and (G) hold for nonnegative regular solutions on
  cylinders `Qbar_{b√h}(s,z)`, with `b√h ≤ R₀`.
* `HG_of_PHI_PE`: (PHI) + (PE) up to `R₀` ⇒ D(b) with `b = 3`, `η = 1/8`
  (Lemma `backward-harmonic`).
* `HG_regular`: D(b) ⇒ Theorem D(c) (local Li–Yau inequality for regular solutions).
* `HG_kernel`: D(b) ⇒ (i), the kernel Li–Yau inequality at the scale `R₀`.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau



namespace SolClass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (S : SolClass X)

/-- Condition (b) of Theorem `local-characterizations` (Theorem D(b)): (H) and (G). -/
def CondHG (R0 b CH CG η : ℝ) : Prop :=
  ∀ (s : ℝ) (z : X) (h : ℝ), 0 < h → b * Real.sqrt h ≤ R0 → ∀ v vt,
    S.Sol (cyl s z (b * Real.sqrt h)) v vt → (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ v q.1 q.2) →
    v (s - h) z ≤ CH * v s z ∧
    ∀ᵐ y ∂S.μ.restrict (ball z (η * Real.sqrt h)),
      Real.sqrt (S.Γ (v (s - h)) y) ≤ CG / Real.sqrt h * v s y

/-- (PHI) + (PE) up to `r₀` imply D(b) at the scale `r₀` (Lemma `backward-harmonic`). -/
theorem HG_of_PHI_PE [ProperSpace X] [OpensMeasurableSpace X] {r0 CPH CPE : ℝ}
    (hPHI : S.PHI r0 CPH) (hPE : S.PE r0 CPE) (hCPH : 1 ≤ CPH) (hCPE : 0 ≤ CPE) :
    S.CondHG r0 3 CPH (8 * CPE * CPH * (1 + theta0 3 CPH)) (1 / 8) := by
  intro s z h hh h3 v vt hv hv0
  refine ⟨S.bh_H' hPHI hh h3 hv hv0, ?_⟩
  rw [show (1 / 8 : ℝ) * Real.sqrt h = Real.sqrt h / 8 by ring]
  exact S.bh_G hPHI hPE hCPH hCPE hh h3 hv hv0

variable [ProperSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- **Theorem D(c) from D(b)**: every positive regular solution `u` on `Qbar_R(t₀,x₀)`,
`R ≤ R₀`, satisfies at each `s ∈ (t₀ - R²/16, t₀]`, a.e. on `B(x₀,R/4)`,
`Γ(log u(s)) - δ ∂ₜ log u(s) ≤ δ(4θ₀ + 16b²)/R²`, `δ = max(1, 9C_Γ²)`. -/
theorem HG_regular {R0 b CH CG η : ℝ} (hVI : S.CondHG R0 b CH CG η) (hb : 1 ≤ b)
    (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η)
    {t0 : ℝ} {x0 : X} {R : ℝ} (hR : 0 < R) (hRR0 : R ≤ R0)
    {u ut : ℝ → X → ℝ} (hu : S.Sol (cyl t0 x0 R) u ut) (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    {s : ℝ} (hs1 : t0 - R ^ 2 / 16 < s) (hs2 : s ≤ t0) :
    ∀ᵐ y ∂S.μ.restrict (ball x0 (R / 4)),
      S.Γ (fun y => Real.log (u s y)) y - max 1 (9 * CG ^ 2) * (ut s y / u s y) ≤
        max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2) / R ^ 2 := by
  obtain ⟨hcu, hcut, hder⟩ := S.sol_cont hu
  have hsubR : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      b * Real.sqrt h ≤ R0 := fun s z h hh hc =>
    (cyl_radius_le (by have : 0 < b := by linarith
                       positivity) hR.le hc).trans hRR0
  refine local_mechanism S.μ S.Γ S.Γ_nonneg hb hCH hCG hη hR hpos hcu hcut hder ?_ ?_ ?_ ?_
    hs1 hs2 ?_ ?_
  · intro s z h hh hc
    exact (hVI s z h hh (hsubR s z h hh hc) u ut (S.sol_mono hu hc)
      (fun q hq => (hpos q (hc hq)).le)).1
  · intro m s z h hh hc hw
    obtain ⟨wt, hwt⟩ := S.sol_w hu m
    exact (hVI s z h hh (hsubR s z h hh hc) _ _ (S.sol_mono hwt hc) hw).1
  · intro s z h hh hc
    exact (hVI s z h hh (hsubR s z h hh hc) u ut (S.sol_mono hu hc)
      (fun q hq => (hpos q (hc hq)).le)).2
  · intro m s z h hh hc hw
    obtain ⟨wt, hwt⟩ := S.sol_w hu m
    exact (hVI s z h hh (hsubR s z h hh hc) _ _ (S.sol_mono hwt hc) hw).2
  · intro θ h hθ hh hsh φ hφ hφ0 hφa hW hbd
    refine S.time_int hu (ball x0 (R / 4)) θ s h isOpen_ball isBounded_ball hθ hh ?_ φ hφ hφ0
      hφa hW hbd
    rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, h3⟩
    replace h3 := closure_ball_subset_closedBall h3
    rw [mem_closedBall] at h3
    exact ⟨⟨by nlinarith, by linarith⟩, mem_closedBall.mpr (by linarith)⟩
  · refine S.chain_log hu hpos s (ball x0 (R / 4)) isOpen_ball ?_
    rintro ⟨t, y⟩ ⟨ht, h3⟩
    rw [mem_singleton_iff] at ht; subst ht
    rw [mem_ball] at h3
    exact ⟨⟨by nlinarith, hs2⟩, mem_closedBall.mpr (by linarith)⟩

/-- **D(b) ⇒ (i)**: if the kernel sections are positive regular solutions, then for every
`t > 0`, a.e. in `y`, `Γ_y(log p_t(x,y)) - δ ∂ₜ log p_t(x,y) ≤ A (4/t + 1/R₀²)`,
`A = δ(4θ₀ + 16b²)`. -/
theorem HG_kernel {R0 b CH CG η : ℝ} (hR0 : 0 < R0) (hVI : S.CondHG R0 b CH CG η) (hb : 1 ≤ b)
    (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η) {p p' : ℝ → X → X → ℝ} {x : X}
    (hker : ∀ K : Set (ℝ × X), (∀ q ∈ K, 0 < q.1) →
      S.Sol K (fun s y => p s x y) (fun s y => p' s x y))
    (hp : ∀ s > 0, ∀ y, 0 < p s x y) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂S.μ, S.Γ (fun y => Real.log (p t x y)) y -
          max 1 (9 * CG ^ 2) * (p' t x y / p t x y) ≤
        max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2) * (4 / t + 1 / R0 ^ 2) := by
  set R := min (Real.sqrt t / 2) R0 with hRdef
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hR : 0 < R := lt_min (by positivity) hR0
  have hR1 : R ≤ Real.sqrt t / 2 := min_le_left _ _
  have hR2 : R ≤ R0 := min_le_right _ _
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hRt : R ^ 2 ≤ t / 4 := by
    have := pow_le_pow_left₀ hR.le hR1 2
    rw [div_pow, hst] at this; linarith
  have hθ0 := theta0_nonneg (b := b) hCH
  set δ := max 1 (9 * CG ^ 2) with hδ
  have hδ0 : 0 ≤ δ := le_trans zero_le_one (le_max_left _ _)
  have hinv : 1 / R ^ 2 ≤ 4 / t + 1 / R0 ^ 2 := by
    rcases le_total (Real.sqrt t / 2) R0 with h | h
    · have hR' : R = Real.sqrt t / 2 := min_eq_left h
      have : 1 / R ^ 2 = 4 / t := by
        rw [hR', div_pow, hst]; field_simp; ring
      rw [this]; have : 0 ≤ 1 / R0 ^ 2 := by positivity
      linarith
    · have hR' : R = R0 := min_eq_right h
      rw [hR']; have : 0 ≤ 4 / t := by positivity
      linarith
  refine ae_of_balls S.μ (by positivity : 0 < R / 4) fun x0 => ?_
  have hpos' : ∀ q ∈ cyl t x0 R, 0 < q.1 := fun q hq => by
    have := hq.1.1; linarith
  have h := S.HG_regular hVI hb hCH hCG hη (t0 := t) (x0 := x0) hR hR2
    (hker _ hpos') (fun q hq => hp q.1 (hpos' q hq) q.2)
    (by nlinarith : t - R ^ 2 / 16 < t) le_rfl
  filter_upwards [h] with y hy
  refine hy.trans ?_
  have hc : 0 ≤ δ * (4 * theta0 b CH + 16 * b ^ 2) := by positivity
  calc δ * (4 * theta0 b CH + 16 * b ^ 2) / R ^ 2
      = δ * (4 * theta0 b CH + 16 * b ^ 2) * (1 / R ^ 2) := by ring
    _ ≤ δ * (4 * theta0 b CH + 16 * b ^ 2) * (4 / t + 1 / R0 ^ 2) :=
        mul_le_mul_of_nonneg_left hinv hc

end SolClass

end LiYau
