/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.TheoremCFinal

/-!
# Theorem `local-characterizations`(c) (Theorem D(c)) for regular solutions

(c): there are `C ≥ 0`, `δ ≥ 1` such that every positive regular solution `u` on `Qbar_R(t,x)`,
`0 < R ≤ R₀`, satisfies `Γ(log u(s)) ≤ δ ∂ₛ log u(s) + C/R²` a.e. on `B(x, R/4)` for
`s ∈ (t - R²/16, t]`. We prove (i) ⇔ (c): (i) ⇒ D(b) ⇒ (c) (`HG_regular`), and (c) applied to
the kernel `(s,y) ↦ p_s(x,y)` on cylinders `Qbar_R(t,y₀)`, `R = min(√t/2, R₀)`, gives (i).
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau



namespace SolClass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (S : SolClass X)

/-- Condition (c) of Theorem `local-characterizations` (regular solutions). -/
def LocLY (R0 C δ : ℝ) : Prop :=
  ∀ (t0 : ℝ) (x0 : X) (R : ℝ), 0 < R → R ≤ R0 → ∀ u ut, S.Sol (cyl t0 x0 R) u ut →
    (∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2) → ∀ s, t0 - R ^ 2 / 16 < s → s ≤ t0 →
    ∀ᵐ y ∂S.μ.restrict (ball x0 (R / 4)),
      S.Γ (fun y => Real.log (u s y)) y - δ * (ut s y / u s y) ≤ C / R ^ 2

variable [ProperSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- D(b) ⇒ (c). -/
theorem HG_locLY {R0 b CH CG η : ℝ} (hVI : S.CondHG R0 b CH CG η) (hb : 1 ≤ b)
    (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η) :
    S.LocLY R0 (max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2)) (max 1 (9 * CG ^ 2)) :=
  fun _ _ _ hR hRR0 _ _ hu hpos _ hs1 hs2 =>
    S.HG_regular hVI hb hCH hCG hη hR hRR0 hu hpos hs1 hs2

omit [ProperSpace X] in
/-- (c) ⇒ the kernel inequality: `Γ_y(log p_t(x,y)) - δ ∂ₜ log p_t(x,y) ≤ C(4/t + 1/R₀²)`. -/
theorem locLY_kernel {R0 C δ : ℝ} (hR0 : 0 < R0) (hC : 0 ≤ C) (hL : S.LocLY R0 C δ)
    {p p' : ℝ → X → X → ℝ} {x : X}
    (hker : ∀ K : Set (ℝ × X), (∀ q ∈ K, 0 < q.1) →
      S.Sol K (fun s y => p s x y) (fun s y => p' s x y))
    (hp : ∀ s > 0, ∀ y, 0 < p s x y) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂S.μ, S.Γ (fun y => Real.log (p t x y)) y - δ * (p' t x y / p t x y) ≤
      C * (4 / t + 1 / R0 ^ 2) := by
  set R := min (Real.sqrt t / 2) R0 with hRdef
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hR : 0 < R := lt_min (by positivity) hR0
  have hR1 : R ≤ Real.sqrt t / 2 := min_le_left _ _
  have hR2 : R ≤ R0 := min_le_right _ _
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hRt : R ^ 2 ≤ t / 4 := by
    have := pow_le_pow_left₀ hR.le hR1 2
    rw [div_pow, hst] at this; linarith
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
  have h := hL t x0 R hR hR2 _ _ (hker _ hpos') (fun q hq => hp q.1 (hpos' q hq) q.2) t
    (by nlinarith) le_rfl
  filter_upwards [h] with y hy
  refine hy.trans ?_
  calc C / R ^ 2 = C * (1 / R ^ 2) := by ring
    _ ≤ C * (4 / t + 1 / R0 ^ 2) := mul_le_mul_of_nonneg_left hinv hC

end SolClass

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : LinkKernel X)

omit [ProperSpace X] [GeodesicSpace X] in
/-- (b) ⇒ (i). -/
theorem locLY_to_i {R0 C δ : ℝ} (hR0 : 0 < R0) (hC : 0 ≤ C) (hδ : 1 ≤ δ)
    (hL : G.S.LocLY R0 C δ) : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ := by
  have hLY : G.LY (C * 4) (C * (1 / R0 ^ 2)) δ := fun t ht x => ⟨G.logp_Floc t ht x, by
    have h := G.S.locLY_kernel hR0 hC hL (p := G.p) (p' := G.p') (x := x)
      (G.kernel_sol x) (fun s hs y => G.pos s hs x y) ht
    rw [G.S_μ, G.S_Γ] at h
    filter_upwards [h] with y hy
    change G.Γ (fun y => Real.log (G.p t x y)) y ≤ δ * (G.p' t x y / G.p t x y) +
      C * (1 / R0 ^ 2) + C * 4 / t
    have e : C * (4 / t + 1 / R0 ^ 2) = C * (1 / R0 ^ 2) + C * 4 / t := by ring
    linarith⟩
  exact G.LY_to_i hR0 (by positivity) (by positivity) hδ hLY

variable [BorelSpace X]

/-- **Theorem `local-characterizations`(c)** (regular solutions): (i) ⇔ (c). -/
theorem localChar_i_iff_c {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ C δ : ℝ, 0 ≤ C ∧ 1 ≤ δ ∧ G.S.LocLY R0 C δ) := by
  constructor
  · intro h
    obtain ⟨b, CH, CG, η, hb, hCH, hCG, hη, -, hVI⟩ := (G.localChar_i_iff_b hR0).1 h
    have hθ := theta0_nonneg (b := b) hCH
    exact ⟨_, _, by positivity, le_max_left _ _, G.S.HG_locLY hVI hb hCH hCG.le hη⟩
  · rintro ⟨C, δ, hC, hδ, hL⟩
    exact G.locLY_to_i hR0 hC hδ hL

end LinkKernel

end LiYau
