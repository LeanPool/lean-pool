/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardCoulombTail

/-! # Weighted bounds from the live radial shooting equations -/

@[expose] public section

namespace C19SchrodingerPoisson

open Filter Set
open scoped Topology
noncomputable section

/-- The exterior profile multiplied by the indicated radial power is
    bounded by a constant independent of radius. -/
def ExteriorBound (f : ℝ → ℝ) (order : ℕ) : Prop :=
  ∃ C ≥ 0, ∀ᶠ r in atTop, |f r| * r ^ order ≤ C

namespace ExteriorBound

theorem weaken {f : ℝ → ℝ} {n m : ℕ} (hf : ExteriorBound f n) (hmn : m ≤ n) :
    ExteriorBound f m := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with r hr h₁
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hmn) (abs_nonneg _)).trans hr

theorem mul {f g : ℝ → ℝ} {n m : ℕ} (hf : ExteriorBound f n) (hg : ExteriorBound g m) :
    ExteriorBound (fun r => f r * g r) (n + m) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (0 : ℝ)] with r hf hg hr
  rw [abs_mul, pow_add]
  calc
    _ = (|f r| * r ^ n) * (|g r| * r ^ m) := by ring
    _ ≤ A * B := mul_le_mul hf hg (mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) hA

theorem add {f g : ℝ → ℝ} {n : ℕ} (hf : ExteriorBound f n) (hg : ExteriorBound g n) :
    ExteriorBound (fun r => f r + g r) n := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (0 : ℝ)] with r hf hg hr
  calc
    _ ≤ (|f r| + |g r|) * r ^ n :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr _)
    _ ≤ _ := by simpa only [add_mul] using add_le_add hf hg

theorem const_mul (c : ℝ) {f : ℝ → ℝ} {n : ℕ} (hf : ExteriorBound f n) :
    ExteriorBound (fun r => c * f r) n := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
  filter_upwards [hf] with r hf
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

theorem sub {f g : ℝ → ℝ} {n : ℕ} (hf : ExteriorBound f n) (hg : ExteriorBound g n) :
    ExteriorBound (fun r => f r - g r) n := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem congr {f g : ℝ → ℝ} {n : ℕ} (hf : ExteriorBound f n) (hg : f =ᶠ[atTop] g) :
    ExteriorBound g n := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, by filter_upwards [hf, hg] with r h he; rwa [← he]⟩

theorem div_pow {f : ℝ → ℝ} {n : ℕ} (hf : ExteriorBound f n) (m : ℕ) :
    ExteriorBound (fun r => f r / r ^ m) (n + m) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (1 : ℝ)] with r h hr
  have hr₀ := zero_lt_one.trans_le hr
  rw [abs_div, abs_of_pos (pow_pos hr₀ _), pow_add, mul_comm (r ^ n) (r ^ m), ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
  exact h

theorem of_exponential {f : ℝ → ℝ} {B k : ℝ} (hB : 0 ≤ B) (hk : 0 < k)
    (hf : ∀ᶠ r in atTop, |f r| ≤ B * Real.exp (-(k * r))) (n : ℕ) :
    ExteriorBound f n := by
  let C : ℝ := B * (n.factorial : ℝ) / k ^ n
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (0 : ℝ)] with r h hr
  have hE : (k * r) ^ n / (n.factorial : ℝ) * Real.exp (-(k * r)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    simpa using Real.pow_div_factorial_le_exp (k * r) (mul_nonneg hk.le hr) n
  calc
    _ ≤ (B * Real.exp (-(k * r))) * r ^ n := mul_le_mul_of_nonneg_right h (pow_nonneg hr _)
    _ = C * ((k * r) ^ n / (n.factorial : ℝ) * Real.exp (-(k * r))) := by
      dsimp only [C]
      rw [mul_pow]
      field_simp [(pow_pos hk n).ne', hn.ne']
    _ ≤ C := mul_le_of_le_one_right (by positivity) hE

end ExteriorBound

private theorem first_radial_rate_from_tail {u w p : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hU : ∀ r > 0, 0 < u r)
    (hP : ∀ r > 0, p r < 0)
    (hW : ∀ r ≥ R, 1 ≤ w r)
    (hu : ∀ r > 0, HasDerivAt u (p r / r ^ 2) r)
    (hp : ∀ r > 0, HasDerivAt p (r ^ 2 * (w r - 1) * u r) r)
    (r : ℝ) (hr : R + 1 ≤ r) :
    |deriv u r| ≤ u (r - 1) := by
  have hr₀ : 0 < r := by linarith only [hr, hR]
  have hr₁ : R ≤ r - 1 := by linarith only [hr]
  have hMon : MonotoneOn p (Ici R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => s ^ 2 * (w s - 1) * u s) (convex_Ici R)
    · exact fun s hs => (hp s (hR.trans_le hs)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun s hs => (hp s (hR.trans hs)).hasDerivWithinAt
    · rw [interior_Ici]
      intro s hs
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hW s hs.le)))
        (hU s (hR.trans hs)).le
  let D := p r / r ^ 2
  have hD : D < 0 := div_neg_of_neg_of_pos (hP r hr₀) (sq_pos_of_pos hr₀)
  have hAnti : AntitoneOn (fun s => u s - D * s) (Icc (r - 1) r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => p s / s ^ 2 - D) (convex_Icc _ _)
    · exact fun s hs => ((hu s (hR.trans_le (hr₁.trans hs.1))).sub
        ((hasDerivAt_id s).const_mul D)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro s hs
      have hh := ((hu s (hR.trans (hr₁.trans_lt hs.1))).sub
        ((hasDerivAt_id s).const_mul D)).hasDerivWithinAt (s := Ioo (r - 1) r)
      change HasDerivWithinAt (u - fun y : ℝ => D * y) (p s / s ^ 2 - D) (Ioo (r - 1) r) s
      simpa only [mul_one, id_eq] using hh
    · rw [interior_Icc]
      intro s hs
      have hs₀ := hR.trans (hr₁.trans_lt hs.1)
      have hpr := hMon (mem_Ici.mpr (hr₁.trans hs.1.le)) (mem_Ici.mpr (by linarith only [hr]))
        hs.2.le
      apply sub_nonpos.mpr
      calc
        p s / s ^ 2 ≤ p r / s ^ 2 := div_le_div_of_nonneg_right hpr (sq_nonneg _)
        _ ≤ D := by
          dsimp only [D]
          have h := div_le_div_of_nonneg_left (neg_nonneg.mpr (hP r hr₀).le)
            (sq_pos_of_pos hs₀) (pow_le_pow_left₀ hs₀.le hs.2.le 2)
          rw [neg_div, neg_div, neg_le_neg_iff] at h
          exact h
  have h := hAnti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : r - 1 ≤ r)
  change u r - D * r ≤ u (r - 1) - D * (r - 1) at h
  rw [(hu r hr₀).deriv, show p r / r ^ 2 = D from rfl, abs_of_neg hD]
  nlinarith only [h, (hU r hr₀).le]

/-- The exterior matter amplitude and its first radial derivative decay
    faster than every inverse power. The potential and its derivative
    have respectively Coulomb and inverse-square envelopes. -/
theorem choquard_first_weighted_radial_derivatives (a M t₀ : ℝ) (ha₀ : 0 < a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    let f := choquardRadialPath a t₀
    let u := fun r => (f r).1
    let w := fun r => (f r).2.1
    ∃ W > 1, (∀ n : ℕ, ExteriorBound u n ∧ ExteriorBound (deriv u) n) ∧
      ExteriorBound (fun r => W - w r) 1 ∧ ExteriorBound (deriv w) 2 := by
  intro f u w
  let p := fun r => (f r).2.2.1
  let q := fun r => (f r).2.2.2
  have H (R : ℝ) : ChoquardRadialSegment R u w p q :=
    choquard_maximal_radial_segment a M t₀ R hM haM h₀ (hGlobal (Real.log R)).1
  have hSign (r : ℝ) (hr : 0 < r) : 0 < u r ∧ p r < 0 := by
    obtain ⟨_, hu, hp⟩ := hGlobal (Real.log r)
    change 0 < (choquardRadialPath a t₀ r).1 ∧ (choquardRadialPath a t₀ r).2.2.1 < 0
    simp only [choquardRadialPath, ite_eq_right (not_le_of_gt hr)]
    exact ⟨hu, mul_neg_of_pos_of_neg hr hp⟩
  obtain ⟨S, hS, γ, hγ, hGap⟩ := choquard_global_eventual_potential_gap a M t₀ ha₀ hM haM h₀ hGlobal
  obtain ⟨R, hR, k, hk, hTail⟩ := choquard_global_exponential_tail a M t₀ ha₀ hM haM h₀ hGlobal
  obtain ⟨W, hW, C, hC, T, hT, _, hCoulomb⟩ := choquard_global_coulomb_bound a M t₀ ha₀ hM haM h₀
    hGlobal
  let B := R * u R * Real.exp (k * (R + 1))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hR.le (hSign R hR).1.le) (Real.exp_pos _).le
  have hExp (s : ℝ) (hs : max R 1 ≤ s) : u s ≤ R * u R * Real.exp (-k * (s - R)) := by
    have hs₁ := (le_max_right R 1).trans hs
    have hs₀ := zero_lt_one.trans_le hs₁
    exact (le_mul_of_one_le_left (hSign s hs₀).1.le hs₁).trans (hTail s ((le_max_left R 1).trans
      hs))
  have hRate (r : ℝ) (hr : S + 1 ≤ r) : |deriv u r| ≤ u (r - 1) :=
    first_radial_rate_from_tail hS (fun s hs => (hSign s hs).1) (fun s hs => (hSign s hs).2)
      (fun s hs => by have h := hGap s hs; linarith only [h, hγ])
      (fun s hs => (H (s + 1)).uRate s ⟨hs, by linarith⟩)
      (fun s hs => (H (s + 1)).pRate s ⟨hs, by linarith⟩) r hr
  have hUExp : ∀ᶠ r in atTop, |u r| ≤ B * Real.exp (-(k * r)) := by
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    rw [abs_of_pos (hSign r (zero_lt_one.trans_le ((le_max_right R 1).trans hr))).1]
    apply (hExp r hr).trans
    dsimp only [B]
    rw [mul_assoc (R * u R), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hk]))
      (mul_nonneg hR.le (hSign R hR).1.le)
  have hU'Exp : ∀ᶠ r in atTop, |deriv u r| ≤ B * Real.exp (-(k * r)) := by
    filter_upwards [eventually_ge_atTop (S + 1), eventually_ge_atTop (max R 1 + 1)] with r hs hr
    apply (hRate r hs).trans ((hExp (r - 1) (by linarith only [hr])).trans_eq ?_)
    dsimp only [B]
    rw [mul_assoc (R * u R), ← Real.exp_add]
    congr 2
    ring
  refine ⟨W, hW, fun n => ⟨ExteriorBound.of_exponential hB hk hUExp n,
    ExteriorBound.of_exponential hB hk hU'Exp n⟩, ⟨C, hC.le, ?_⟩, ⟨C, hC.le, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop T] with r hr
    obtain ⟨h₁, h₂, _⟩ := hCoulomb r hr
    rw [abs_of_nonneg h₁, pow_one]
    exact (le_div_iff₀ (hT.trans_le hr)).mp h₂
  · filter_upwards [eventually_ge_atTop T] with r hr
    have hr₀ := hT.trans_le hr
    have hRateW := ((H (r + 1)).wRate r ⟨hr₀, by linarith⟩).deriv
    have hq₀ : 0 ≤ q r := (H r).potential_flux_nonneg ⟨hr₀.le, le_rfl⟩
    rw [hRateW, abs_of_nonneg (div_nonneg hq₀ (sq_nonneg r)),
      div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
    exact (hCoulomb r hr).2.2

end
end C19SchrodingerPoisson
