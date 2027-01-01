/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Lemma `temporal` (paper, Section 5.2, `sec:temporal`)

A lower bound for the logarithmic time derivative of a positive solution `u` on a closed
cylinder `Qbar_R(t₀,x₀) = [t₀-R², t₀] × Bbar(x₀,R)`, from the same-point Harnack inequality (H)
applied to `u` and to the solutions `w = ∂ₜu + m u`:
`∂ₜ log u ≥ -θ₀/(R-r)²` on `Qbar_r(t₀,x₀)`, `θ₀ = λb²(1-τ)⁻²(1-λ/τ²)⁻¹`,
`λ = 1 - 1/C_H`, `τ = (1+√λ)/2`.

The argument is abstract: `u` and `∂ₜu` are continuous on the cylinder, and (H) is assumed
for `u` and, whenever they are nonnegative on the subcylinder, for `∂ₜu + m u` (these are
regular solutions, paper Definition `regular-solution`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace LiYau



variable {X : Type*} [MetricSpace X]

/-- The closed cylinder `Qbar_R(t,x) = [t-R², t] × Bbar(x,R)`. -/
def cyl (t : ℝ) (x : X) (R : ℝ) : Set (ℝ × X) := Icc (t - R ^ 2) t ×ˢ closedBall x R

lemma cyl_mono {t : ℝ} {x : X} {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) : cyl t x r ⊆ cyl t x R := by
  rintro ⟨s, z⟩ ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, h2⟩, closedBall_subset_closedBall h h3⟩
  have : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr h 2
  linarith

lemma mem_cyl_self {t : ℝ} {x : X} {r : ℝ} (hr : 0 ≤ r) : (t, x) ∈ cyl t x r :=
  ⟨⟨by nlinarith, le_rfl⟩, mem_closedBall_self hr⟩

/-- `θ₀(b, C_H) = λb²(1-τ)⁻²(1-λ/τ²)⁻¹`, `λ = 1 - 1/C_H`, `τ = (1+√λ)/2`. -/
noncomputable def theta0 (b CH : ℝ) : ℝ :=
  (1 - 1 / CH) * b ^ 2 / (1 - (1 + Real.sqrt (1 - 1 / CH)) / 2) ^ 2 /
    (1 - (1 - 1 / CH) / ((1 + Real.sqrt (1 - 1 / CH)) / 2) ^ 2)

/-- The comparison step in time: if `U' = -Uₜ` and `Uₜ + mU ≤ K` on `[0,h]`, then
`U(0) - e^{-mh} U(h) ≤ K (1 - e^{-mh})/m`. -/
lemma time_comparison {U Ut : ℝ → ℝ} {m h K : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hU : ∀ σ ∈ Icc 0 h, HasDerivAt U (-(Ut σ)) σ)
    (hW : ∀ σ ∈ Icc 0 h, Ut σ + m * U σ ≤ K) :
    U 0 - Real.exp (-(m * h)) * U h ≤ K * (1 - Real.exp (-(m * h))) / m := by
  set φ : ℝ → ℝ := fun σ => -(Real.exp (-(m * σ)) * U σ) + K * Real.exp (-(m * σ)) / m with hφ
  have hE : ∀ σ, HasDerivAt (fun σ => Real.exp (-(m * σ))) (Real.exp (-(m * σ)) * (-(m * 1))) σ :=
    fun σ => ((hasDerivAt_id' σ).const_mul m).neg.exp
  have hφd : ∀ σ ∈ Icc 0 h, HasDerivAt φ
      (-(Real.exp (-(m * σ)) * (-(m * 1)) * U σ + Real.exp (-(m * σ)) * (-(Ut σ))) +
        K * (Real.exp (-(m * σ)) * (-(m * 1))) / m) σ := fun σ hσ =>
    (((hE σ).mul (hU σ hσ)).neg).add (((hE σ).const_mul K).div_const m)
  have hanti : AntitoneOn φ (Icc 0 h) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) ?_ ?_ ?_
    · exact fun σ hσ => (hφd σ hσ).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun σ hσ => (hφd σ (Ioo_subset_Icc_self hσ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro σ hσ
      rw [(hφd σ (Ioo_subset_Icc_self hσ)).deriv]
      have he := Real.exp_pos (-(m * σ))
      have hw := hW σ (Ioo_subset_Icc_self hσ)
      have e : -(Real.exp (-(m * σ)) * (-(m * 1)) * U σ + Real.exp (-(m * σ)) * (-(Ut σ))) +
          K * (Real.exp (-(m * σ)) * (-(m * 1))) / m =
          Real.exp (-(m * σ)) * (Ut σ + m * U σ - K) := by
        field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
  have hhh : h ∈ Icc 0 h := ⟨hh, le_rfl⟩
  have := hanti h0 hhh hh
  simp only [hφ, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at this
  have e2 : K * (1 - Real.exp (-(m * h))) / m = K / m - K * Real.exp (-(m * h)) / m := by ring
  rw [e2]
  linarith

/-- The elementary inequality `m/(1 - e^{-mh}) ≤ m + 1/h`, in the form
`m ≤ (1 - e^{-mh})(m + 1/h)`. -/
lemma exp_aux {m h : ℝ} (_hm : 0 < m) (hh : 0 < h) :
    m ≤ (1 - Real.exp (-(m * h))) * (m + 1 / h) := by
  have h1 := Real.add_one_le_exp (m * h)
  have h2 : Real.exp (-(m * h)) * Real.exp (m * h) = 1 := by
    rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-(m * h))
  have h3 : Real.exp (-(m * h)) * (m * h + 1) ≤ 1 := by nlinarith
  have e : (1 - Real.exp (-(m * h))) * (m + 1 / h) =
      m + (1 - Real.exp (-(m * h)) * (m * h + 1)) / h := by field_simp; ring
  rw [e]
  have : 0 ≤ (1 - Real.exp (-(m * h)) * (m * h + 1)) / h := div_nonneg (by linarith) hh.le
  linarith

private theorem logarithmicDerivativeBound {m h C u v derivative factor : ℝ}
    (hm : 0 < m) (hC : 0 < C) (hC₁ : 1 ≤ C) (hu : 0 < u)
    (hFactor : 0 ≤ factor) (hFactor₁ : factor < 1)
    (comparison : u - factor * v ≤ C * (derivative + m * u) * (1 - factor) / m)
    (previous : v ≤ C * u)
    (estimate : m ≤ (1 - factor) * (m + 1 / h)) :
    -(derivative / u) ≤ (1 - 1 / C) * (m + 1 / h) := by
  have weighted := mul_le_mul_of_nonneg_left previous hFactor
  have scaled := mul_le_mul_of_nonneg_right weighted hm.le
  have rearranged := (le_div_iff₀ hm).mp comparison
  have bound : -(C * derivative) * (1 - factor) ≤ (C - 1) * m * u :=
    by nlinarith only [scaled, rearranged]
  have cost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left estimate (sub_nonneg.mpr hC₁)) hu.le
  have cancelled : -(C * derivative) ≤ (C - 1) * (m + 1 / h) * u := by
    have scaledBound : -(C * derivative) * (1 - factor) ≤
        (C - 1) * (m + 1 / h) * u * (1 - factor) := by
      calc
        -(C * derivative) * (1 - factor) ≤ (C - 1) * m * u := bound
        _ ≤ (C - 1) * ((1 - factor) * (m + 1 / h)) * u := cost
        _ = (C - 1) * (m + 1 / h) * u * (1 - factor) := by ring
    exact (mul_le_mul_iff_left₀ (sub_pos.mpr hFactor₁)).mp scaledBound
  rw [neg_div', div_le_iff₀ hu]
  have coefficient : (1 - 1 / C) * (m + 1 / h) * u =
      (C - 1) * (m + 1 / h) * u / C := by
    field_simp
  rw [coefficient, le_div_iff₀ hC]
  simpa only [neg_mul, mul_comm derivative C] using cancelled

private theorem temporalRecursion {b CH R t0 l : ℝ} {x0 : X}
    {u ut : ℝ → X → ℝ} {F : ℝ → ℝ}
    (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hl : l = 1 - 1 / CH) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z))
    (hFle : ∀ a, 0 ≤ a → a ≤ R → ∀ q ∈ cyl t0 x0 a, max (-(ut q.1 q.2 / u q.1 q.2)) 0 ≤ F a)
    (hFlub : ∀ a, 0 ≤ a → ∀ B, (∀ q ∈ cyl t0 x0 a, max (-(ut q.1 q.2 / u q.1 q.2)) 0 ≤ B) →
      F a ≤ B)
    (hF0 : ∀ a, 0 ≤ a → a ≤ R → 0 ≤ F a) :
    ∀ r a, 0 < r → r < a → a ≤ R → F r ≤ l * (F a + b ^ 2 / (a - r) ^ 2) := by
  have hCH0 : 0 < CH := zero_lt_one.trans_le hCH
  intro r a hr hra haR
  have ha0 : 0 < a := by linarith
  refine hFlub r hr.le _ fun q hq => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, z⟩ := q
  obtain ⟨⟨hs1, hs2⟩, hz⟩ := hq
  rw [mem_closedBall] at hz
  set m := F a + ε with hm
  have hm0 : 0 < m := by have := hF0 a ha0.le haR; linarith
  set ρ := (a - r) / b with hρ
  have hb0 : 0 < b := by linarith
  have hρ0 : 0 < ρ := div_pos (by linarith) hb0
  set h := ρ ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hbρ : b * ρ = a - r := by rw [hρ]; field_simp
  -- subcylinders
  have hsub : ∀ σ, 0 < σ → σ ≤ h → cyl s z (b * Real.sqrt σ) ⊆ cyl t0 x0 a := by
    intro σ hσ hσh
    have hsq : Real.sqrt σ ≤ ρ := by
      rw [hh] at hσh; exact Real.sqrt_le_iff.mpr ⟨hρ0.le, hσh⟩ |>.trans le_rfl
    have hbs : b * Real.sqrt σ ≤ a - r := by rw [← hbρ]; exact mul_le_mul_of_nonneg_left hsq hb0.le
    have hbs0 : 0 ≤ b * Real.sqrt σ := by positivity
    rintro ⟨s', y⟩ ⟨⟨h1, h2⟩, h3⟩
    rw [mem_closedBall] at h3
    refine ⟨⟨?_, by linarith⟩, ?_⟩
    · have : (b * Real.sqrt σ) ^ 2 ≤ (a - r) ^ 2 := pow_le_pow_left₀ hbs0 hbs 2
      nlinarith
    · rw [mem_closedBall]; linarith [dist_triangle y z x0]
  have hsubR : ∀ σ, 0 < σ → σ ≤ h → cyl s z (b * Real.sqrt σ) ⊆ cyl t0 x0 R := fun σ h1 h2 =>
    (hsub σ h1 h2).trans (cyl_mono ha0.le haR)
  -- `w = uₜ + m u > 0` on `Qbar_a`
  have hwpos : ∀ q ∈ cyl t0 x0 a, 0 ≤ ut q.1 q.2 + m * u q.1 q.2 := by
    intro q hq
    have hu := hpos q (cyl_mono ha0.le haR hq)
    have hgq : -(ut q.1 q.2 / u q.1 q.2) ≤ F a := (le_max_left _ _).trans (hFle a ha0.le haR q hq)
    have h' : -(ut q.1 q.2) / u q.1 q.2 ≤ F a := by rw [neg_div]; exact hgq
    have := (div_le_iff₀ hu).mp h'
    nlinarith
  -- membership of the time slices
  have hmemK : ∀ σ ∈ Icc 0 h, ((s - σ, z) : ℝ × X) ∈ cyl t0 x0 R := by
    intro σ hσ
    refine cyl_mono ha0.le haR ⟨⟨?_, by linarith [hσ.1]⟩, mem_closedBall.mpr (by linarith)⟩
    have : h = (a - r) ^ 2 / b ^ 2 := by rw [hh, hρ, div_pow]
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have : h ≤ (a - r) ^ 2 := by
      rw [this]; exact div_le_self (sq_nonneg _) hb2
    nlinarith [hσ.2]
  have hU : ∀ σ ∈ Icc 0 h, HasDerivAt (fun σ => u (s - σ) z) (-(ut (s - σ) z)) σ := by
    intro σ hσ
    have h1 := hder (s - σ, z) (hmemK σ hσ)
    have h2 := h1.comp σ ((hasDerivAt_id' σ).const_sub s)
    exact h2.congr_deriv (by ring)
  have hW : ∀ σ ∈ Icc 0 h, ut (s - σ) z + m * u (s - σ) z ≤ CH * (ut s z + m * u s z) := by
    intro σ hσ
    rcases hσ.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [sub_zero]
      have := hwpos (s, z) (by
        refine ⟨⟨by nlinarith, hs2⟩, mem_closedBall.mpr (by linarith)⟩)
      nlinarith
    · exact hHw m s z σ h0 (hsubR σ h0 hσ.2) (fun q hq => hwpos q (hsub σ h0 hσ.2 hq))
  have hcmp := time_comparison hm0 hh0.le hU hW
  simp only [sub_zero] at hcmp
  have hHu' : u (s - h) z ≤ CH * u s z := by
    have := hHu s z h hh0 (hsubR h hh0 le_rfl); exact this
  have hu0 : 0 < u s z := hpos (s, z) (cyl_mono hr.le (by linarith) ⟨⟨hs1, hs2⟩,
    mem_closedBall.mpr hz⟩)
  set E := Real.exp (-(m * h)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := by
    rw [hE]; exact (Real.exp_lt_exp.mpr (by nlinarith)).trans_eq Real.exp_zero
  have hex := exp_aux hm0 hh0
  rw [← hE] at hex
  have hx : -(ut s z / u s z) ≤ l * (m + 1 / h) := by
    rw [hl]
    exact logarithmicDerivativeBound hm0 hCH0 hCH hu0 hE0.le hE1 hcmp hHu' hex
  have h1h : 1 / h = b ^ 2 / (a - r) ^ 2 := by
    rw [hh, hρ, div_pow, one_div_div]
  have hRHS : 0 ≤ l * (m + 1 / h) := mul_nonneg hl0 (by positivity)
  change max (-(ut s z / u s z)) 0 ≤ l * (F a + b ^ 2 / (a - r) ^ 2) + ε
  refine max_le (hx.trans ?_) ?_
  · rw [hm, ← h1h]
    have error_bound : l * ε ≤ ε := mul_le_of_le_one_left hε.le hl1.le
    nlinarith only [error_bound]
  · have := hF0 a ha0.le haR
    have : 0 ≤ b ^ 2 / (a - r) ^ 2 := by positivity
    nlinarith

/-- **Lemma `temporal`.** Let `b ≥ 1`, `C_H ≥ 1`, and let `u > 0` be a function on the
cylinder `Qbar_R(t₀,x₀)` with time derivative `uₜ`, both continuous on the cylinder. Assume (H)
for `u` and, when nonnegative on the subcylinder, for `uₜ + m u`, on every subcylinder
`Qbar_{b√h}(s,z) ⊆ Qbar_R(t₀,x₀)`. Then `∂ₜ log u ≥ -θ₀/(R-r)²` on `Qbar_r(t₀,x₀)`, `0 < r < R`. -/
theorem temporal_on_cylinder {b CH R t0 : ℝ} {x0 : X} (hb : 1 ≤ b) (hCH : 1 ≤ CH)
    (hR : 0 < R) (compact : IsCompact (cyl t0 x0 R))
    {u ut : ℝ → X → ℝ}
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hcu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (cyl t0 x0 R))
    (hcut : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) (cyl t0 x0 R))
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z))
    {r : ℝ} (hr : 0 < r) (hrR : r < R) {q : ℝ × X} (hq : q ∈ cyl t0 x0 r) :
    -(theta0 b CH / (R - r) ^ 2) ≤ ut q.1 q.2 / u q.1 q.2 := by
  set K := cyl t0 x0 R with hKdef
  set g : ℝ × X → ℝ := fun q => max (-(ut q.1 q.2 / u q.1 q.2)) 0 with hg
  have hdiv : ContinuousOn (fun q : ℝ × X => -(ut q.1 q.2 / u q.1 q.2)) K :=
    (hcut.div hcu (fun q hq => (hpos q hq).ne')).neg
  have hgc : ContinuousOn g K := continuous_max.comp_continuousOn (hdiv.prodMk continuousOn_const)
  set F : ℝ → ℝ := fun a => sSup (g '' cyl t0 x0 a) with hF
  have hbdd : ∀ a, 0 ≤ a → a ≤ R → BddAbove (g '' cyl t0 x0 a) := fun a ha haR =>
    (compact.bddAbove_image hgc).mono (image_mono (cyl_mono ha haR))
  have hFle : ∀ a, 0 ≤ a → a ≤ R → ∀ q ∈ cyl t0 x0 a, g q ≤ F a := fun a ha haR q hq =>
    le_csSup (hbdd a ha haR) (mem_image_of_mem g hq)
  have hFlub : ∀ a, 0 ≤ a → ∀ B, (∀ q ∈ cyl t0 x0 a, g q ≤ B) → F a ≤ B := by
    intro a ha B hB
    refine csSup_le (Set.Nonempty.image g ⟨(t0, x0), mem_cyl_self ha⟩) ?_
    rintro _ ⟨q, hq, rfl⟩; exact hB q hq
  have hF0 : ∀ a, 0 ≤ a → a ≤ R → 0 ≤ F a := fun a ha haR =>
    (le_max_right _ _).trans (hFle a ha haR _ (mem_cyl_self ha))
  have hFR : ∀ a, 0 ≤ a → a ≤ R → F a ≤ F R := fun a ha haR =>
    hFlub a ha _ (fun q hq => hFle R hR.le le_rfl q (cyl_mono ha haR hq))
  set l := 1 - 1 / CH with hl
  have hCH0 : 0 < CH := by linarith
  have hl0 : 0 ≤ l := by
    have : 1 / CH ≤ 1 := (div_le_one hCH0).mpr hCH; linarith
  have hl1 : l < 1 := by have : 0 < 1 / CH := by positivity
                         linarith
  have hrec := temporalRecursion hb hCH hl hl0 hl1 hpos hder hHu hHw hFle hFlub hF0
  -- Step 2: iteration
  set τ := (1 + Real.sqrt l) / 2 with hτ
  have hsl0 := Real.sqrt_nonneg l
  have hsl1 : Real.sqrt l < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hl0 hl1
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  have hτl : l < τ ^ 2 := by
    have : Real.sqrt l < τ := by rw [hτ]; linarith
    have h2 : Real.sqrt l ^ 2 < τ ^ 2 := pow_lt_pow_left₀ this hsl0 two_ne_zero
    rwa [Real.sq_sqrt hl0] at h2
  set c := l * b ^ 2 / (1 - τ) ^ 2 with hc
  set S := (fun r => (R - r) ^ 2 * F r) '' Ioo 0 R with hS
  have hSne : S.Nonempty := (nonempty_Ioo.mpr hR).image _
  have hSbdd : BddAbove S := by
    refine ⟨R ^ 2 * F R, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h1 : (R - r) ^ 2 ≤ R ^ 2 := by nlinarith [hr.1, hr.2]
    exact mul_le_mul h1 (hFR r hr.1.le hr.2.le) (hF0 r hr.1.le hr.2.le) (sq_nonneg _)
  set N := sSup S with hN
  have hstep : ∀ r ∈ Ioo 0 R, (R - r) ^ 2 * F r ≤ l / τ ^ 2 * N + c := by
    intro r hr
    set a := R - τ * (R - r) with ha
    have hRr : 0 < R - r := by linarith [hr.2]
    have hra : r < a := by rw [ha]; nlinarith [hr.2]
    have haR : a < R := by rw [ha]; nlinarith
    have hrec' := hrec r a hr.1 hra haR.le
    have haS : (R - a) ^ 2 * F a ≤ N := le_csSup hSbdd ⟨a, ⟨by linarith [hr.1], haR⟩, rfl⟩
    have e1 : R - a = τ * (R - r) := by rw [ha]; ring
    have e2 : a - r = (1 - τ) * (R - r) := by rw [ha]; ring
    have h1τ : 0 < 1 - τ := by linarith
    calc (R - r) ^ 2 * F r ≤ (R - r) ^ 2 * (l * (F a + b ^ 2 / (a - r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hrec' (sq_nonneg _)
      _ = l / τ ^ 2 * ((R - a) ^ 2 * F a) + c := by
          rw [e1, e2, hc]; field_simp
      _ ≤ l / τ ^ 2 * N + c := by
          have : 0 ≤ l / τ ^ 2 := by positivity
          nlinarith
  have hNle : N ≤ l / τ ^ 2 * N + c := csSup_le hSne (by rintro _ ⟨r, hr, rfl⟩; exact hstep r hr)
  have hq1 : 0 < 1 - l / τ ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hτl
  have hNθ : N ≤ theta0 b CH := by
    have : N * (1 - l / τ ^ 2) ≤ c := by nlinarith
    have h' : N ≤ c / (1 - l / τ ^ 2) := by rw [le_div_iff₀ hq1]; exact this
    calc N ≤ c / (1 - l / τ ^ 2) := h'
      _ = theta0 b CH := rfl
  -- conclusion
  have hRr : 0 < R - r := by linarith
  have hgq : g q ≤ F r := hFle r hr.le hrR.le q hq
  have hFr : (R - r) ^ 2 * F r ≤ theta0 b CH :=
    (le_csSup hSbdd ⟨r, ⟨hr, hrR⟩, rfl⟩).trans hNθ
  have h1 : -(ut q.1 q.2 / u q.1 q.2) ≤ theta0 b CH / (R - r) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_max_left _ _).trans hgq
    nlinarith [sq_nonneg (R - r)]
  linarith

variable [ProperSpace X]

/-- **Lemma `temporal`.** Let `b ≥ 1`, `C_H ≥ 1`, and let `u > 0` be a function on the
cylinder `Qbar_R(t₀,x₀)` with time derivative `uₜ`, both continuous on the cylinder. Assume (H)
for `u` and, when nonnegative on the subcylinder, for `uₜ + m u`, on every subcylinder
`Qbar_{b√h}(s,z) ⊆ Qbar_R(t₀,x₀)`. Then `∂ₜ log u ≥ -θ₀/(R-r)²` on `Qbar_r(t₀,x₀)`, `0 < r < R`. -/
theorem temporal {b CH R t0 : ℝ} {x0 : X} (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hR : 0 < R)
    {u ut : ℝ → X → ℝ}
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hcu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (cyl t0 x0 R))
    (hcut : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) (cyl t0 x0 R))
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z))
    {r : ℝ} (hr : 0 < r) (hrR : r < R) {q : ℝ × X} (hq : q ∈ cyl t0 x0 r) :
    -(theta0 b CH / (R - r) ^ 2) ≤ ut q.1 q.2 / u q.1 q.2 :=
  temporal_on_cylinder hb hCH hR (isCompact_Icc.prod (isCompact_closedBall x0 R))
    hpos hcu hcut hder hHu hHw hr hrR hq

end LiYau
