/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeasurableLevel
public import LeanPool.LiYau.Form.Glue
public import LeanPool.LiYau.Form.Active

/-! # An energy comparison for a positive perturbation of a smooth test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}
  {a b : F} {f g w B : X → ℝ} {x : X}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure] {d : h.EnergyDominant}

/-- A test below an admissible function cannot have energy density strictly
above one by more than the weak generator error throughout the positive cap. -/
theorem no_energy_cap (p : h.Admissible d f)
    (e : ⇑(D.j a) =ᵐ[μ] g) (c : Continuous B)
    (l : ∀ b, D.energy a b = ∫ y, B y * D.j b y ∂μ)
    (u : D.LocalDomain univ w) (t : Continuous w) (k : HasCompactSupport w)
    (n : ∀ y, 0 ≤ w y) (i : 0 < w x)
    (q : ∀ y, 0 < w y → g y + w y = f y)
    (r : ∀ᵐ y ∂μ, 0 < w y → 1 + w y ≤ h.localGamma d g y + 2 * (B y * w y)) :
    False := by
  obtain ⟨b,j⟩ := h.compact_support_lift u t k (subset_univ _)
  have m : ⇑(D.j (a+b)) =ᵐ[μ] g+w := by
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (e.add j)
  have W := t.integrable_of_hasCompactSupport (μ:=μ) k
  have P := t.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ:=μ) k n (x:=x) i.ne'
  have I : Integrable (fun y => B y * w y) μ :=
    (c.mul t).integrable_of_hasCompactSupport k.mul_left
  have H : ∀ᵐ y ∂μ, h.formGamma d (a+b) y + w y ≤ h.formGamma d a y + 2 * (B y * w y) := by
    have M : D.LocalDomain univ (g+w) := LocalDomain.of_global m
    filter_upwards [h.localGamma_global d m,h.localGamma_global d e,
      h.localGamma_values d M (LocalDomain.of_global e),h.localGamma_values d M p.2.1,
      p.2.2,r] with y A C L N F R
    rw [← A,← C]
    rcases (n y).eq_or_lt with o|o
    · rw [L (by simp [← o]),← o]
      simp
    rw [N (q y o)]
    exact (add_le_add_left F _).trans (R o)
  have z := integral_mono_ae ((h.formGamma_integrable d _).add W)
    ((h.formGamma_integrable d _).add (I.const_mul 2)) H
  have J : D.energy a b = ∫ y, B y * w y ∂μ := by
    rw [l]
    exact integral_congr_ae (j.mono fun _ hy => congrArg (B _ * ·) hy)
  simp only [Pi.add_apply,integral_add (h.formGamma_integrable d _) W,
    integral_add (h.formGamma_integrable d _) (I.const_mul 2),
    integral_const_mul,h.formGamma_mass,← J,map_add,add_apply] at z
  linarith [h.symm a b,h.nonneg b]

end
end LiYau.FormData.IsDirichlet
