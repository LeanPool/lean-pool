/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassMatch
public import LeanPool.LiYau.Form.RightSums
public import LeanPool.LiYau.Form.LocalIdentity

/-! # Convergence of the weighted Riemann sums in local energy -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (hd₀ : D.IsDirichlet) (d₀ : hd₀.EnergyDominant)

theorem Matches.energy_limit {V : Set X} {A : ℕ → F} {v : ℕ → X → ℝ} (ho : IsOpen V)
    (h : ∀ n, D.Matches V (A n) (v n)) (ht : Tendsto A atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in V, ENNReal.ofReal (hd₀.localGamma d₀ (v n) x) ∂μ) atTop (𝓝 0) := by
  have H := ENNReal.tendsto_ofReal (ht.norm.pow 2)
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) ?_
  intro n
  have q := hd₀.localGamma_local d₀ (f := ⇑(D.j (A n))) (g := v n) (c := 0) ho
    (by simpa using (ae_restrict_iff' ho.measurableSet).mp (h n))
  have e := lintegral_congr_ae (q.fun_comp ENNReal.ofReal)
  simp only [Function.comp_def] at e
  dsimp only
  rw [← e]
  refine (lintegral_mono' (Measure.restrict_le_self (μ := μ) (s := V)) le_rfl).trans ?_
  obtain ⟨i,r⟩ := hd₀.localGamma_energy d₀ (u := A n) EventuallyEq.rfl
  rw [← ofReal_integral_eq_lintegral_ofReal i
    (ae_of_all _ (hd₀.localGamma_nonneg d₀ _)),← r,hd₀.graph]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

theorem weighted_sums {I : Set ℝ} {B : Set X} {u ut : ℝ → X → ℝ} {g : ℝ → F}
    (hi : IsOpen I) (ho : IsOpen B) (hc : ContDiffOn ℝ ∞ g I)
    (hu : ∀ t ∈ I, D.Matches B (g t) (u t)) (hd : ∀ t ∈ I, D.Matches B (deriv g t) (ut t))
    (θ s h : ℝ) (hh : 0 < h) (hs : Icc (s - h) s ⊆ I) :
    Tendsto (fun n : ℕ => ∫⁻ y in B, ENNReal.ofReal (hd₀.localGamma d₀ (fun y => u s y -
      Real.exp (-(θ * h)) * u (s - h) y - ∑ i ∈ Finset.range n, h / n *
        Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
          (ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y)) y) ∂μ)
      atTop (𝓝 0) := by
  let w := fun r => Real.exp (-(θ*r))
  let d := fun r => w r • (deriv g (s-r) + θ • g (s-r))
  let f := fun r => -(w r • g (s-r))
  have hm : MapsTo (fun r => s-r) (Icc 0 h) I :=
    fun r hr => hs ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have H : ∀ r ∈ Icc 0 h, HasDerivAt f (d r) r := by
    intro r hr
    have hg := ((hc.differentiableOn (by simp)).differentiableAt
      (hi.mem_nhds (hm hr))).hasDerivAt
    have hw : HasDerivAt w (w r * (-θ)) r := by
      simpa only [w,mul_one,Pi.neg_apply] using (((hasDerivAt_id' r).const_mul θ).neg.exp)
    refine (hw.fun_smul (hg.comp_const_sub s r)).neg.congr_deriv ?_
    unfold d
    rw [mul_smul,neg_smul,smul_neg,smul_neg,smul_add]
    abel
  have D : ContinuousOn d (Icc 0 h) := by
    have cd := (hc.deriv_of_isOpen hi (m := ∞) (by simp)).continuousOn
    have c : ContinuousOn (fun r => s-r) (Icc 0 h) := by fun_prop
    have cw : Continuous w := by unfold w; fun_prop
    intro r hr
    exact (cw.continuousWithinAt).smul (((cd.comp c hm) r hr).add
      ((continuousWithinAt_const (b := θ)).smul ((hc.continuousOn.comp c hm) r hr)))
  refine Matches.energy_limit hd₀ d₀ ho ?_ (right_sums hh H D)
  intro n
  have he : f h - f 0 = g s - w h • g (s-h) := by simp [f,w]; abel
  rw [he]
  refine ((hu s (hs ⟨by linarith,le_rfl⟩)).sub
    ((hu (s-h) (hs ⟨le_rfl,by linarith⟩)).smul (w h))).sub ?_
  apply Matches.sum
  intro i hi'
  let r := ((i:ℝ)+1)*h/n
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt (Finset.mem_range.mp hi'))
  have hr : r ∈ Icc 0 h := by
    refine ⟨by unfold r; positivity,(div_le_iff₀ hn).mpr ?_⟩
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hi') hh.le
  have H' := (((hd _ (hm hr)).add ((hu _ (hm hr)).smul θ)).smul (h/n*w r))
  rw [mul_smul] at H'
  exact H'

end
end LiYau.FormData
