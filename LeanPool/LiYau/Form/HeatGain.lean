/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatBounds
public import LeanPool.LiYau.EssentialVersion

/-! # Integrating the heat equation improves the local growth exponent -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.LinkKernel

private lemma half_gain {u : ℝ → ℝ} {t T B : ℝ} {n : ℕ} (ht : 0 < t)
    (htT : t ≤ T) (hB : 0 ≤ B) (hi : IntervalIntegrable u volume t T)
    (hb : ∀ s ∈ Ioc t T, |u s| ≤ B / (Real.sqrt s) ^ (n + 1)) :
    |(∫ s in (0:ℝ)..T, u s) - ∫ s in (0:ℝ)..t, u s| ≤ B * (2 * Real.sqrt T) / (Real.sqrt t)^n := by
  have hT := ht.trans_le htT
  by_cases hu : IntervalIntegrable u volume 0 t
  · rw [← intervalIntegral.integral_add_adjacent_intervals hu hi,add_sub_cancel_left]
    obtain ⟨hI,hJ⟩ := GradientKernel.integral_sqrt_bound (Λ := 0) (A := 1) one_pos hT
    simp only [Real.sqrt_zero,zero_add,Real.sqrt_one,zero_mul,one_mul] at hI hJ
    let C := B / (Real.sqrt t)^n
    have hc : 0 ≤ C := by unfold C; positivity
    let v := fun s => C * (1 / Real.sqrt s)
    have hv : IntervalIntegrable v volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hI.const_mul C)
    have hv' : IntervalIntegrable v volume t T := hv.mono_set (by
      rw [uIcc_of_le htT,uIcc_of_le hT.le]; exact Icc_subset_Icc ht.le le_rfl)
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le htT ?_ hv').trans ?_
    · filter_upwards with s hs
      rw [Real.norm_eq_abs]
      refine (hb s hs).trans ?_
      unfold v C
      rw [pow_succ,← div_div,mul_one_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hB (by positivity)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hs.1.le) _)) (Real.sqrt_nonneg _)
    · refine (intervalIntegral.integral_mono_interval ht.le htT le_rfl
        (ae_of_all _ fun s => show 0 ≤ v s by unfold v; positivity) hv).trans_eq ?_
      rw [intervalIntegral.integral_of_le hT.le]
      unfold v C
      rw [integral_const_mul,hJ]
      ring
  have h' : ¬ IntervalIntegrable u volume 0 T := fun h => hu (h.trans hi.symm)
  rw [intervalIntegral.integral_undef h',intervalIntegral.integral_undef hu,sub_zero,abs_zero]
  positivity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  {G : LinkKernel X} {o : X} {r : ℝ} {n : ℕ} {f g : X → ℝ}

omit [SecondCountableTopology X] [GeodesicSpace X] in
lemma Growth.lower (h : G.Growth o r g (n + 1)) (hf : G.SquareData f) (hg : G.SquareData g)
    (hl : G.LDom f g) : G.Growth o r f n := by
  obtain ⟨T,B,hT,hB,hb⟩ := h
  obtain ⟨M,hM,hm⟩ := hf.bound hT o r
  refine ⟨T,M*(Real.sqrt T)^n+B*(2*Real.sqrt T),hT,by positivity,?_⟩
  intro t ht
  have ht0 := ht.1
  let L := (M*(Real.sqrt T)^n+B*(2*Real.sqrt T))/(Real.sqrt t)^n
  have ha : ∀ᵐ x ∂G.μ.restrict (ball o r), |G.avg f t x| ≤ L := by
    filter_upwards [ae_restrict_of_ae (G.ftc f g hl T hT),ae_restrict_of_ae (G.ftc f g hl t ht0),
      ae_restrict_mem measurableSet_ball] with x hx hx' hxr
    have hi : IntervalIntegrable (fun s => G.avg g s x) volume t T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.2]
      exact hg.cont.comp (f := fun s : ℝ => (s,x)) (continuous_id.prodMk (continuous_const
        (y := x))).continuousOn
        (fun s hs => ⟨ht0.trans_le hs.1,mem_univ _⟩)
    have he := half_gain ht0 ht.2 hB hi (n := n) (fun s hs => hb s ⟨ht0.trans hs.1,hs.2⟩ x hxr)
    change f x = G.avg f T x - ∫ s in (0:ℝ)..T, G.avg g s x at hx
    change f x = G.avg f t x - ∫ s in (0:ℝ)..t, G.avg g s x at hx'
    have hmt : M ≤ M*(Real.sqrt T)^n/(Real.sqrt t)^n :=
      (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ht.2) _) hM)
    have hh := hm x hxr
    unfold L
    rw [add_div,abs_le]
    rw [abs_le] at he hh
    constructor <;> linarith
  have := G.isOpenPosMeasure
  have hu := (hf.space ht0).abs.continuousOn (s := ball o r)
  have heq := Measure.eqOn_of_ae_eq (ha.mono fun _ h => min_eq_left h) (hu.inf continuousOn_const)
    hu (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  exact fun x hx => min_eq_left_iff.mp (heq hx)

end LiYau.LinkKernel
