/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MassWindow
public import LeanPool.LiYau.Form.VKernel
public import LeanPool.LiYau.Conservative

/-! # Conservativity from exponential volume growth for an intrinsic form -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}
variable {α C : ℝ} {w : F} {o : X}

namespace Kernel

include m K in
theorem sturm_ball (grow : ∀ r > 0, μ (ball o r) ≤ ENNReal.ofReal (C * exp (α * r)))
    (ht : 0 < T) (S : ℝ) :
    ∀ᵐ x ∂μ.restrict (ball o S), ∫ y, p T x y ∂μ = 1 := by
  let E := ball o S
  have a : MeasurableSet E := measurableSet_ball
  have b := h.intrinsic_ball_finite d m o S
  let v := indicatorConstLp 2 a b.ne (1:ℝ)
  have e : ⇑v =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have i : inner ℝ v v = (μ E).toReal := by
    rw [real_inner_self_eq_norm_sq,← (sq_L2 v e).2,← show (∫ x, E.indicator (1:X → ℝ) x ∂μ) =
      (μ E).toReal from integral_indicator_one a]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E <;> simp [hx]
  have t := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) ((h.heat_continuous v).tendsto 0)
  rw [h.heat_zero,i] at t
  have l : (μ E).toReal ≤ ∫ x in E, ∫ y, p T x y ∂μ ∂μ := by
    apply le_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht)] with s hs hst
    exact K.mass_pair_lower h d m grow e hs hst
  have j := integrableOn_const b.ne (C := (1:ℝ))
  have g := K.mass_integrable_ball h d m ht o S
  have q : ∀ᵐ x ∂μ.restrict E, 0 ≤ 1 - ∫ y, p T x y ∂μ :=
    Eventually.of_forall fun x => sub_nonneg.mpr (K.mass_le_one ht x)
  have z : (fun x => 1 - ∫ y, p T x y ∂μ) =ᵐ[μ.restrict E] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae q (j.sub g)).mp
    apply le_antisymm _ (integral_nonneg_of_ae q)
    rw [integral_sub j g,setIntegral_const,smul_eq_mul,mul_one]
    exact sub_nonpos.mpr l
  filter_upwards [z] with x hx
  exact (sub_eq_zero.mp hx).symm

include m K in
theorem sturm (grow : ∀ x : X, ∃ a C : ℝ, ∀ R > 0, μ (ball x R) ≤ ENNReal.ofReal (C * exp (a * R)))
    (t : ℝ) (ht : 0 < t) : ∀ᵐ x ∂μ, ∫ y, p t x y ∂μ = 1 := by
  rcases isEmpty_or_nonempty X with empty | inhabited
  · exact Eventually.of_forall isEmptyElim
  obtain ⟨o⟩ := inhabited
  obtain ⟨α,C,g⟩ := grow o
  have a := ae_all_iff.mpr fun n : ℕ =>
    (ae_restrict_iff' measurableSet_ball).mp (K.sturm_ball h d m g ht n)
  filter_upwards [a] with x hx
  obtain ⟨n,k⟩ := exists_nat_gt (dist x o)
  exact hx n (mem_ball.mpr k)

/-- The intrinsic reverse-gradient kernel with the cutoff calculus. -/
def intrinsicC (K : h.Kernel p) (d : h.EnergyDominant) (m : h.Intrinsic d)
    (B : RowBound p) : CKernel X where
  toRevKernel := K.intrinsicRev h d m B
  sturm := (K.intrinsicHeat_kernel h d m).sturm h d m

end Kernel
end
end LiYau.FormData.IsDirichlet
