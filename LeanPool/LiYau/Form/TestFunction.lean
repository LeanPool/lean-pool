/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BoundedLift

/-! # Cutoff and truncation tests for the Poincaré argument -/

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

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}

variable (m : h.Intrinsic d)
open scoped NNReal
include m

theorem gradient_test (o : IsOpen U) (hf : D.LocalDomain U f) {k : ℝ≥0}
    (l : LipschitzWith k χ) (b : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (c : HasCompactSupport χ)
    (j : tsupport χ ⊆ U) (a : ℝ) (p : 0 ≤ Δ) :
    (∃ u : F, ⇑(D.j u) =ᵐ[μ] fun z => χ z * min Δ (max (f z - a) 0)) ∧
    ∀ᵐ z ∂μ, Real.sqrt (h.localGamma d (fun z => χ z * min Δ (max (f z - a) 0)) z) ≤
      (Function.support χ).indicator (fun z => Real.sqrt (h.localGamma d f z)) z + Δ * k := by
  let v := fun z => min Δ (max (f z - a) 0)
  have w (x : X) : |v x| ≤ Δ := by
    rw [abs_of_nonneg (show 0 ≤ v x from le_min p (le_max_right _ _))]
    exact min_le_left _ _
  obtain ⟨i,r⟩ := h.localGamma_trunc d hf a p
  obtain ⟨g,u,e,t,s⟩ := h.bounded_extension i w p c.isCompact j
  have y (x : X) : |χ x| ≤ 1 := by rw [abs_of_nonneg (b x).1]; exact (b x).2
  obtain ⟨q,z⟩ := h.intrinsic_rademacher d m isOpen_univ l.lipschitzOnWith
  rw [Measure.restrict_univ] at z
  obtain ⟨hg,ag⟩ := h.localGamma_product d q (.of_global e) ⟨1,y⟩ ⟨Δ,t⟩
  have eq : (fun x => χ x * min Δ (max (f x - a) 0)) = fun x => χ x * g x := by
    ext x
    by_cases hx : χ x = 0
    · simp [hx]
    rw [s (subset_tsupport _ hx)]
  rw [eq]
  constructor
  · apply h.bounded_support_lift hg _ c.mul_right
    exact ⟨1*Δ,fun x => by rw [abs_mul]; exact mul_le_mul (y x) (t x) (abs_nonneg _) zero_le_one⟩
  have op := l.continuous.isOpen_support
  have d1 := h.localGamma_local d (f := g) (g := v) (c := 0) op
    (Eventually.of_forall fun x hx => by rw [add_zero]; exact s (subset_tsupport _ hx))
  filter_upwards [ag,z,(ae_restrict_iff' op.measurableSet).mp d1,
    (ae_restrict_iff' o.measurableSet).mp r] with x hx hz hxg hxr
  apply hx.trans
  apply add_le_add
  · by_cases hx : x ∈ Function.support χ
    · rw [indicator_of_mem hx,hxg hx]
      apply (mul_le_of_le_one_left (Real.sqrt_nonneg _) (y x)).trans
      exact Real.sqrt_le_sqrt (hxr (j (subset_tsupport _ hx)))
    rw [indicator_of_notMem hx,Function.notMem_support.mp hx,abs_zero,zero_mul]
  · exact mul_le_mul (t x) ((Real.sqrt_le_sqrt hz).trans_eq (Real.sqrt_sq k.coe_nonneg))
      (Real.sqrt_nonneg _) p

end
end LiYau.FormData.IsDirichlet
