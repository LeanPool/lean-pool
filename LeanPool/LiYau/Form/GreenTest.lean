/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GreenGap
public import LeanPool.LiYau.Oscillation
public import LeanPool.LiYau.Form.Multiplier

/-! # Interior tests belong to the part form -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]

include m in
theorem test_part_ball (hr : 0 < r) (i : D.Test (ball o (r / 2)) a) :
    a ∈ D.partSpace (ball o r) := by
  let : ProperSpace X := h.intrinsic_proper d m
  have p := half_pos hr
  have q : 0 < r/4 := by positivity
  let ψ := LiYau.cutoff o (r/2) (r/4)
  have f : LipschitzWith _ ψ := cutoff_lip q
  have b (x) : |ψ x| ≤ 1 := by
    have e := cutoff_mem (o:=o) (r:=r/2) q x
    exact (abs_of_nonneg e.1).trans_le e.2
  obtain ⟨L,e,_⟩ := (h.intrinsic_compatible d m).multiplier h f b
  change ∀ v, ∀ᵐ x ∂μ, D.j (L v) x = ψ x * D.j v x at e
  have g : L a = a := by
    obtain ⟨S,_,l,z⟩ := i
    apply h.injective
    apply Lp.ext
    filter_upwards [e a,z] with x hx hy
    erw [hx]
    by_cases u : x ∈ S
    · rw [show ψ x = 1 from cutoff_one (l u),one_mul]
    rw [hy u,mul_zero]
  rw [← g]
  refine closure_mono ?_ (mem_closure_image L.continuous.continuousAt (h.core a))
  rintro _ ⟨v,⟨w,c,_,ev⟩,rfl⟩
  refine ⟨_,f.continuous.mul c,?_,tsupport ψ,hasCompactSupport_cutoff p q,
    (tsupport_cutoff p q).trans (closedBall_subset_ball (by linarith)),?_⟩
  · filter_upwards [e v,ev] with x hx hy
    rw [hx,hy]
    rfl
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

end
end LiYau.FormData.IsDirichlet
