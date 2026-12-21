/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Rademacher

/-! # Localizing the intrinsic distance bound by a pair of distance cones -/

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

open Metric
variable {U : Set X} {f : X → ℝ} {x : X}

theorem admissible_shift (hf : h.AdmissibleOn d U f) (a : ℝ) :
    h.AdmissibleOn d U (fun x => f x + a) := by
  refine ⟨hf.1.add continuousOn_const,?_,?_⟩
  · simpa using hf.2.1.linear (h.local_const U a) 1 1
  rw [h.localGamma_add_const]
  exact hf.2.2

theorem admissible_patch (l : ∀ x : X, ∃ V, IsOpen V ∧ x ∈ V ∧ h.AdmissibleOn d V f) :
    h.Admissible d f := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro x
    obtain ⟨V,o,m,t⟩ := l x
    exact t.1.continuousAt (o.mem_nhds m)
  · intro x _
    obtain ⟨V,_,m,t⟩ := l x
    exact t.2.1 x m
  suffices q : ∀ᵐ y ∂μ.restrict univ, h.localGamma d f y ≤ 1 by simpa using q
  apply patch_ae
  intro x _
  obtain ⟨V,o,m,t⟩ := l x
  exact ⟨V,o,m,t.2.2⟩

variable (m : h.Intrinsic d)
include m

theorem admissible_lip (hf : h.Admissible d f) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_le_iff]
  exact ⟨(m x y).1 ⟨f,hf,rfl⟩,((m y x).1 ⟨f,hf,rfl⟩).trans_eq (dist_comm _ _)⟩

theorem intrinsic_local_unit (o : IsOpen U) (hf : h.AdmissibleOn d U f) (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, LipschitzOnWith 1 f V := by
  obtain ⟨r,p,i⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
  let C := fun y => max 0 (r/2 - dist y x)
  have l : LipschitzWith 1 C := by
    have q : LipschitzWith 1 (fun y => r/2 - dist y x) := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [Real.dist_eq,sub_sub_sub_cancel_left,NNReal.coe_one,one_mul]
      simpa [Real.dist_eq,dist_comm z y] using (LipschitzWith.dist_left x).dist_le_mul z y
    simpa [C] using (LipschitzWith.const 0).max q
  let g := fun y => min (C y) (max (-C y) (f y + -f x))
  have a := h.intrinsic_unit d m l
  have b := h.admissible_mono d ((h.admissible_univ d).mpr a) (subset_univ U)
  have gU : h.AdmissibleOn d U g := h.admissible_min d o b
    (h.admissible_max d o (h.admissible_neg d b) (h.admissible_shift d hf (-f x)))
  have gX : h.Admissible d g := by
    apply h.admissible_patch d
    intro y
    by_cases hy : y ∈ U
    · exact ⟨U,o,hy,gU⟩
    let W := (closedBall x (r/2))ᶜ
    have j : IsOpen W := isClosed_closedBall.isOpen_compl
    have k : y ∈ W := fun h' => hy (i (mem_ball.mpr ((mem_closedBall.mp h').trans_lt
      (by linarith))))
    have e : EqOn g (fun _ => 0) W := by
      intro z hz
      have t : r/2 < dist z x := lt_of_not_ge (fun h' => hz (mem_closedBall.mpr h'))
      have zc : C z = 0 := max_eq_left (by linarith)
      unfold g
      rw [zc,neg_zero,min_eq_left (le_max_left _ _)]
    refine ⟨W,j,k,continuousOn_const.congr e,?_,?_⟩
    · intro z hz
      refine ⟨W,j,hz,0,?_⟩
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y he hi
      exact he.trans (e hi).symm
    have t : h.localGamma d g =ᵐ[μ.restrict W] h.localGamma d (fun _ => 0) :=
      h.localGamma_local d j (c := 0) (Eventually.of_forall fun z hz => by rw [e hz,add_zero])
    filter_upwards [t,ae_restrict_of_ae (h.localGamma_constant d 0)] with z hz he
    rw [hz,he]
    exact zero_le_one
  have t := h.admissible_lip d m gX
  have v : ∀ᶠ y in 𝓝 x, |f y + -f x| < C y := by
    have w : ContinuousAt (fun y => |f y + -f x|) x :=
      ((hf.1.continuousAt (o.mem_nhds hx)).add continuousAt_const).abs
    exact (w.eventually_lt l.continuous.continuousAt (by simp [C,p]))
  have q (z : X) (hz : |f z + -f x| < C z) : g z = f z + -f x := by
    unfold g
    rw [max_eq_right (abs_lt.mp hz).1.le,min_eq_right (abs_lt.mp hz).2.le]
  refine ⟨_,v,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  simpa only [Real.dist_eq,q y hy,q z hz,add_sub_add_right_eq_sub] using t.dist_le_mul y z

end
end LiYau.FormData.IsDirichlet
