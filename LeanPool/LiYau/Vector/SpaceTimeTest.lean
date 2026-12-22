/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TestPair

/-! # Arbitrary compactly supported space-time test functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable {J L : Set ℝ} {O U : Set X} {u w : ℝ → X → ℝ}
include B

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem distributional_on {T : ℝ} (oU : IsOpen U) (p : 0 < T) (h : (form μ V).Weak (Ioo 0 T) U u)
    (c : ContMDiff P S ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (i : tsupport w.uncurry ⊆ Ioo 0 T ×ˢ U) :
    (∫ t, ∫ y, (dt w t y + laplace V A (w t) y) * u t y ∂μ) = 0 := by
  let W := Prod.fst '' tsupport w.uncurry
  let K := Prod.snd '' tsupport w.uncurry
  have b : IsCompact W := k.image continuous_fst
  have r : IsCompact K := k.image continuous_snd
  have j : W ⊆ Ioo 0 T := by
    rintro _ ⟨q,hq,rfl⟩
    exact (i hq).1
  obtain ⟨a,d,m,n,l,s,g,y⟩ := test_window p b j
  obtain ⟨O,o,e,dO,z⟩ := exists_open_between_and_isCompact_closure r oU
    (by rintro _ ⟨q,hq,rfl⟩; exact (i hq).2)
  obtain ⟨f,⟨q,t⟩,E'⟩ := h.2 _ isCompact_Icc ordConnected_Icc l O o z dO
  have x (s) (y) (hy : y ∉ K) : w s y = 0 :=
    image_eq_zero_of_notMem_tsupport (f:=w.uncurry) (x:=(s,y)) (fun v => hy ⟨_,v,rfl⟩)
  obtain ⟨v,C,H'⟩ := form_path μ V c r x
  have Z (s) (hs : s ∉ W) (y) : w s y = 0 :=
    image_eq_zero_of_notMem_tsupport (f:=w.uncurry) (x:=(s,y)) (fun v => hs ⟨_,v,rfl⟩)
  have Y := test_time_support B H' b Z
  have R : HasCompactSupport v := b.of_isClosed_subset (isClosed_tsupport _) Y
  have Q (s) : (form μ V).Test O (v s) :=
    ⟨K,r,e,(H' s).mono fun _ hy hn => hy.trans (x _ _ hn)⟩
  refine Eq.trans ?_ (E'.varying q C R s g (Y.trans y) Q)
  apply integral_congr_ae
  filter_upwards [t] with τ ht
  by_cases L' : τ ∈ Icc a d
  · exact (test_pair B (f:=u τ) (t:=τ) (v:=f τ) c r x C H'
      ((ht L').mono fun _ hz hK => hz (e hK))).symm
  have M' : τ ∉ W := fun hw => L' ⟨s.le.trans (y hw).1,(y hw).2.trans g.le⟩
  have N : τ ∉ tsupport v := fun hv => M' (Y hv)
  have F : v τ = 0 := image_eq_zero_of_notMem_tsupport N
  have G : deriv v τ = 0 := image_eq_zero_of_notMem_tsupport (fun h => N (tsupport_deriv_subset h))
  have L₀ (y : X) : dt w τ y = 0 := dt_off fun h => M' ⟨_,h,rfl⟩
  have L₁ (y : X) : laplace V A (w τ) y = 0 := by
    apply laplace_off
    rw [show w τ = 0 from funext (Z _ M')]
    simp
  simp [L₀,L₁,FormData.timeTest,G,F]

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] in
theorem distributional {T : ℝ} (p : 0 < T) (h : (form μ V).Weak (Ioo 0 T) univ u)
    (c : ContMDiff P S ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (i : tsupport w.uncurry ⊆ Ioo 0 T ×ˢ univ) :
    (∫ t, ∫ y, (dt w t y + laplace V A (w t) y) * u t y ∂μ) = 0 :=
  distributional_on B isOpen_univ p h c k i

end VectorForm
end
end LiYau
