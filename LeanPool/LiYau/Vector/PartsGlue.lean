/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.AdjointLocal

/-! # From local to global integration by parts by finite cutoff splitting -/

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
variable {A B : X → ℝ} {U W : Set X}
variable [IsLocallyFiniteMeasure μ] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
  [SecondCountableTopology X]

omit [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem add_parts (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (d : CMDiff ∞ g) (l : HasCompactSupport g) (b : Continuous A)
    (p : (∫ x, horizontal v f x ∂μ) = ∫ x, A x * f x ∂μ)
    (q : (∫ x, horizontal v g x ∂μ) = ∫ x, A x * g x ∂μ) :
    (∫ x, horizontal v (f+g) x ∂μ) = ∫ x, A x * (f+g) x ∂μ := by
  have e (x) : horizontal v (f+g) x = horizontal v f x + horizontal v g x :=
    component_add (fun _ : Unit => v) c d (some ()) x
  simp only [e,Pi.add_apply,mul_add]
  rw [integral_add ((horizontal_continuous v c).integrable_of_hasCompactSupport (compact v k))
      ((horizontal_continuous v d).integrable_of_hasCompactSupport (compact v l)),
    integral_add (f:=fun x => A x * f x) (g:=fun x => A x
      * g x) ((b.mul c.continuous).integrable_of_hasCompactSupport k.mul_left)
      ((b.mul d.continuous).integrable_of_hasCompactSupport l.mul_left),p,q]

theorem parts_cover {Y : Type*} (P : Y → Set X) (o : ∀ i, IsOpen (P i))
    (p : ∀ i, AdjointOn μ v (P i) A) (b : Continuous A)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) (s : tsupport f ⊆ ⋃ i, P i) :
    (∫ x, horizontal v f x ∂μ) = ∫ x, A x * f x ∂μ := by
  classical
  obtain ⟨S,h⟩ := k.isCompact.elim_finite_subcover P o s
  clear s
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e : f = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (by simpa using fun i => h (a:=x) i)
    simp [e,horizontal,mvfderiv_zero]
  | @insert i T _ ih =>
    let W := ⋃ j ∈ T, P j
    have q : IsOpen W := isOpen_biUnion fun j _ => o j
    have a : tsupport f \ W ⊆ P i := by
      rintro x ⟨hx,hy⟩
      obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp (h hx)
      rcases Finset.mem_insert.mp hj with rfl|u
      · exact hz
      exact (hy (mem_iUnion₂.mpr ⟨j,u,hz⟩)).elim
    obtain ⟨ψ,d,_,l,_,u⟩ := bump I (k.isCompact.diff q) (o i) a
    have r : tsupport (f - ψ*f) ⊆ W := by
      intro x hx
      by_contra z
      refine absurd hx ?_
      apply notMem_tsupport_iff_eventuallyEq.mpr
      by_cases j : x ∈ tsupport f
      · filter_upwards [u x ⟨j,z⟩] with y hy
        simp [hy]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp j] with y hy
      simp [hy]
    have t := (p i).parts _ (d.mul c) k.mul_left (tsupport_mul_subset_left.trans l)
    have z := add_parts (f:=ψ*f) (g:=f-ψ*f) (d.mul c) k.mul_left (c.sub (d.mul c))
      (k.sub k.mul_left) b t
      (ih (c.sub (d.mul c)) (k.sub k.mul_left) r)
    rwa [add_sub_cancel] at z


theorem glue_adjoint [μ.IsOpenPosMeasure]
    (j : ∀ x : X, ∃ U A, IsOpen U ∧ x ∈ U ∧ AdjointOn μ v U A) :
    ∃ B : X → ℝ, CMDiff ∞ B ∧ Adjoint μ v B := by
  choose P A o m r using j
  let B := fun x => A x x
  have e (x) : EqOn B (A x) (P x) :=
    fun z hz => (r z).overlap (r x) (o z) (o x) ⟨m z,hz⟩
  have c : CMDiff ∞ B := fun x =>
    ((r x).smooth _ (m x)).congr_of_eventuallyEq ((e x).eventuallyEq_of_mem ((o x).mem_nhds (m x)))
  have a (x) : AdjointOn μ v (P x) B := by
    refine ⟨fun z _ => c z,fun f d k s => ?_⟩
    rw [(r x).parts f d k s]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport f
    · rw [e x (s hz)]
    simp [image_eq_zero_of_notMem_tsupport hz]
  exact ⟨B,c,c.continuous,fun _ d k => parts_cover P o a c.continuous d k
    (fun z _ => mem_iUnion.mpr ⟨z,m z⟩)⟩

end VectorForm
end
end LiYau
