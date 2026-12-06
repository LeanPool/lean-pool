/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185End.Marginal

/-!
# Information in end
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Square C185Screen
namespace C185End
private theorem tv_inj {Ω X Y : Type*} [MeasurableSpace Ω] [Finite X]
    (P Q : Measure Ω) (x : Ω → X) (d : X → Y) (hd : Function.Injective d) :
    C185Poisson.tv (law P (d ∘ x)) (law Q (d ∘ x)) = C185Poisson.tv (law P x) (law Q x) := by
  classical
  let _ := Fintype.ofFinite X
  let S := Finset.univ.image d
  have e (M : Measure Ω) (u : X) : law M (d ∘ x) (d u) = law M x u := by
    unfold law; apply congrArg M.real; ext z; simp [hd.eq_iff]
  have zero (M : Measure Ω) (y : Y) (hy : y ∉ S) : law M (d ∘ x) y = 0 := by
    have h : (d ∘ x) ⁻¹' {y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz; exact hy ((show d (x z)=y from hz) ▸ Finset.mem_image_of_mem d
        (Finset.mem_univ _))
    simp [law,h]
  unfold C185Poisson.tv
  rw [tsum_eq_sum (s := S) (fun y hy => by simp [zero P y hy,zero Q y hy]),
    tsum_fintype]
  simp [S,Finset.sum_image (fun i _ j _ h => hd h),e]
private theorem retain_tv {W V C : Type*} [Finite W] [Finite V] [Fintype C]
    (u v : W × V → ℝ) (K : W → C → ℝ) (hr : C185Fine.Rows K) :
    C185Poisson.tv (fun y : (W × V) × C => u y.1*K y.1.1 y.2) (fun y => v y.1*K y.1.1 y.2) =
      C185Poisson.tv u v := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite V
  simp only [C185Poisson.tv,tsum_fintype,Fintype.sum_prod_type,← sub_mul,abs_mul,
    abs_of_nonneg ((hr _).1 _),← Finset.mul_sum,(hr _).2,mul_one]

/-- Joint mass of the observed terminal buffer and exterior field under the iid grid law. -/
def retainedEnd {N k : ℕ} (a : Start N (k + 21)) (μ : Measure ℝ) (s : ℝ) :=
  law (grid N μ) (keep (rawBuf (walk N (k+21) a) s) (outsideData a s))
theorem terminal_information {N k : ℕ} (a : Start N (k + 21)) (b : onBoundary a) (hk : k ≤ 20)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c r d t s : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N μ s) (fullMass N ν s) ≤
      C185Poisson.tv (retainedEnd a μ s) (retainedEnd a ν s) + errOne c s + errOne d s +
      2 * C185Poisson.tv (C185Multi.window ν s) (C185Multi.window μ s) := by
  classical
  let p := walk N (k+21) a
  let P := grid N μ
  let Q := grid N ν
  let f := rawBuf p s
  let g := fun x => raw p s x (central k)
  let ker := kernel P f g 0
  have hg (y) : MeasurableSet (fiber g y) := by
    have hm : Measurable g := by
      unfold g raw C185Square.code
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
          measurable_const)
    exact hm (measurableSet_singleton _)
  let obs' := fun x => (keep f (outsideData a s) x,g x)
  have ind : readEnd a ∘ squareField N s = obs' := funext (read_end_physical a s)
  have eq := tv_inj P Q (squareField N s) _ (fun {_ _} h => all_letters a _ _ h)
  rw [ind] at eq
  change C185Poisson.tv (law P _) (law Q _) ≤ _
  rw [← eq]
  let sim (m : (Buf k → Fin 3) × (OuterEdge a → Fin 3) → ℝ) := fun y : ((Buf k → Fin 3) ×
    (OuterEdge a → Fin 3)) × Fin 3 => m y.1 * ker y.1.1 y.2
  have L : C185Poisson.tv (law P obs') (sim (retainedEnd a μ s)) ≤ errOne c s := by
    have h := physical_end_reverse p (outsideData a s) (meas_out a s) (free_exterior a b s) H H
      hs h1 hr
    change C185Poisson.tv (law P obs') (sim (retainedEnd a μ s)) ≤ errOne c s +
      2*C185Poisson.tv (shortWindow a μ s) (shortWindow a μ s) at h
    have zero : C185Poisson.tv (shortWindow a μ s) (shortWindow a μ s) = 0 := by simp
      [C185Poisson.tv]
    simpa only [zero,mul_zero,add_zero] using h
  have R : C185Poisson.tv (law Q obs') (sim (retainedEnd a ν s)) ≤
      errOne d s + 2*C185Poisson.tv (shortWindow a ν s) (shortWindow a μ s) :=
    physical_end_reverse p (outsideData a s) (meas_out a s) (free_exterior a b s) H K hs h1 ht
  have T := C185Fine.finite_triangle (law P obs') (sim (retainedEnd a μ s)) (law Q obs')
  have U := C185Fine.finite_triangle (sim (retainedEnd a μ s)) (sim (retainedEnd a ν s)) (law Q
    obs')
  have V := retain_tv (retainedEnd a μ s) (retainedEnd a ν s) ker (kernel_rows P f g hg 0)
  change C185Poisson.tv (sim _) (sim _) = _ at V
  have sym : C185Poisson.tv (sim (retainedEnd a ν s)) (law Q obs') = C185Poisson.tv (law Q
    obs') (sim (retainedEnd a ν s)) := by
    unfold C185Poisson.tv; congr 1; exact tsum_congr fun _ => abs_sub_comm ..
  linarith [clipped_tv a hk μ ν s]
end C185End
