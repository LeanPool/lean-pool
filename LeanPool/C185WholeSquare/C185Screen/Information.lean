/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Square

/-!
# Whole-square information bound

Bound the testing information lost by one interior deletion.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Square
namespace C185Screen
private theorem tv_inj {Ω X Y : Type*} [MeasurableSpace Ω] [Finite X] [Finite Y]
    (P Q : Measure Ω) (x : Ω → X) (d : X → Y) (hd : Function.Injective d) :
    C185Poisson.tv (law P (d ∘ x)) (law Q (d ∘ x)) = C185Poisson.tv (law P x) (law Q x) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let S := Finset.univ.image d
  have e (M : Measure Ω) (u : X) : law M (d ∘ x) (d u) = law M x u := by
    unfold law; apply congrArg M.real; ext z; simp [hd.eq_iff]
  have zero (M : Measure Ω) (y : Y) (hy : y ∉ S) : law M (d ∘ x) y = 0 := by
    have h : (d ∘ x) ⁻¹' {y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hy ((show d (x z) = y from hz) ▸ Finset.mem_image_of_mem d (Finset.mem_univ _))
    simp [law,h]
  unfold C185Poisson.tv
  rw [tsum_eq_sum (s := S) (fun y hy => by simp [zero P y hy, zero Q y hy]), tsum_fintype]
  simp [S,Finset.sum_image (fun i _ j _ h => hd h),e]
private theorem retain_tv {W V C : Type*} [Finite W] [Finite V] [Fintype C]
    (u v : W × V → ℝ) (K : W → C → ℝ) (hr : C185Fine.Rows K) :
    C185Poisson.tv (fun y : (W × V) × C => u y.1*K y.1.1 y.2) (fun y => v y.1*K y.1.1 y.2) =
      C185Poisson.tv u v := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite V
  simp only [C185Poisson.tv,tsum_fintype,Fintype.sum_prod_type,← sub_mul,abs_mul,
    abs_of_nonneg ((hr _).1 _),← Finset.mul_sum,(hr _).2,mul_one]
/-- Joint law of the two buffers and the square edges outside the path. -/
def retained {N : ℕ} (a : Start N 41) (μ : Measure ℝ) (s : ℝ) :=
  law (grid N μ) (keep (rawW (walk N 41 a) s) (outer a s))
/-- Joint law of the two buffers and the center letter of the path. -/
def windowLaw {N : ℕ} (a : Start N 41) (μ : Measure ℝ) (s : ℝ) :=
  localLaw (grid N μ) (rawW (walk N 41 a) s) (fun x => rawEdge (walk N 41 a) s x 20)

/-- One actual interior deletion, retaining every other edge of the square (merely reindexed).
This is an upper bound on the lost binary testing information, not an equality assertion. -/
theorem whole_square_one_cut {N : ℕ} (a : Start N 41)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c r d t s : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (hr : s ≤ r) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N μ s) (fullMass N ν s) ≤
      C185Poisson.tv (retained a μ s) (retained a ν s) + err c s + err d s +
      2 * C185Poisson.tv (windowLaw a ν s) (windowLaw a μ s) := by
  classical
  let p := walk N 41 a
  let P := grid N μ
  let Q := grid N ν
  let f := rawW p s
  let g := fun x => rawEdge p s x 20
  let ker := kernel P f g 0
  have hg (y) : MeasurableSet (fiber g y) := by
    have hm : Measurable g := by
      unfold g rawEdge C185Square.code
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
          measurable_const measurable_const)
    exact hm (measurableSet_singleton _)
  let obs' := fun x => (keep f (outer a s) x,g x)
  have ind : readAll a ∘ squareField N s = obs' := funext (readAll_physical a s)
  have eq := tv_inj P Q (squareField N s) _ (readAll_inj a)
  rw [ind] at eq
  change C185Poisson.tv (law P _) (law Q _) ≤ _
  rw [← eq]
  let sim (m : Wrd × (Outside a → Fin 3) → ℝ) :=
    fun y : (Wrd × (Outside a → Fin 3)) × Fin 3 => m y.1 * ker y.1.1 y.2
  have L : C185Poisson.tv (law P obs') (sim (retained a μ s)) ≤ err c s := by
    have h := physical_reverse p (outer a s) (measurable_outer_fiber a s)
      (outer_exterior a s) H H hs h1 hr
    change C185Poisson.tv (law P obs') (sim (retained a μ s)) ≤
      err c s + 2 * C185Poisson.tv (windowLaw a μ s) (windowLaw a μ s) at h
    have zero : C185Poisson.tv (windowLaw a μ s) (windowLaw a μ s) = 0 := by simp [C185Poisson.tv]
    simpa only [zero,mul_zero,add_zero] using h
  have R : C185Poisson.tv (law Q obs') (sim (retained a ν s)) ≤
      err d s + 2*C185Poisson.tv (windowLaw a ν s) (windowLaw a μ s) :=
    physical_reverse p (outer a s) (measurable_outer_fiber a s) (outer_exterior a s) H K hs h1 ht
  have T := C185Fine.finite_triangle (law P obs') (sim (retained a μ s)) (law Q obs')
  have U := C185Fine.finite_triangle (sim (retained a μ s)) (sim (retained a ν s)) (law Q obs')
  have V := retain_tv (retained a μ s) (retained a ν s) ker (kernel_rows P f g hg 0)
  change C185Poisson.tv (sim _) (sim _) = _ at V
  have sym : C185Poisson.tv (sim (retained a ν s)) (law Q obs') =
      C185Poisson.tv (law Q obs') (sim (retained a ν s)) := by
    unfold C185Poisson.tv; congr 1; exact tsum_congr fun _ => abs_sub_comm ..
  linarith
end C185Screen
