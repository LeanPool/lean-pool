/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import Mathlib.Probability.Independence.InfinitePi
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Split

/-! Statistics of one original field and one fresh field are independent across disjoint
coordinate sets (pl:4165–4166). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace FPPCurvature

private theorem resample_select_coordinates {ι κ : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] {f : κ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun x i => x (f i)) (Measure.infinitePi ν)
      (Measure.infinitePi fun i => ν (f i)) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (f i)),
    Measure.map_infinitePi_infinitePi_of_inj hf⟩

private theorem resample_pair_law {ι : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun x : Bool × ι → ℝ≥0 => (fun e => x (false, e), fun e => x (true, e)))
      (Measure.infinitePi fun c => ν c.2) ((Measure.infinitePi ν).prod (Measure.infinitePi ν)) := by
  let p (c : Bool × ι) := c.1 = false
  let inst : DecidablePred p := fun c => inferInstanceAs (Decidable (c.1 = false))
  let f (e : ι) : Subtype p := ⟨(false, e), rfl⟩
  let g (e : ι) : {c // ¬ p c} := ⟨(true, e), Bool.noConfusion⟩
  let _ := inst
  exact ((resample_select_coordinates (fun c : Subtype p => ν c.val.2)
      (f := f) (fun _ _ h => congrArg (fun c : Subtype p => c.val.2) h)).prod
    (resample_select_coordinates (fun c : {c // ¬ p c} => ν c.val.2)
      (f := g) (fun _ _ h => congrArg (fun c : {c // ¬ p c} => c.val.2) h))).comp
      (measurePreserving_piEquivPiSubtypeProd_infinitePi (fun c => ν c.2) p)

open Classical in
/-- Each statistic can use an arbitrary function of the two fields on its assigned set. -/
theorem resample_iIndepFun_of_disjoint_coordinates {ι J : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)]
    (S : J → Set ι) (hS : ∀ i j e, e ∈ S i → e ∈ S j → i = j)
    (V : J → ((ι → ℝ≥0) × (ι → ℝ≥0)) → ℝ) (hm : ∀ j, Measurable (V j))
    (hlocal : ∀ j q q', (∀ e ∈ S j, q.1 e = q'.1 e ∧ q.2 e = q'.2 e) → V j q = V j q') :
    iIndepFun V ((Measure.infinitePi ν).prod (Measure.infinitePi ν)) := by
  let Q := Measure.infinitePi fun c : Bool × ι => ν c.2
  let P := (Measure.infinitePi ν).prod (Measure.infinitePi ν)
  let pair (x : Bool × ι → ℝ≥0) : (ι → ℝ≥0) × (ι → ℝ≥0) :=
    (fun e => x (false, e), fun e => x (true, e))
  have hpair : MeasurePreserving pair Q P := resample_pair_law ν
  let E (j : J) := {e : Bool × ι // e.2 ∈ S j}
  let coord : (j : J) × E j → Bool × ι := fun e => e.2.val
  have hinj : Function.Injective coord := by
    rintro ⟨i, e⟩ ⟨j, f⟩ h
    have hef : e.val = f.val := h
    have hij := hS i j e.val.2 e.property (hef.symm ▸ f.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hef)
  let restrict (x : Bool × ι → ℝ≥0) (j : J) (e : E j) := x e.val
  have hrestrict (j : J) : Measurable (fun x => restrict x j) :=
    Measurable.of_eval fun e => measurable_pi_apply e.val
  have hInd : iIndepFun (fun j x => restrict x j) Q := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hrestrict]
    change Q.map ((MeasurableEquiv.piCurry (fun (j : J) (_ : E j) => ℝ≥0)) ∘
        (fun x e => x (coord e))) = _
    have hflat : Measurable (fun (x : Bool × ι → ℝ≥0) (e : (j : J) × E j) => x (coord e)) :=
      Measurable.of_eval fun e => measurable_pi_apply (coord e)
    rw [← Measure.map_map (MeasurableEquiv.measurable
      (MeasurableEquiv.piCurry (fun (j : J) (_ : E j) => ℝ≥0))) hflat]
    rw [show Q.map (fun x e => x (coord e)) = _ from
      (resample_select_coordinates (fun c : Bool × ι => ν c.2) hinj).map_eq,
      Measure.infinitePi_map_piCurry (fun (j : J) (e : E j) => ν e.val.2)]
    congr 1
    funext j
    exact (resample_select_coordinates (fun c : Bool × ι => ν c.2)
      (f := fun e : E j => e.val) Subtype.val_injective).map_eq.symm
  let extend (j : J) (x : E j → ℝ≥0) (e : Bool × ι) := if he : e.2 ∈ S j then x ⟨e, he⟩ else 0
  have hextend (j : J) : Measurable (extend j) := by
    apply Measurable.of_eval
    intro e
    by_cases h : e.2 ∈ S j
    · simpa only [extend, dite_eq_left h] using measurable_pi_apply (a := (⟨e, h⟩ : E j))
    · simpa only [extend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))
  have heq : (fun j => V j ∘ pair) =
      fun j => (V j ∘ pair ∘ extend j) ∘ (fun x => restrict x j) := by
    funext j x
    apply hlocal
    intro e he
    simp only [Function.comp_apply, pair, restrict, extend, dite_eq_left he, and_self]
  have hV : iIndepFun (fun j => V j ∘ pair) Q := by
    rw [heq]
    exact hInd.comp _ fun j => (hm j).comp (hpair.measurable.comp (hextend j))
  change iIndepFun V P
  rw [← hpair.map_eq, iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => (hm j).comp hpair.measurable)] at hV
  rw [Measure.map_map (Measurable.of_eval hm) hpair.measurable]
  simpa only [Measure.map_map (hm _) hpair.measurable, Function.comp_def] using hV

end FPPCurvature
