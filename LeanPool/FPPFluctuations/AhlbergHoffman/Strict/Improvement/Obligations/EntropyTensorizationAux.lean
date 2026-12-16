/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EntropyTensorizationAuxProduct
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Finite-product entropy tensorization -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.EntropyTensorization

/-- Entropy of a function along the coordinate with law `ν e`, keeping the others fixed at `w`.
-/
noncomputable def coordEnt {E : Type*} [DecidableEq E] (ν : E → Measure ℝ)
    (Z : (E → ℝ) → ℝ) (e : E) (w : E → ℝ) : ℝ :=
  ent (ν e) (fun y => Z (Function.update w e y))

theorem BM.coordEnt {E : Type*} [DecidableEq E] {ν : E → Measure ℝ}
    [∀ e, IsProbabilityMeasure (ν e)] {Z : (E → ℝ) → ℝ} (hZ : BM Z)
    {a : ℝ} (ha : 0 < a) (hZa : ∀ w, a ≤ Z w) (e : E) : BM (coordEnt ν Z e) :=
  (hZ.comp measurable_update').ent_right ha (fun z => hZa (Function.update z.1 e z.2))

theorem ent_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : β → ℝ) : ent μ (fun x => f (e x)) = ent ν f := by
  unfold ent
  rw [he.integral_comp' (fun x => f x * Real.log (f x)), he.integral_comp' f]

theorem measurable_cons {n : ℕ} :
    Measurable (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem integral_cons {n : ℕ} (ν : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {f : (Fin (n + 1) → ℝ) → ℝ} (hf : BM f) :
    (∫ w, f w ∂Measure.pi ν) =
      ∫ x, ∫ w, f (Fin.cons x w) ∂Measure.pi (fun i => ν i.succ) ∂ν 0 := by
  have hp := (measurePreserving_piFinSuccAbove ν 0).symm
  have heq : (∫ z, f (Fin.cons z.1 z.2) ∂(ν 0).prod (Measure.pi (fun i => ν i.succ))) =
      ∫ w, f w ∂Measure.pi ν := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq] using hp.integral_comp' f
  rw [← heq]
  exact integral_prod _ ((hf.comp measurable_cons).integrable _)

theorem fin_tensorization (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (Z : (Fin n → ℝ) → ℝ) (hZ : BM Z) (a b : ℝ) (ha : 0 < a)
    (hZab : ∀ w, a ≤ Z w ∧ Z w ≤ b) :
    ent (Measure.pi ν) Z ≤ ∑ i, ∫ w, coordEnt ν Z i w ∂Measure.pi ν := by
  induction n with
  | zero =>
    have heq : Z = fun _ => Z (fun _ => 0) :=
      funext fun w => congrArg Z (Subsingleton.elim _ _)
    rw [heq]
    simp [ent]
  | succ n ih =>
    let ρ : Measure (Fin n → ℝ) := Measure.pi (fun i => ν i.succ)
    let f : ℝ × (Fin n → ℝ) → ℝ := fun z => Z (Fin.cons z.1 z.2)
    have hf : BM f := hZ.comp measurable_cons
    have hfab : ∀ z, a ≤ f z ∧ f z ≤ b := fun z => hZab _
    have he : ent (Measure.pi ν) Z = ent ((ν 0).prod ρ) f := by
      unfold ent
      rw [integral_cons ν (hZ.mul (hZ.log ha (fun w => (hZab w).1))), integral_cons ν hZ]
      rw [integral_prod f (hf.integrable _),
        integral_prod (fun z => f z * Real.log (f z))
          ((hf.mul (hf.log ha (fun z => (hfab z).1))).integrable _)]
    have hi := ent_prod_le (μ := ν 0) (ν := ρ) hf ha hfab
    have hs : (∫ x, ent ρ (fun w => f (x, w)) ∂ν 0) ≤
        ∑ i : Fin n, ∫ x, ∫ w, coordEnt (fun j => ν j.succ)
          (fun w => f (x, w)) i w ∂ρ ∂ν 0 := by
      calc
        _ ≤ ∫ x, ∑ i : Fin n, ∫ w, coordEnt (fun j => ν j.succ)
              (fun w => f (x, w)) i w ∂ρ ∂ν 0 := by
          apply integral_mono ((hf.ent_right ha (fun z => (hfab z).1)).integrable _)
          · apply integrable_finsetSum
            intro i _
            have hc := (hZ.coordEnt (ν := ν) ha (fun w => (hZab w).1) i.succ).comp measurable_cons
            simpa only [Function.comp_def, coordEnt, ← Fin.cons_update, f] using
              (hc.integral_right ρ).integrable (ν 0)
          · intro x
            exact ih (fun i => ν i.succ) (fun w => f (x, w))
              (hf.comp measurable_prodMk_left) (fun w => hfab (x, w))
        _ = _ := by
          rw [integral_finsetSum]
          intro i _
          have hc := (hZ.coordEnt (ν := ν) ha (fun w => (hZab w).1) i.succ).comp measurable_cons
          simpa only [Function.comp_def, coordEnt, ← Fin.cons_update, f] using
            (hc.integral_right ρ).integrable (ν 0)
    have hzero : (∫ w, coordEnt ν Z 0 w ∂Measure.pi ν) =
        ∫ w, ent (ν 0) (fun x => f (x, w)) ∂ρ := by
      rw [integral_cons ν (hZ.coordEnt (ν := ν) ha (fun w => (hZab w).1) 0)]
      simp only [coordEnt, Fin.update_cons_zero, f]
      simp [ρ]
    have hsucc (i : Fin n) : (∫ w, coordEnt ν Z i.succ w ∂Measure.pi ν) =
        ∫ x, ∫ w, coordEnt (fun j => ν j.succ) (fun w => f (x, w)) i w ∂ρ ∂ν 0 := by
      rw [integral_cons ν (hZ.coordEnt (ν := ν) ha (fun w => (hZab w).1) i.succ)]
      simp only [coordEnt, ← Fin.cons_update, f, ρ]
    rw [he, Fin.sum_univ_succ, hzero]
    simp_rw [hsucc]
    exact hi.trans (by linarith only [hs])

/-- Reindexing preserves a single-coordinate replacement. -/
theorem reindex_update {I E : Type*} [DecidableEq I] [DecidableEq E]
    (e : I ≃ E) (w : I → ℝ) (i : I) (y : ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) e (Function.update w i y) =
      Function.update (MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) e w) (e i) y := by
  ext j
  obtain ⟨k, rfl⟩ := e.surjective j
  by_cases h : k = i
  · subst k
    simp only [MeasurableEquiv.piCongrLeft_apply_apply, Function.update_self]
  · have h' : e k ≠ e i := fun hk => h (e.injective hk)
    simp only [MeasurableEquiv.piCongrLeft_apply_apply, Function.update_of_ne h,
      Function.update_of_ne h']

/-- Entropy tensorization on an arbitrary finite coordinate set. -/
theorem tensorization {E : Type*} [Fintype E] [DecidableEq E] (ν : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)] (Z : (E → ℝ) → ℝ) (hZ : BM Z)
    (a b : ℝ) (ha : 0 < a) (hZab : ∀ w, a ≤ Z w ∧ Z w ≤ b) :
    ent (Measure.pi ν) Z ≤ ∑ i, ∫ w, coordEnt ν Z i w ∂Measure.pi ν := by
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let q := MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) e
  have hp : MeasurePreserving q (Measure.pi (fun i => ν (e i))) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν e
  have hi := fin_tensorization (Fintype.card E) (fun i => ν (e i))
    (fun w => Z (q w)) (hZ.comp q.measurable) a b ha (fun w => hZab (q w))
  rw [ent_comp q hp Z] at hi
  have hc (i : Fin (Fintype.card E)) :
      (∫ w, coordEnt (fun j => ν (e j)) (fun w => Z (q w)) i w
        ∂Measure.pi (fun j => ν (e j))) = ∫ w, coordEnt ν Z (e i) w ∂Measure.pi ν := by
    calc
      _ = ∫ w, coordEnt ν Z (e i) (q w) ∂Measure.pi (fun j => ν (e j)) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro w
        simp only [coordEnt, q, reindex_update]
      _ = _ := hp.integral_comp' _
  simp_rw [hc] at hi
  exact hi.trans_eq (e.sum_comp (fun i => ∫ w, coordEnt ν Z i w ∂Measure.pi ν))

end AhlbergHoffman.Strict.Improvement.EntropyTensorization
