/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Chain
public import LeanPool.ExponentialGraph.Sections
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma

/-! # Lebesgue sublevel estimates in real and complex cubes -/

@[expose] public section
namespace ExponentialGraph
open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- The coordinatewise inclusion of real tuples into complex tuples. -/
noncomputable def realEmbed {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun j ↦ x j

/-- Combine a real-part tuple and an imaginary-part tuple into a complex tuple. -/
noncomputable def joinRI {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I

/-- The closed coordinate cube of radius `R` in real `n`-space. -/
def realCube (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := Set.Icc (fun _ ↦ -R) (fun _ ↦ R)

/-- Membership in the complex cube with real and imaginary coordinates in `[-R, R]`. -/
def inCube {n : ℕ} (R : ℝ) (x : Fin n → ℂ) : Prop :=
  (∀ j, |(x j).re| ≤ R) ∧ (∀ j, |(x j).im| ≤ R)

lemma continuous_graph {n : ℕ} : Continuous (graph (n := n)) := by
  apply continuous_pi
  rintro (i | i)
  · exact continuous_apply i
  · exact Complex.continuous_exp.comp (continuous_apply i)

lemma measurable_eval_graph {n : ℕ} (P : MvPolynomial (Vars n) ℂ) :
    Measurable (fun x ↦ P.eval (graph x)) := (P.continuous_eval.comp continuous_graph).measurable

lemma joinRI_cube {n : ℕ} {R : ℝ} {x y : Fin n → ℝ} :
    inCube R (joinRI x y) ↔ x ∈ realCube n R ∧ y ∈ realCube n R := by
  simp only [inCube, joinRI, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, realCube, mem_Icc, Pi.le_def,
    abs_le, forall_and]

lemma realEmbed_cube {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) :
    inCube R (realEmbed x) ↔ x ∈ realCube n R := by
  have he : realEmbed x = joinRI x 0 := by funext j; simp [realEmbed, joinRI]
  rw [he, joinRI_cube]
  have h : (0 : Fin n → ℝ) ∈ realCube n R := ⟨fun _ ↦ neg_nonpos.mpr hR, fun _ ↦ hR⟩
  simp [h]

/-- Points in the cube where polynomial evaluation on the graph has norm at most `η`
and its `i`-th tangent derivative has norm at least `lam`. -/
noncomputable def polyEvent {n : ℕ} (P : MvPolynomial (Vars n) ℂ) (i : Fin n)
    (R η lam : ℝ) : Set (Fin n → ℂ) :=
  {x | inCube R x ∧ ‖P.eval (graph x)‖ ≤ η ∧ lam ≤ ‖(tangent i P).eval (graph x)‖}

lemma measurable_joinRI {n : ℕ} : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ joinRI p.1 p.2)
  := by
  apply measurable_pi_iff.mpr
  intro j
  unfold joinRI
  fun_prop

lemma measurableSet_polyEvent {n : ℕ} (P : MvPolynomial (Vars n) ℂ) (i : Fin n) (R η lam : ℝ) :
    MeasurableSet (polyEvent P i R η lam) := by
  have hre (j : Fin n) : Measurable (fun x : Fin n → ℂ ↦ |(x j).re|) := by fun_prop
  have him (j : Fin n) : Measurable (fun x : Fin n → ℂ ↦ |(x j).im|) := by fun_prop
  have h (f : (Fin n → ℂ) → Fin n → ℝ) (hf : ∀ j, Measurable (fun x ↦ f x j)) :
      MeasurableSet {x | ∀ j, f x j ≤ R} := by
    rw [show {x | ∀ j, f x j ≤ R} = ⋂ j, {x | f x j ≤ R} by ext x; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (hf j) measurable_const
  exact ((h _ hre).inter (h _ him)).inter
    ((measurableSet_le (measurable_eval_graph P).norm measurable_const).inter
    (measurableSet_le measurable_const (measurable_eval_graph (tangent i P)).norm))

private lemma measure_real_slice_cube {n : ℕ} (P : MvPolynomial (Vars (n + 1)) ℂ)
    (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) {R L η lam : ℝ}
    (hR : 0 ≤ R) (hL : 0 < L) (hη : 0 ≤ η) (hlam : 0 < lam)
    (hy : y ∈ realCube (n + 1) R)
    (hbound : ∀ x, inCube R x → ‖(tangent i (tangent i P)).eval (graph x)‖ ≤ L) :
    volume {x | joinRI x y ∈ polyEvent P i R η lam} ≤
      ENNReal.ofReal (8 * (1 + 8 * R * L / lam) * η / lam) * volume (realCube n R) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have hE : MeasurePreserving E := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ)
    i).symm _
  let Z (v : Fin n → ℝ) (t : ℝ) := joinRI (E (t, v)) y
  have hz (v : Fin n → ℝ) (t : ℝ) : Z v t = realLine (Z v 0) i t := by
    funext j
    change joinRI (i.insertNth t v) y j = Function.update (joinRI (i.insertNth 0 v) y) i
      ((t : ℂ) + (joinRI (i.insertNth 0 v) y i).im * Complex.I) j
    refine i.succAboveCases ?_ (fun l ↦ ?_) j
    · simp [joinRI]
    · rw [Function.update_of_ne (Fin.succAbove_ne i l)]
      simp [joinRI]
  have hm : Measurable (Function.uncurry Z) := by
    let f : ((Fin n → ℝ) × ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
      fun p ↦ (E (p.2, p.1), y)
    have hf : Measurable f := (E.measurable.comp (measurable_snd.prodMk measurable_fst)).prodMk
      measurable_const
    exact measurable_joinRI.comp hf
  let S : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ realCube n R ∧ p.2 ∈ Set.Icc (-R) R ∧
    ‖P.eval (graph (Z p.1 p.2))‖ ≤ η ∧ lam ≤ ‖(tangent i P).eval (graph (Z p.1 p.2))‖}
  have hc (v : Fin n → ℝ) (t : ℝ) : inCube R (Z v t) ↔ v ∈ realCube n R ∧ t ∈ Icc (-R) R := by
    rw [show Z v t = joinRI (i.insertNth t v) y from rfl, joinRI_cube]
    rw [and_iff_left hy]
    simp only [realCube, mem_Icc, Pi.le_def]
    rw [i.forall_iff_succAbove, i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    tauto
  have he : E ⁻¹' {x | joinRI x y ∈ polyEvent P i R η lam} = Prod.swap ⁻¹' S := by
    ext p
    rcases p with ⟨t, v⟩
    change (inCube R (Z v t) ∧ _ ∧ _) ↔ (v ∈ realCube n R ∧ t ∈ Icc (-R) R ∧ _ ∧ _)
    rw [hc]
    tauto
  rw [← hE.measure_preimage_equiv, he]
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × (Fin n → ℝ)) ≃ᵐ _) volume
    volume :=
    Measure.measurePreserving_swap
  change volume ((MeasurableEquiv.prodComm : (ℝ × (Fin n → ℝ)) ≃ᵐ _) ⁻¹' S) ≤ _
  rw [hswap.measure_preimage_equiv S]
  unfold S
  refine measure_complex_sublevel_prod volume (realCube n R) measurableSet_Icc
    (F := fun v t ↦ P.eval (graph (Z v t)))
    (F₁ := fun v t ↦ (tangent i P).eval (graph (Z v t)))
    (F₂ := fun v t ↦ (tangent i (tangent i P)).eval (graph (Z v t))) hR hL hlam hη ?_ ?_ ?_ ?_ ?_
  · exact (measurable_eval_graph P).comp hm
  · exact (measurable_eval_graph (tangent i P)).comp hm
  · intro v hv t ht
    rw [show (fun s ↦ P.eval (graph (Z v s))) =
      (fun s ↦ P.eval (graph (realLine (Z v 0) i s))) from funext (fun s ↦ congrArg (fun x ↦
        P.eval (graph x)) (hz v s)), hz v t]
    exact hasDerivAt_eval_graph (Z v 0) i t P
  · intro v hv t ht
    let Q := tangent i P
    change HasDerivAt (fun s ↦ Q.eval (graph (Z v s))) ((tangent i Q).eval (graph (Z v t))) t
    rw [show (fun s ↦ Q.eval (graph (Z v s))) =
      (fun s ↦ Q.eval (graph (realLine (Z v 0) i s))) from funext (fun s ↦ congrArg (fun x ↦
        Q.eval (graph x)) (hz v s)), hz v t]
    exact hasDerivAt_eval_graph (Z v 0) i t Q
  · intro v hv t ht
    exact hbound _ ((hc v t).2 ⟨hv, ht⟩)

/-- One common sublevel constant works for the real and complex cubes. -/
theorem measure_polyEvent_both {n : ℕ} (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (P : MvPolynomial (Vars n) ℂ) (i : Fin n) (L η lam : ℝ),
      0 < L → 0 ≤ η → 0 < lam →
      (∀ x, inCube R x → ‖(tangent i (tangent i P)).eval (graph x)‖ ≤ L) →
      volume (realEmbed ⁻¹' polyEvent P i R η lam) ≤
        ENNReal.ofReal (8 * (1 + 8 * R * L / lam) * η / lam) * K ∧
      volume (polyEvent P i R η lam) ≤
        ENNReal.ofReal (8 * (1 + 8 * R * L / lam) * η / lam) * K := by
  cases n with
  | zero => omega
  | succ n =>
    let V := volume (realCube n R)
    let W := volume (realCube (n + 1) R)
    have hV : V ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    have hW : W ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    refine ⟨V + V * W, ENNReal.add_ne_top.mpr ⟨hV, ENNReal.mul_ne_top hV hW⟩, ?_⟩
    intro P i L η lam hL hη hlam hb
    let b := ENNReal.ofReal (8 * (1 + 8 * R * L / lam) * η / lam)
    have hs (y : Fin (n + 1) → ℝ) (hy : y ∈ realCube (n + 1) R) :
      volume {x | joinRI x y ∈ polyEvent P i R η lam} ≤ b * V :=
        measure_real_slice_cube P i y hR hL hη hlam hy hb
    constructor
    · have h := hs 0 ⟨fun _ ↦ neg_nonpos.mpr hR, fun _ ↦ hR⟩
      have he : realEmbed (n := n + 1) = fun x ↦ joinRI x 0 := by
        funext x j
        simp [realEmbed, joinRI]
      rw [he]
      exact h.trans (mul_le_mul_right (le_self_add : V ≤ V + V * W) b)
    · let E := (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin
      (n + 1))) Complex.measurableEquivRealProd).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1)))
      have hE : MeasurePreserving E :=
        (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ _).comp
          (volume_preserving_arrowCongr' _ _ Complex.volume_preserving_equiv_real_prod)
      let Q := polyEvent P i R η lam
      let A := {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | joinRI p.2 p.1 ∈ Q}
      have he (x : Fin (n + 1) → ℂ) : joinRI (E x).1 (E x).2 = x := by
        funext j
        change ((x j).re : ℂ) + ((x j).im : ℂ) * Complex.I = x j
        exact Complex.re_add_im _
      have hswap : MeasurePreserving (MeasurableEquiv.prodComm : ((Fin (n + 1) → ℝ) × (Fin (n + 1) →
        ℝ)) ≃ᵐ _) volume volume := Measure.measurePreserving_swap
      have hpre : (MeasurableEquiv.prodComm.trans E.symm : _ ≃ᵐ (Fin (n + 1) → ℂ)) ⁻¹' Q = A := by
        ext p
        change E.symm (Prod.swap p) ∈ Q ↔ joinRI p.2 p.1 ∈ Q
        rw [← he (E.symm (Prod.swap p)), E.apply_symm_apply]
        rfl
      have hmap : MeasurePreserving (MeasurableEquiv.prodComm.trans E.symm) volume volume :=
        (hE.symm E).comp hswap
      rw [← hmap.measure_preimage_equiv Q, hpre]
      have hAm : MeasurableSet A := (measurableSet_polyEvent P i R η lam).preimage
        (measurable_joinRI.comp measurable_swap)
      have hAT (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (hp : p ∈ A) :
          p.1 ∈ realCube (n + 1) R :=
        (joinRI_cube.mp hp.1).2
      have h := measure_prod_le_of_sections volume volume A (realCube (n + 1) R) hAm
        measurableSet_Icc hAT (b * V) hs
      refine h.trans ?_
      change (b * V) * W ≤ b * (V + V * W)
      rw [mul_assoc]
      exact mul_le_mul_right (le_add_self : V * W ≤ V + V * W) b

end ExponentialGraph
