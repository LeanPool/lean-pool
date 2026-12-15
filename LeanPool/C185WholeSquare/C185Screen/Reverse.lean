/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Replica

/-!
# Single-letter replacement

Construct a normalized kernel from the buffer and compute the replacement law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace C185Screen
variable {Ω W V C : Type*} [MeasurableSpace Ω] [Fintype W] [Fintype C] [DecidableEq C]
/-- Conditional law of the omitted letter given the buffer, with a default at zero mass. -/
def kernel (P : Measure Ω) (f : Ω → W) (g : Ω → C) (d : C) (w : W) (a : C) : ℝ :=
  if P.real (fiber f w) = 0 then if a=d then 1 else 0
  else P.real (fiber g a ∩ fiber f w) / P.real (fiber f w)
omit [Fintype W] in
theorem kernel_rows (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → W) (g : Ω → C)
    (hg : ∀ a, MeasurableSet (fiber g a)) (d : C) : C185Fine.Rows (kernel P f g d) := by
  classical
  intro w
  by_cases h : P.real (fiber f w)=0
  · constructor
    · intro y
      rw [kernel, ite_eq_left h]
      split <;> norm_num
    · simp [kernel, h]
  · constructor
    · intro y
      rw [kernel, ite_eq_right h]
      positivity
    · have H := sum_measureReal_preimage_singleton (μ := P.restrict (fiber f w))
        Finset.univ (f := g) (fun a _ => hg a)
      change (∑ a, (P.restrict (fiber f w)).real (fiber g a)) = _ at H
      simp only [measureReal_restrict_apply (hg _), Finset.coe_univ, preimage_univ,
        measureReal_restrict_apply_univ] at H
      simp [kernel, h, ← Finset.sum_div, H]
/-- Pair the buffer and the exterior statistic from one configuration. -/
def keep (f : Ω → W) (v : Ω → V) (x : Ω) := (f x,v x)
/-- Read the buffer, exterior statistic, and omitted letter from the first replica. -/
def obs (f : Ω → W) (v : Ω → V) (g : Ω → C) (z : Ω × Ω) := (keep f v z.1,g z.1)
/-- Keep the first replica’s buffer and exterior and use the second replica’s letter. -/
def fresh (f : Ω → W) (v : Ω → V) (g : Ω → C) (z : Ω × Ω) := (keep f v z.1,g z.2)
variable (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → W) (v : Ω → V) (g : Ω → C)
variable (hf : ∀ w, MeasurableSet (fiber f w))
    (hv : ∀ a, MeasurableSet (fiber v a)) (hg : ∀ a, MeasurableSet (fiber g a))
include hf hv hg in
omit [Fintype C] in
theorem fresh_law (d : C) (y : (W × V) × C) :
    C185Collar.law (joint P f) (fresh f v g) y =
    C185Collar.law P (keep f v) y.1 * kernel P f g d y.1.1 y.2 := by
  classical
  rcases y with ⟨⟨w,b⟩,a⟩
  let A := fiber f w ∩ fiber v b
  let B := fiber g a
  have fa : fiber (keep f v) (w,b) = A := by ext x; simp [fiber,A,keep]
  have eq : fiber (fresh f v g) ((w,b),a) = A ×ˢ B := by ext z; simp [fiber,A,B,fresh,keep]
  change (joint P f).real (fiber _ _) = P.real (fiber _ _) * _
  rw [fa,eq,joint_rect P f A B ((hf w).inter (hv b)) (hg a),Finset.sum_eq_single w]
  · have he : A ∩ fiber f w = A := inter_eq_left.mpr inter_subset_left
    rw [he]
    by_cases h : P.real (fiber f w)=0
    · have nn : 0 ≤ P.real A := measureReal_nonneg
      have ha := measureReal_mono (μ := P) (show A ⊆ fiber f w from inter_subset_left)
      simp [h,show P.real A=0 by linarith]
    · simp [kernel,h,B,div_eq_mul_inv]; ring
  · intro b' _ ne
    have eqA : A ∩ fiber f b' = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx; exact ne (hx.2.symm.trans hx.1.1)
    simp [eqA]
  · simp
include hf hv hg in
omit [Fintype C] [DecidableEq C] in
theorem obs_law (y : (W × V) × C) : C185Collar.law (joint P f) (obs f v g) y =
    C185Collar.law P (fun x => (keep f v x,g x)) y := by
  rcases y with ⟨⟨w,b⟩,a⟩
  let A := (fiber f w ∩ fiber v b) ∩ fiber g a
  have h : fiber (obs f v g) ((w,b),a) = A ×ˢ univ := by ext z; simp [fiber,obs,keep,A]
  have h' : fiber (fun x => (keep f v x,g x)) ((w,b),a) = A := by ext z; simp [fiber,keep,A]
  change (joint P f).real (fiber _ _) = P.real (fiber _ _)
  rw [h,h']; exact (replica_marginals P f hf A (((hf w).inter (hv b)).inter (hg a))).1
end C185Screen
