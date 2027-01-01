/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Schedule
public import LeanPool.FPPFluctuations.Lattice.RegSoft.Defs
public import LeanPool.FPPFluctuations.Lattice.RegPaths
public import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Probability.Independence.Basic

/-!
# The history test and its strip fields

Each summand factors through one strip, and all its coordinates are
revealed by the current column (regularity.tex, lines 381 and 397).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- A real version of the past test; all summands have finite real values almost surely. -/
@[expose] noncomputable def regHistory (μ : PtNorm 1) (t b M a₀ ε : ℝ)
    (L n : ℕ) (hL : 2 ≤ L) (hn : 1 ≤ n) (i y : ℤ) (ω : Config 1) : ℝ :=
  let h := (y : ℝ) - t * i
  ∑ j ∈ regHistoryIndices L n,
    let a := i - (regLag L n j : ℤ)
    let a' := i - (regLag L n (j + 1) : ℤ)
    let q := regLagScale μ t L n j
    let hq : 0 < q := (scaleR_spec μ (by exact_mod_cast regLag_gap_pos hL hn j) t).1
    (regSoft μ t b M h q hq a a' ω).toReal - ε * (regDeficit μ t b a₀ h q hq a a' ω).toReal

theorem regLagScale_pos (μ : PtNorm 1) (t : ℝ) {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (j : ℕ) : 0 < regLagScale μ t L n j :=
  (scaleR_spec μ (by exact_mod_cast regLag_gap_pos hL hn j) t).1

theorem regHistory_cut_le {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) (i : ℤ)
    {j k : ℕ} (hjk : j ≤ k) :
    i - (regLag L n k : ℤ) ≤ i - (regLag L n j : ℤ) :=
  sub_le_sub_left (by exact_mod_cast (regLag_strictMono hL hn).monotone hjk) _

theorem regHistory_cut_abs_sub {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) (j : ℕ) (i : ℤ) :
    |(i - (regLag L n (j + 1) : ℤ)) - (i - (regLag L n j : ℤ))| =
      ((regLag L n (j + 1) - regLag L n j : ℕ) : ℤ) := by
  have h := (regLag_strictMono hL hn).monotone (Nat.le_succ j)
  rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (regHistory_cut_le hL hn i (Nat.le_succ j)))]
  ring

private theorem reg_history_strip_factor (μ : PtNorm 1) (t b M a₀ ε h q : ℝ)
    (hq : 0 < q) (a a' : ℤ) :
    ∃ f : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → ℝ, Measurable f ∧
      ∀ ω, (regSoft μ t b M h q hq a a' ω).toReal -
        ε * (regDeficit μ t b a₀ h q hq a a' ω).toReal = f (stripRestrict (min a a') (max a a') ω)
          := by
  classical
  have hc (x z : ℤ) : ∃ f : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → EReal, Measurable f ∧
      ∀ ω, regStripCost μ t b a a' x z ω = f (stripRestrict (min a a') (max a a') ω) :=
    exists_regStripCost_measurable_eq_comp μ t b a a' x z
  choose f hf heq using hc
  let G (s : stripEdgeSet (min a a') (max a a') → ℝ≥0) : EReal :=
    ⨅ x : ℤ, ⨅ z : ℤ, ((q⁻¹ : ℝ) : EReal) * f x z s +
      ((M * |regOffset t h a x| / q ^ 2 : ℝ) : EReal)
  let Z (s : stripEdgeSet (min a a') (max a a') → ℝ≥0) : EReal :=
    ⨆ x : ℤ, ⨆ z : ℤ, max 0
      (((a₀ * |regOffset t h a' z| / q ^ 2 - 2 * a₀ * |regOffset t h a x| / q ^ 2 : ℝ) : EReal) -
        ((q⁻¹ : ℝ) : EReal) * f x z s)
  have hG : Measurable G :=
    Measurable.iInf fun x => Measurable.iInf fun z => ((hf x z).const_mul _).add_const _
  have hZ : Measurable Z := by
    unfold Z
    simp only [sub_eq_add_neg]
    exact Measurable.iSup fun x => Measurable.iSup fun z =>
      measurable_const.max (((hf x z).const_mul _).neg.const_add _)
  refine ⟨fun s => (G s).toReal - ε * (Z s).toReal,
    hG.ereal_toReal.sub (hZ.ereal_toReal.const_mul _), fun ω => ?_⟩
  simp only [regSoft, regDeficit, heq, G, Z]

theorem regHistory_stronglyMeasurable (μ : PtNorm 1) (t b M a₀ ε : ℝ)
    {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n) (i y : ℤ) :
    StronglyMeasurable[regPast i] (regHistory μ t b M a₀ ε L n hL hn i y) := by
  apply Measurable.stronglyMeasurable
  unfold regHistory
  apply Finset.measurable_fun_sum
  intro j _
  let a := i - (regLag L n j : ℤ)
  let a' := i - (regLag L n (j + 1) : ℤ)
  obtain ⟨f, hf, heq⟩ := reg_history_strip_factor μ t b M a₀ ε ((y : ℝ) - t * i)
    (regLagScale μ t L n j) (regLagScale_pos μ t hL hn j) a a'
  have hr : Measurable[regPast i] (stripRestrict (min a a') (max a a')) := by
    apply (@measurable_pi_iff _ _ _ (regPast i) _ _).mpr
    intro e
    have hei : e.val ∈ regPastEdges i := fun x hx =>
      ((e.property.1 x hx).2).trans (max_le (sub_le_self _ (Nat.cast_nonneg _))
        (sub_le_self _ (Nat.cast_nonneg _)))
    exact measurable_iff_comap_le.mpr
      (le_iSup (fun e : regPastEdges i => MeasurableSpace.comap (fun ω : Config 1 => ω e.val)
        inferInstance) ⟨e.val, hei⟩)
  have hm := hf.comp hr
  change Measurable[regPast i] (fun ω => f (stripRestrict (min a a') (max a a') ω)) at hm
  rw [← funext heq] at hm
  exact hm

theorem regHistory_iIndepFun (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b M a₀ ε : ℝ) {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (i y : ℤ) :
    let a := fun j => i - (regLag L n j : ℤ)
    let h := (y : ℝ) - t * i
    let q := regLagScale μ t L n
    let hq := regLagScale_pos μ t hL hn
    iIndepFun (fun (j : ℕ) ω =>
      (regSoft μ t b M h (q j) (hq j) (a j) (a (j + 1)) ω).toReal -
        ε * (regDeficit μ t b a₀ h (q j) (hq j) (a j) (a (j + 1)) ω).toReal) P := by
  intro a h q hq
  have hcut : Antitone a := fun _ _ hab => regHistory_cut_le hL hn i hab
  have hdisj : Pairwise fun j k => a j ≤ a (k + 1) ∨ a k ≤ a (j + 1) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact Or.inr (hcut (Nat.succ_le_of_lt hlt))
    · exact Or.inl (hcut (Nat.succ_le_of_lt hgt))
  have hf (j : ℕ) := reg_history_strip_factor μ t b M a₀ ε h (q j) (hq j) (a j) (a (j + 1))
  choose f hmf heq using hf
  simp_rw [heq]
  apply (iIndepFun_stripRestrict F P hP (fun j => min (a j) (a (j + 1)))
    (fun j => max (a j) (a (j + 1))) ?_).comp f hmf
  intro j k hjk
  simpa only [min_eq_right (hcut (Nat.le_succ j)), min_eq_right (hcut (Nat.le_succ k)),
    max_eq_left (hcut (Nat.le_succ j)), max_eq_left (hcut (Nat.le_succ k))] using hdisj hjk

end FPPLattice
