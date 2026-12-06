/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interface.Ternary

public import LeanPool.C185WholeSquare.C185General.RunJet

/-!
# Cells in general
-/

@[expose] public section
noncomputable section
open Set C185Grade C185Physical MeasureTheory Polynomial
namespace C185General
private theorem product_fit {r} {f g : ℝ → ℝ} {p q : ℝ[X]} (F : Fits r f p) (G : Fits r g q)
    (hg : ∀ s, |g s| ≤ 1) : Fits r (fun s => f s*g s) (p*q) := by
  obtain ⟨a,ha,fa⟩ := F;obtain ⟨b,hb,gb⟩ := G
  have cont : Continuous (fun x : ℝ => |p.eval x|) := p.continuous.abs
  obtain ⟨M,bd⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=1)).bddAbove_image cont.continuousOn
  refine ⟨a+|M| *b,by positivity,?_⟩;intro s hs h1 hr
  have bound : |p.eval s|≤|M| := (bd (mem_image_of_mem _ ⟨hs.le,h1⟩)).trans (le_abs_self _)
  rw [eval_mul,show f s*g s-p.eval s*q.eval s=(f s-p.eval s)*g s+p.eval s*(g s-q.eval s) by ring]
  apply (abs_add_le ..).trans;rw [abs_mul,abs_mul,add_mul,mul_assoc]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hg s)).trans (fa s hs h1 hr))
    (mul_le_mul bound (gb s hs h1 hr) (abs_nonneg _) (abs_nonneg _))

/-- Decode the first orientation as `true` and every other letter as `false`. -/
def decode {m} (a : Cell m) : Word m := fun i => decide (a i = C185Ternary.first)
private theorem decode_eq {m} (a : Cell m) (h : ∀ i, a i ≠ 0) : letters (decode a)=a := by
  obtain ⟨w,rfl⟩ := represents a h
  congr 1;funext i;cases g : w i <;> simp [decode,letters,g]

/-- An unselected edge splits independent site sets. Keeping the full product instead
of explicitly truncating it leaves all coefficients of degree zero through four unchanged. -/
def testPoly (μ : Measure ℝ) (c : ℝ) {m} (a : Cell m) : ℝ[X] :=
  if h : ∃ k, a k = C185Ternary.blank then
    testPoly μ c (leftPart a h.choose)*testPoly μ c (rightPart a h.choose)
  else runPoly (decode a) μ c
termination_by m
decreasing_by all_goals have := h.choose.isLt;omega

/-- The cylinder mass polynomial obtained by inverting the wildcard test polynomials. -/
def cellPoly (μ : Measure ℝ) (c : ℝ) {m} (y : Cell m) : ℝ[X] :=
  ∑ a : Cell m, C (signed y a)*testPoly μ c a

theorem test_fits {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ} (H
  : LinearTail μ c r) :
    ∀ m (a : Cell m), Fits r (raw (arrows a) μ) (testPoly μ c a) := by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a;rw [testPoly]
    split
    next h =>
      let k := h.choose
      have eq := gap_factor a k h.choose_spec μ
      rw [funext eq]
      apply product_fit (ih _ k.isLt _) (ih _ (by have := k.isLt;omega) _)
      intro s;rw [abs_of_nonneg (show 0≤raw _ μ s from measureReal_nonneg)]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    next h =>
      have eq := decode_eq a (fun i hi => h ⟨i,hi⟩)
      simpa only [rel,eq] using run_fits (decode a) H

/-- Physical full ternary cell probability, not a positive cylinder probability.
The finite signed recipe works for unequal slopes, atomless exact-linear materials,
arbitrary block lengths, measured zeros, and possible zero fourth coefficients. -/
theorem cell_fits {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : LinearTail μ c r) {m} (y : Cell m) :
    Fits r (fun s => C185Square.cellMass m μ s y) (cellPoly μ c y) := by
  choose K hn b using test_fits H m
  refine ⟨∑ a, |signed y a| *K a,Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hn i),?_⟩
  intro s hs h1 hr
  dsimp only
  rw [ternary_inversion (C185Square.cellMass m μ s) y]
  simp only [cellPoly,eval_finsetSum,eval_mul,eval_C,←Finset.sum_sub_distrib,←mul_sub,
    Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum;intro a _
  rw [abs_mul,physical_test a H h1,mul_assoc];exact mul_le_mul_of_nonneg_left (b a s hs h1 hr)
    (abs_nonneg _)
end C185General
