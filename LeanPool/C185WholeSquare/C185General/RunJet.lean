/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Physical
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Run Jet in general
-/

@[expose] public section
noncomputable section
open C185Grade C185Physical MeasureTheory Polynomial Set
namespace C185General
/-- A polynomial approximates `f` with absolute error bounded by a multiple of `s ^ 5`. -/
def Fits (r : ℝ) (f : ℝ → ℝ) (p : ℝ[X]) := ∃ C : ℝ, 0≤C ∧ ∀ s, 0<s → s≤1 → s≤r →
  |f s-p.eval s|≤C*s^5
/-- The run mass polynomial through degree four, including the slack correction. -/
def runPoly {m} (w : Word m) (μ : Measure ℝ) (c : ℝ) : ℝ[X] :=
  if m=0 then 1 else if e w≤4 then C (alpha w μ c)*X^(e w) -
    (if exceptional w then C (alpha mate μ c/3)*X^4 else 0) else 0
private theorem empty_raw (w : Word 0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    raw (rel w) μ s=1 := by
  have E : cone (rel w) s=Set.univ := Set.eq_univ_of_forall fun x i j ⟨e,_⟩ => Fin.elim0 e
  rw [raw,E,probReal_univ]
/-- All connected positive words, including the two reflected exceptional cubic words.
A high-cost or long word is not an extra required parameter. -/
theorem run_fits {m} (w : Word m) {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r : ℝ} (H : LinearTail μ c r) : Fits r (raw (rel w) μ) (runPoly w μ c) := by
  by_cases hm : m=0
  · subst m;exact ⟨0,le_rfl,fun s _ _ _ => by simp [runPoly,empty_raw]⟩
  let A := amplitude (d w) c
  let U : ℝ := A*Fintype.card (Fin (m+1))*max c 1
  have ha : 0≤A := Finset.prod_nonneg fun i _ => by unfold weight;split <;> linarith [H.slope]
  have hu : 0≤U := by dsimp [U];positivity
  by_cases hi : e w≤4
  · by_cases ex : exceptional w
    · refine ⟨0,le_rfl,?_⟩;intro s hs h1 hr
      obtain ⟨ec,p⟩ := exceptional_formula w ex H hs h1 hr
      simp [runPoly,hm,ex,ec,p,exceptional_leading w ex H];ring_nf
    · by_cases lo : e w<4
      · have T := (subcritical_tight_or_exception w lo).resolve_right ex
        exact ⟨0,le_rfl,fun s hs h1 hr => by simp [runPoly,hm,hi,ex,exact_tight w T H hs h1 hr]⟩
      · have ec : e w=4 := by omega
        refine ⟨U,hu,?_⟩;intro s hs h1 hr
        obtain ⟨n,b,_,_⟩ := physical_expansion (profile w) H hs h1 hr
        change 0 ≤ alpha w μ c*s^(e w)-raw (rel w) μ s at n
        change alpha w μ c*s^(e w)-raw (rel w) μ s≤U*s^(e w+1) at b
        simp only [runPoly,ite_eq_right hm,ite_eq_left hi,ite_eq_right ex,sub_zero,eval_mul,
          eval_C,eval_pow,eval_X]
        rw [abs_sub_comm,abs_of_nonneg n];simpa only [ec] using b
  · refine ⟨A,ha,?_⟩;intro s hs h1 hr
    have b := (physical_expansion (profile w) H hs h1 hr).2.2.2
    change raw (rel w) μ s≤A*s^(e w) at b
    simpa [runPoly,hm,hi,abs_of_nonneg (show 0≤raw (rel w) μ s from measureReal_nonneg)] using
      b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h1 (by omega : 5≤e w)) ha)
end C185General
