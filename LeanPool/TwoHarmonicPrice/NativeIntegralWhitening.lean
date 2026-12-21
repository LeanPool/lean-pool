/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGlobalCovariance

/-! Whiten and then recover the original noise in the original filtration. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable [Fintype ι] {X : ι → Proc Ω} {a : Cov Ω ι} {H G : Field Ω ι} {I Y : Proc Ω}

theorem AllRows.withMG (u : AllRows F P H X I) (x : VectorMG F P X a) (h : Regular F H)
    (y : Martingale Y F P) (y2 : ∀ t, MemLp (Y t) 2 P) (b : Regular F G)
    (q : ∀ i, Cross F P (X i) Y (area (fun t ω => G t ω i))) :
    Cross F P I Y (area (pairField H G)) := by
  apply mg_of_cuts
  intro T
  have z (i : ι) : Cross F P (X i) (cut T Y) (columns G T i) :=
    ((q i).flip.stop (x.mg i) y2 (x.sq i) y T).flip
  obtain ⟨K, hk, hb⟩ := b.bound
  have e :=
    (u T).product x h (native_martingale_deterministic_stop y T) (fun t => y2 _) b.cont hk hb
      z
  simpa only [Cross, cut, min_self] using! e

variable [DecidableEq ι]
/-- The constant identity covariance density on the vector index set. -/
def eye (Ω ι : Type*) [DecidableEq ι] : Cov Ω ι := fun _ _ i j => if i = j then 1 else 0

theorem area_zero (a : Proc Ω) : area a 0 = 0 := by
  ext ω
  simp [area]

omit [Fintype ι] in
theorem area_eye (i j : ι) (t : ℝ≥0) (ω : Ω) :
    area (entry (eye Ω ι) i j) t ω = if i = j then (t : ℝ) else 0 := by
  by_cases h : i = j <;> simp [area, entry, eye, h]

theorem contract_eye (H : Field Ω ι) : contract (eye Ω ι) H = H := by
  funext t ω j
  simp [contract, eye]

/-- Extracts a row from a time- and sample-dependent matrix field. -/
def matRow (S : ℝ≥0 → Ω → Matrix ι ι ℝ) (i : ι) : Field Ω ι := fun t ω => S t ω i

theorem whiten_reconstruct (x : VectorMG F P X a) (S D : ℝ≥0 → Ω → Matrix ι ι ℝ)
    (s : ∀ i, Regular F (matRow S i)) (d : ∀ i, Regular F (matRow D i))
    (factor : ∀ t ω, a t ω = (S t ω * (S t ω).transpose : Matrix ι ι ℝ))
    (left : ∀ t ω, D t ω * S t ω = 1) :
    ∃ W : ι → Proc Ω,
      VectorMG F P W (eye Ω ι) ∧
        (∀ i j, Cross F P (W i) (X j) (area (fun t ω => S t ω j i))) ∧
          ∀ i, AllRows F P (matRow S i) W (X i) := by
  choose W hw using fun i => allRows_exists x (d i)
  have c (j : ι) (t : ℝ≥0) (ω : Ω) (i : ι) : contract a (matRow D j) t ω i = S t ω i j := by
    change ∑ k, D t ω j k * a t ω k i = _
    rw [factor]
    change (D t ω * (S t ω * (S t ω).transpose)) j i = _
    rw [← Matrix.mul_assoc, left, Matrix.one_mul, Matrix.transpose_apply]
  have q (i j : ι) : Cross F P (W i) (X j) (area (fun t ω => S t ω j i)) := by
    simpa only [c] using (hw i).input x (d i) j
  have we (i j : ι) :
    pairField (matRow D i) (contract a (matRow D j)) = entry (eye Ω ι) i j := by
    funext t ω
    simp only [pairField, c]
    change (D t ω * S t ω) i j = _
    rw [left, Matrix.one_apply]
    rfl
  have wc : VectorMG F P W (eye Ω ι) := by
    refine
      ⟨fun i => (hw i).mg, ?_, fun i => (hw i).zero, ?_, fun _ _ => measurable_const,
        ⟨1, zero_le_one, ?_⟩, fun _ _ _ => continuous_const⟩
    · exact ae_all_iff.mpr fun i => (hw i).cont
    · intro i j
      rw [← we]
      exact (hw i).pair (hw j) x (d i) (d j)
    · intro t ω i j
      by_cases h : i = j <;> simp [eye, h]
  refine ⟨W, wc, q, fun i => ?_⟩
  obtain ⟨J, hj⟩ := allRows_exists wc (s i)
  have r : pairField (matRow S i) (matRow S i) = entry a i i := by
    funext t ω
    unfold entry
    rw [factor]
    rfl
  have jj := hj.pair hj wc (s i) (s i)
  rw [contract_eye, r] at jj
  have ji := hj.withMG wc (s i) (x.mg i) (x.sq i) (s i) (fun j => q j i)
  rw [r] at ji
  have eq (t : ℝ≥0) : J t =ᵐ[P] X i t :=
    cross_same jj (x.cov i i) ji hj.zero (x.zero i) (area_zero _) (area_zero _) (area_zero _)
      rfl rfl
  intro T
  have u := hj T
  have v (t : ℝ≥0) : cut T J t =ᵐ[P] cut T (X i) t := eq _
  have g (t : ℝ≥0) := x.sq i (min t T)
  refine
    ⟨native_martingale_deterministic_stop (x.mg i) T,
      x.cont.mono fun ω h => (h i).comp (continuous_id.min continuous_const),
      (v 0).symm.trans u.zero, g, u.gs, fun t => ?_⟩
  have e : (g t).toLp (cut T (X i) t) = (u.sq t).toLp (cut T J t) :=
    Lp.ext ((g t).coeFn_toLp.trans ((v t).symm.trans (u.sq t).coeFn_toLp.symm))
  rw [e]
  exact u.approx t

end Bridge
end C201.AppendixB.Path
