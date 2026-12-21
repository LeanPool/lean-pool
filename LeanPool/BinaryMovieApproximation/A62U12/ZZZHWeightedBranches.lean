/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZGWorkAssembly

/-! Positive family weights rescale the harmonic function and terminal score
together; original starts and every conditioned hazard are unchanged.
Different colors may have different finite mark alphabets. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Palm A62U12.Flow A62U12.Mark A62U12.Work A62U12.Physical
variable {X : Type*} [Fintype X]
/-- Rescale both the harmonic potential and the exit source by the same positive weight. -/
def weightBranch (D : Branch X) (s : ℝ) (hs : 0 < s) : Branch X where
  toClock := D.toClock
  h i := s * D.h i
  b i := s * D.b i
  pos i := mul_pos hs (D.pos i)
  exitNonneg i := mul_nonneg hs.le (D.exitNonneg i)
  harmonic i := by
    have eq := D.harmonic i
    simp only [Clock.res,act] at eq ⊢
    simp_rw [mul_left_comm _ s,←Finset.mul_sum]
    linear_combination s * eq
theorem weighted_entry (D : Branch X) (s p : ℝ) (hs : 0 < s) (i : X) :
    (weightBranch D s hs).start i/(s*p)=D.start i/p := by
  simp [Branch.start,weightBranch];field_simp
theorem weighted_exit (D : Branch X) (s : ℝ) (hs : 0 < s) (i : X) :
    (weightBranch D s hs).exit i=D.exit i := by
  simp only [Branch.exit,weightBranch];field_simp [hs.ne',(D.pos i).ne']
theorem weighted_inside (D : Branch X) (s : ℝ) (hs : 0 < s) (i j : X) :
    (weightBranch D s hs).inside i j=D.inside i j := by
  simp only [Branch.inside,tilt,weightBranch];field_simp [hs.ne',(D.pos i).ne']
variable [DecidableEq X] in
theorem weighted_generator (D : Branch X) (s : ℝ) (hs : 0 < s) :
    doobQ (weightBranch D s hs)=doobQ D := by
  ext x y;simp [doobQ,weighted_inside,weighted_exit]
variable {C W : Type*} [Fintype C] [DecidableEq C] [Fintype W]
    {M : C → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
/-- Joint mass of a class and its mark, factoring into class weight and conditional mark
marginal. -/
def joint (w : C → ℝ) (g : (i : C) → ℝ → M i → ℝ) (q : Sigma M) :=
  w q.1 * target (g q.1) q.2
variable (B J : ℕ) {a : ℝ} (D : C → Finset ℝ) (g : (i : C) → ℝ → M i → ℝ) (ha : 0 < a)
  (G : ∀ i, Guarantees B J (D i) (g i) a) (low : ∀ i m, a ≤ target (g i) m) (w : C → ℝ)
  (hw : ∀ i, 0 < w i) (R : Register W (Sigma M) (joint w g))
/-- Assemble class-specific physical branches into one register machine with tagged marks. -/
def combine : Machine W (Sigma M) (Fin (J+1)) (Nets (widthN B) (Sigma M) J) where
  D q l := weightBranch (physicalBranch B J (D q.1) (g q.1) ha (G q.1) q.2 l) (w q.1) (hw q.1)
  mark := R.m
  p := joint w g
  ppos q := mul_pos (hw q.1) (ha.trans_le (low q.1 q.2))
  weights q := by
    simp only [Branch.start,weightBranch,joint,mul_left_comm _ (w q.1),←Finset.mul_sum]
    exact congrArg (w q.1 * ·) (mark_weights B J (D q.1) (g q.1) ha (G q.1) q.2)
  reg := R.R
  reg0 := R.r0
  row1 := R.r1
  ν := R.ν
  nu0 := R.ν0
  nu1 := R.ν1
  inv := R.inv
  markLaw := R.fiber
theorem combined_density (u : W) (t : ℝ) :
    let A := combine B J D g ha G low w hw R
    (∑ l,
        ∑ x,
          ∑ y,
            A.entry u l x * NormedSpace.exp (t • doobQ (A.D (A.mark u) l)) x y *
              (A.D (A.mark u) l).exit y) =
      conditionalExit B J (D (R.m u).1) (g (R.m u).1) ha (G (R.m u).1) (R.m u).2 t := by
  dsimp only
  simp only [Machine.entry, combine, joint, weighted_entry, weighted_generator, weighted_exit,
    conditionalExit]
end A62U12.Family
