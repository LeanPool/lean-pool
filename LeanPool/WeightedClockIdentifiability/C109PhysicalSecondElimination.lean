/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.C109PhysicalFirstElimination

/-! Physical Section 7.2 joint numerator rows. The zero elimination branches remain live. -/

@[expose] public section

namespace C109DRE20.PhysicalSecondElimination

open Polynomial
open CXS6106n.ObservationSeparation
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.PhysicalJointPair
open C109DRE20.PhysicalFirstElimination
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.Compatible31NumeratorSources

noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Literal source h_i=a_i v+b_i, with the source's fixed five-edge order. -/
def sourceA : Fin 5 → ℝ := ![0,0,0,1,1]
/-- Constant terms of the affine potential chart in the five-edge source order. -/
def sourceB (r : ℝ) : Fin 5 → ℝ := ![1,r,r-1,0,1-r]

/-- First chart coordinate recovered from the reduced linear equation. -/
def sourceRecoveredR (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  -sourceM d x / sourceEll d x

/-- Quadratic coefficient of the source pair polynomial, independent of the
first chart coordinate. -/
def sourceJA (d : ObservationTable (Fin 5)) (x q z : ℝ)
    (i j : Fin 5) : Polynomial ℝ :=
  C (gap d j * sourceA i ^ 2) * numeratorMatrix d x q z i j +
  C (gap d i * sourceA j ^ 2) * numeratorMatrix d x q z j i -
  C (pairK d i j * sourceA i * sourceA j) * denominator d x

/-- Coefficient of the linear term in the source pair polynomial in the chart coordinate. -/
def sourceJB (d : ObservationTable (Fin 5)) (x q z r : ℝ)
    (i j : Fin 5) : Polynomial ℝ :=
  C (2 * gap d j * sourceA i * sourceB r i) * numeratorMatrix d x q z i j +
  C (2 * gap d i * sourceA j * sourceB r j) * numeratorMatrix d x q z j i -
  C (pairK d i j * (sourceA i * sourceB r j + sourceA j * sourceB r i)) *
    denominator d x

/-- Constant term in the source pair polynomial in the chart coordinate. -/
def sourceJC (d : ObservationTable (Fin 5)) (x q z r : ℝ)
    (i j : Fin 5) : Polynomial ℝ :=
  C (gap d j * sourceB r i ^ 2) * numeratorMatrix d x q z i j +
  C (gap d i * sourceB r j ^ 2) * numeratorMatrix d x q z j i -
  C (pairK d i j * sourceB r i * sourceB r j) * denominator d x

/-- Pair polynomial after inserting the affine potential chart. -/
def sourceJ (d : ObservationTable (Fin 5)) (x q z r : ℝ)
    (i j : Fin 5) (v : ℝ) : Polynomial ℝ :=
  sourceJA d x q z i j * C v ^ 2 +
  sourceJB d x q z r i j * C v + sourceJC d x q z r i j

/-- Linear coefficient obtained by eliminating the quadratic term from rows 03 and 04. -/
def sourceLambda (d : ObservationTable (Fin 5)) (x q z r : ℝ) : Polynomial ℝ :=
  sourceJA d x q z 0 3 * sourceJB d x q z r 0 4 -
  sourceJA d x q z 0 4 * sourceJB d x q z r 0 3

/-- Constant coefficient obtained by eliminating the quadratic term from rows 03 and 04. -/
def sourceMu (d : ObservationTable (Fin 5)) (x q z r : ℝ) : Polynomial ℝ :=
  sourceJA d x q z 0 3 * sourceJC d x q z r 0 4 -
  sourceJA d x q z 0 4 * sourceJC d x q z r 0 3

/-- Literal source (20.16) polynomial, with no inverse of lambda. -/
def sourceF (d : ObservationTable (Fin 5)) (x q z r : ℝ)
    (i j : Fin 5) : Polynomial ℝ :=
  sourceJA d x q z i j * sourceMu d x q z r ^ 2 -
  sourceJB d x q z r i j * sourceMu d x q z r * sourceLambda d x q z r +
  sourceJC d x q z r i j * sourceLambda d x q z r ^ 2

/-- The source's two J rows eliminate the quadratic v term without division. -/
theorem lambda_mu_of_two_J (a3 b3 c3 a4 b4 c4 v : ℝ)
    (h3 : a3 * v ^ 2 + b3 * v + c3 = 0)
    (h4 : a4 * v ^ 2 + b4 * v + c4 = 0) :
    (a3*b4-a4*b3)*v+(a3*c4-a4*c3)=0 := by
  calc
    (a3*b4-a4*b3)*v+(a3*c4-a4*c3) =
      a3*(a4*v^2+b4*v+c4)-a4*(a3*v^2+b3*v+c3) := by ring
    _ = 0 := by rw [h3,h4]; ring

/-- Source (20.16) is an identity at zero lambda too. -/
theorem F_identity (a b c lam mu v : ℝ) :
    a*mu^2-b*mu*lam+c*lam^2 =
      lam^2*(a*v^2+b*v+c)-
      (lam*v+mu)*(a*(lam*v-mu)+b*lam) := by ring

theorem F_zero_of_J (a b c lam mu v : ℝ)
    (hJ : a * v ^ 2 + b * v + c = 0) (hlin : lam * v + mu = 0) :
    a*mu^2-b*mu*lam+c*lam^2=0 := by
  rw [F_identity, hJ, hlin]
  ring

/-- The actual full-network potential has the source's five affine chart
coordinates, with the measured gap guard providing its nonzero scale. -/
theorem physicalH_affine (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0) :
    physicalH m 0 ≠ 0 ∧
    ∀ i : Fin 5, physicalH m i = physicalH m 0 *
      (sourceA i * physicalV m + sourceB (physicalR m) i) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := physicalH_normalized_chart D m hc hflat hg0
  refine ⟨h0, ?_⟩
  intro i
  fin_cases i
  · simp [sourceA,sourceB]
  · simpa [sourceA,sourceB] using h1
  · simpa [sourceA,sourceB] using h2
  · simpa [sourceA,sourceB] using h3
  · have h4' : physicalH m 4 =
        physicalH m 0 * (physicalV m + (1 - physicalR m)) := by
      calc
        physicalH m 4 = physicalH m 0 * (physicalV m - physicalR m + 1) := h4
        _ = physicalH m 0 * (physicalV m + (1 - physicalR m)) := by ring
    simpa [sourceA,sourceB] using h4'

/-- Evaluation of the checker J source equals D0 times the cleared pair row
after substituting the source affine potential chart. -/
theorem sourceJ_eval_of_numerator (d : ObservationTable (Fin 5))
    (B : Matrix (Fin 5) (Fin 5) ℝ) (x q z u r v : ℝ)
    (hn : NumeratorNecessity d B x q z u) (i j : Fin 5) :
    (sourceJ d x q z r i j v).eval u =
      (denominator d x).eval u *
        (B i j * gap d j * (sourceA i*v+sourceB r i) ^ 2 +
         B j i * gap d i * (sourceA j*v+sourceB r j) ^ 2 -
         pairK d i j * (sourceA i*v+sourceB r i) *
           (sourceA j*v+sourceB r j)) := by
  simp only [sourceJ,sourceJA,sourceJB,sourceJC, eval_add,eval_sub,
    eval_mul,eval_pow,eval_C,hn.numerator_eq]
  ring

/-- Every actual compatible physical competitor satisfies each source J row;
no elimination coefficient is inverted here. -/
theorem physical_sourceJ_zero (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0)
    (x q z u : ℝ)
    (hn : NumeratorNecessity D.normalized m.B x q z u)
    (i j : Fin 5) (hij : i ≠ j) :
    (sourceJ D.normalized x q z (physicalR m) i j (physicalV m)).eval u=0 := by
  obtain ⟨h0,hchart⟩ := physicalH_affine D m hc hflat hg0
  have hp := compatible31_physical_joint_pair_residual D m hc hflat i j hij
  rw [hchart i,hchart j] at hp
  have hrow :
      m.B i j * gap D.normalized j *
          (sourceA i*physicalV m+sourceB (physicalR m) i)^2 +
        m.B j i * gap D.normalized i *
          (sourceA j*physicalV m+sourceB (physicalR m) j)^2 -
        pairK D.normalized i j *
          (sourceA i*physicalV m+sourceB (physicalR m) i) *
          (sourceA j*physicalV m+sourceB (physicalR m) j)=0 := by
    have hs : (physicalH m 0)^2 *
        (m.B i j * gap D.normalized j *
          (sourceA i*physicalV m+sourceB (physicalR m) i)^2 +
         m.B j i * gap D.normalized i *
          (sourceA j*physicalV m+sourceB (physicalR m) j)^2 -
         pairK D.normalized i j *
          (sourceA i*physicalV m+sourceB (physicalR m) i) *
          (sourceA j*physicalV m+sourceB (physicalR m) j))=0 := by
      calc
        _ = m.B i j * gap D.normalized j *
              (physicalH m 0 *
                (sourceA i*physicalV m+sourceB (physicalR m) i))^2 +
            m.B j i * gap D.normalized i *
              (physicalH m 0 *
                (sourceA j*physicalV m+sourceB (physicalR m) j))^2 -
            pairK D.normalized i j *
              (physicalH m 0 *
                (sourceA i*physicalV m+sourceB (physicalR m) i)) *
              (physicalH m 0 *
                (sourceA j*physicalV m+sourceB (physicalR m) j)) := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 h0)
  rw [sourceJ_eval_of_numerator D.normalized m.B x q z u
    (physicalR m) (physicalV m) hn i j,hrow]
  ring

/-- The source's lambda and mu row is necessary without a lambda guard. -/
theorem physical_sourceLambdaMu_zero (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0)
    (x q z u : ℝ)
    (hn : NumeratorNecessity D.normalized m.B x q z u) :
    (sourceLambda D.normalized x q z (physicalR m)).eval u * physicalV m +
      (sourceMu D.normalized x q z (physicalR m)).eval u=0 := by
  have h03 := physical_sourceJ_zero D m hc hflat hg0 x q z u hn 0 3 (by decide)
  have h04 := physical_sourceJ_zero D m hc hflat hg0 x q z u hn 0 4 (by decide)
  simp only [sourceJ,eval_add,eval_mul,eval_pow,eval_C] at h03 h04
  have h := lambda_mu_of_two_J
    ((sourceJA D.normalized x q z 0 3).eval u)
    ((sourceJB D.normalized x q z (physicalR m) 0 3).eval u)
    ((sourceJC D.normalized x q z (physicalR m) 0 3).eval u)
    ((sourceJA D.normalized x q z 0 4).eval u)
    ((sourceJB D.normalized x q z (physicalR m) 0 4).eval u)
    ((sourceJC D.normalized x q z (physicalR m) 0 4).eval u)
    (physicalV m) h03 h04
  simpa only [sourceLambda,sourceMu,eval_sub,eval_mul] using h

/-- All selected J-elimination source rows vanish for the actual compatible
physical competitor, including lambda=mu=0. -/
theorem physical_sourceF_zero (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0)
    (x q z u : ℝ)
    (hn : NumeratorNecessity D.normalized m.B x q z u)
    (i j : Fin 5) (hij : i ≠ j) :
    (sourceF D.normalized x q z (physicalR m) i j).eval u=0 := by
  have hJ := physical_sourceJ_zero D m hc hflat hg0 x q z u hn i j hij
  have hlin := physical_sourceLambdaMu_zero D m hc hflat hg0 x q z u hn
  simp only [sourceJ,eval_add,eval_mul,eval_pow,eval_C] at hJ
  have h := F_zero_of_J
    ((sourceJA D.normalized x q z i j).eval u)
    ((sourceJB D.normalized x q z (physicalR m) i j).eval u)
    ((sourceJC D.normalized x q z (physicalR m) i j).eval u)
    ((sourceLambda D.normalized x q z (physicalR m)).eval u)
    ((sourceMu D.normalized x q z (physicalR m)).eval u)
    (physicalV m) hJ hlin
  simpa only [sourceF,eval_add,eval_sub,eval_mul,eval_pow] using h

/-- Division by ell is used only to recover the source's first chart coordinate.
No zero-ell branch is discarded by this theorem. -/
theorem physicalR_eq_sourceRecoveredR (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0)
    (x q z u : ℝ)
    (hn : NumeratorNecessity D.normalized m.B x q z u)
    (hell : sourceEll D.normalized x ≠ 0) :
    physicalR m = sourceRecoveredR D.normalized x := by
  have h := physical_first_elimination_of_numerator D m hc hflat hg0 x q z u hn
  unfold sourceRecoveredR
  apply (eq_div_iff hell).2
  nlinarith [h]

/-- The source's recorded J/F row is physically necessary on the protected
ell-nonzero reconstruction branch; lambda itself need not be nonzero. -/
theorem physical_sourceF_recovered_zero (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0)
    (x q z u : ℝ)
    (hn : NumeratorNecessity D.normalized m.B x q z u)
    (hell : sourceEll D.normalized x ≠ 0)
    (i j : Fin 5) (hij : i ≠ j) :
    (sourceF D.normalized x q z (sourceRecoveredR D.normalized x) i j).eval u=0 := by
  rw [← physicalR_eq_sourceRecoveredR D m hc hflat hg0 x q z u hn hell]
  exact physical_sourceF_zero D m hc hflat hg0 x q z u hn i j hij

/-- Actual raw31-compatible positive connected models force every selected
J-elimination row, with only the source's protected ell guard. -/
theorem compatible31_sourceF_recovered_zero
    (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : prod D.normalized 0 1 ≠ 0)
    (hp03 : prod D.normalized 0 3 ≠ 0)
    (hp13 : prod D.normalized 1 3 ≠ 0)
    (hp04 : prod D.normalized 0 4 ≠ 0)
    (hp14 : prod D.normalized 1 4 ≠ 0)
    (hg0 : gap D.normalized 0 ≠ 0)
    (hell : sourceEll D.normalized (m.B 0 1) ≠ 0)
    (i j : Fin 5) (hij : i ≠ j) :
    (sourceF D.normalized (m.B 0 1)
      (m.B 1 3 / m.B 0 3) (m.B 1 4 / m.B 0 4)
      (sourceRecoveredR D.normalized (m.B 0 1)) i j).eval (m.B 0 3)=0 := by
  have hn := compatible31_numerator_parametrization_and_sources D m hc hflat
    hp01 hp03 hp13 hp04 hp14
  exact physical_sourceF_recovered_zero D m hc hflat hg0 _ _ _ _ hn hell i j hij


end
end C109DRE20.PhysicalSecondElimination
