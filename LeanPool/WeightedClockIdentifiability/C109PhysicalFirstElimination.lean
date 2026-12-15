/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalJointPair

/-! First source §7.1 joint-pair elimination for one actual compatible physical
competitor. The incidence chart is obtained from the actual controlled edges;
no fitted potential, division by ell, or uniqueness conclusion is introduced. -/

@[expose] public section

namespace C109DRE20.PhysicalFirstElimination

open Matrix
open CXS6106n.ActualTwoPort29
open CXS6106n.ActualTwoPort29.PhysicalTwoPort
open CXS6106n.ActualRankOneOrigin
open CXS6106n.TwoPortPhysical
open CXS6106n.PartialLocalFactors
open CXS6106n.TwoPortForests
open CXS61.PhysicalRankOne CXS61.PhysicalResponse
open C109DRE20.PhysicalJointPair
open C109DRE20.Compatible31JointPairNecessity
open C109DRE20.Compatible31NumeratorSources
open C109DRE20.Compatible31PhysicalQx
open C109DRE20.Compatible31PhysicalQuadratics
open CXS6106n.ObservationSeparation

noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

private theorem incidence_col2 (i : Fin 3) :
    incidence (K := ℝ) i 2 = incidence (K := ℝ) i 1 - incidence (K := ℝ) i 0 := by
  fin_cases i <;> norm_num [incidence]

private theorem incidence_col4 (i : Fin 3) :
    incidence (K := ℝ) i 4 = incidence (K := ℝ) i 3 - incidence (K := ℝ) i 2 := by
  fin_cases i <;> norm_num [incidence]

/-- The actual controlled potential is the full-network return-time row
restricted through the actual selected incidence; exterior states remain. -/
theorem physicalH_actual_incidence (m : PhysicalTwoPort n E) :
    physicalH m =
      returnTime (killed (rateGenerator m.src m.dst m.f m.r)) ᵥ*
        (injection m.w * incidence (K := ℝ)) := by
  unfold physicalH
  rw [controlled_potential_origin]
  rw [selected_incidence m.src m.dst m.cell m.w m.tails m.heads]

private theorem selected_incidence_col2 (m : PhysicalTwoPort n E) (i : Fin n) :
    (injection m.w * incidence (K := ℝ)) i 2 =
      (injection m.w * incidence (K := ℝ)) i 1 -
      (injection m.w * incidence (K := ℝ)) i 0 := by
  simp only [Matrix.mul_apply, incidence_col2, mul_sub, Finset.sum_sub_distrib]

private theorem selected_incidence_col4 (m : PhysicalTwoPort n E) (i : Fin n) :
    (injection m.w * incidence (K := ℝ)) i 4 =
      (injection m.w * incidence (K := ℝ)) i 3 -
      (injection m.w * incidence (K := ℝ)) i 2 := by
  simp only [Matrix.mul_apply, incidence_col4, mul_sub, Finset.sum_sub_distrib]

/-- Literal source potential chart from the same actual full-network model. -/
theorem physicalH_chart (m : PhysicalTwoPort n E) :
    physicalH m 2 = physicalH m 1 - physicalH m 0 ∧
    physicalH m 4 = physicalH m 3 - physicalH m 2 := by
  rw [physicalH_actual_incidence]
  constructor
  · simp only [Matrix.vecMul_apply_eq_sum, selected_incidence_col2, mul_sub,
      Finset.sum_sub_distrib]
  · simp only [Matrix.vecMul_apply_eq_sum, selected_incidence_col4, mul_sub,
      Finset.sum_sub_distrib]


/-- The physical potential chart coordinate; its denominator is shown nonzero
only under the explicit measured gap-zero guard in the theorem below. -/
def physicalR (m : PhysicalTwoPort n E) : ℝ :=
  physicalH m 1 / physicalH m 0

/-- The ratio of the fourth controlled potential to the first. -/
def physicalV (m : PhysicalTwoPort n E) : ℝ :=
  physicalH m 3 / physicalH m 0

/-- Literal source §7.1 second-row coefficient C20, depending on x and
measured data but independent of u. -/
def sourceC20 (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  -dataA d * diag d 0 + dataB d * y d x

/-- Quadratic coefficient in the first pair equation for the potential ratio. -/
def sourceP1a (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  y d x * gap d 0
/-- Linear coefficient in the first pair equation for the potential ratio. -/
def sourceP1b (d : ObservationTable (Fin 5)) : ℝ :=
  -pairK d 0 1
/-- Constant coefficient in the first pair equation for the potential ratio. -/
def sourceP1c (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  x * gap d 1

/-- Quadratic coefficient in the second pair equation for the potential ratio. -/
def sourceP2a (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  sourceC20 d x * gap d 0
/-- Linear coefficient in the second pair equation for the potential ratio. -/
def sourceP2b (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  -2 * sourceC20 d x * gap d 0 - pairK d 0 2
/-- Constant coefficient in the second pair equation for the potential ratio. -/
def sourceP2c (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  sourceC20 d x * gap d 0 + pairK d 0 2 + (x - diag d 0) * gap d 2

/-- Linear coefficient after eliminating the shared quadratic term. -/
def sourceEll (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  sourceP1a d x * sourceP2b d x - sourceP2a d x * sourceP1b d

/-- Constant coefficient after eliminating the shared quadratic term. -/
def sourceM (d : ObservationTable (Fin 5)) (x : ℝ) : ℝ :=
  sourceP1a d x * sourceP2c d x - sourceP2a d x * sourceP1c d x

/-- The first elimination is valid even if ell vanishes. -/
theorem first_quadratic_elimination (a b c d e f r : ℝ)
    (h1 : a * r ^ 2 + b * r + c = 0) (h2 : d * r ^ 2 + e * r + f = 0) :
    (a*e-d*b)*r+(a*f-d*c)=0 := by
  calc
    (a*e-d*b)*r+(a*f-d*c) =
        a*(d*r^2+e*r+f)-d*(a*r^2+b*r+c) := by ring
    _ = 0 := by rw [h1, h2]; ring


private theorem h0_ne_of_measured_gap (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0) : physicalH m 0 ≠ 0 := by
  have he := compatible31_extracts_invariants D m hc hflat
  have hgap := gap_of_rank_one D.normalized m.A m.B
    (physicalJ m) (physicalH m) 0 (physical_common_pair m 0 0)
    (he.1 0).1 (he.1 0).2
  intro hz
  apply hg0
  simpa [hz] using hgap

private theorem h1_normalized (m : PhysicalTwoPort n E)
    (h0 : physicalH m 0 ≠ 0) :
    physicalH m 1 = physicalH m 0 * physicalR m := by
  unfold physicalR
  field_simp [h0]

private theorem h2_normalized (m : PhysicalTwoPort n E)
    (h0 : physicalH m 0 ≠ 0) :
    physicalH m 2 = physicalH m 0 * (physicalR m - 1) := by
  have hc := (physicalH_chart m).1
  rw [h1_normalized m h0] at hc
  calc
    physicalH m 2 = physicalH m 0 * physicalR m - physicalH m 0 := hc
    _ = physicalH m 0 * (physicalR m - 1) := by ring

private theorem h3_normalized (m : PhysicalTwoPort n E)
    (h0 : physicalH m 0 ≠ 0) :
    physicalH m 3 = physicalH m 0 * physicalV m := by
  unfold physicalV
  field_simp [h0]

/-- Full literal source chart, including the fourth edge coordinate, from the
actual incidence and an explicit measured nonzero gap. -/
theorem physicalH_normalized_chart (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0) :
    physicalH m 0 ≠ 0 ∧
    physicalH m 1 = physicalH m 0 * physicalR m ∧
    physicalH m 2 = physicalH m 0 * (physicalR m - 1) ∧
    physicalH m 3 = physicalH m 0 * physicalV m ∧
    physicalH m 4 = physicalH m 0 * (physicalV m - physicalR m + 1) := by
  have h0 := h0_ne_of_measured_gap D m hc hflat hg0
  have h1 := h1_normalized m h0
  have h2 := h2_normalized m h0
  have h3 := h3_normalized m h0
  have h4 := (physicalH_chart m).2
  rw [h3, h2] at h4
  refine ⟨h0, h1, h2, h3, ?_⟩
  calc
    physicalH m 4 = physicalH m 0 * physicalV m -
      physicalH m 0 * (physicalR m - 1) := h4
    _ = physicalH m 0 * (physicalV m - physicalR m + 1) := by ring

private theorem pair01_scaled (b01 b10 g0 g1 k h0 h1 r : ℝ)
    (hh1 : h1 = h0 * r) (hh0 : h0 ≠ 0)
    (hp : b01 * g1 * h0 ^ 2 + b10 * g0 * h1 ^ 2 - k * h0 * h1 = 0) :
    b10*g0*r^2-k*r+b01*g1=0 := by
  rw [hh1] at hp
  have hs : h0 ^ 2 * (b10*g0*r ^ 2-k*r+b01*g1)=0 := by
    calc
      h0 ^ 2 * (b10*g0*r ^ 2-k*r+b01*g1) =
        b01*g1*h0^2+b10*g0*(h0*r)^2-k*h0*(h0*r) := by ring
      _ = 0 := hp
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 hh0)

private theorem pair02_scaled (b02 b20 g0 g2 k h0 h2 r : ℝ)
    (hh2 : h2 = h0 * (r - 1)) (hh0 : h0 ≠ 0)
    (hp : b02 * g2 * h0 ^ 2 + b20 * g0 * h2 ^ 2 - k * h0 * h2 = 0) :
    b20*g0*r^2+(-2*b20*g0-k)*r+
      (b20*g0+k+b02*g2)=0 := by
  rw [hh2] at hp
  have hs : h0 ^ 2 * (b20*g0*r ^ 2+(-2*b20*g0-k)*r+
      (b20*g0+k+b02*g2))=0 := by
    calc
      _ = b02*g2*h0^2+b20*g0*(h0*(r-1))^2-k*h0*(h0*(r-1)) := by ring
      _ = 0 := hp
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 hh0)

/-- First source §7.1 elimination for an actual compatible physical model
whose already-accepted numerator parametrization supplies the literal C(x).
The zero-ell/zero-m branch is not rejected. -/
theorem physical_first_elimination_of_numerator
    (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hg0 : gap D.normalized 0 ≠ 0)
    (x q z u : ℝ)
    (hn : NumeratorNecessity D.normalized m.B x q z u) :
    sourceEll D.normalized x * physicalR m + sourceM D.normalized x = 0 := by
  let d := D.normalized
  have h0 := h0_ne_of_measured_gap D m hc hflat hg0
  have h1 := h1_normalized m h0
  have h2 := h2_normalized m h0
  have hp01 := compatible31_physical_joint_pair_residual D m hc hflat 0 1 (by decide)
  have hp02 := compatible31_physical_joint_pair_residual D m hc hflat 0 2 (by decide)
  have hq1 := pair01_scaled (m.B 0 1) (m.B 1 0) (gap d 0) (gap d 1)
    (pairK d 0 1) (physicalH m 0) (physicalH m 1) (physicalR m)
    h1 h0 hp01
  have hq2 := pair02_scaled (m.B 0 2) (m.B 2 0) (gap d 0) (gap d 2)
    (pairK d 0 2) (physicalH m 0) (physicalH m 2) (physicalR m)
    h2 h0 hp02
  have hb01 : m.B 0 1 = x := by
    have h := congrArg (fun B : Matrix (Fin 5) (Fin 5) ℝ => B 0 1) hn.matrix_eq
    simpa [rationalMatrix] using h
  have hb10 : m.B 1 0 = y d x := by
    have h := congrArg (fun B : Matrix (Fin 5) (Fin 5) ℝ => B 1 0) hn.matrix_eq
    simpa [rationalMatrix] using h
  have hb02 : m.B 0 2 = x - diag d 0 := by
    have h := congrArg (fun B : Matrix (Fin 5) (Fin 5) ℝ => B 0 2) hn.matrix_eq
    simpa [rationalMatrix] using h
  have hb20 : m.B 2 0 = sourceC20 d x := by
    have h := congrArg (fun B : Matrix (Fin 5) (Fin 5) ℝ => B 2 0) hn.matrix_eq
    simpa [rationalMatrix, sourceC20] using h
  have hs1 : sourceP1a d x * (physicalR m) ^ 2 +
      sourceP1b d * physicalR m + sourceP1c d x = 0 := by
    unfold sourceP1a sourceP1b sourceP1c
    rw [← hb10, ← hb01]
    nlinarith [hq1]
  have hs2 : sourceP2a d x * (physicalR m) ^ 2 +
      sourceP2b d x * physicalR m + sourceP2c d x = 0 := by
    unfold sourceP2a sourceP2b sourceP2c
    rw [← hb20, ← hb02]
    nlinarith [hq2]
  simpa [sourceEll, sourceM] using
    first_quadratic_elimination
      (sourceP1a d x) (sourceP1b d) (sourceP1c d x)
      (sourceP2a d x) (sourceP2b d x) (sourceP2c d x)
      (physicalR m) hs1 hs2

/-- Every actual competitor satisfying the already needed measured guards
obeys ell*r+m=0; no elimination divisor is assumed nonzero. -/
theorem compatible31_physical_first_elimination
    (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : prod D.normalized 0 1 ≠ 0)
    (hp03 : prod D.normalized 0 3 ≠ 0)
    (hp13 : prod D.normalized 1 3 ≠ 0)
    (hp04 : prod D.normalized 0 4 ≠ 0)
    (hp14 : prod D.normalized 1 4 ≠ 0)
    (hg0 : gap D.normalized 0 ≠ 0) :
    sourceEll D.normalized (m.B 0 1) * physicalR m +
      sourceM D.normalized (m.B 0 1) = 0 := by
  have hn := compatible31_numerator_parametrization_and_sources D m hc hflat
    hp01 hp03 hp13 hp04 hp14
  exact physical_first_elimination_of_numerator D m hc hflat hg0 _ _ _ _ hn


end
end C109DRE20.PhysicalFirstElimination
