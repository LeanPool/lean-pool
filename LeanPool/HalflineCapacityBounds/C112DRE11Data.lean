/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-!
Exact scalar data of native C112 / CXS61-05f DRE11 CONSEQUENCES.json.
Source SHA256: 3606a87cf1d29241a26d57764c940033361ecffcd330ae5fbab2c8a9d289d8a0.
The statements here concern rational affine functions. They do not establish
continuum operator bounds, spectral indexing, or physical feasibility.
-/

@[expose] public section

noncomputable section
namespace C112DRE11

/-- The five native resource-budget nodes for the lower interpolation. -/
def lowerNode : Fin 5 → ℝ :=
  ![(6 : ℝ),
  (12 : ℝ),
  (20 : ℝ),
  (25 : ℝ),
  (30 : ℝ)]

/-- The native lower-bound ordinate at each resource-budget node. -/
def lowerValue : Fin 5 → ℝ :=
  ![(10853568852799891 : ℝ) / 500000000000000000,
  (30283990473126967 : ℝ) / 1000000000000000000,
  (16707976484726809 : ℝ) / 500000000000000000,
  (2148876943789267 : ℝ) / 62500000000000000,
  (35035620618946499 : ℝ) / 1000000000000000000]

/-- Exact slopes of the four chords joining consecutive lower-bound nodes. -/
def lowerSlope : Fin 4 → ℝ :=
  ![(1715370553505437 : ℝ) / 1200000000000000000,
  (3131962496326651 : ℝ) / 8000000000000000000,
  (483039065587327 : ℝ) / 2500000000000000000,
  (653589518318227 : ℝ) / 5000000000000000000]

/-- Exact intercepts of the four chords joining consecutive lower-bound nodes. -/
def lowerIntercept : Fin 4 → ℝ :=
  ![(13130284938072597 : ℝ) / 1000000000000000000,
  (51172093457273981 : ℝ) / 2000000000000000000,
  (14775820222377501 : ℝ) / 500000000000000000,
  (31114083509037137 : ℝ) / 1000000000000000000]

/-- Exact slopes of the four native fixed-two-particle affine upper lines. -/
def upperSlope : Fin 4 → ℝ :=
  ![(107155805611112382107325894455695 : ℝ) / 166153499473114484112975882535043072,
  (318595599213432998463876104782593 : ℝ) / 1329227995784915872903807060280344576,
  (12961557482940612722313808658065 : ℝ) / 83076749736557242056487941267521536,
  (145762645669068848671241483665821 : ℝ) / 1329227995784915872903807060280344576]

/-- Exact intercepts of the four native fixed-two-particle affine upper lines. -/
def upperIntercept : Fin 4 → ℝ :=
  ![(28483500313516209733184913565418359297625899023035993 : ℝ) /
    1361129467683753853853498429727072845824000000000000000,
  (4915974876125427185857346239612159676249915520505247729 : ℝ) /
    174224571863520493293247799005065324265472000000000000000,
  (330284040922285998000283363615574508704031331588584819 : ℝ) /
    10889035741470030830827987437816582766592000000000000000,
  (690942295168229993220283166623341919933367869475997763 : ℝ) /
    21778071482940061661655974875633165533184000000000000000]

/-- Evaluate the selected adjacent-node lower chord at resource budget R. -/
def lowerChord (i : Fin 4) (R : ℝ) : ℝ :=
  lowerSlope i * R + lowerIntercept i

/-- Evaluate the selected fixed-two-particle upper line at resource budget R. -/
def upperLine (i : Fin 4) (R : ℝ) : ℝ :=
  upperSlope i * R + upperIntercept i

/-- The native adjacent-node interpolation, with the first segment used to its
right endpoint. Its use as a feasible lower bound is a separate premise. -/
def lowerEnvelope (R : ℝ) : ℝ :=
  if R ≤ 12 then lowerChord 0 R else
  if R ≤ 20 then lowerChord 1 R else
  if R ≤ 25 then lowerChord 2 R else lowerChord 3 R

/-- Minimum of all four native fixed-two-particle affine upper lines. -/
def upperEnvelope (R : ℝ) : ℝ :=
  min (min (upperLine 0 R) (upperLine 1 R))
    (min (upperLine 2 R) (upperLine 3 R))

/-- The native advertised uniform gap between the scalar envelopes. -/
def advertisedGap : ℝ := (23249657352383 : ℝ) / 1000000000000000000

/-- The native exact minimum of the lower envelope minus the upper envelope. -/
def nativeExactMinimumGap : ℝ :=
  (31645793735879190432689991336017532173597872158467801 : ℝ) /
    1361129467683753853853498429727072845824000000000000000000

/-- The endpoints and internal cuts used to partition the gap certificate interval. -/
def cut : Fin 10 → ℝ :=
  ![(10 : ℝ),
  (12 : ℝ),
  (41618205441895705477437105872522762195887733 : ℝ) / 2313487766138869750363396122172155842527232,
  (671193749351014859635451855452423024299371 : ℝ) / 34889174968735295622654160342997610266624,
  (20 : ℝ),
  (700658155972706713568198803684327933903901 : ℝ) / 34724996014579557486790988653932302041088,
  (25 : ℝ),
  (12077294506185483293399042563671079748061947 : ℝ) / 477646231359953899448936705267652978802688,
  (6679904094567495105521462950566031995885185 : ℝ) / 247437294381377102824736959791295579029504,
  (30 : ℝ)]

/-- All four affine coefficients exactly reproduce adjacent native-node chords. -/
theorem lowerChord_eq_native_interpolation (i : Fin 4) (R : ℝ) :
    lowerChord i R = lowerValue i.castSucc +
      (R - lowerNode i.castSucc) *
      (lowerValue i.succ - lowerValue i.castSucc) /
      (lowerNode i.succ - lowerNode i.castSucc) := by
  fin_cases i <;>
    norm_num [lowerChord, lowerSlope, lowerIntercept, lowerNode, lowerValue] <;> ring

theorem chord_join_12 : lowerChord 0 12 = lowerChord 1 12 := by
  norm_num [lowerChord, lowerSlope, lowerIntercept]

theorem chord_join_20 : lowerChord 1 20 = lowerChord 2 20 := by
  norm_num [lowerChord, lowerSlope, lowerIntercept]

theorem chord_join_25 : lowerChord 2 25 = lowerChord 3 25 := by
  norm_num [lowerChord, lowerSlope, lowerIntercept]

theorem lowerEnvelope_eq_chord0 {R : ℝ} (h : R ≤ 12) :
    lowerEnvelope R = lowerChord 0 R := by
  simp [lowerEnvelope, h]

theorem lowerEnvelope_eq_chord1 {R : ℝ} (ha : 12 ≤ R) (hb : R ≤ 20) :
    lowerEnvelope R = lowerChord 1 R := by
  by_cases h : R ≤ 12
  · have he : R = 12 := le_antisymm h ha
    subst R
    simpa [lowerEnvelope] using chord_join_12
  · simp [lowerEnvelope, h, hb]

theorem lowerEnvelope_eq_chord2 {R : ℝ} (ha : 20 ≤ R) (hb : R ≤ 25) :
    lowerEnvelope R = lowerChord 2 R := by
  by_cases h : R ≤ 20
  · have he : R = 20 := le_antisymm h ha
    subst R
    simpa [lowerEnvelope, show ¬ (20 : ℝ) ≤ 12 by norm_num] using chord_join_20
  · have h12 : ¬ R ≤ 12 := by linarith
    simp [lowerEnvelope, h12, h, hb]

theorem lowerEnvelope_eq_chord3 {R : ℝ} (ha : 25 ≤ R) :
    lowerEnvelope R = lowerChord 3 R := by
  by_cases h : R ≤ 25
  · have he : R = 25 := le_antisymm h ha
    subst R
    simpa [lowerEnvelope, show ¬ (25 : ℝ) ≤ 12 by norm_num,
      show ¬ (25 : ℝ) ≤ 20 by norm_num] using chord_join_25
  · have h12 : ¬ R ≤ 12 := by linarith
    have h20 : ¬ R ≤ 20 := by linarith
    simp [lowerEnvelope, h12, h20, h]

theorem upperEnvelope_le_line (i : Fin 4) (R : ℝ) :
    upperEnvelope R ≤ upperLine i R := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem advertisedGap_pos : 0 < advertisedGap := by
  norm_num [advertisedGap]

end C112DRE11
