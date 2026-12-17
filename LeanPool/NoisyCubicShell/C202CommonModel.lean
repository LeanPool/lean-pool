/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Order.Compact

public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! # Common Model -/

@[expose] public section

namespace U1.OpenFace

/-- A binary value with addition modulo two for open-face readings. -/
abbrev Bit :=
  ZMod 2

end U1.OpenFace

namespace U1.Chi
open Finset U1.OpenFace

/-- The two-element field used for the linear span of sampled labels. -/
abbrev F₂ :=
  ZMod 2

variable {A I H : Type*} [AddCommGroup A] [Module (ZMod 2) A] [Fintype I] [DecidableEq I]
  [Fintype H]
noncomputable section
/-- The *actual* finite span cut from a possibly infinite-dimensional ambient label space. -/
def labSpan (v : I → A) (b : A) :=
  Submodule.span (ZMod 2) (insert b (Set.range v))
/-- A finite index set gives a finite span of the sampled labels and center. -/
instance spanFinite [Finite I] (v : I → A) (b : A) : Module.Finite (ZMod 2) (labSpan v b) :=
  Module.Finite.span_of_finite _ ((Set.finite_range v).insert b)

/-- The rational-function field over the two-element field used for Laurent labels. -/
abbrev RF :=
  RatFunc (ZMod 2)
/-- An integer lattice site with three signed coordinates. -/
abbrev Site :=
  ℤ × ℤ × ℤ
/-- Distinct sites in the integer cube with at least one boundary coordinate. -/
def sites (R : ℕ) : Finset Site :=
  let line := Finset.Icc (-(R : ℤ)) (R : ℤ)
  (line ×ˢ line ×ˢ line).filter fun p => p.1.natAbs = R ∨ p.2.1.natAbs = R ∨ p.2.2.natAbs = R
/-- Canonical Laurent site labels with t, t+1 and t²+t+1 in the rational-function field. -/
def siteM (p : Site) : RF :=
  let t : RF := RatFunc.X
  t ^ p.1 * (t + 1) ^ p.2.1 * (t ^ 2 + t + 1) ^ p.2.2

/-- The complete original finite observation packet: center plus distinct shell. -/
def cubicPredictionPacket (R : ℕ) : Finset Site :=
  insert 0 (sites R)

/-- The origin viewed as a member of the center-and-shell packet. -/
def cubicPacketCenter (R : ℕ) : ↥(cubicPredictionPacket R) :=
  ⟨0, mem_insert_self _ _⟩

/-- The inclusion of a shell site into the center-and-shell packet. -/
def cubicPacketShell (R : ℕ) (p : ↥(sites R)) : ↥(cubicPredictionPacket R) :=
  ⟨p.val, mem_insert_of_mem p.property⟩


/-- Clean ground labels on a finite physical observation packet. -/
abbrev CubicGroundDual (O : Finset Site) :=
  Module.Dual F₂ (labSpan (fun p : ↥O => siteM p.val) 1)

theorem cubicGroundDualFinite (O : Finset Site) : Finite (CubicGroundDual O) :=
  Module.finite_of_finite F₂

noncomputable instance cubicGroundDualFintype (O : Finset Site) :
    Fintype (CubicGroundDual O) :=
  @Fintype.ofFinite _ (cubicGroundDualFinite O)

/-- Explicit extension of a finite native binary character; the choice cannot
change any of its sampled labels or the designated center. -/
def cubicHaarExtend (O : Finset Site) (l : CubicGroundDual O) : RF →+ Bit :=
  let V := labSpan (fun p : ↥O => siteM p.val) 1
  let W := (Submodule.exists_isCompl V).choose
  (l.comp (V.projectionOnto W (Submodule.exists_isCompl V).choose_spec)).toAddMonoidHom


end
end U1.Chi

namespace C202
open Finset Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A spin bit with addition modulo two. -/
abbrev Bit :=
  ZMod 2
/-- A physical lattice site with signed integer coordinates. -/
abbrev Site :=
  ℤ × ℤ × ℤ
/-- The rational-function field containing the canonical Laurent site labels. -/
abbrev Label :=
  RatFunc Bit

/-- The distinct lattice sites on the boundary of the centered radius-`R` cube. -/
abbrev sites :=
  U1.Chi.sites
/-- The Laurent label of a site, with its coordinates as the three exponents. -/
abbrev label :=
  U1.Chi.siteM

/-- A periodic lattice site with each coordinate reduced modulo `N`. -/
abbrev TorusSite (N : ℕ) :=
  ZMod N × ZMod N × ZMod N
/-- A bit configuration on the periodic lattice. -/
abbrev Spin (N : ℕ) :=
  TorusSite N → Bit
/-- A periodic check specified by its interaction type and lattice site. -/
abbrev Check (N : ℕ) :=
  Bool × TorusSite N

/-- The projection of an integer lattice site onto the periodic lattice. -/
def reduceSite (N : ℕ) (p : Site) : TorusSite N :=
  (p.1, p.2.1, p.2.2)

/-- The two actual violation fields, one for each interaction. -/
def syndrome (N : ℕ) (s : Spin N) : Spin N × Spin N :=
  ((fun t => s t + s (t + reduceSite N (1, 0, 0)) + s (t + reduceSite N (0, 1, 0))),
    (fun t => s t + s (t + reduceSite N (1, 1, 0)) + s (t + reduceSite N (0, 0, 1))))

/-- Six typed coefficients at a compatibility equation, on the actual torus. -/
def incidence (N : ℕ) (p : TorusSite N) : List (Check N) :=
  [(false, p), (false, p - reduceSite N (1, 1, 0)), (false, p - reduceSite N (0, 0, 1)),
    (true, p), (true, p - reduceSite N (1, 0, 0)), (true, p - reduceSite N (0, 1, 0))]

/-- Two checks are adjacent if they occur in a common compatibility equation. -/
def adjacent (N : ℕ) (a b : Check N) : Prop :=
  ∃ p : TorusSite N, a ∈ incidence N p ∧ b ∈ incidence N p

/-- A nonempty set of checks in which every pair can be joined by an adjacency path staying in the
set.
-/
def connected (N : ℕ) (U : Finset (Check N)) : Prop :=
  U.Nonempty ∧
    ∀ a ∈ U, ∀ b ∈ U, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ adjacent N x y) a b

/-- Two check sets conflict if a check in one is adjacent to a check in the other. -/
def conflict (N : ℕ) (A B : Finset (Check N)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, adjacent N a b

/-- The two syndrome fields of a check set, read at reflected lattice coordinates. -/
def bitmap (N : ℕ) (U : Finset (Check N)) : Spin N × Spin N :=
  ((fun p => if (false, -p) ∈ U then 1 else 0), (fun p => if (true, -p) ∈ U then 1 else 0))

/-- A species is connected, realizable by the original syndrome and strictly below the cutoff.
-/
abbrev Species (N : ℕ) (cutoff : ℕ) :=
  { U : Finset (Check N) //
    U.card < cutoff ∧ connected N U ∧ bitmap N U ∈ Set.range (syndrome N) }

instance speciesFintype (N cutoff : ℕ) [NeZero N] : Fintype (Species N cutoff) :=
  Fintype.ofFinite _

/-- Membership in the closed radius-`R` cube centered at the origin. -/
def short (R : ℕ) (p : Site) : Prop :=
  (-(R : ℤ) ≤ p.1 ∧ p.1 ≤ R) ∧ (-(R : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ R) ∧ (-(R : ℤ) ≤ p.2.2 ∧ p.2.2 ≤ R)

/-- An occupied check chosen as the reference point of the contour. -/
def root (N cutoff : ℕ) (U : Species N cutoff) : Check N :=
  U.property.2.1.1.choose

/-- Locality binds the fill to the occupied root of the selected contour. -/
def localFill (N cutoff : ℕ) (U : Species N cutoff) (s : Spin N) : Prop :=
  syndrome N s = bitmap N U.val ∧
    ∀ p, s p ≠ 0 → ∃ d : Site, short U.val.card d ∧ -p = (root N cutoff U).2 + reduceSite N d

/-- A chosen local fill of a contour when one exists, with the zero field as fallback. -/
def fill (N cutoff : ℕ) (U : Species N cutoff) : Spin N :=
  if h : ∃ s, localFill N cutoff U s then h.choose else 0

/-- An unnormalized term of the finite repulsive contour gas. -/
def gasWeight (N cutoff : ℕ) (u : ℝ) (G : Finset (Species N cutoff)) : ℝ :=
  if ∀ U ∈ G, ∀ V ∈ G, U ≠ V → ¬conflict N U.val V.val then ∏ U ∈ G, u ^ U.val.card else 0

/-- The weight of a finite contour configuration divided by the total contour-gas weight. -/
def gasMass (N cutoff : ℕ) [NeZero N] (u : ℝ) (G : Finset (Species N cutoff)) : ℝ :=
  gasWeight N cutoff u G / ∑ A : Finset (Species N cutoff), gasWeight N cutoff u A

/-- The periodic side length `2^(j + 4) - 1` at stage `j`. -/
def period (j : ℕ) : ℕ :=
  2 ^ (j + 4) - 1

theorem period_ne_zero (j : ℕ) : period j ≠ 0 :=
  Nat.ne_of_gt
    (Nat.sub_pos_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_add_left 1 (j + 3)) (Nat.lt_two_pow_self (n := j + 4))))

instance periodNeZero (j : ℕ) : NeZero (period j) :=
  ⟨period_ne_zero j⟩

/-- The largest `l ≤ N` with `l^3 ≤ N`, used as the strict contour-size cutoff. -/
def cutoff (N : ℕ) : ℕ :=
  Nat.findGreatest (fun l => l ^ 3 ≤ N) N

/-- The finite observation of the sum of actual local fills at the selected period. -/
def thermalExpectation {W : Type*} (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ) (j : ℕ) : ℝ :=
  let N := period j
  let e := cutoff N
  ∑ G : Finset (Species N e),
    gasMass N e u G * f (fun w => (∑ U ∈ G, fill N e U) (reduceSite N (q w)))

/-- The atom of the selected local heat law. Its convergence is asserted separately. -/
def heat {W : Type*} (u : ℝ) (q : W → Site) (v : W → Bit) : ℝ :=
  limUnder atTop (thermalExpectation u q fun y => if y = v then 1 else 0)

/-- The real sign of a bit, with zero sent to `1` and one to `-1`. -/
def bitSign (v : Bit) : ℝ :=
  if v = 0 then 1 else -1

/-- The expected sign of the selected heat bit at the origin. -/
def magnetization (u : ℝ) : ℝ :=
  letI : DecidableEq Unit := Classical.decEq _
  ∑ x : Unit → Bit, heat u (fun _ : Unit => (0 : Site)) x * bitSign (x ())

/-- The type of sites belonging to the radius-`R` shell. -/
abbrev Shell (R : ℕ) :=
  ↥(sites R)
/-- A bit reading at every site of the shell. -/
abbrev Word (R : ℕ) :=
  Shell R → Bit

/-- The observation packet formed by adjoining the origin to the shell. -/
abbrev packet :=
  U1.Chi.cubicPredictionPacket
/-- The origin index in the observation packet. -/
abbrev center :=
  U1.Chi.cubicPacketCenter
/-- The packet index corresponding to a given shell site. -/
abbrev shellIndex :=
  U1.Chi.cubicPacketShell
/-- A heat-bit pattern on the full center-and-shell packet. -/
abbrev Phase (R : ℕ) :=
  ↥(packet R) → Bit
/-- The binary linear dual of the span of the packet labels and the label one. -/
abbrev Ground :=
  U1.Chi.CubicGroundDual
/-- The chosen extension of a ground functional to the full rational-function field. -/
abbrev extendGround :=
  U1.Chi.cubicHaarExtend

/-- The detector sign, with `false` sent to `1` and `true` to `-1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1
/-- The mass of one detector flip outcome at bias `δ`. -/
def detectorAtom (δ : ℝ) (b : Bool) : ℝ :=
  (1 + δ * boolSign b) / 2
/-- The bit added by the detector, equal to one exactly when a flip occurs. -/
def flipBit (b : Bool) : Bit :=
  if b then 1 else 0

/-- The shell word formed from ground-label evaluations and heat before noise. -/
def signalWord (R : ℕ) (τ : Phase R) (g : Ground (packet R)) : Word R := fun p =>
  extendGround (packet R) g (label p.val) + τ (shellIndex R p)

/-- The shell signal after adding the detector flips site by site. -/
def detectedWord (R : ℕ) (τ : Phase R) (g : Ground (packet R)) (e : Shell R → Bool) :
    Word R := fun p => signalWord R τ g p + flipBit (e p)

/-- The center bit given by the ground value at label one plus the center heat. -/
def targetBit (R : ℕ) (τ : Phase R) (g : Ground (packet R)) : Bit :=
  extendGround (packet R) g 1 + τ (center R)

/-- The product of the packet heat mass, uniform ground mass and independent shell flip masses. -/
def latentMass (R : ℕ) (u δ : ℝ) (τ : Phase R × (Ground (packet R) × (Shell R → Bool))) : ℝ :=
  heat u (fun p : ↥(packet R) => p.val) τ.1 *
    ((1 / (Fintype.card (Ground (packet R)) : ℝ)) * ∏ p, detectorAtom δ (τ.2.2 p))

/-- The center mistake probability for a fixed decision that receives only the detector word.
-/
def decisionRisk (R : ℕ) (u δ : ℝ) (D : Word R → Bit) : ℝ := by
  classical
    exact
    ∑ τ : Phase R × (Ground (packet R) × (Shell R → Bool)),
      if D (detectedWord R τ.1 τ.2.1 τ.2.2) ≠ targetBit R τ.1 τ.2.1 then latentMass R u δ τ
      else 0

/-- The infimum of the center prediction error over all shell-word decisions. -/
def bayesRisk (R : ℕ) (u δ : ℝ) : ℝ :=
  sInf (Set.range (decisionRisk R u δ))

/-- Squared biases from `δ ∈ [0, 1]` whose shell Bayes risk is at most the target error `e`. -/
def admissible (R : ℕ) (u e : ℝ) : Set ℝ :=
  (fun δ : ℝ => δ ^ 2) '' (Set.Icc 0 1 ∩ {δ | bayesRisk R u δ ≤ e})

/-- Signed coordinates on the negative y face excluding both horizontal boundary lines. -/
def inOpenNegativeFace (R : ℕ) (p : Site) : Prop :=
  p.2.1 = -(R : ℤ) ∧ -(R : ℤ) < p.1 ∧ p.1 < R ∧ -(R : ℤ) < p.2.2 ∧ p.2.2 < R

/-- Bit readings on the strictly open negative-`y` face of the shell. -/
abbrev OpenFaceWord (R : ℕ) :=
  { p : Shell R // inOpenNegativeFace R p.val } → Bit

/-- Restriction of a full shell word to its open negative-`y` face. -/
def observeOpenFace (R : ℕ) (y : Word R) : OpenFaceWord R := fun p => y p.val

/-- The number `2(r + 1) + 1` of sites along one side at radius `r + 1`. -/
def sideLength (r : ℕ) : ℝ :=
  2 * ((r : ℝ) + 1) + 1
/-- The quantity `192 * exp 1 * sideLength r * α` for a squared bias `α`. -/
def biasScale (r : ℕ) (α : ℝ) : ℝ :=
  (192 * Real.exp 1 * sideLength r) * α

/-- The physical conditional joint law of the noisy shell and center, for fixed heat. -/
def conditionalAtom (R : ℕ) (δ : ℝ) (τ : Phase R) (sample : Word R × Bit) : ℝ :=
  (∑ g : Ground (packet R),
      if targetBit R τ g = sample.2 then
        ∏ p,
          detectorAtom δ
            (Bool.xor (decide (signalWord R τ g p ≠ 0)) (decide (sample.1 p ≠ 0)))
      else 0) /
    Fintype.card (Ground (packet R))

/-- The mass of each outcome under independent fair center and shell bits. -/
def fairCenterAndWord (R : ℕ) : ℝ :=
  (∏ _p : Shell R, (1 / 2 : ℝ)) / 2

/-- Pearson divergence of the center and noisy shell law at fixed heat from the fair product law. -/
def conditionalPearson (R : ℕ) (δ : ℝ) (τ : Phase R) : ℝ :=
  ∑ y : Word R × Bit,
    (conditionalAtom R δ τ y - fairCenterAndWord R) ^ 2 / fairCenterAndWord R

/-- Pearson divergence of the law retaining heat, the noisy shell and center from the law with the
same heat mass and independent fair center and shell bits.
-/
def jointPearson (R : ℕ) (u δ : ℝ) : ℝ :=
  ∑ a : Phase R × (Word R × Bit),
    let h := heat u (fun p : ↥(packet R) => p.val) a.1
    (h * conditionalAtom R δ a.1 a.2 - h * fairCenterAndWord R) ^ 2 /
      (h * fairCenterAndWord R)

end
end C202

namespace C202
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The spin sign used in the Hamiltonian, equal to `-1` for bit one. -/
def physicalSign (v : Bit) : ℝ :=
  if v = 1 then -1 else 1

/-- The original two-interaction spin Hamiltonian on the actual periodic lattice. -/
def hamiltonian (N : ℕ) [NeZero N] (J : ℝ) (s : Spin N) : ℝ :=
  (-J) *
    ∑ t : TorusSite N,
      (physicalSign (s t) * physicalSign (s (t + reduceSite N (1, 0, 0))) *
          physicalSign (s (t + reduceSite N (0, 1, 0))) +
        physicalSign (s t) * physicalSign (s (t + reduceSite N (1, 1, 0))) *
          physicalSign (s (t + reduceSite N (0, 0, 1))))

/-- The Boltzmann mass of a periodic spin configuration, normalized over all torus spins. -/
def finiteGibbsMass (N : ℕ) [NeZero N] (J β : ℝ) (s : Spin N) : ℝ :=
  Real.exp (-β * hamiltonian N J s) / ∑ t : Spin N, Real.exp (-β * hamiltonian N J t)

/-- The finite Gibbs mass of configurations matching a given lattice pattern after reduction modulo
`N`.
-/
def gibbsCylinder (N : ℕ) [NeZero N] (J β : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  ∑ q : Spin N,
    finiteGibbsMass N J β q * (if (fun i : ↥O => q (reduceSite N i.val)) = v then 1 else 0)

/-- Selected local spin mass before the detector, as thermal correction plus uniform ground.
-/
def selectedSpinCylinder (u : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  ∑ g : Ground O,
    (1 / (Fintype.card (Ground O) : ℝ)) *
      heat u Subtype.val (v - fun i => extendGround O g (label i.val))

end
end C202

namespace U1.Chi

/-- Indices of one complete face of the radius-R integer cube. -/
abbrev OppositePanelIndex (R : ℕ) :=
  Fin (2 * R + 1) × Fin (2 * R + 1)

/-- Lower z-panel, enumerated southwestward from the northeast corner. -/
def lowerPanelSite (R : ℕ) (i j : Fin (2 * R + 1)) : Site :=
  ((R : ℤ) - (i : ℕ), (R : ℤ) - (j : ℕ), -(R : ℤ))

/-- Upper z-panel, enumerated northeastward from the southwest corner. -/
def upperPanelSite (R : ℕ) (i j : Fin (2 * R + 1)) : Site :=
  (-(R : ℤ) + (i : ℕ), -(R : ℤ) + (j : ℕ), (R : ℤ))

/-- The actual two-panel observation map into the original lattice. -/
def oppositePanelNativeSite (R : ℕ) : OppositePanelIndex R ⊕ OppositePanelIndex R → Site :=
  Sum.elim (fun i => lowerPanelSite R i.1 i.2) (fun i => upperPanelSite R i.1 i.2)

/-- The finite physical observation set for the two opposite panels. -/
def oppositePanelNativeSites (R : ℕ) : Finset Site := by
  classical exact Finset.univ.image (oppositePanelNativeSite R)

end U1.Chi

namespace U1.N5

open Finset MeasureTheory TopologicalSpace
open scoped ENNReal NNReal PadicInt

noncomputable section

instance dyadicMeasurableSpace : MeasurableSpace ℤ_[2] :=
  borel _

instance dyadicBorelSpace : BorelSpace ℤ_[2] :=
  ⟨rfl⟩

/-- The compact normalization set for the additive Haar probability. -/
def dyadicUniv : PositiveCompacts ℤ_[2]
    where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Additive Haar on the compact two-adic integers, normalized on the whole group. -/
def dyadicHaarProbability : ProbabilityMeasure ℤ_[2] :=
  ⟨Measure.addHaarMeasure dyadicUniv, ⟨Measure.addHaarMeasure_self⟩⟩

/-- The uniform empirical law on the radii 1 through N+1, with repetitions retained. -/
def radiusEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] (x : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω :=
  by
  refine ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • (∑ i ∈ range (N + 1), Measure.dirac (x (i + 1))), ⟨?_⟩⟩
  rw [smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, sum_const, card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    mul_one]
  apply ENNReal.inv_mul_cancel <;> simp

/-- Upper box dimension, in its polynomial-covering formulation. It is the infimum of
the nonnegative exponents d for which the number of closed balls of radius r needed
to cover the set is O(r^(-d)) as r tends to zero through positive values. For nonempty
compact sets this is the usual upper limit of log N(r) / log (1/r). -/
def upperBoxDimension (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ :
    ∃ K : ℝ,
      0 < K ∧
        ∃ r₀ : ℝ≥0,
          0 < r₀ ∧
            ∀ r : ℝ≥0,
              0 < r →
                r ≤ r₀ →
                  ∃ N : ℕ,
                    Metric.externalCoveringNumber r A ≤ (N : ℕ∞) ∧
                      (N : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))),
    (d : ℝ≥0∞)

end
end U1.N5

namespace C202

open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The distinct physical sites on the planes z = -R and z = R. -/
abbrev PanelSites :=
  U1.Chi.oppositePanelNativeSites
/-- A bit reading at each distinct site of the two opposite panels. -/
abbrev PanelWord (R : ℕ) :=
  ↥(PanelSites R) → Bit
/-- The packet formed by adjoining the origin to the distinct panel sites. -/
abbrev PanelPacket (R : ℕ) :=
  insert 0 (PanelSites R)
/-- The heat pattern and ground functional on the panel packet, with one detector flip
outcome per observed site.
-/
abbrev PanelLatent (R : ℕ) :=
  (↥(PanelPacket R) → Bit) × (Ground (PanelPacket R) × (↥(PanelSites R) → Bool))

/-- Actual lower and upper noisy z-panel readings, with one binary channel per site. -/
def panelReading (R : ℕ) (z : PanelLatent R) (p : ↥(PanelSites R)) : Bit :=
  extendGround (PanelPacket R) z.2.1 (label p.val) +
      z.1 ⟨p.val, mem_insert_of_mem p.property⟩ +
    flipBit (z.2.2 p)

/-- The center bit from the panel packet ground value at one and center heat. -/
def panelTarget (R : ℕ) (z : PanelLatent R) : Bit :=
  extendGround (PanelPacket R) z.2.1 1 + z.1 ⟨0, mem_insert_self _ _⟩

/-- The product of the panel packet heat mass, uniform ground mass and detector flip masses over
distinct panel sites.
-/
def panelLatentMass (R : ℕ) (u δ : ℝ) (z : PanelLatent R) : ℝ :=
  heat u (fun p : ↥(PanelPacket R) => p.val) z.1 *
    ((1 / (Fintype.card (Ground (PanelPacket R)) : ℝ)) * ∏ p, detectorAtom δ (z.2.2 p))

/-- Error in predicting the physical center from the two noisy opposite panels alone. -/
def oppositePanelDecisionRisk (R : ℕ) (u δ : ℝ) (D : PanelWord R → Bit) : ℝ := by
  classical
    exact
    ∑ z : PanelLatent R,
      if D (panelReading R z) ≠ panelTarget R z then panelLatentMass R u δ z else 0

/-- The infimum of the center prediction error over all decisions based on the noisy panels. -/
def oppositePanelRisk (R : ℕ) (u δ : ℝ) : ℝ :=
  sInf (Set.range (oppositePanelDecisionRisk R u δ))

end
end C202
