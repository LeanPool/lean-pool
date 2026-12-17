/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPeriodicModel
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

/-! # Algebraic model for noisy cubic shell reconstruction -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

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
  U1.Chi.Site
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
  U1.Chi.TorusSite N

/-- A bit configuration on the periodic lattice. -/
abbrev Spin (N : ℕ) :=
  U1.Chi.TorusSpin N

/-- A periodic check specified by its interaction type and lattice site. -/
abbrev Check (N : ℕ) :=
  U1.Chi.TypedTorusCheck N

/-- The projection of an integer lattice site onto the periodic lattice. -/
abbrev reduceSite (N : ℕ) (p : Site) : TorusSite N :=
  U1.Chi.torusProject N p

/-- The two actual violation fields, one for each interaction. -/
abbrev syndrome (N : ℕ) (s : Spin N) : Spin N × Spin N :=
  U1.Chi.torusSyndrome N s

/-- Six typed coefficients at a compatibility equation, on the actual torus. -/
abbrev incidence (N : ℕ) (p : TorusSite N) : List (Check N) :=
  U1.Chi.torusIncidentChecks N p

/-- Two checks are adjacent if they occur in a common compatibility equation. -/
abbrev adjacent (N : ℕ) (a b : Check N) : Prop :=
  U1.Chi.torusRuleEdge N a b

/-- Connected support for a contour. -/
abbrev connected (N : ℕ) (U : Finset (Check N)) : Prop :=
  U1.Chi.torusConnectedSupport N U

/-- Two check sets conflict if a check in one is adjacent to a check in the other. -/
abbrev conflict (N : ℕ) (A B : Finset (Check N)) : Prop :=
  U1.Chi.torusContourConflict N A B

/-- The two syndrome fields of a check set, read at reflected lattice coordinates. -/
abbrev bitmap (N : ℕ) (U : Finset (Check N)) : Spin N × Spin N :=
  U1.Chi.torusTypedBitmap N U

/-- A connected and realizable species strictly below the cutoff. -/
abbrev Species (N : ℕ) (cutoff : ℕ) :=
  U1.Chi.TorusSmallSpec N cutoff

/-- The finite enumeration of short contour species on the periodic lattice. -/
abbrev speciesFintype (N cutoff : ℕ) [NeZero N] : Fintype (Species N cutoff) :=
  inferInstance

/-- Membership in the closed radius-`R` cube centered at the origin. -/
def short (R : ℕ) (p : Site) : Prop :=
  (-(R : ℤ) ≤ p.1 ∧ p.1 ≤ R) ∧ (-(R : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ R) ∧ (-(R : ℤ) ≤ p.2.2 ∧ p.2.2 ≤ R)

/-- An occupied check chosen as the reference point of the contour. -/
abbrev root (N cutoff : ℕ) (U : Species N cutoff) : Check N :=
  U1.Chi.torusSmallRoot N cutoff U

/-- Locality binds the fill to the occupied root of the selected contour. -/
abbrev localFill (N cutoff : ℕ) (U : Species N cutoff) (s : Spin N) : Prop :=
  U1.Chi.torusLocalFill N cutoff U s

/-- A chosen local fill of a contour when one exists, with the zero field as fallback. -/
def fill (N cutoff : ℕ) (U : Species N cutoff) : Spin N :=
  if h : ∃ s, localFill N cutoff U s then h.choose else 0

/-- An unnormalized term of the finite repulsive contour gas. -/
abbrev gasWeight (N cutoff : ℕ) (u : ℝ) (G : Finset (Species N cutoff)) : ℝ :=
  U1.OpenFace.gasWeight
    (U1.OpenFace.pairAllowed (fun U V : Species N cutoff => conflict N U.val V.val))
    (fun U => u ^ U.val.card) G

/-- The weight of a finite contour configuration divided by the total contour-gas weight. -/
abbrev gasMass (N cutoff : ℕ) [NeZero N] (u : ℝ) (G : Finset (Species N cutoff)) : ℝ :=
  U1.Chi.torusNativeGasMass N cutoff u G

/-- The periodic side length `2^(j + 4) - 1` at stage `j`. -/
abbrev period (j : ℕ) : ℕ :=
  U1.Chi.cubicSelectedPeriod j

theorem period_ne_zero (j : ℕ) : period j ≠ 0 :=
  (U1.Chi.cubicSelectedPeriod_nonzero j).out

/-- The stage-specific periodic lattice has nonzero side length. -/
abbrev periodNeZero (j : ℕ) : NeZero (period j) :=
  U1.Chi.cubicSelectedPeriod_nonzero j

/-- The largest `l ≤ N` with `l^3 ≤ N`, used as the strict contour-size cutoff. -/
abbrev cutoff (N : ℕ) : ℕ :=
  U1.Chi.cubicWrapCutoff N

/-- The finite observation of the sum of actual local fills at the selected period. -/
def thermalExpectation {W : Type*} (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ) (j : ℕ) : ℝ :=
  let N := period j
  let e := cutoff N
  U1.Chi.torusThermalExpectation N e u q f (fun G => ∑ U ∈ G, fill N e U)

/-- The atom of the selected local heat law. Its convergence is asserted separately. -/
def heat {W : Type*} (u : ℝ) (q : W → Site) (v : W → Bit) : ℝ :=
  limUnder atTop (thermalExpectation u q fun y => if y = v then 1 else 0)

/-- The real sign of a bit, with zero sent to `1` and one to `-1`. -/
abbrev bitSign (v : Bit) : ℝ :=
  U1.OpenFace.bitSign v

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
abbrev boolSign (b : Bool) : ℝ :=
  U1.sign b

/-- The mass of one detector flip outcome at bias `δ`. -/
abbrev detectorAtom (δ : ℝ) (b : Bool) : ℝ :=
  U1.bsc δ b

/-- The bit added by the detector, equal to one exactly when a flip occurs. -/
abbrev flipBit (b : Bool) : Bit :=
  U1.Chi.detectorBit b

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
abbrev sideLength (r : ℕ) : ℝ :=
  U1.Chi.sideLength r

/-- The quantity `192 * exp 1 * sideLength r * α` for a squared bias `α`. -/
abbrev biasScale (r : ℕ) (α : ℝ) : ℝ :=
  U1.Chi.biasScale r α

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
abbrev physicalSign (v : Bit) : ℝ :=
  U1.Chi.groundPhysicalSign v

/-- The original two-interaction spin Hamiltonian on the actual periodic lattice. -/
abbrev hamiltonian (N : ℕ) [NeZero N] (J : ℝ) (s : Spin N) : ℝ :=
  U1.Chi.torusSpinHamiltonian N J s

/-- The Boltzmann mass of a periodic spin configuration, normalized over all torus spins. -/
abbrev finiteGibbsMass (N : ℕ) [NeZero N] (J β : ℝ) (s : Spin N) : ℝ :=
  U1.Chi.torusGibbsMass N J β s

/-- The finite Gibbs mass of configurations matching the given projected lattice pattern. -/
abbrev gibbsCylinder (N : ℕ) [NeZero N] (J β : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  U1.Chi.torusGibbsCylinder N J β O v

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
