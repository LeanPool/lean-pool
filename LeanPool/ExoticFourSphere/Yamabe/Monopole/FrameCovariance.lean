/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.FrameCoefficients
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.AlmostKahlerValidDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinCorrectionDef
import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinCorrection
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.GaugeTransform
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ChartCalculus
import LeanPool.ExoticFourSphere.Yamabe.Monopole.OperatorNaturality

/-!
# Monopole: Frame Covariance
-/

namespace ExoticFourSphere


@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : Equation X} {z : Configuration X} {B : Bundle X SpinGaugeGroup} {g : X →
  SpinGaugeGroup}
variable [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable {x : X} {a : X → TwistedAlmostKahler E} {α : Form X ℝ 1}

lemma fq_pot (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hg : B.SmoothFrameAt ⊤ g x)
    (hp : TwistedAlmostKahler.Presents q.solderForm.orient q.metric a (fq B g q).solderForm α x)
    (he : q.rotationConnection x = TwistedAlmostKahler.conn B.rotationBundle q.solderForm a x)
      (p : E) :
    ((fq B g q).rotationConnection x p).1 = halfSpin ((α x).to1 p) := by
  rw [fq_theta] at hp
  rw [fq_alpha, Bundle.potential, Bundle.potentialWithin_congr_right he, halfSpin, ← neg_div]
  exact hp.pot_conn ((hB x).push SpinGaugeGroup.rot) (hq.solder x (Set.mem_univ x))
    (hg.push SpinGaugeGroup.rot) (Filter.Eventually.of_forall fun _ => rfl) p

omit [FiniteDimensional ℝ E] in
lemma nab_cov (hB : B.Regular ⊤) (hg : B.SmoothFrameAt 1 g x)
    (hv : B.positiveSpinors.SmoothSectionAt 1 z.v x) :
    (fq B g q).nabla 1 (fz B g z).A (fz B g z).v x =
      (SpinGaugeGroup.pos (g x)⁻¹).toContinuousLinearMap ∘L q.nabla B z.A z.v x :=
  Equation.nablaW_gaugeW (k := g⁻¹) (Set.mem_univ _) uniqueDiffOnLeaves_univ rfl
    ((hB x).of_le le_top) (Bundle.regular_one x) hg.smoothBundleMapAt.inv hv

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end ExoticFourSphere
