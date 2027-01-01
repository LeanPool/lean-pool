/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanStressEnergyDerivation. -/
module

public import LeanPool.C19RadiationRecoil.MomentumReadout

/-! # Longitudinal stress from the full two-field C19 action -/

@[expose] public section
namespace StressEnergy.Momentum

open LeanDirac C19Core.CoarseGraining
open scoped BigOperators

noncomputable section

/-- The axial quotient retains all face and edge bonds of the C19 geometry. -/
def axialGeometry (N : ℕ) : C19Lattice (ZMod N) where
  neighbor z n := z + (c19Coord 2 n : ZMod N)
  neighbor_reverse z n := by simp [c19_reverse_coord]

theorem axial_stencil (N : ℕ) (q : VectorLayer (ZMod N)) (i : ZMod N) :
    vectorStencil (axialGeometry N) q i =
      (12 : ℝ) • ((q (i + 1) - q i) + (q (i - 1) - q i)) := by
  rw [smul_add]
  norm_num [vectorStencil, axialGeometry, c19Coord, c19Weight, Fin.sum_univ_succ, sub_eq_add_neg]
  module

/-- Differential of the native exterior-area and regulator spring channels. -/
def channelTangent (q v : SiteVector) : SiteVector :=
  (wedge q.2 v.1 + wedge v.2 q.1, v.2)

/-- Pull the actual action transport force back to the two channel pairings. -/
theorem transport_pair (q d v : SiteVector) :
    sitePair 1 1 (transportResponse q d) v =
      sitePair (1 / (19 : ℝ)^2) 1 d (channelTangent q v) := by
  have add (u z w : C3) : c3RealPair (u + z) w = c3RealPair u w + c3RealPair z w := by
    rw [real_pair_comm (u + z), realPair_add_right, real_pair_comm w u, real_pair_comm w z]
  have adj := realPair_neg_wedgeAdjoint q.1 d.1 v.2
  rw [realPair_neg_left, realPair_wedgeAdjoint] at adj
  simp only [sitePair_apply, transportResponse, channelTangent, one_mul, add,
    realPair_scale_left, realPair_neg_left, realPair_add_right, realPair_wedgeAdjoint]
  linear_combination (1 / (19 : ℝ)^2) * adj

/-- The C19 action at a plane, after evaluating its original vector stencil. -/
def axialForce (left here right : SiteVector) : SiteVector :=
  localForce here + transportResponse here
    ((12 : ℝ) • ((channels right - channels here) + (channels left - channels here)))

/-- The unchanged local potential, evaluated at a single site. -/
def localPotential (q : SiteVector) : ℝ :=
  substrateSitePotential 19 (stateOfLayer (fun _ : Unit => q)) ()

/-- Local chain-rule residual for the spatially centered potential difference. -/
def onsiteDefect (l q r : SiteVector) : ℝ :=
  sitePair 1 1 (localForce q) (r - l) + (localPotential r - localPotential l)

/-- The nonlinear channel chain-rule residual. The regulator spring part cancels
because its channel is linear. The area-channel part is evaluated at the actual sites. -/
def areaDefect (l q r : SiteVector) : ℝ :=
  sitePair (1 / (19 : ℝ)^2) 1
    ((12 : ℝ) • ((channels r - channels q) + (channels l - channels q)))
    (channelTangent q (r - l) - (channels r - channels l))

/-- The area derivative error is exactly the difference of the two quadratic
neighbor increments, and the direct regulator displacement has zero error. -/
theorem channel_defect_exact (l q r : SiteVector) :
    channelTangent q (r - l) - (channels r - channels l) =
      (wedge (l.2 - q.2) (l.1 - q.1) - wedge (r.2 - q.2) (r.1 - q.1), 0) := by
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [channelTangent, channels, wedge] <;> ring
  · simp [channelTangent, channels]

/-- The longitudinal bond stress from the native action and the two kinetic links. -/
def axialFlux {S : Type} (tau : ℝ) (p q r : VectorLayer S) (i j : S) : ℝ :=
  kineticFlux (sitePair 1 1) p q r i j +
    springFlux (sitePair (1 / (19 : ℝ)^2) 1) 12 tau (channels ∘ q) i j -
    tau / 2 * (localPotential (q i) + localPotential (q j))

theorem axial_force_contraction (l q r : SiteVector) :
    sitePair 1 1 (axialForce l q r) (r - l) =
      onsiteDefect l q r - (localPotential r - localPotential l) + areaDefect l q r +
        12 * (sitePair (1 / (19 : ℝ)^2) 1 (channels r - channels q) (channels r - channels q) -
          sitePair (1 / (19 : ℝ)^2) 1 (channels q - channels l) (channels q - channels l)) := by
  let B := sitePair (1 / (19 : ℝ)^2) 1
  let d := (12 : ℝ) • ((channels r - channels q) + (channels l - channels q))
  have hspring : B d (channels r - channels l) =
      12 * (B (channels r - channels q) (channels r - channels q) -
        B (channels q - channels l) (channels q - channels l)) := by
    simp only [d, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    exact spring_contraction B (sitePair_comm _ _) (channels q) (channels l) (channels r)
  have hsplit : B d (channelTangent q (r - l)) =
      B d (channelTangent q (r - l) - (channels r - channels l)) +
        B d (channels r - channels l) := by
    rw [map_sub, sub_add_cancel]
  unfold axialForce
  simp only [map_add, LinearMap.add_apply, transport_pair]
  change sitePair 1 1 (localForce q) (r - l) + B d (channelTangent q (r - l)) = _
  rw [hsplit, hspring]
  unfold onsiteDefect areaDefect
  dsimp only [B, d]
  ring

/-- On one axis the exact full V3.7 update gives momentum change plus net outward
stress. Both nonlinear translation defects are explicit functions of the middle layer. -/
theorem native_planar_momentum_balance {N : ℕ} [NeZero N] (h : ℝ)
    (old now : State (ZMod N)) (i : ZMod N) :
    let p := vectorLayer old
    let q := vectorLayer now
    let r := vectorLayer (LeanGauge.advance h (c19Bond (axialGeometry N)) old now)
    layerMomentum (sitePair 1 1) q r (i - 1) i (i + 1) -
        layerMomentum (sitePair 1 1) p q (i - 1) i (i + 1) +
        (axialFlux (h ^ 2) p q r i (i + 1) - axialFlux (h ^ 2) p q r (i - 1) i) =
      -(h ^ 2) / 2 * (onsiteDefect (q (i - 1)) (q i) (q (i + 1)) +
        areaDefect (q (i - 1)) (q i) (q (i + 1))) := by
  dsimp only
  let p := vectorLayer old
  let q := vectorLayer now
  let r := vectorLayer (LeanGauge.advance h (c19Bond (axialGeometry N)) old now)
  have hupdate : r i = (2 : ℝ) • q i - p i + h ^ 2 • axialForce (q (i - 1)) (q i) (q (i + 1)) := by
    have native := congrFun (native_vector_step (axialGeometry N) h old now) i
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, vectorForce, axial_stencil,
      axialForce, Function.comp_apply, p, q, r, two_smul] using native
  have kick : r i - (2 : ℝ) • q i + p i =
      h ^ 2 • axialForce (q (i - 1)) (q i) (q (i + 1)) := by rw [hupdate]; abel
  have balance := centered_momentum (sitePair 1 1) (sitePair_comm _ _) p q r (i - 1) i (i + 1)
  rw [kick] at balance
  simp only [span, map_smul, LinearMap.smul_apply, smul_eq_mul, axial_force_contraction] at balance
  change layerMomentum _ q r _ _ _ - layerMomentum _ p q _ _ _ + _ = _
  simp only [axialFlux, springFlux, Function.comp_apply]
  linear_combination balance

end
end StressEnergy.Momentum
