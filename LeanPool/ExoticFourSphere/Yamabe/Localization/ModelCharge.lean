/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.RelativeCharge
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.SlopeLabels
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollar
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Orientation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Tube
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Space
import LeanPool.ExoticFourSphere.Yamabe.Clutching.FillingCharge
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Slope.SlopeRoots
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import LeanPool.ExoticFourSphere.Yamabe.Clutching.CharacteristicForms
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientationLaws
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollarIdentities
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.GaugeTransform
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Curvature
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.ConnectionRegularity
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Orientation.IntegralLinearity
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The model drum sector has zero relative charge.
-/

namespace ExoticFourSphere

open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open Manifolds TorusCap Monopole

open Set Clutching

-- A gauge potential pulled from the circle sees no Chern–Simons form.
private theorem cs_zero {f : UnitAddCircle → AdjointGaugeGroup}
    (hf : Smooth ⊤ f) {g : Tor3 → UnitAddCircle} (hg : Smooth ⊤ g) (i : Node) :
    chernSimons 1 0 ((1 : Bundle Tor3 AdjointGaugeGroup).potential (f ∘ g) 0) i = 0 := by
  let P : Bundle UnitAddCircle AdjointGaugeGroup := 1
  let A := P.potential f 0
  have h0 : P.SmoothConnection 1 0 := fun _ => Bundle.smoothConnectionWithin_one_zero
  have hA : P.SmoothConnection 1 A := by
    intro x
    exact Bundle.smoothConnectionWithin_one_iff.mpr
      (Bundle.SmoothConnectionWithin.potentialWithin (h0 x) (mem_univ _) uniqueDiffOnLeaves_univ
      Bundle.regularWithin_one (Bundle.smoothFrameWithin_one.mpr (hf.of_le le_top x)))
  have hp : (1 : Bundle Tor3 AdjointGaugeGroup).potential (f ∘ g) 0 = Connection.pull g A := by
    funext y
    have h := Bundle.potentialWithin_pullWithin (P := P) (mem_univ y) uniqueDiffOnLeaves_univ
      uniqueDiffOnLeaves_univ
      (hg.of_le le_top y) (mapsTo_univ ..) (Bundle.smoothFrameWithin_one.mpr (hf.of_le le_top (g
        y))) 0
    rw [Connection.pullWithin_zero] at h
    exact h
  change chernSimons (P.pull g) 0 _ i = 0
  rw [hp, show (0 : Connection Tor3 AdjointGaugeGroup) = Connection.pull g 0 from
    Connection.pullWithin_zero.symm,
    chernSimons_pull (hg.of_le le_top) Bundle.regular_one h0 hA]
  funext y
  change Alternating.pull (diff g y) (chernSimons P 0 A i (g y)) = 0
  have hz (α : Alternating ℝ ℝ 3) : α = 0 := by
    apply DFunLike.ext
    intro v
    exact α.toAlternatingMap.map_linearDependent v
      (fun h => by simpa using h.fintype_card_le_finrank)
  rw [hz (chernSimons P 0 A i (g y))]
  rfl

public theorem relativeCharge_zero_of_circle {p : Slope} {f : UnitAddCircle → SpinGaugeGroup}
    (hf : Smooth ⊤ f) :
    Clutching.MarkedFillings.relativeCharge (DiskBundle.tube p) DiskBundle.orient
      threeTorusOrientation ⟨1, fun z => f (z.2 1)⟩ = 0 := by
  funext i
  let s : FramedBundle DiskBundle Tor3 SpinGaugeGroup := ⟨1, fun z => f (z.2 1)⟩
  change MarkedFillings.relativeCharge _ _ _ s i = 0
  let g := fun y : Tor3 => y 1
  have hg : Smooth ⊤ g := smooth_apply 1
  have hs : s.Compatible (DiskBundle.tube p) :=
    ⟨Bundle.regular_one, Bundle.smoothFrameOn_one.mpr ((hf.comp (hg.comp smooth_snd)).smoothOn)⟩
  have hP : s.bundle.adjointGaugeBundle = 1 := Bundle.adjointGaugeBundle_one
  have h0 : s.bundle.adjointGaugeBundle.SmoothConnection 2 0 := by
    rw [hP]
    exact fun _ => Bundle.smoothConnectionWithin_one_zero
  have hc : chernWeil s.bundle.adjointGaugeBundle 0 i = 0 := by
    rw [hP]
    exact funext fun x => chernWeilWithin_zero_of_curvW_zero Bundle.curvatureWithin_zero_one i
  have he : chernSimons 1 0 (MarkedFillings.seamConn (DiskBundle.tube p) s 0) i = 0 := by
    unfold MarkedFillings.seamConn
    rw [hP, show Connection.pull _ 0 = (0 : Connection Tor3 AdjointGaugeGroup) from
      Connection.pullWithin_zero]
    exact cs_zero (SpinGaugeGroup.adj.smooth.comp hf) hg i
  have h := MarkedFillings.relativeCharge_formula (by simp [Module.finrank_prod,
    Complex.finrank_real_complex]) (by simp)
    (tube_identities.good p) (tube_identities.covers p)
    radial_identities.regular_orientation regular_threeTorusOrientation
      (coframe_identities.tube_pos p) hs h0 i
  rw [hc, he, Orientation.integralForm_zero, Orientation.integralForm_zero, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by simp [Real.pi_ne_zero])

public theorem relativeCharge_zero {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) :
    Clutching.MarkedFillings.relativeCharge (DiskBundle.tube p) DiskBundle.orient
      threeTorusOrientation (DiskBundle.framedSpinBundle p t) = 0 := by
  exact relativeCharge_zero_of_circle (DiskBundle.smooth_collar (Slope.root_labels ht))

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end ExoticFourSphere

namespace ExoticFourSphere

/-!
# The model drum sector has zero relative charge.
-/


open scoped Yamabe.NormedInstances

namespace Yamabe.Localization.Seam.ChernWeil

open Manifolds TorusCap Monopole

public theorem relativeCharge_zero_of_circle {p : Slope} {f : UnitAddCircle → SpinGaugeGroup}
    (hf : Smooth ⊤ f) :
    Clutching.MarkedFillings.relativeCharge (DiskBundle.tube p) DiskBundle.orient
      threeTorusOrientation ⟨1, fun z => f (z.2 1)⟩ = 0 :=
  (ChargeEstimates.relativeCharge_zero_of_circle hf)

public theorem relativeCharge_zero {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) :
    Clutching.MarkedFillings.relativeCharge (DiskBundle.tube p) DiskBundle.orient
      threeTorusOrientation (DiskBundle.framedSpinBundle p t) = 0 :=
  (ChargeEstimates.relativeCharge_zero ht)

end Yamabe.Localization.Seam.ChernWeil

end ExoticFourSphere
