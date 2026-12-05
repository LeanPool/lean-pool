/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.TorusBoundary
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Collar
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ConfigurationFiber
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeQuotients
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinFrame

/-! The framed bundles and monopole equations on the two fillings. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
namespace OAI.Yamabe

open Manifolds TorusCap Monopole

/-- The gauges identify the restrictions of the framed rotation bundles with the
exterior bundle and the standard cap bundle. The clamp functional bounds
solutions of the exterior boundary problem along the branch. -/
structure CountTransfer extends PairedFillings where
  exteriorBundle : FramedBundle exterior Tor3 SO4
  rotationBundle : ∀ p, FramedBundle (filling p) Tor3 SO4
  exteriorGauge : ∀ _p : Slope, exterior → SO4
  capGauge : ∀ _p : Slope, DiskBundle → SO4
  exteriorEquation : Equation exterior
  equation : ∀ p, Equation (filling p)
  clamp : Bundle exterior SpinGaugeGroup → Configuration exterior → ℝ

/-- Rotation bundle gluing data. -/
abbrev CountTransfer.rotationGluing (s : CountTransfer) (p : Slope) :
    BundleGluing s.exterior DiskBundle (s.filling p) Tor3 SO4 :=
  ⟨s.exteriorBundle, DiskBundle.framedTangentBundle p, s.rotationBundle p,
    s.exteriorGauge p, s.capGauge p⟩

/-- Data of a CountTransfer over given PairedFillings. -/
structure CountTransfer.BundleData (a : PairedFillings) where
  exteriorBundle : FramedBundle a.exterior Tor3 SO4
  rotationBundle : ∀ p, FramedBundle (a.filling p) Tor3 SO4
  exteriorGauge : ∀ _p : Slope, a.exterior → SO4
  capGauge : ∀ _p : Slope, DiskBundle → SO4
  exteriorEquation : Equation a.exterior
  equation : ∀ p, Equation (a.filling p)
  clamp : Bundle a.exterior SpinGaugeGroup → Configuration a.exterior → ℝ

/-- Assemble the CountTransfer over given PairedFillings. -/
abbrev CountTransfer.BundleData.countTransfer {a : PairedFillings}
    (f : CountTransfer.BundleData a) : CountTransfer :=
  ⟨a, f.exteriorBundle, f.rotationBundle, f.exteriorGauge, f.capGauge,
    f.exteriorEquation, f.equation, f.clamp⟩

end OAI.Yamabe
