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

namespace ExoticFourSphere.Yamabe

open Manifolds TorusCap Monopole

/-- The gauges identify the restrictions of the framed rotation bundles with the
exterior bundle and the standard cap bundle. The clamp functional bounds
solutions of the exterior boundary problem along the branch. -/
structure CountTransfer extends PairedFillings where
  /-- Exterior bundle of `CountTransfer`, of type `FramedBundle exterior Tor3 SO4`. -/
  exteriorBundle : FramedBundle exterior Tor3 SO4
  /-- Rotation bundle in the form `∀ p, FramedBundle (filling p) Tor3 SO4`. -/
  rotationBundle : ∀ p, FramedBundle (filling p) Tor3 SO4
  /-- Exterior gauge in the form `∀ _p : Slope, exterior → SO4`. -/
  exteriorGauge : ∀ _p : Slope, exterior → SO4
  /-- Cap gauge in the form `∀ _p : Slope, DiskBundle → SO4`. -/
  capGauge : ∀ _p : Slope, DiskBundle → SO4
  /-- Exterior equation of `CountTransfer`, of type `Equation exterior`. -/
  exteriorEquation : Equation exterior
  /-- Equation in the form `∀ p, Equation (filling p)`. -/
  equation : ∀ p, Equation (filling p)
  /--
  Clamp of `CountTransfer`, of type
  `Bundle exterior SpinGaugeGroup → Configuration exterior → ℝ`.
  -/
  clamp : Bundle exterior SpinGaugeGroup → Configuration exterior → ℝ

/-- Rotation bundle gluing data. -/
abbrev CountTransfer.rotationGluing (s : CountTransfer) (p : Slope) :
    BundleGluing s.exterior DiskBundle (s.filling p) Tor3 SO4 :=
  ⟨s.exteriorBundle, DiskBundle.framedTangentBundle p, s.rotationBundle p,
    s.exteriorGauge p, s.capGauge p⟩

/-- Data of a CountTransfer over given PairedFillings. -/
structure CountTransfer.BundleData (a : PairedFillings) where
  /-- Exterior bundle of `BundleData`, of type `FramedBundle a.exterior Tor3 SO4`. -/
  exteriorBundle : FramedBundle a.exterior Tor3 SO4
  /-- Rotation bundle in the form `∀ p, FramedBundle (a.filling p) Tor3 SO4`. -/
  rotationBundle : ∀ p, FramedBundle (a.filling p) Tor3 SO4
  /-- Exterior gauge in the form `∀ _p : Slope, a.exterior → SO4`. -/
  exteriorGauge : ∀ _p : Slope, a.exterior → SO4
  /-- Cap gauge in the form `∀ _p : Slope, DiskBundle → SO4`. -/
  capGauge : ∀ _p : Slope, DiskBundle → SO4
  /-- Exterior equation of `BundleData`, of type `Equation a.exterior`. -/
  exteriorEquation : Equation a.exterior
  /-- Equation in the form `∀ p, Equation (a.filling p)`. -/
  equation : ∀ p, Equation (a.filling p)
  /--
  Clamp of `BundleData`, of type
  `Bundle a.exterior SpinGaugeGroup → Configuration a.exterior → ℝ`.
  -/
  clamp : Bundle a.exterior SpinGaugeGroup → Configuration a.exterior → ℝ

/-- Assemble the CountTransfer over given PairedFillings. -/
abbrev CountTransfer.BundleData.countTransfer {a : PairedFillings}
    (f : CountTransfer.BundleData a) : CountTransfer :=
  ⟨a, f.exteriorBundle, f.rotationBundle, f.exteriorGauge, f.capGauge,
    f.exteriorEquation, f.equation, f.clamp⟩

end ExoticFourSphere.Yamabe
