/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ProductGeometry.CollarConditions
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.BlockPoint.SeamStepData
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.ShearStatic
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.FormsCalibration

/-!
# Interface: system of thick seam recipes
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.CollarSystem

open Manifolds Filter Topology

/-- Agreement with the toric overlap model.
Normal momentum limiting to zero; transverse point in a cusp annulus. -/
def ToricConditions (w : Panels) (amt : Fin 3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (a : ToricCorner.Seam), a.amt = amt i →
  ∀ {z : Pair}, z.1.1 = 0 → 0 < z.2.1 → z.2.1 < Seam.rotLo →
    ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z,
      SignedCalibration.pullField (Prod.map id (Pants.cuff i) : Pair → Face) (w sx.1) =ᶠ[𝓝 sx.2]
        fun y => ToricCorner.signedCalibration (a.plain sx.1) (ToricCorner.momentum y)

/-- Source and target thick seam recipes, fitting into the block geometry.
Both sides in face coordinates (normal, transverse). Both indexed by
the directed seam. -/
structure MatchedCollars where
  /-- B of `MatchedCollars`, of type `ℝ`. -/
  B : ℝ
  hB : 1 ≤ B
  /-- Source of `MatchedCollars`, of type `Seam → Panels`. -/
  source : Seam → Panels
  /-- Target of `MatchedCollars`, of type `Seam → Panels`. -/
  target : Seam → Panels
  source_ok (e : Seam) : CollarConditions (source e) B
  target_ok (e : Seam) : CollarConditions (target e) B
  source_toric (e : Seam) : ToricConditions (source e) (fun i => -(e.twist i : ℝ))
  target_toric (e : Seam) : ToricConditions (target e) (fun _ => 0)
  /-- Agreement across face, up to prescribed sign.
  Full two-sided germs at each seam point; radius needn't be uniform. -/
  fits (e : Seam) {z : Face} : z.1.1 = 0 → z.2 ∈ interior Pants.core →
    ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z, sx.2.1.1 = 0 →
      SignedCalibration.pullField (BlockPoint.seam e) (target e sx.1) =ᶠ[𝓝 sx.2]
        fun y => (source e sx.1 y).signed e.sign

end Yamabe.Surgery.ProductGeometry.CollarSystem

end

end

end ExoticFourSphere
