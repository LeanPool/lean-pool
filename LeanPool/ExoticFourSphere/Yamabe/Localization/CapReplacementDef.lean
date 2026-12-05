/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.TorusBoundary
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Coframe
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Frame
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricBounds

/-!
# Compatible base geometries for cap replacement

The closed old-slope path (`InitialCapMatching`) and its extension across
cap replacement (`TerminalCapMatching`). To coordinate equation data through the
path with the cap trivialization (`capFrame`), we record an explicit
metric transport (`transFrame`) as well.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
open TorusCap

/-- Drum base defined by `HybridGeometry.ordinary (Solder.metric (DiskBundle.coframe p))`. -/
def drumBase (p : Slope) : HybridGeometry DiskBundle :=
  HybridGeometry.ordinary (Solder.metric (DiskBundle.coframe p))

/-- Hex base defined by `HybridGeometry.ordinary (Solder.metric Hexagonal.frame)`. -/
def hexBase : HybridGeometry (ℝ × Tor3) :=
  HybridGeometry.ordinary (Solder.metric Hexagonal.frame)

/-- A regular family of old-filling geometries matched at the tube and right boundary. -/
structure InitialCapMatching (s : PairedFillings) where
  /-- B of `InitialCapMatching`, of type `ℝ → HybridGeometry (s.filling .old)`. -/
  b₂ : ℝ → HybridGeometry (s.filling .old)
  good : HybridGeometry.RegularFamily (s.orientation .old) b₂
  right : (drumBase .old).Matches (b₂ 1) (s.glue .old).right
  tube : ∀ x ∈ (s.glue .old).tube.domain,
    hexBase.MatchesAt (b₂ 1) (s.glue .old).tube.embedding x
  /-- Cap frame of `InitialCapMatching`, of type `ℝ → Solder DiskBundle E4`. -/
  capFrame : ℝ → Solder DiskBundle E4
  /-- Trans frame of `InitialCapMatching`, of type `ℝ → s.filling .old → E4 →L[ℝ] E4`. -/
  transFrame : ℝ → s.filling .old → E4 →L[ℝ] E4
  trans_iso : ∀ t x, IsGramIso ((b₂ t).g x) ((b₂ 1).g x) (transFrame t x)
  trans_smooth :
    (((tangentBundle (s.filling .old)).hom (tangentBundle (s.filling .old))).pull (@Prod.snd ℝ
      _)).SmoothSection ⊤
      (fun z => transFrame z.1 z.2)
  trans_one : ∀ x, transFrame 1 x = ContinuousLinearMap.id ℝ _
  cap_eq : let j := (s.glue .old).right
           ∀ t x, capFrame t x = DiskBundle.coframe .old x ∘L
             (diff j x).inverse ∘L transFrame t (j x) ∘L diff j x

/--
The terminal cap matching with `exteriorData_regular`, `surgeryData_regular`, `left₂`, `left₃`,
`right₃`.
-/
structure TerminalCapMatching (s : PairedFillings) (b₂ : HybridGeometry (s.filling .old))
    (bE : HybridGeometry s.exterior) (b₃ : HybridGeometry (s.filling .new)) : Prop where
  exteriorData_regular : bE.Regular s.exteriorOrientation
  surgeryData_regular : b₃.Regular (s.orientation .new)
  left₂ : bE.Matches b₂ (s.glue .old).left
  left₃ : bE.Matches b₃ (s.glue .new).left
  right₃ : (drumBase .new).Matches b₃ (s.glue .new).right
  tube₃ : ∀ x ∈ (s.glue .new).tube.domain,
    hexBase.MatchesAt b₃ (s.glue .new).tube.embedding x

end Yamabe.Localization

end

end ExoticFourSphere
