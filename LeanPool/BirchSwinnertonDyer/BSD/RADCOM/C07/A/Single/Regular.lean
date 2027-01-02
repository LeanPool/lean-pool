/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Single.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Fan.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Rank.On.Defs

/-!
# Regular single pair frames
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
namespace Single.Frame

variable {Λ L : Type*} [Lattice L] [SupSet L] [InfSet L]

/-- A frame with basic uniform grid, rank function, compatible fans and packet stability on all
subboxes. -/
structure Regular (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop where
  grid : F.toGrid.Basic B
  isRank : IsRankOn F.lo F.hi r
  mass : F.toGrid.Uniform B r m
  fans : CompatibleFans F.lo F.hi a c F.y F.z
  stable_y ⦃A : Box⦄ : A ≤ B → FanStable F.lo F.hi a F.y (F.box A)
  stable_z ⦃A : Box⦄ : A ≤ B → FanStable F.lo F.hi c F.z (F.box A)

end Single.Frame

variable {Λ L M : Type*}

/-- `f` carries the grid `F` to the grid `G`, preserving bottom, top and subboxes of `B`. -/
structure Grid.Carries (F : Grid L) (G : Grid M) (B : Box) (f : L → M) : Prop where
  lo : f F.lo = G.lo
  hi : f F.hi = G.hi
  box ⦃A : Box⦄ : A ≤ B → f (F.box A) = G.box A

namespace Single

/-- `f` carries the frame `F` to `G`: the grids correspond and both packet families are preserved.
-/
structure Frame.Carries (F : Frame Λ L) (G : Frame Λ M)
    (B : Box) (f : L → M) : Prop extends F.toGrid.Carries G.toGrid B f where
  y (g : Λ) (x : ℝ) : f (F.y g x) = G.y g x
  z (g : Λ) (x : ℝ) : f (F.z g x) = G.z g x

end Single
end OAI.NumberTheory.BSD.RADCOM.Cones
