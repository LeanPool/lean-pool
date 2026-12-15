/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.CornerCoordinates
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.Labels

/-!
# Toric labels on the block/gluing combinatorics
-/

namespace ExoticFourSphere

@[expose] public section
namespace Yamabe.Surgery

/-- Deep pin at seam 0–3, 9–4. Argument is the seam, i.e. the first-factor cuff. -/
def Seam.deep (e : Seam) : Bool := decide (e.cuff = 0)

namespace Sector

/-- Express the sector boundary ray in the toric frame. -/
def ray (s : Sector) : ToricCorner.Ray where
  seam := {
    bend := if s.edge.twist s.cuff = -1 then .pos
      else if s.edge.twist s.cuff = 1 then .neg else .zero
    source := true }
  pace := if s.edge.deep then .deep
    else if s.edge.block = false ∧ s.cuff = 0 then .special else .ordinary

/-- Express the sector in toric coordinates using its adjacent rays and frame. -/
def toricLabel (s : Sector) : ToricCorner.Sector :=
  let F := s.frame.adj
  ⟨s.ray, s.prev.ray.rev, !![F.a, F.b; F.c, F.d], decide (s.fan = 4)⟩

@[simp] theorem toricLabel_x (s : Sector) : s.toricLabel.x = s.ray := rfl

@[simp] theorem toricLabel_y (s : Sector) : s.toricLabel.y = s.prev.ray.rev := rfl

@[simp] theorem toricLabel_exceptional (s : Sector) : s.toricLabel.exceptional = decide (s.fan
  = 4) := rfl

@[simp] theorem ray_deep : ∀ s : Sector, s.ray.pace = .deep ↔ s.edge.deep = true := by decide

@[simp] theorem ray_bend_int :
    ∀ s : Sector, s.ray.seam.bend.int = -(s.edge.twist s.cuff) := by decide

@[simp] theorem ray_source (s : Sector) : s.ray.seam.source = true := rfl

@[simp] theorem ray_bend_d (s : Sector) : s.ray.seam.bend.d = -(s.edge.twist s.cuff : ℝ) := by
  have h (b : ToricCorner.Bend) : b.d = b.int := by
    cases b <;> simp [ToricCorner.Bend.d, ToricCorner.Bend.int]
  rw [h, ray_bend_int, Int.cast_neg]

theorem valid_toricLabel (s : Sector) : s.toricLabel.Valid := by
  constructor <;> decide +revert

theorem fits_toricLabel (s : Sector) : s.toricLabel.Fits s.next.toricLabel.swap := by
  constructor
  · decide +revert
  · decide +revert
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> decide +revert

end Sector
end Yamabe.Surgery

end

end ExoticFourSphere
