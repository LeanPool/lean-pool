/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Section

/-! # Identifying the radical by its bracket with the whole algebra -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {S T : Submodule ℝ E} {p : E →L[ℝ] F} {s : F →L[ℝ] E}
variable {A : G →L[ℝ] E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
open LiYau.Rotation

variable {B : G →L[ℝ] G →L[ℝ] G} {M : G →L[ℝ] F →L[ℝ] F}
open ContinuousLinearMap

variable {f : G →L[ℝ] E} {q : E →L[ℝ] G} {Y : Submodule ℝ E}
    {V : ℕ → Submodule ℝ E} {n : ℕ}
variable (d : Section L Y B q f) (z : Flag L Y V n)

theorem CompactType.center {x : E} (a : CompactType L) (c : ∀ y, L x y = 0) : x = 0 := by
  let S := LinearMap.ker L.toLinearMap
  have e (y) (v) (i : v ∈ S) : L y v = 0 := by rw [a.skew,show L v = 0 from i];simp
  obtain ⟨P,h,b,w⟩ := a.bounded.projection (S:=S) (fun y v i => by rw [e _ v i];exact S.zero_mem)
  have k : P = 0 := a.perfect.ext fun y v => (w y v).symm.trans (e y _ (h v))
  have g : x ∈ S := by change L x = 0;ext;exact c _
  exact (b x g).symm.trans (by rw [k];rfl)

omit [FiniteDimensional ℝ E] in
include d in
theorem Section.ker {x : E} (c : ∀ v, L x v ∈ Y) : q x = 0 := by
  apply d.compact.center
  intro v
  have k := d.kills _ (c (f v))
  rwa [d.project,d.right] at k

end
end LiYau.Levi
