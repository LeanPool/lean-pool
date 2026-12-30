/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Bigon
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanSpace

/-!
# The two arcs of each added bigon and the old disk boundaries

Both parallel edges are oriented using the positive direction of their
common label. The left arc is traversed backwards in the attaching word.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Mixed
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} {P : Polygon m} {i : Fin m.dirs} {H : Finset (Fin m.positions)}
    {positive : 0 < (mixedEdges m.X i H).card} (S : (P.mixedPlan i H positive).Space.{u})

theorem left (e : ↥(mixedEdges m.X i H)) (t : I) :
    S.A.disks.chart (.inr e) (Bigon.bend (t, 0)) =
      (S.A.base ((P.mixedPlan i H positive).walk S.G (.inr e, m.plus e.val) t)).val := by
  obtain ⟨k, rfl⟩ := (m.mixedCopy i H).surjective e
  let s : I := ⟨(1 - (t : ℝ))/2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have hs : 2 * (s : ℝ) = 1 - (t : ℝ) := by dsimp [s]; ring
  have h := S.bottom (.inr ()) k (.inr false) [.inr true] [] rfl (unitInterval.symm t) s
    (by change (s : ℝ) * ((2 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) + (1 - (t : ℝ)); push_cast; linarith)
  rw [P.mixedPlan_face_inr, P.mixedPlan_ends_false] at h
  rw [Bigon.left t s hs, h]
  simp only [Plan.walk]
  cases m.plus (m.mixedCopy i H k).val <;> simp

theorem right (e : ↥(mixedEdges m.X i H)) (t : I) :
    S.A.disks.chart (.inr e) (Bigon.bend (t, 1)) =
      (S.A.base ((P.mixedPlan i H positive).walk S.G (.inl e.val, m.plus e.val) t)).val := by
  obtain ⟨k, rfl⟩ := (m.mixedCopy i H).surjective e
  let s : I := ⟨(1 + (t : ℝ))/2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have hs : 2 * (s : ℝ) = 1 + (t : ℝ) := by dsimp [s]; ring
  have h := S.bottom (.inr ()) k (.inr true) [] [.inr false] rfl t s
    (by change (s : ℝ) * ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + (t : ℝ); push_cast; linarith)
  rw [P.mixedPlan_face_inr, P.mixedPlan_ends_true] at h
  rw [Bigon.right t s hs, h]

theorem bigon (e : ↥(mixedEdges m.X i H)) (z : Disk 2) (hz : ‖z.val‖ = 1) :
    ∃ a : m.mixedE i H, m.forgetE i H a = e.val ∧
      S.A.disks.chart (.inr e) z =
        (S.A.base ((P.mixedPlan i H positive).walk S.G (a, m.plus e.val) (Bigon.clock z))).val := by
  let y : Period.S := ⟨z.val, by rw [Metric.mem_sphere, dist_zero_right]; exact hz⟩
  obtain ⟨s, r, eq, side⟩ := rimSlide_coords y
  have he : z = Rose.square s r := Subtype.ext eq
  subst z
  by_cases hr : r = 0
  · subst r
    rcases le_total (2 * (s : ℝ)) 1 with h|h
    · let t : I := ⟨1 - 2 * (s : ℝ), by constructor <;> linarith [s.property.1]⟩
      exact ⟨.inr e, rfl, by rw [← Bigon.left t s (by dsimp [t]; ring), Bigon.clock_bend, left]⟩
    · let t : I := ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.property.2]⟩
      exact ⟨.inl e.val, rfl, by rw [← Bigon.right t s (by dsimp [t]; ring), Bigon.clock_bend,
        right]⟩
  · have hs : s = 0 ∨ s = 1 ∨ r = 1 := by tauto
    refine ⟨.inr e, rfl, ?_⟩
    rw [S.sides _ _ _ hs, Bigon.clock_side s r hs, ← Bigon.left 1 0 (by norm_num), left]

theorem old (j : Σ j : Fin m.faces, Fin (m.X.k j)) (z : Disk 2) (hz : ‖z.val‖ = 1) :
    ∃ a : m.mixedE i H × Bool, ∃ t : I,
      S.A.disks.chart (.inl j) z = (S.A.base ((P.mixedPlan i H positive).walk S.G a t)).val ∧
      m.faceAt (P.face j) z = m.walk P.src.edge (m.forgetE i H a.1, a.2) t := by
  let y : Period.S := ⟨z.val, by rw [Metric.mem_sphere, dist_zero_right]; exact hz⟩
  obtain ⟨s, r, eq, side⟩ := rimSlide_coords y
  have he : z = Rose.square s r := Subtype.ext eq
  rw [he]
  suffices bot : ∀ s : I, ∃ a : m.mixedE i H × Bool, ∃ t : I,
      S.A.disks.chart (.inl j) (Rose.square s 0) = (S.A.base ((P.mixedPlan i H positive).walk
        S.G a t)).val ∧
      m.faceAt (P.face j) (Rose.square s 0) = m.walk P.src.edge (m.forgetE i H a.1, a.2) t by
    by_cases hr : r = 0
    · subst r; exact bot s
    · have h : s = 0 ∨ s = 1 ∨ r = 1 := by tauto
      rw [S.sides _ s r h, P.sides j s r h]
      exact bot 0
  intro u
  obtain ⟨p, x, y, t, w, time⟩ := Relabel.portion P j.1 u
  refine ⟨m.pickEnd i H p j.2.val, t, ?_, ?_⟩
  · apply S.bottom (.inl j.1) j.2 (.inl p) (x.map Sum.inl) (y.map Sum.inl) _ t u
    · change (u : ℝ) * (((P.tgt.positions j.1).map (Sum.inl (β := Bool))).length : ℝ) = _
      simpa only [List.length_map] using time
    · change (P.tgt.positions j.1).map _ = _
      rw [w, List.map_append, List.map_cons]
  · rw [m.pick_old]
    exact P.bottom j.1 j.2 p x y w t u time

end WhiteheadDirect.Model.Polygon.Mixed
