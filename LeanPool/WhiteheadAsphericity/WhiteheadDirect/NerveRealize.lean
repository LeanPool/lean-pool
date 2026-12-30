/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveCharts
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NervePlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanSpace

/-!
# Realizing the triangular charts on the actual source CW complex

The characteristic squares and the barycentric charts trace the same
three closed intervals on the lower graph, including both endpoints
and the three stationary sides of the square.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Nerve.Coloring
universe u

variable {X Y : Type*} {K J : Type} [Fintype K] [LinearOrder J]
    {V : K → Set X} {U : J → Set Y} {φ : K → J} (C : Coloring V U φ)
    (S : C.plan.Space.{u}) (ne : ∀ i, (V i).Nonempty)

private theorem bottom_pair (a : Face V φ) (s : I) :
    ∃ (e : Edge V φ) (t : I),
      S.A.disks.chart a (Rose.square s 0) = (S.A.base (S.G.path e t)).val ∧
        tri a (Rose.square s 0) = line e t := by
  obtain ⟨⟨j, k⟩, rfl⟩ := C.plan.face.surjective a
  let a := C.plan.face ⟨j, k⟩
  rcases le_total ((s : ℝ) * 3) 1 with h|h
  · let t : I := ⟨s * (3 : ℝ), by linarith [s.property.1], h⟩
    refine ⟨a.ab, t, ?_, tri_ab _ _ _ rfl⟩
    have eq := S.bottom j k (j, 0) [(j, 2), (j, 1)] [] rfl t s (by
      change (s : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(0 : ℕ) + (t : ℝ)
      simp [t])
    rw [C.plan_ab] at eq
    exact eq
  rcases le_total ((s : ℝ) * 3) 2 with l|l
  · let t : I := ⟨(s : ℝ) * 3 - 1, by constructor <;> linarith⟩
    have time : (s : ℝ) * 3 = 1 + (t : ℝ) := by dsimp [t]; ring
    refine ⟨a.bc, t, ?_, tri_bc _ _ _ time⟩
    have eq := S.bottom j k (j, 1) [(j, 2)] [(j, 0)] rfl t s (by
      change (s : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(1 : ℕ) + (t : ℝ)
      simpa using time)
    rw [C.plan_bc] at eq
    exact eq
  · let t : I := ⟨(s : ℝ) * 3 - 2, by constructor <;> linarith [s.property.2]⟩
    have time : (s : ℝ) * 3 = 2 + (t : ℝ) := by dsimp [t]; ring
    refine ⟨a.ac, unitInterval.symm t, ?_, tri_ca _ _ _ time⟩
    have eq := S.bottom j k (j, 2) [] [(j, 1), (j, 0)] rfl t s (by
      change (s : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(2 : ℕ) + (t : ℝ)
      simpa using time)
    rw [C.plan_ca] at eq
    exact eq

private theorem rim_pair (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ = 1) :
    ∃ (e : Edge V φ) (t : I),
      S.A.disks.chart a z = (S.A.base (S.G.path e t)).val ∧ tri a z = line e t := by
  let y : Period.S := ⟨z.val, by rwa [Metric.mem_sphere, dist_zero_right]⟩
  obtain ⟨s, t, eq, side⟩ := rimSlide_coords y
  have he : z = Rose.square s t := Subtype.ext eq
  rw [he]
  by_cases ht : t = 0
  · subst t
    exact C.bottom_pair S a s
  have h : s = 0 ∨ s = 1 ∨ t = 1 :=
    side.imp_right fun h => h.imp_right fun h => h.resolve_right ht
  have ha : tri a (Rose.square s t) = tri a (Rose.square 0 0) := by
    apply Subtype.ext
    funext i
    classical
    obtain ⟨hb, hc⟩ := Triangle.sides s t h
    obtain ⟨hb', hc'⟩ := Triangle.sides 0 0 (.inl rfl)
    simp only [tri_val, hb, hc, hb', hc']
  rw [S.sides _ _ _ h, ha]
  exact C.bottom_pair S _ _

/-- A continuous CW realization map to the nerve with prescribed values on the characteristic
charts. -/
structure Charts where
  /-- The realization map from the attached graph to the barycentric nerve. -/
  map : C(S.A.stage.carrier, Nerve V)
  point : ∀ i, map (S.A.base (S.G.point i)).val = vertex V ne i
  edge : ∀ e t, map (S.A.base (S.G.path e t)).val = line e t
  face : ∀ a z, map (S.A.disks.chart a z) = tri a z

theorem charts : Nonempty (C.Charts S ne) := by
  obtain ⟨g, pt, edge⟩ := S.G.glue (vertex V ne) (fun e => line e)
    (fun e => line_zero ne e) (fun e => line_one ne e)
  let l := g.comp ⟨S.A.base.symm, S.A.base.symm.continuous⟩
  have low (x : S.G.space) : l (S.A.base x) = g x :=
    congrArg g (S.A.base.symm_apply_apply x)
  have bd (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      tri a z = l ⟨S.A.disks.chart a z, S.A.disks.boundary _ _ hz⟩ := by
    obtain ⟨e, t, he, ht⟩ := C.rim_pair S a z hz
    exact ht.trans ((edge e t).symm.trans ((low _).symm.trans (congrArg l (Subtype.ext he.symm))))
  obtain ⟨f, gl, gd⟩ := Cells.glue S.A.disks l (fun a => tri a) bd
  have hg (x : S.G.space) := (gl (S.A.base x)).trans (low x)
  exact ⟨⟨f, fun i => (hg _).trans (pt i), fun e t => (hg _).trans (edge e t), gd⟩⟩

end WhiteheadDirect.Nerve.Coloring
