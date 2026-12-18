/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodLift
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodArcs
public import LeanPool.WhiteheadAsphericity.CyclicTowers.DiskPort

/-!
# The obstruction to filling a circle-valued boundary map

Lift the two arcs with a common initial point. The difference of their
endpoints is an integer independent of the chosen lifts. If it vanishes
the lifts agree on overlaps and glue to a real-valued map. Extending a
linear homotopy from zero over the disk then gives the desired filling.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Period

theorem arc_lifts (f : C(S, Circle)) :
    ∃ u v : C(I,ℝ), (∀ t, proj (u t) = f (first t)) ∧
      (∀ t, proj (v t) = f (second t)) ∧ u 0 = v 0 := by
  obtain ⟨x,hx⟩ := onto (f (first 0))
  have h : (f.comp first) 0 = proj x := hx.symm
  have k : (f.comp second) 0 = proj x := (congrArg f first_zero.symm).trans hx.symm
  exact ⟨cover.liftPath (f.comp first) x h,cover.liftPath (f.comp second) x k,
    fun t => congrFun (cover.liftPath_lifts _ x h) t,
    fun t => congrFun (cover.liftPath_lifts _ x k) t,
    (cover.liftPath_zero _ x h).trans (cover.liftPath_zero _ x k).symm⟩

theorem exists_period (f : C(S, Circle)) : ∃ n : ℤ, ∀ u v : C(I, ℝ),
    (∀ t, proj (u t) = f (first t)) → (∀ t, proj (v t) = f (second t)) →
    u 0 = v 0 → (n : ℝ) = u 1 - v 1 := by
  obtain ⟨a,b,ha,hb,h0⟩ := arc_lifts f
  obtain ⟨n,hn⟩ := integral ((ha 1).trans ((congrArg f first_one).trans (hb 1).symm))
  refine ⟨n,fun u v hu hv hz => ?_⟩
  have h1 := displacement (u := a) (v := u) fun t => (ha t).trans (hu t).symm
  have h2 := displacement (u := b) (v := v) fun t => (hb t).trans (hv t).symm
  linarith

/-- Choose the integer translation associated with a loop in the additive circle. -/
def number (f : C(S, Circle)) : ℤ := (exists_period f).choose

theorem number_add (f g : C(S, Circle)) : number (f + g) = number f + number g := by
  obtain ⟨u,v,hu,hv,h0⟩ := arc_lifts f
  obtain ⟨r,s,hr,hs,h1⟩ := arc_lifts g
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add]
  have h : (number (f+g) : ℝ) = (u+r) 1 - (v+s) 1 :=
    (exists_period (f+g)).choose_spec (u+r) (v+s)
      (fun t => (AddCircle.coe_add 1 (u t) (r t)).trans (congrArg₂ (·+·) (hu t) (hr t)))
      (fun t => (AddCircle.coe_add 1 (v t) (s t)).trans (congrArg₂ (·+·) (hv t) (hs t)))
      (congrArg₂ (·+·) h0 h1)
  have a : (number f : ℝ) = u 1 - v 1 := (exists_period f).choose_spec u v hu hv h0
  have b : (number g : ℝ) = r 1 - s 1 := (exists_period g).choose_spec r s hr hs h1
  rw [h,a,b,ContinuousMap.add_apply,ContinuousMap.add_apply]
  ring

/-- The additive winding-number homomorphism on circle-valued maps from the boundary square. -/
def period : C(S,Circle) →+ ℤ := AddMonoidHom.mk' number number_add

theorem boundary_lift (f : C(S, Circle)) (hf : period f = 0) :
    ∃ g : C(S,ℝ), ∀ z, proj (g z) = f z := by
  obtain ⟨u,v,hu,hv,h0⟩ := arc_lifts f
  have h : (period f : ℝ) = u 1 - v 1 := (exists_period f).choose_spec u v hu hv h0
  rw [hf,Int.cast_zero] at h
  obtain ⟨g,hg,hg'⟩ := glue u v h0 (sub_eq_zero.mp h.symm)
  refine ⟨g,fun z => ?_⟩
  obtain ⟨w,rfl⟩ := arcs_quotient.surjective z
  rcases w with t | t
  · exact (congrArg proj (hg t)).trans (hu t)
  · exact (congrArg proj (hg' t)).trans (hv t)

theorem extend (f : C(S, Circle)) (hf : period f = 0) :
    ∃ g : C(Disk 2,Circle), ∀ z : S, g (TwoSphere.rimMap z) = f z := by
  obtain ⟨k,hk⟩ := boundary_lift f hf
  let wall : C(I × S,ℝ) := ⟨fun z => (z.1 : ℝ) * k z.2,
    (continuous_subtype_val.comp continuous_fst).mul (k.continuous.comp continuous_snd)⟩
  let b := ContinuousMap.const (Disk 2) (0 : ℝ)
  have hz : ∀ z, wall (0,z) = b (CyclicTowers.DiskHEP.boundaryInclusion 2 z) :=
    fun z => by simp [wall,b]
  let e := CyclicTowers.DiskHEP.extend b wall hz
  let g : C(Disk 2,Circle) := ⟨fun z => proj (e (1,z)),
    cover.continuous.comp (e.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨g,fun z => ?_⟩
  have he : e (1,TwoSphere.rimMap z) = k z :=
    (CyclicTowers.DiskHEP.extend_side b wall hz 1 z).trans (by simp [wall])
  exact (congrArg proj he).trans (hk z)

end WhiteheadDirect.Period
