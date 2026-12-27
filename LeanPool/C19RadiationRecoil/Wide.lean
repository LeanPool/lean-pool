/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Recoil

/-! # Larger planar domains for the same C19 pulse -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac C19Core.CoarseGraining
open scoped BigOperators
noncomputable section

/-- Longitudinal quotient of the full periodic C19 geometry. -/
def geometry (N : ℕ) : C19Lattice (ZMod N) where
  neighbor z n := z + (c19Coord 2 n : ZMod N)
  neighbor_reverse z n := by simp [c19_reverse_coord]

theorem stencil (N : ℕ) (f : VectorLayer (ZMod N)) (z : ZMod N) :
    vectorStencil (geometry N) f z =
      (12 : ℝ) • (f (z + 1) - f z) + (12 : ℝ) • (f (z - 1) - f z) := by
  norm_num [vectorStencil, geometry, c19Coord, c19Weight, Fin.sum_univ_succ, sub_eq_add_neg]
  module

/-- The exact local force, with the two neighboring layers supplied as site vectors. -/
def siteForce (q right left : SiteVector) : SiteVector :=
  localForce q + transportResponse q
    ((12 : ℝ) • (channels right - channels q) + (12 : ℝ) • (channels left - channels q))

/-- One site of the synchronous centered step. Both fields are advanced. -/
def siteStep (h : ℝ) (p q right left : SiteVector) : SiteVector :=
  (2 : ℝ) • q - p + h ^ 2 • siteForce q right left

/-- One full step on a periodic planar quotient. -/
def step {N : ℕ} [NeZero N] (h : ℝ) (p q : State (ZMod N)) : State (ZMod N) :=
  LeanGauge.advance h (c19Bond (geometry N)) p q

theorem step_apply {N : ℕ} [NeZero N] (h : ℝ) (p q : State (ZMod N)) (z : ZMod N) :
    atSite (step h p q) z =
      siteStep h (atSite p z) (atSite q z) (atSite q (z + 1)) (atSite q (z - 1)) := by
  have hh := congrFun (native_vector_step (geometry N) h p q) z
  change atSite (step h p q) z = _ at hh
  rw [hh]
  simp [siteStep, siteForce, vectorForce, vectorLayer, stencil, two_smul]

/-- Lift a planar state to the ordinary periodic three-dimensional lattice. -/
def lift {N : ℕ} (q : State (ZMod N)) : State (PeriodicCubicSite N) :=
  ⟨fun i => q.psi (i 2), fun i => q.chi (i 2)⟩

theorem lift_step {N : ℕ} [NeZero N] (h : ℝ) (p q : State (ZMod N)) :
    LeanGauge.advance h (c19Bond (periodicC19Geometry N)) (lift p) (lift q) =
      lift (step h p q) := by
  rw [← stateOfLayer_vectorLayer
      (LeanGauge.advance h (c19Bond (periodicC19Geometry N)) (lift p) (lift q)),
    ← stateOfLayer_vectorLayer (lift (step h p q))]
  congr 1
  rw [native_vector_step]
  funext i
  have hh := congrFun (native_vector_step (geometry N) h p q) (i 2)
  change vectorLayer (step h p q) (i 2) = _ at hh
  change _ = vectorLayer (step h p q) (i 2)
  rw [hh]
  rfl

/-- Reflect the longitudinal coordinate and preserve both field components. -/
def mirror {N : ℕ} (q : State (ZMod N)) : State (ZMod N) :=
  ⟨fun z => q.psi (-z), fun z => q.chi (-z)⟩

theorem mirror_step {N : ℕ} [NeZero N] (h : ℝ) (p q : State (ZMod N)) :
    step h (mirror p) (mirror q) = mirror (step h p q) := by
  have eq (z : ZMod N) : atSite (step h (mirror p) (mirror q)) z =
      atSite (step h p q) (-z) := by
    rw [step_apply, step_apply]
    change siteStep h (atSite p (-z)) (atSite q (-z))
      (atSite q (-(z+1))) (atSite q (-(z-1))) = _
    rw [show -(z + 1) = -z - 1 by ring, show -(z - 1) = -z + 1 by ring]
    unfold siteStep siteForce
    rw [add_comm
      ((12 : ℝ) • (channels (atSite q (-z - 1)) - channels (atSite q (-z)))) _]
  exact state_ext (funext fun z => congrArg Prod.fst (eq z))
    (funext fun z => congrArg Prod.snd (eq z))

/-- The same local recurrence on an integer chart without periodic images. -/
def lineStep (h : ℝ) (p q : VectorLayer ℤ) : VectorLayer ℤ :=
  fun z => siteStep h (p z) (q z) (q (z + 1)) (q (z - 1))

/-- The periodic state viewed on its integer covering line. -/
def cover {N : ℕ} (q : State (ZMod N)) : VectorLayer ℤ := fun z => atSite q (z : ZMod N)

theorem cover_step {N : ℕ} [NeZero N] (h : ℝ) (p q : State (ZMod N)) :
    cover (step h p q) = lineStep h (cover p) (cover q) := by
  funext z
  simp [cover, step_apply, lineStep]

/-- Two committed layers after a specified number of exact centered updates. -/
def layers {A : Type} (advance : A → A → A) (p q : A) : ℕ → A × A
  | 0 => (p, q)
  | n + 1 => let pair := layers advance p q n
    (pair.2, advance pair.1 pair.2)

theorem layers_reflect {A : Type} (advance : A → A → A) (reflect : A → A)
    (commutes : ∀ p q, advance (reflect p) (reflect q) = reflect (advance p q))
    (p q : A) (n : ℕ) :
    layers advance (reflect p) (reflect q) n =
      (reflect (layers advance p q n).1, reflect (layers advance p q n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [layers, ih, commutes]

theorem cover_layers {N : ℕ} [NeZero N] (h : ℝ)
    (p q : State (ZMod N)) (n : ℕ) :
    (cover (layers (step h) p q n).1, cover (layers (step h) p q n).2) =
      layers (lineStep h) (cover p) (cover q) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [layers, cover_step, ← ih]

/-- Agreement of both fields on an unwrapped closed interval. -/
def agrees (center : ℤ) (r : ℕ) (p q : VectorLayer ℤ) : Prop :=
  ∀ z : ℤ, center - (r : ℤ) ≤ z → z ≤ center + (r : ℤ) → p z = q z

/-- The exact radius of dependence grows by at most one plane per update. -/
theorem cone (h : ℝ) (p q p' q' : VectorLayer ℤ) (center : ℤ) (n r : ℕ)
    (hp : agrees center (r + n) p p') (hq : agrees center (r + n) q q') :
    agrees center r (layers (lineStep h) p q n).1 (layers (lineStep h) p' q' n).1 ∧
      agrees center r (layers (lineStep h) p q n).2 (layers (lineStep h) p' q' n).2 := by
  induction n generalizing r with
  | zero =>
      exact ⟨hp, hq⟩
  | succ n ih =>
      have hp' : agrees center (r + 1 + n) p p' := by
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using hp
      have hq' : agrees center (r + 1 + n) q q' := by
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using hq
      obtain ⟨old, now⟩ := ih (r + 1) hp' hq'
      constructor
      · intro z zl zh
        exact now z (by omega) (by omega)
      · intro z zl zh
        change lineStep h _ _ z = lineStep h _ _ z
        rw [lineStep, lineStep, old z (by omega) (by omega),
          now z (by omega) (by omega), now (z + 1) (by omega) (by omega),
          now (z - 1) (by omega) (by omega)]

/-- If the initial periodic copies coincide with the localized launch on the
dependence interval, then the later local measurement has no periodic wrap. -/
theorem no_wrap {N : ℕ} [NeZero N] (h : ℝ) (p q : State (ZMod N))
    (p' q' : VectorLayer ℤ) (center : ℤ) (n r : ℕ)
    (hp : agrees center (r + n) (cover p) p')
    (hq : agrees center (r + n) (cover q) q') :
    agrees center r (cover (layers (step h) p q n).1) (layers (lineStep h) p' q' n).1 ∧
      agrees center r (cover (layers (step h) p q n).2) (layers (lineStep h) p' q' n).2 := by
  have hh := cover_layers h p q n
  have old : cover (layers (step h) p q n).1 =
      (layers (lineStep h) (cover p) (cover q) n).1 := congrArg Prod.fst hh
  have now : cover (layers (step h) p q n).2 =
      (layers (lineStep h) (cover p) (cover q) n).2 := congrArg Prod.snd hh
  rw [old, now]
  exact cone h (cover p) (cover q) p' q' center n r hp hq

private theorem cast_eq_on_interval {N r : ℕ} (size : r + 2 < N)
    {z a : ℤ} (zl : -(r : ℤ) ≤ z) (zh : z ≤ r) (al : -2 ≤ a) (ah : a ≤ 0) :
    ((z : ZMod N) = (a : ZMod N)) ↔ z = a := by
  constructor
  · intro h
    have t : ((z - a : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, h, sub_self]
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - a) N).mp t
    have k : |z - a| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd d k)
  · rintro rfl
    rfl

/-- The original slab and two optical samples, expressed using three plane tests. -/
def sampleAt (lit old : Bool) (dir : ℝ) (target front rear : Prop)
    [Decidable target] [Decidable front] [Decidable rear] : SiteVector :=
  let psi := if target then vec (if old then 1 - Complex.I else 1) 0 0 else 0
  let xy := if lit then (if front then (u, v) else if rear then (v, -u) else (0, 0)) else (0, 0)
  let chi := if old then
    vec (xy.1 * clockCos - dir * xy.2 * clockSin : ℝ)
      (xy.2 * clockCos + dir * xy.1 * clockSin : ℝ) radius
    else vec xy.1 xy.2 radius
  (psi, chi)

/-- The original localized launch on the integer chart. -/
def lineLaunch (lit old : Bool) (dir : ℝ) : VectorLayer ℤ :=
  fun z => sampleAt lit old dir (z = 0) (z = -1) (z = -2)

/-- The same initial samples on a wider periodic grid. -/
def launch (N : ℕ) (lit old : Bool) (dir : ℝ) : State (ZMod N) :=
  stateOfLayer fun z => sampleAt lit old dir (z = 0) (z = -1) (z = -2)

theorem launch_six (lit old : Bool) (dir : ℝ) :
    launch 6 lit old dir = RadiationPressure.launch lit dir old := by
  cases lit <;> cases old <;> rfl

theorem seed_agrees {N r : ℕ} (size : r + 2 < N) (lit old : Bool) (dir : ℝ) :
    agrees 0 r (cover (launch N lit old dir)) (lineLaunch lit old dir) := by
  intro z zl zh
  have zl' : -(r : ℤ) ≤ z := by simpa using zl
  have zh' : z ≤ (r : ℤ) := by simpa using zh
  have e0 : ((z : ZMod N) = 0) ↔ z = 0 := by
    simpa only [Int.cast_zero] using cast_eq_on_interval size zl' zh' (a := 0)
      (by norm_num) (by norm_num)
  have e1 : ((z : ZMod N) = -1) ↔ z = -1 := by
    simpa only [Int.cast_neg, Int.cast_one] using cast_eq_on_interval size zl' zh' (a := -1)
      (by norm_num) (by norm_num)
  have e2 : ((z : ZMod N) = -2) ↔ z = -2 := by
    simpa only [Int.cast_neg, Int.cast_ofNat] using cast_eq_on_interval size zl' zh' (a := -2)
      (by norm_num) (by norm_num)
  change sampleAt lit old dir _ _ _ = sampleAt lit old dir _ _ _
  simp only [sampleAt, e0, e1, e2]

/-- Any period greater than the launch width plus the observation radius and
number of updates gives exactly the same local history as the integer chart. -/
theorem launch_no_wrap {N : ℕ} [NeZero N] (n r : ℕ) (size : r + n + 2 < N)
    (lit : Bool) (dir : ℝ) :
    let s := layers (step dt) (launch N lit true dir) (launch N lit false dir) n
    let t := layers (lineStep dt) (lineLaunch lit true dir) (lineLaunch lit false dir) n
    agrees 0 r (cover s.1) t.1 ∧ agrees 0 r (cover s.2) t.2 :=
  no_wrap dt _ _ _ _ 0 n r (seed_agrees size lit true dir) (seed_agrees size lit false dir)

end
end RadiationPressure.Wide
