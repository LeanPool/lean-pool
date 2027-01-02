/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Value
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Perturb

/-! # Net trades and energy -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

variable (s : 𝕜) (e : Template) (r : ℝˢ) (f g : Fuel)
variable (X Y : V.Pt) (z : Site → Site → 𝕜)

/-- Negative deficit (surplus) testing from f (source) against g (target).
Cross-distance z(v,u) from mapped source state v to target state u. -/
def surplus (v : Site) :=
  D.toll e r f X v - D.toll e r g Y v +
    (e.dist r v).E (fun i => z v (e.wire v i)^2 -
      (D.run e r g Y v).d (D.run e r g Y (e.wire v i)) ^ 2) / 2
    - z v v ^ 2 / 2

/-- The net trade conditions: reversibility of the template, legality of `z`, a cross-distance
four-point bound, and a cross-distance triangle bound. -/
structure NetTrade : Prop where
  reversible : e.Reversible r s
  legal_z : Legal z
  /-- Cross-distance four point. -/
  quad {v u} : e.On v → e.On u →
    z v u ^ 2 + z u v ^ 2 ≤ₐ[s]
      (D.run e r f X v).d (D.run e r f X u)^2 +
      (D.run e r g Y v).d (D.run e r g Y u)^2 + 2*z v v*z u u
  /-- Cross-distance triangle. -/
  triangle {v} : e.On v → ∀ u,
    |z v u - (D.run e r g Y v).d (D.run e r g Y u)| ≤ₐ[s] z v v
  /-- Adjustment at boundary edges. -/
  boundary {v} : e.On v → ∀ i, ¬e.On (e.wire v i) →
    z v (e.wire v i)^2 - e.refund g E (e.wire v i)
      ≤ₐ[s] D.spanCost e r f X v i
  /-- Local optimality. -/
  local_gap {v} : e.On v → 0 ≤ₐ[s] D.surplus e r f g X Y z v

namespace NetTrade

open scoped Classical in
/-- Internal flow that cancels in total. -/
def flux (v u : Site) :=
  if e.On v ∧ e.On u then (z u u^2 - z v v^2 + z v u^2 - z u v^2) / 4 else 0

open scoped Classical in
/-- The diagonal value `z v v` if `v` is on the template and `0` otherwise. -/
def diag (v : Site) := if e.On v then z v v else 0

open scoped Classical in
/-- The expected squared difference of diagonals between `v` and its wired neighbors under the
distribution at `v`. -/
def energy (v : Site) :=
  (e.dist r v).E (fun i => (diag e z v - diag e z (e.wire v i))^2)

open scoped Classical in
theorem energy_nonneg (v) : 0 ≤ energy e r z v := by
  unfold energy; focus_sum; intro; cash

variable {D s e r f g X Y z} (h : D.NetTrade s e r f g X Y z) {v : Site}
include h

open scoped Classical in
/-- Local energy budget. At off-neighbor use boundary d² saving,
at on-neighbor use four point. -/
theorem budget (t : e.On v) :
    energy e r z v / 4 + D.surplus e r f g X Y z v ≤ₐ[s]
      D.price e r f X v - D.price e r g Y v +
      (e.dist r v).E (fun i => flux e z v (e.wire v i)) := by
  unfold energy surplus price
  focus_sum; intro i
  by_cases a : e.On (e.wire v i)
  · simp only [diag, t, ↓reduceIte, a, Template.share, one_div, spanCost, Template.refund,
        sub_zero, flux, and_self]
    xtrop [h.quad t a]
  simp only [diag, t, ↓reduceIte, a, sub_zero, Template.share, one_div, flux, and_false, add_zero]
  xtrop [h.boundary t i a] unfold [spanCost]

open scoped Classical in
theorem global_budget (t : e.On v) :
    e.payment r v * (energy e r z v / 4 + D.surplus e r f g X Y z v) ≤ₐ[s]
      D.value e r f X - D.value e r g Y := by
  have l := h.legal_z
  refine h.reversible.production (fun v => energy e r z v / 4 + D.surplus e r f g X Y z v)
    _ _ (by legal) (by legal)
    (flux e z) (by unfold flux; legal)
    ?_ (by intro v u a; simp [flux,a])
    ?_ (fun _ => h.budget) t
  · intro v u
    unfold flux
    simp only [and_comm]
    split <;> cash
  intro v a
  trop [h.local_gap a,energy_nonneg e r z v]

open scoped Classical in
theorem value_le : D.value e r g Y ≤ₐ[s] D.value e r f X := by
  have t := h.reversible.good.terminal_on
  trop [h.global_budget t,h.local_gap t,energy_nonneg e r z e.terminal]

variable (eq : D.value e r f X ≤ₐ[s] D.value e r g Y)
include eq

open scoped Classical in
theorem zeroes (t : e.On v) :
    energy e r z v =ₐ[s] 0 ∧ D.surplus e r f g X Y z v =ₐ[s] 0 := by
  trop [h.global_budget t,h.local_gap t,energy_nonneg e r z v,h.reversible.visible t]

open scoped Classical in
theorem close (t : e.On v) : z v v ≺ₐ[s] 1 := by
  have l := h.legal_z
  have k := h.reversible.good.flat h.reversible.damp h.reversible.moderate
    (diag e z) (by unfold diag; legal) (fun _ a => by simp [diag,a])
    (fun _ t => (h.zeroes eq t).1) v
  rw [diag,ite_eq_left t] at k
  trop

open scoped Classical in
theorem toll {S} (target : D.Session S e r g Y) (t : e.On v)
    (a : e.mode v ≠ .ignite ∨ ρ J ≼ₐ[s] 1) :
    D.toll e r f X v =ₐ[s] D.toll e r g Y v := by
  have d := h.close eq t
  have k : (e.dist r v).E (fun i => z v (e.wire v i)^2 -
      (D.run e r g Y v).d (D.run e r g Y (e.wire v i)) ^ 2) =ₐ[s] 0 := by
    focus_sum; intro i
    xtrop [h.triangle t (e.wire v i),target.wire_mod h.reversible.moderate t a i]
  have b := (h.zeroes eq t).2
  unfold surplus at b
  trop

end NetTrade
end OAI.NumberTheory.RankCircuits.Harp.Instrument
