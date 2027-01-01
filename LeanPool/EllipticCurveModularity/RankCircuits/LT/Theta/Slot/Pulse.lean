/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Theta.Slot.Core

/-! # Conjugation and norm form on the local product -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open scoped Classical in
/-- The map on adeles of `L` induced by the field map `job`. -/
abbrev flip := Ade.map t.job

open scoped Classical in
lemma flip_flip (x : Ade L) : t.flip (t.flip x) = x := by
  have h := t.jobA_d x
  rw [t.two] at h
  exact h

open scoped Classical in
lemma i_NA₂ (x : Ade L) :
    Ade.map t.i (t.NA x) = x * t.flip x := by
  rw [t.i_NA,t.two,Finset.prod_range_succ,Finset.prod_range_one]
  rfl

variable (v : Spot K r)

open scoped Classical in
/-- The image of a place above `v` under `job`, which again lies above `v`. -/
def twin (w : t.Over v) : t.Over v :=
  ⟨w.val.under t.job, (t.under_job_i _).trans w.property⟩

open scoped Classical in
lemma twin_twin (w : t.Over v) : t.twin v (t.twin v w) = w := by
  have h := t.under_job_d w.val
  rw [t.two] at h
  exact Subtype.ext h

open scoped Classical in
/-- The ring endomorphism of the product of completions above `v` induced by `job`, permuting the
places. -/
@[no_expose] def bar : t.J v →+* t.J v :=
  RingHom.pi fun w =>
    (Spot.map t.job (show w.val.under _ = (t.twin v w).val by rfl)).comp
      (Pi.evalRingHom _ (t.twin v w))

open scoped Classical in
lemma bar_apply (x : t.J v) (w : t.Over v) :
    t.bar v x w = Spot.map t.job (show w.val.under _ = (t.twin v w).val by rfl)
      (x (t.twin v w)) := by rfl

open scoped Classical in
lemma bar_ear (x : Ade L) :
    t.bar v (t.ear v x) = t.ear v (t.flip x) := by
  funext w
  rw [bar_apply,ear_apply,ear_apply,Place.read_def,Place.read_def,flip,Ade.map_apply]
  exact Spot.map_read ..

open scoped Classical in
lemma bar_bar (x : t.J v) : t.bar v (t.bar v x) = x := by
  obtain ⟨x,rfl⟩ := t.ear_surj v x
  rw [bar_ear,bar_ear,flip_flip]

open scoped Classical in
lemma norm_bar (x : t.J v) : ‖t.bar v x‖ = ‖x‖ := by
  have h y : ‖t.bar v y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro w
    rw [bar_apply,Spot.map_norm]
    exact norm_le_pi_norm ..
  exact (h _).antisymm (by simpa only [bar_bar] using h (t.bar v x))

open scoped Classical in
lemma bar_ι (x : v.F) : t.bar v (t.ι v x) = t.ι v x := by
  rw [← v.place.read_post x,ι_ear,bar_ear,flip,Flight.jobA_i]

open scoped Classical in
/-- The multiplicative map `t.J v → v.F` obtained from the adelic norm `NA` read at `v`. -/
@[no_expose] def q : t.J v →* v.F :=
  v.place.read.toMonoidHom.comp (t.NA.comp (t.post v))

open scoped Classical in
lemma q_def (x : t.J v) : t.q v x = v.place.read (t.NA (t.post v x)) := by rfl

open scoped Classical in
@[fun_prop] lemma continuous_q : Continuous (t.q v) :=
  v.place.continuous_read.comp ((Ade.continuous_normMap _).comp (t.continuous_post v))

open scoped Classical in
lemma ι_q (x : t.J v) : t.ι v (t.q v x) = x * t.bar v x := by
  rw [q_def,ι_ear,i_NA₂,map_mul, ← bar_ear,ear_post]

open scoped Classical in
lemma q_ear (x : Ade L) :
    t.q v (t.ear v x) = v.place.read (t.NA x) := by
  apply t.ι_inj v
  rw [ι_q,ι_ear,i_NA₂,map_mul,bar_ear]

open scoped Classical in
lemma q_ι (x : v.F) : t.q v (t.ι v x) = x ^ 2 := by
  apply t.ι_inj v
  rw [ι_q,bar_ι,map_pow,sq]

open scoped Classical in
lemma norm_q_le (x : t.J v) : ‖t.q v x‖ ≤ ‖x‖^2 := by
  rw [← t.norm_ι v (t.q v x),ι_q,sq]
  simpa only [norm_bar] using norm_mul_le x (t.bar v x)

open scoped Classical in
lemma q_zero : t.q v 0 = 0 :=
  norm_eq_zero.mp (le_antisymm (by simpa using t.norm_q_le v 0) (norm_nonneg _))

open scoped Classical in
lemma q_neg (x : t.J v) : t.q v (-x) = t.q v x := by
  apply t.ι_inj v
  rw [ι_q,ι_q,map_neg,neg_mul_neg]

open scoped Classical in
lemma NA_post (x : t.J v) :
    t.NA (t.post v x) = v.place.post (t.q v x) := by
  apply Ade.ext_place
  intro w
  by_cases h : w = v.place
  · subst w; rw [Place.read_post,q_def]
  · rw [Place.read_post_of_ne h]
    change w.spot.place.read _ = _
    rw [← q_ear,t.ear_post_ne (v':=w.spot) h,map_one]

open scoped Classical in
lemma q_prod (x : t.J v) :
    t.q v x = ∏ w : t.Over v, t.NSpot w.property (x w) := by
  rw [q_def,post_def,map_prod,map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Flight.NA, Ade.normMap_spot _ w.property,Place.read_post]

open scoped Classical in
/-- The map on unit groups induced by the local norm `q`. -/
abbrev qU := Units.map (t.q v)

open scoped Classical in
lemma NAU_postU (x : (t.J v)ˣ) :
    t.NAU (t.postU v x) = v.place.postU (t.qU v x) :=
  Units.ext (t.NA_post ..)

open scoped Classical in
/-- The polar form `q(x+y) - q(x) - q(y)` of the local norm. -/
@[no_expose] def cross (x y : t.J v) :=
  t.q v (x+y) - t.q v x - t.q v y

open scoped Classical in
lemma q_add (x y : t.J v) :
    t.q v (x+y) = t.q v x + t.q v y + t.cross v x y := by
  unfold cross; ring

open scoped Classical in
@[fun_prop] lemma continuous_cross {X : Type} [TopologicalSpace X]
    {x y : X → t.J v} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => t.cross v (x z) (y z)) := by
  unfold cross
  exact (((t.continuous_q v).comp (hx.add hy)).sub ((t.continuous_q v).comp hx)).sub
    ((t.continuous_q v).comp hy)

open scoped Classical in
lemma ι_cross (x y : t.J v) :
    t.ι v (t.cross v x y) = x * t.bar v y + t.bar v x * y := by
  simp only [cross,map_sub,ι_q,map_add]
  ring

open scoped Classical in
lemma cross_comm (x y : t.J v) : t.cross v x y = t.cross v y x := by
  unfold cross
  rw [add_comm]; ring

open scoped Classical in
lemma cross_add (x y z : t.J v) :
    t.cross v x (y+z) = t.cross v x y + t.cross v x z := by
  apply t.ι_inj v
  simp only [ι_cross,map_add]
  ring

open scoped Classical in
lemma cross_zero (x : t.J v) : t.cross v x 0 = 0 := by simp [cross,q_zero]

open scoped Classical in
lemma cross_right (x : t.J v) (a : v.F) (y : t.J v) :
    t.cross v x (t.ι v a * y) = a * t.cross v x y := by
  apply t.ι_inj v
  simp only [ι_cross,map_mul,bar_ι]
  ring

open scoped Classical in
lemma cross_left (a : v.F) (x y : t.J v) :
    t.cross v (t.ι v a * x) y = a * t.cross v x y := by
  rw [cross_comm,cross_right,cross_comm]

open scoped Classical in
lemma cross_mul (h x y : t.J v) :
    t.cross v (h*x) (h*y) = t.q v h * t.cross v x y := by
  rw [cross, ← mul_add, map_mul,map_mul,map_mul,cross]
  ring

open scoped Classical in
lemma cross_ear (x y : Ade L) :
    t.cross v (t.ear v x) (t.ear v y) =
      v.place.read (t.NA (x+y) - t.NA x - t.NA y) := by
  rw [cross,← map_add,q_ear,q_ear,q_ear,map_sub,map_sub]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
