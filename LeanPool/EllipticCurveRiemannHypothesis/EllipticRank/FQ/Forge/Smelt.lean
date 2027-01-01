/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Batch

/-! # Cords, lines and charms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

open scoped Classical in
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX

open scoped Classical in
private theorem plus_inf (L : Lab z) (E : Plan a)
    {g k} (hg : (stock z).Ok g) (hk : (stock z).Ok k)
    (h : ∀ o, L.motor.Knows o E.lockup g) :
    L.zone (E.plus (hg.sup hk)) = L.zone (E.plus hg) ⊓ L.zone (E.plus hk) := by
  apply le_antisymm
  · intro o p m
    obtain ⟨i,w,t,e⟩ := L.motor.mem_zone.mp m
    change L.motor.Silent o (plug i ▷ (E.g ⊔ (g ⊔ k))) at t
    rw [Op.load_sup,Op.load_sup] at t
    rw [Zone.mem_inf]
    refine ⟨L.motor.mem_zone.mpr ⟨i,w,?_,e⟩,L.motor.mem_zone.mpr ⟨i,w,?_,e⟩⟩
    · rw [Card.plus,Op.load_sup]; exact t.fst.both t.snd.fst
    · rw [Card.plus,Op.load_sup]; exact t.fst.both t.snd.snd
  · intro o p m
    obtain ⟨a',b⟩ := Zone.mem_inf.mp m
    obtain ⟨i,w,t,rfl⟩ := L.motor.mem_zone.mp b
    rw [Card.plus,Op.load_sup] at t
    refine L.motor.mem_zone.mpr ⟨i,w,?_,rfl⟩
    rw [Card.plus,Op.load_sup,Op.load_sup]
    exact t.fst.both (((L.motor.locked_zone hg (h o) w.plays t.fst).mp a').both t.snd)

open scoped Classical in
private theorem plus_pre (L : Lab z) (E : Plan a) (d : Tick z.G)
    {g} (hg : (stock z).Ok g)
    (h : ∀ o, L.motor.Knows o E.lockup g) :
    L.zone (E.plus (hg.shift d.neg_mod)) =
      (L.zone E).rollPre (z.G.res d.val) (L.zone (E.plus hg)) := by
  apply le_antisymm
  · intro o p m
    have a := (L.motor.plus_le _ _) m
    exact Zone.mem_rollPre.mpr ⟨a,(L.motor.roll_locked d E hg (h o) a).mpr m⟩
  · intro o p m
    obtain ⟨a,b⟩ := Zone.mem_rollPre.mp m
    exact (L.motor.roll_locked d E hg (h o) a).mp b

namespace Batch
variable (x : Batch a) (r : z.Voices a)

open scoped Classical in
/-- The target of `abc z` with the shape `a` and the voice `r`. -/
@[internal] def medium (r : z.Voices a) : Target (abc z) := ★[a := a.val](⟨a,r⟩)

open scoped Classical in
/-- The internal form of the expression `Kiln.cord x r`. -/
@[internal] def cord : Expr (medium r) := ★(Kiln.cord x r)

variable {r}

open scoped Classical in
/-- The internal form of the command `t` as a sensor at `medium r`. -/
@[internal] def heat (t : z.Cmd r) : Sensor (medium r) := ★(t)

open scoped Classical in
/-- The guard with the single claim of sensor `heat t`, offset `0` and expression `x.cord r`. -/
def line (t : z.Cmd r) : Guard (abc z) := {see (heat t) 0 (x.cord r)}
-- transfer
open scoped Classical in
attribute [internal] line

open scoped Classical in
theorem cord_foot : (x.cord r).support ≤ {x.slot r} :=
  single_support (by standardize; exact ⟨_,rfl⟩)

open scoped Classical in
theorem line_foot (t : z.Cmd r) : root (x.line t) ≤ {x.slot r} := by
  rw [line,root_see]; exact x.cord_foot

variable {t : z.Cmd r}

open scoped Classical in
theorem line_ok (h : x.Sings r) (ht : z.Valid t) : (stock z).Ok (x.line t) := by
  refine Budget.see_ok ⟨?_,?_⟩ z.G.mod_zero (good_single h (x.cord_foot))
  · rw [show targetShape (medium r) = a.val from by standardize; rfl]
    exact a.property
  · standardize with ht; exact ht

open scoped Classical in
/-- Batch plan with command claim imposed. -/
def smelt (h : x.Sings r) (t : z.Cmd r) (ht : z.Valid t) : Plan a :=
  x.glazed h (x.line_ok h ht)

open scoped Classical in
@[legal] theorem legal_smelt : Legal (@smelt z) := by unfold smelt; legal

open scoped Classical in
/-- The scene at hot mode `i` from the glass of `x` with the melted test of `t`. -/
@[internal] def charm (t : z.Cmd r) (i : z.loc) : Scene (hot z i) a :=
  ★(Kiln.glass x (some i) (Kiln.melted r t i 0))

variable (ω : Oracle.Eye) (i : z.loc)

open scoped Classical in
theorem depicts_smelt (h : x.Sings r) (ht : z.Valid t) :
    Depicts ω (x.charm t i) (x.smelt h t ht) := by
  refine depicts_single ω h _ (x.line t) (glazed_g ..) rfl (x.line_foot _) ?_
  standardize
  refine ⟨_,?_,rfl⟩
  change Ties (Kiln.hear x r (some i) (Kiln.line x r t 0)) _
  rw [Kiln.hear_line]

open scoped Classical in
/-- Output eye test knows claim because taps full label. Hence membership in
subzone can use any solution with desired output, enabling intersection and roll-preimage rules. -/
private theorem lock (h : x.Sings r) (ht : z.Valid t) {o} :
    (Slice ω (hot z i)).motor.Knows o ((x.rawPlan r h).lockup) (x.line t) := by
  have e : (x.rawPlan r h).lockup = {see (seeAll a) 0 (x.rod r)} := bot_sup_eq _
  refine sparks_knows h (Plan.ok_lockup _) (by rw [e,root_see]; exact x.footprint r)
    (x.line_ok h ht) (x.line_foot _) ?_
  rw [e]
  fqstd with ht
  change Kiln.hear x r (some i) (Kiln.line x r t 0) ≤ Kiln.hear x r (some i) _
  rw [Kiln.hear_eye,Kiln.hear_line]
  unfold Kiln.melted
  refine ((ht i).2.1.shift _).pull_le ?_
  simp only [hurdle, map_zero, add_zero, zero_add]
  exact fun _ _ h => congrArg r.code (h.eq (f:=_root_.id) le_rfl)

open scoped Classical in
/-- Local mute. -/
abbrev molten (h : x.Sings r) (t : z.Cmd r) (ht : z.Valid t) :=
  (Slice ω (hot z i)).zone (x.smelt h t ht)

open scoped Classical in
theorem molten_le (h : x.Sings r) (ht : z.Valid t) :
    x.molten ω i h t ht ≤ (Slice ω (hot z i)).zone (x.rawPlan r h) :=
  (Slice ω (hot z i)).motor.plus_le (x.rawPlan r h) (x.line_ok h ht)

open scoped Classical in
theorem molten_add (h : x.Sings r) {u : z.Cmd r} (ht : z.Valid t) (hu : z.Valid u) :
    x.molten ω i h (t+u) (ht.add hu) = x.molten ω i h t ht ⊓ x.molten ω i h u hu := by
  refine Eq.trans ?_ (plus_inf (Slice ω (hot z i)) (x.rawPlan r h)
    (x.line_ok h ht) (x.line_ok h hu) (fun _ => x.lock ω i h ht))
  apply (x.depicts_smelt ω i h (ht.add hu)).shows.eq
  apply Depicts.shows
  refine depicts_single ω h _ (x.line t ⊔ x.line u) (bot_sup_eq _) rfl
    (by rw [root_sup]; exact sup_le (x.line_foot t) (x.line_foot u)) ?_
  standardize
  refine ⟨_,?_,rfl⟩
  refine (Kiln.hear_union x r (some i) (Kiln.line x r t 0) (Kiln.line x r u 0)).trans ?_
  rw [Kiln.hear_line,Kiln.hear_line]
  simp only [Kiln.melted, add_zero, Pi.add_apply, Test.add_shift, Test.add_pull]
  exact .refl _

open scoped Classical in
theorem molten_pre (h : x.Sings r) (ht : z.Valid t) (d : Tick z.G) :
    x.molten ω i h _ (ht.waitCmd d.nonneg) =
      ((Slice ω (hot z i)).zone (x.rawPlan r h)).rollPre (z.G.res d.val) (x.molten ω i h t ht) := by
  refine Eq.trans ?_ (plus_pre _ _ _ (x.line_ok h ht) (fun _ => x.lock ω i h ht))
  apply (x.depicts_smelt ω i h (ht.waitCmd d.nonneg)).shows.eq
  apply Depicts.shows
  refine depicts_single ω h _ {see (heat t) (-d.val) (x.cord r)} ?_ rfl
    (by rw [root_see]; exact x.cord_foot) ?_
  · change ⊥ ⊔ (x.line t).shift _ = _
    simp [line]
  · generalize d.val = D
    standardize
    refine ⟨_,?_,rfl⟩
    change Ties (Kiln.hear x r (some i) (Kiln.line x r t (-D))) _
    rw [Kiln.hear_line]
    simp only [Kiln.melted, add_zero, Test.shift_shift, add_comm]
    exact .refl _

end Batch
end OAI.NumberTheory.EllipticRank.Forge
