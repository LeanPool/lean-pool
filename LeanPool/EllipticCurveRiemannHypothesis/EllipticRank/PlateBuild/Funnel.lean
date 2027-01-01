/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.PlateBuild.Stage

/-! # Funnel arrows from racks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical in
lemma row_inj {I : NSA.Obj} (S : HFinset I) : Function.Injective (rowList S) := by
  intro i j e
  standardize with e; exact S.equivFin.symm.injective (Subtype.ext e)

open scoped Classical in
lemma cell_out (x : Sigil p A) (i) (k : Key letters) (g : k ∉ x.val.support) :
    cell x i k = 0 := by
  simp only [Expr.mem_support, ne_eq, Decidable.not_not] at g
  exact Subtype.ext (by simp [cell,g])

open scoped Classical in
/-- Wire map from a line to an ample list; map each index to matching key if available,
restricted to selected columns. -/
def funnel (t : Rack D) (m : Line T) (P : T.ix → Prop) (hq : Legal P := by legal) :
    Arr T (span t) :=
  ⟨fun i j => if P j ∧ line t i = m j then 1 else 0, by legal⟩

open scoped Classical in
lemma funnel_yes (t : Rack D) (m : Line T) (P : T.ix → Prop)
    (x : Sigil p A) (h : x.val.support ≤ t.val)
    (i j) (y : P j) (hq : Legal P := by legal) :
    ((form (line t) x).comp (funnel t m P hq)) i j = cell x i (m j) := by
  rw [MatZ.comp_entry]
  by_cases e : m j ∈ t.val
  · obtain ⟨k,w⟩ : ∃ k, line t k = m j := row_onto e
    rw [Integer.sum_eq_single k _ ?_ ?_]
    · simp [funnel,y,w,form]
    · intro k' g
      have u : line t k' ≠ m j := fun e => g (row_inj _ (e.trans w.symm))
      simp [funnel,u]
    · legal
  · rw [cell_out _ _ _ (fun s => e (h s))]
    have u (k) : line t k ≠ m j := fun z => e (by rw [←z]; exact row_mem ..)
    simp [funnel,u]

open scoped Classical in
lemma funnel_no (t : Rack D) (m : Line T) (P : T.ix → Prop)
    (x : Sigil p A) (i j) (y : ¬ P j) (hq : Legal P := by legal) :
    ((form (line t) x).comp (funnel t m P hq)) i j = 0 := by
  simp [MatZ.comp_entry,funnel,y]

open scoped Classical in
/-- The funnel arrow with the always-true predicate. -/
abbrev insertAll (t : Rack D) (m : Line T) : Arr T (span t) := funnel t m (fun _ => True)

open scoped Classical in
/-- Evaluation on any line factors through evaluation on an ample one. -/
lemma scan_insert (m : Line T) {t : Rack D} (x : Sigil p A)
    (s : x.val.support ≤ t.val) :
    scan m x = (scan (line t) x).comp (run h X (insertAll t m)) := by
  unfold scan; rw [←run_comp]
  exact congrArg _ (MatZ.eq_of_entries fun i j =>
      (funnel_yes _ m (fun _ => True) _ s i j trivial).symm)

open scoped Classical in
instance : SemilatticeSup (Rack D) := Subtype.semilatticeSup fun _ _ => light_sup

open scoped Classical in
/-- Expression support. -/
def keysOf (x : Sigil p A) : Rack D := ⟨_,x.prop.1.1⟩

open scoped Classical in
@[legal] lemma legal_keysOf : Legal (@keysOf D G kx C h X p) := by unfold keysOf; legal

open scoped Classical in
/-- The support of the expression of a claim. -/
@[internal] def uses : claims letters ⟶ᵢ HFinset (keys letters) :=
  ★(fun c => c.expr.support)

open scoped Classical in
lemma uses_parse (c : Safe p) : uses c.val = (keysOf (parse c)).val := by
  change _ = (cx c.val).support
  generalize c.val = b; standardize; rfl

open scoped Classical in
/-- All keys used by a guard. -/
def spine (g : File p) : Rack D :=
  ⟨splice g.val uses, light_splice g.prop.1 (fun c s => by
    let k : Safe p := ⟨c,g.prop.2 _ s⟩
    change D.Light (uses k.val)
    rw [uses_parse]; exact (keysOf (parse k)).prop)⟩

open scoped Classical in
@[legal] lemma legal_spine : Legal (@spine D G kx C h X p) := by unfold spine; legal

open scoped Classical in
lemma leg {g : File p} (c : Safe p) (s : c.val ∈ g.val) : keysOf (parse c) ≤ spine g := by
  intro j m; exact mem_splice.mpr ⟨_,s,by rw [uses_parse]; exact m⟩

open scoped Classical in
@[legal] lemma legal_rack_sup : Legal (fun r s : Rack D => r ⊔ s) := by
  legal_intro P r hr s hs
  change Plot (fun i => (r i).val ⊔ (s i).val)
  legal

open scoped Classical in
lemma sol_insert (m : Line T) {g : File p} {t : Rack D}
    (s : spine g ≤ t) :
    sol m g = (run h X (insertAll t m)).preimage (sol (line t) g) :=
  sol_pre _ _ _ _ (fun c i => scan_insert m _ ((leg c i).trans s))

end OAI.NumberTheory.EllipticRank.PlateBuild
