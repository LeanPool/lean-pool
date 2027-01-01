/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.High
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectrum.Arena

/-! # Receivers of arenas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set

variable {S : Scene} {F : Frame S}
variable {K α : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
variable {H : Config.Costs S K}
variable [Finite α] [Nonempty α]

open scoped Classical in
/-- A model realizes arena norms on words with leaves available at zero. -/
def Accepts (R : Arena H v) (c : Config S K α) (ts)
    {M : Model.{1} S (Cp p)} (x : M.Symbol α) :=
  ∀ (w : Word S (Cp p) α), w.All (c.Holds (S.core 0)) →
    ‖x.eval w‖ = R.N c ts 0 w

open scoped Classical in
/-- Joint model via a signal carrying all available information. -/
lemma receiver (R : Arena H v) {c : Config S K α} {ts : Multiset (ATest S (Cp p) α)}
    (hc : Valid c ts) :
    ∃ M, ∃ x : Model.Symbol M α, Accepts R c ts x := by
  let s (a b : α) := ∀ r ∈ c.records, r.site = S.core 0 → r.eqv.r a b
  let t : Setoid α := ⟨s, fun _ r _ _ => r.eqv.refl' _,
    fun h r m e => r.eqv.symm' (h r m e),
    fun h k r m e => r.eqv.trans' (h r m e) (k r m e)⟩
  let f (a : α) := (Quotient.mk t a).out
  have held : c.Holds (S.core 0) f :=
    fun _ _ h => congrArg Quotient.out (Quotient.sound (s := t) h)
  obtain ⟨M,x,e⟩ := R.model hc held
  refine ⟨M,x,fun w h => ?_⟩
  rw [e,Function.comp_apply]
  congr 1
  induction w with
  | leaf z =>
    simp only [Word.map,Word.leaf.injEq]
    exact funext fun a => h (Quotient.exact (Quotient.out_eq (Quotient.mk t a)))
  | add _ _ i j => simp [Word.map,i h.1,j h.2]
  | mul _ _ i j => simp [Word.map,i h.1,j h.2]
  | cut _ _ _ _ i => simp [Word.map,i h]

variable {M : Model.{1} S (Cp p)} {x : M.Symbol α} {d : ℝ}

open scoped Classical in
lemma High.project {y : M.A} (h : High d y) {U : Set F.M} (u : IsCell U) :
    High d (M.act.e F U y) := (M.contraction F u y).trans h

open scoped Classical in
omit [Finite α] [Nonempty α] in
lemma High.value (x : M.Symbol α) {z : α → Cp p} (h : ∀ i, High d (z i)) :
    High d (x.val z) := x.bound _ (Real.exp_pos _).le h

variable {R : Arena H v} {c : Config S K α} {ts : Multiset (ATest S (Cp p) α)}

open scoped Classical in
lemma Accepts.cut (h : Accepts R c ts x) {w} (hw : Word.All (c.Holds (S.core 0)) w)
    {U : Set F.M} (u : IsCell U) :
    (R.N c ts 0 (w.cut F U u) ≤ Real.exp (-d)) ↔ High d (M.act.e F U (x.eval w)) := by
  rw [← h (w.cut F U u) hw]; rfl

open scoped RealInnerProductSpace

open scoped Classical in
lemma Accepts.wall (h : Accepts R c ts x) (hc : Valid c ts)
    {z : α → Cp p} (unit : ∀ i, ‖z i‖ ≤ 1)
    (held : c.Holds (S.core 0) z) (a : F.M) (held' : c.Holds (F.site a) z)
    {U : Set F.M} (u : IsCell U) (b : ∀ t ∈ U, d ≤ ⟪a, t⟫) :
    High d (M.act.e F U (x.val z)) :=
  (h.cut (w := .leaf z) held u).mp (R.wall hc 0 F a z held (by simpa) unit u d b)

end OAI.NumberTheory.EllipticRank.Apex
