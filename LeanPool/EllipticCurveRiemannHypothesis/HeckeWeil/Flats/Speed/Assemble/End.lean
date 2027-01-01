/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Solve
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Deploy.Code

/-!
# Closing a representation by packing into lanes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

namespace End

open scoped Classical in
/-- Option elimination -/
@[wire_rule] def once {α β : Type} (u : Option α) (d : β) (f : α → β) :=
  let z := u
  if h : z.isSome then f (z.get h) else d

variable {c : Scale} (l : Level c)

open scoped Classical in
/-- Job indices, `Fin (l.count / c.H)`. -/
@[oom_inline] abbrev Job := Fin (l.count / c.H)

open scoped Classical in
/-- Group blocks into H lanes -/
def lane : Fin c.H × Job l ≃ l.Block := Fintype.equivOfCardEq (by oom)

open scoped Classical in
/-- Index time slots in a lane -/
def slot : Job l × l.Time ≃ Fin (c.T / c.H) := Fintype.equivOfCardEq (by oom)

variable {l} (r : Rep l)

open scoped Classical in
/-- A key element of `r` for every job. -/
@[oom_inline] abbrev Keys := Job l → r.key.α
open scoped Classical in
/-- A bank element of `r` for every job. -/
@[oom_inline] abbrev Guess := Job l → r.bank.α
open scoped Classical in
/-- A tape of `T / H` inputs, one lane of the full tape. -/
@[oom_inline] abbrev LaneTape (c : Scale) := Fin (c.T / c.H) → c.Input

open scoped Classical in
/-- The frame of job `j`: its key together with the inputs of `y` at the slots of block `j`. -/
@[wire_rule] def laneFrame (y : LaneTape c) (k : Keys r) (j : Job l) : Frame l r.key :=
  (k j, fun t => y (slot l (j, t)))

open scoped Classical in
/-- Sign function for `Checks`; options allow key/guess decode failure. -/
def test (y : LaneTape c) (k : Option (Keys r)) (g : Option (Guess r)) : SignType :=
  once k 0 fun keys => once g 0 fun guess =>
    ∏ j, settle l (r.run (laneFrame r y keys j, guess j))

open scoped Classical in
/-- Block product within a lane (zero on bad key codes) -/
def laneSum (p : Bits (width (Keys r)) × LaneTape c) : ℚ :=
  ∑ u, (test r p.2 (dec le_rfl p.1) (some u) : ℚ)

open scoped Classical in
lemma cheap (short : l.d = c.s) : Checks (laneSum r) c.fastCost c.fastCost := by
  refine ⟨width (Guess r), by oom,
    (fun p => test r p.1.2 (dec le_rfl p.1.1) (dec le_rfl p.2)), ?_, fun p => ?_⟩
  · wire [test, settle_gates l short]
    oom
  · exact (sum_dec le_rfl
      (fun u => (test r p.2 (dec le_rfl p.1) u : ℚ))
      (by simp [test, once])).symm

open scoped Classical in
lemma laneSum_eq (y : LaneTape c) (k : Keys r) :
    laneSum r (enc le_rfl k, y) = ∏ j, r.block (laneFrame r y k j) := by
  unfold laneSum
  simp only [dec_enc]
  change ∑ u : Guess r, (((∏ j, settle l (r.run (laneFrame r y k j, u j))) : SignType) : ℚ) =
    (∏ j, r.block (laneFrame r y k j) : ℚ)
  simp only [cast_sign_prod, settle_cast, Rep.block, Fintype.prod_sum]

open scoped Classical in
/-- The keys of the jobs, read from the commands of ticket `p` on the `i`-th lane. -/
@[wire_rule] def packedKeys (p : Ticket l r.key) (i : Fin c.H) : Keys r :=
  fun j => (p.cmd (lane l (i, j))).knob

open scoped Classical in
/-- Gather lane instructions from ticket (ignoring `ok`) -/
def packTicket (p : Ticket l r.key) : c.FastInst (width (Keys r)) where
  exponent := ⟨p.exp.val, by oom⟩
  code i := enc le_rfl (packedKeys r p i)
  read i b :=
    let z := (slot l).symm b
    (p.cmd (lane l (i, z.1))).read z.2

open scoped Classical in
/-- For an optional index, builds the fast instance that packs the tickets of the jobs whose issued
ticket is `ok`. -/
def issue (u : Option r.index.α) : Option (c.FastInst (width (Keys r))) :=
  once u none fun j =>
    let p := r.issue j
    if p.ok then some (packTicket r p) else none

open scoped Classical in
/-- Packed evaluator at final height -/
def fast (short : l.d = c.s) : c.Fast where
  a := width r.index.α
  b := width (Keys r)
  a_le := by oom
  b_le := by oom
  inst u := issue r (dec le_rfl u)
  gates := by wire [issue, packTicket]; oom
  localSum := laneSum r
  cheap := cheap r short

open scoped Classical in
/-- Term for a given `Fast` instruction (all lanes) -/
def laneValue (x : Tape c) (p : c.FastInst (width (Keys r))) : ℚ :=
  2 ^ p.exponent.val * ∏ i, laneSum r (p.code i, x ∘ p.read i)

open scoped Classical in
lemma pack_eq (x : Tape c) (p : Ticket l r.key) :
    laneValue r x (packTicket r p) =
      2 ^ p.exp.val * ∏ b, r.block ((p.cmd b).frame x) := by
  have h (i : Fin c.H) :
      laneSum r ((packTicket r p).code i, x ∘ (packTicket r p).read i)
      = ∏ j, r.block ((p.cmd (lane l (i, j))).frame x) := by
    refine (laneSum_eq r _ (packedKeys r p i)).trans (Finset.prod_congr rfl fun j _ => ?_)
    simp [laneFrame, Command.frame, packedKeys, packTicket]
  simp only [laneValue, h]
  refine congrArg (2 ^ p.exp.val * ·) ?_
  simpa only [Fintype.prod_prod_type] using
    (lane l).prod_comp (fun b => r.block ((p.cmd b).frame x))

open scoped Classical in
lemma exact_eval (short : l.d = c.s) (x : Tape c) :
    (fast r short).eval x = r.eval x := by
  refine (sum_dec le_rfl
    (fun u => (issue r u).elim 0 (laneValue r x)) rfl).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (r.issue j).ok = true <;> simp [issue, once, h, Rep.term, pack_eq]

end End
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
