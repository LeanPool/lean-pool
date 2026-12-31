/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Zones
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Symphony
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Proven

/-! Spend matching charges on shot lists. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

namespace Setup
variable (p : Setup t S)

open scoped Classical in
lemma pad_ticket : p.desk.Safe ∅ p.W p.V :=
  .of_rule .bad ⟨rfl,rfl⟩

open scoped Classical in
lemma knob_ticket (v : Spot E none) (h : Knob) :
    p.desk.Safe ∅ (h.ade v) (h.ade (v.under t.i)) := by
  apply Desk.Safe.of_rule (.sky (v.under t.i))
  change (Zone.skyRule ..).takes ..
  let i : Letter t (v.under t.i) Knob := (⟨v,rfl⟩,h)
  exact ⟨[i],by simp [i]⟩

open scoped Classical in
private lemma key_ticket (j : Key F S) {c A B}
    (h : (Zone.keyRule p j).takes c A B) : p.desk.Safe c A B :=
  .of_rule (.key j) h

open scoped Classical in
lemma plain_ticket {j : Key E S} (hs : p.score.plain j) (k : Kind) :
    p.desk.Safe ∅ (k.op j) (k.op (p.down.dest j)) := by
  let v := p.down.dest j
  have e : t.Split v.v := hs
  let i : Letter t v.v Kind := (⟨j.v,rfl⟩,k)
  apply p.key_ticket v
  rw [Zone.keyRule, dite_eq_left e]
  refine ⟨[i], ?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact ⟨rfl,rfl⟩

open scoped Classical in
lemma ball_ticket (j : Key E S) :
    p.desk.Safe ∅ j.v.eK (p.down.dest j).v.eK := by
  by_cases hs : p.score.plain j
  · exact p.plain_ticket hs .ball
  apply p.key_ticket (p.down.dest j)
  rw [Zone.key_inert p (j:=p.down.dest j) hs (w:=j.v) rfl]
  exact Or.inl ⟨rfl,rfl⟩

open scoped Classical in
private lemma diff_ticket {j : Key E S} (hs : ¬ p.score.plain j) {n} (hn : 0 < n) :
    p.desk.Safe {.land j} (j.v.CS 1 n) ((p.down.dest j).v.CS t.d n) := by
  let v := p.down.dest j
  have e : j.v.under t.i = v.v := rfl
  apply p.key_ticket v
  rw [Zone.key_inert p (j:=v) hs e]
  refine Or.inr ⟨rfl,⟨?_,v.v.CS_local ..,(FiniteLaw.pair t (p.good v.mem) e hs).CS n hn⟩,
    j.v.eK_mul_CS ..,j.v.CS_mul_eK ..,v.v.eK_mul_CS ..,v.v.CS_mul_eK ..⟩
  exact (j.v.CS_local ..).mono (one_above t e hs).ge

open scoped Classical in
lemma shot_ticket {c n} (h : (p.score.shape c).valid n) :
    p.desk.Safe {c} (p.up.shot c n) (p.down.shot c n) := by
  cases c with
  | sky v b => exact ((p.knob_ticket v b).pow n).mono (Set.empty_subset _)
  | land j =>
    rw [Side.shot, Side.shot]
    split
    · rename_i hs; exact ((p.plain_ticket hs .t).pow n).mono (Set.empty_subset _)
    · rename_i hs
      rw [p.inert_k hs]
      exact p.diff_ticket hs (p.score.pos hs h)

open scoped Classical in
lemma shots_ticket {L} (h : p.score.Valid L) :
    p.desk.Safe {c | c ∈ L.map Prod.fst} (p.up.shots L) (p.down.shots L) := by
  obtain ⟨nd,ok⟩ := h
  replace nd := (List.nodup_cons.mp nd).2
  unfold Side.shots
  induction L with
  | nil => exact .one
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp ok
    exact ((p.shot_ticket ha).join (ih hl nd.2)
      (Set.disjoint_singleton_left.mpr nd.1)).mono (fun _ => List.mem_cons.mpr)

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
