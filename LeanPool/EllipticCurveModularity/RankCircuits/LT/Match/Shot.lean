/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Match.Line

/-! Channel samples and escape operators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

open scoped Classical in
lemma knob_local (v : Spot K none) (h : Knob) :
    (h.ade v).Local {v.place} := .postG _ _

namespace Side
variable (P : Side m K)

open scoped Classical in
/-- The `n`-th sample operator of a channel: a power of a knob or of `T`, or the `CS` operator for
non-plain keys. -/
def shot : Chan E S → ℕ → Parcel K
  | .sky v h, n => h.ade (P.arch v) ^ n
  | .land j, n =>
    if m.plain j then (P.dest j).v.T ^ n
    else (P.dest j).v.CS (P.k j) n

open scoped Classical in
lemma shot_out (n) :
    P.shot m.out n = P.e.v.CS (P.k m.esc) n := ite_eq_right m.dark

open scoped Classical in
lemma shot_local {c} (hc : c ≠ m.out) (n) :
    (P.shot c n).Local P.e.away := by
  cases c with
  | sky v h => exact ((knob_local _ _).pow _).mono (P.e.sub_away (P.e.arch _))
  | land j =>
    have d := P.e.sub_away (P.apart (show j ≠ m.esc by rintro rfl; exact hc rfl))
    rw [shot]
    split
    · exact ((P.dest j).v.T_local.pow _).mono d
    · exact ((P.dest j).v.CS_local ..).mono d

open scoped Classical in
lemma amp_ratio (j) : ((P.dest j).v.size : ℂ)⁻¹ ^ (P.k j) = (j.v.size : ℂ)⁻¹ := by
  rw [P.size, Nat.cast_pow, inv_pow]

variable {l : Line K S} {f : GL2 (Ade K) → ℂ}

open scoped Classical in
lemma diff_note (a : Plays f l) (r : P.Root l) (j) (n) :
    Note f ((P.dest j).v.CS (P.k j) n) ((diff j).sample n (P.read l (.land j))) := by
  have seq := (a.tone (P.dest j)).trace (a.zed (P.dest j))
  have h := ((seq (P.k j*(n+2))).sub ((((a.zed (P.dest j)).pow (P.k j)).mul
    (seq (P.k j*n))).smul ((j.v.size : ℂ)⁻¹))).mul (a.sphere (P.dest j))
  rw [Spot.CS, P.amp_ratio]
  rw [mul_one, adams_mul, adams_mul, r.pow, one_mul] at h
  exact h

open scoped Classical in
lemma shot_note (a : Plays f l) (r : P.Root l) (c) (n) :
    Note f (P.shot c n) ((m.shape c).sample n (P.read l c)) := by
  cases c with
  | sky v h => exact (a.knob (P.arch v) h).pow n
  | land j =>
    rw [shot, Score.shape]
    split
    · rename_i hj
      rw [read, P.short hj, adams_one]
      exact (a.tone _).pow n
    · exact P.diff_note a r j n

open scoped Classical in
/-- The product of the channel sample operators over a list of channel-exponent pairs. -/
def shots (L : List (Chan E S × ℕ)) : Parcel K :=
  (L.map fun c => P.shot c.1 c.2).prod

open scoped Classical in
lemma shots_local {L} (h : m.Valid L) : (P.shots L).Local P.e.away := by
  apply Local.list_prod
  intro x hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  exact P.shot_local (fun e => (List.nodup_cons.mp h.1).1 (List.mem_map.mpr ⟨c,hc,e⟩)) _

open scoped Classical in
/-- Test after cocenter replacement. -/
def sphereTest (L : List (Chan E S × ℕ)) (n : ℕ) : Parcel K :=
  P.shots L * P.shot m.out n

open scoped Classical in
lemma sphereTest_live (a : Plays f l) (r : P.Root l) (L) (n) :
    Note f (P.sphereTest L n) (scan m.shape (P.read l) ((m.out,n)::L)) := by
  rw [scan_cons, mul_comm]
  exact (Note.list a.cont fun _ _ => P.shot_note a r _ _).mul (P.shot_note a r _ _)

open scoped Classical in
lemma sphereTest_dead (h : Note f P.e.v.eK 0) (L) (n) : Note f (P.sphereTest L n) 0 := by
  have t := h.prepend (P.sphereTest L n)
  rw [sphereTest, shot_out, mul_assoc, Spot.CS_mul_eK] at t
  rwa [sphereTest, shot_out]

open scoped Classical in
/-- Escape CI. -/
def spike (n : ℕ) : Parcel K := P.e.v.CI (P.k m.esc) n

open scoped Classical in
lemma spike_local (n) : (P.spike n).Local {P.e.loc} := P.e.v.CI_local ..

open scoped Classical in
/-- Test before cocenter replacement. -/
def burst (L : List (Chan E S × ℕ)) (n : ℕ) : Parcel K :=
  P.shots L * P.spike n

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
