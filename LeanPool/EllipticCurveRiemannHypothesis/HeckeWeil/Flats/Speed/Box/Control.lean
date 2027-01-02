/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Rotation
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Radix.Pair

/-!
# Backbone certificate

One letter (one child tag) handles both validating
the payload permutation and transporting all control/metadata.
A passport is guessed at each receiving slot; sending packets
are assembled recursively by scattering the previous packet layer.
Given bijective destinations the letter accepts exactly one
passport (array of received packets).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)

open scoped Classical in
/-- A slot together with a first-phase and a second-phase key. -/
@[oom_inline] abbrev Info := Slot f × g.K₁ f × g.K₂ f

open scoped Classical in
/-- For every slot and rung, the `Info` packet received. -/
@[oom_inline] abbrev Passport := Slot f → g.Rung → g.Info f

open scoped Classical in
/-- For every slot and row, an `Info` record. -/
@[oom_inline] abbrev Hist := Slot f → g.Row → g.Info f

open scoped Classical in
lemma message_width : width (g.Rung → g.Info f) ≤ f.w := by oom

open scoped Classical in
/-- The color of slot `s` computed from the first key in its first received packet. -/
@[wire_rule] def reported (r : g.Passport f) (s : Slot f) :=
  g.color f (r s g.first).2.1

variable (x : g.Input f) (K : g.Book₁ f) (H : g.Book₂ f)

open scoped Classical in
/-- Guess determines the color matching, thus the relocation
to the next source slot. -/
@[wire_rule] def drift {α : Type}
    (r : g.Passport f) (y : Slot f → α) :=
  scatterColor (g.reported f r) (fun i => g.color f (K i)) y

open scoped Classical in
/-- The drift of the pockets (at flag `true`) under the reported colors. -/
def pockets (r : g.Passport f) :=
  g.drift f K r (fun i => g.pocket f x true i)

open scoped Classical in
/-- Slot histories: row-0 metadata, followed by relocated
passport entries. Check by sending these (all but last entry) to the
target slot and requiring them to be the passport entries guessed there. -/
def hist (r : g.Passport f) : g.Hist f :=
  let del := g.drift f K r r
  fun i j =>
    if h : j.val = 0 then (i, K i, H i)
    else del i ⟨j.val - 1, by omega⟩

open scoped Classical in
@[wire_rule] lemma hist_gates :
    Gates (fun p : _ × _ × _ => g.hist f p.1 p.2.1 p.2.2)
      (f.hop * c.S ^ ⌜100000⌝) := by
  unfold hist; wire; oom

open scoped Classical in
/-- The single letter query that checks the passport against the history it determines. -/
def backbone (r : g.Passport f) : Query f.b f.w :=
  let h := g.hist f K H r
  letter (g.message_width f) x.1.dst (fun i j => h i j.castSucc) r

open scoped Classical in
lemma hist_zero (r : g.Passport f) (s) : g.hist f K H r s 0 = (s, K s, H s) := by
  simp [hist]

variable (π : Perm f)

open scoped Classical in
local notation "σ" => g.step f π K

open scoped Classical in
lemma drift_step {α : Type} {r : g.Passport f}
    (reported : g.reported f r = g.received f π K)
    (y : Slot f → α) (i) :
    g.drift f K r y (σ i) = y (π i) := by
  simp [drift, reported, step, scatterColor]

open scoped Classical in
lemma hist_step {r : g.Passport f}
    (reported : g.reported f r = g.received f π K)
    (i) (j : g.Rung) :
    g.hist f K H r (σ i) j.succ = r (π i) j := by
  simp [hist, g.drift_step f K π reported]

open scoped Classical in
/-- Correct histories by tracing rows to anchors. -/
def record : g.Hist f :=
  fun s j =>
    let i := (g.place f σ j).symm s
    (i, K i, H i)

open scoped Classical in
lemma record_zero (s) : g.record f K H π s 0 = (s, K s, H s) := by
  unfold record place
  rw [Fin.val_zero, pow_zero]
  rfl

open scoped Classical in
lemma record_step (s) (j : g.Rung) :
    g.record f K H π (σ s) j.succ = g.record f K H π s j.castSucc := by
  have eq : (g.place f σ j.succ).symm (σ s) =
      (g.place f σ j.castSucc).symm s := by
    apply (g.place f σ j.succ).injective
    rw [Equiv.apply_symm_apply,
      show g.place f σ j.succ = σ * g.place f σ j.castSucc from pow_succ' ..,
      Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  unfold record
  rw [eq]

open scoped Classical in
/-- The passport whose entry at slot `s` and rung `j` is the record of slot `π.symm s` at the
preceding row. -/
def passport : g.Passport f :=
  fun s j => g.record f K H π (π.symm s) j.castSucc

open scoped Classical in
lemma truthful : g.reported f (g.passport f K H π) = g.received f π K := by
  funext s
  unfold reported passport
  rw [show g.first.castSucc = 0 from rfl, record_zero]
  rfl

open scoped Classical in
lemma history :
    g.hist f K H (g.passport f K H π) = g.record f K H π := by
  funext s j
  cases j using Fin.cases with
  | zero => rw [hist_zero, record_zero]
  | succ j =>
      obtain ⟨s, rfl⟩ := (σ).surjective s
      rw [hist_step _ _ _ _ _ (g.truthful f K H π), record_step]
      simp [passport]

open scoped Classical in
/-- In particular for the forcing direction: sending row-0 data forces
received colors to be correct, hence relocations match the successor.
Then induct on row number. -/
lemma backbone_iff (m : g.Matches f x π) (r) :
    Good (g.backbone f x K H r) ↔ r = g.passport f K H π := by
  simp only [backbone, good_letter, show x.1.dst = _ from m, π.bijective, true_and]
  constructor
  · intro ok
    have truth : g.reported f r = g.received f π K := by
      funext i
      obtain ⟨i, rfl⟩ := π.surjective i
      rw [reported, ok, received, Equiv.symm_apply_apply]
      dsimp only
      rw [show g.first.castSucc = 0 from rfl, hist_zero]
    have hist_ok (i) (j : g.Row) : g.hist f K H r i j = g.record f K H π i j := by
      induction j using Fin.induction generalizing i with
      | zero => rw [hist_zero, record_zero]
      | succ j ih =>
        obtain ⟨i, rfl⟩ := (σ).surjective i
        rw [hist_step _ _ _ _ _ truth, record_step, ok]
        exact ih i
    funext i j
    obtain ⟨i, rfl⟩ := π.surjective i
    simp [ok, hist_ok, passport]
  · rintro rfl
    rw [history]
    intro i; funext j
    simp [passport]

open scoped Classical in
/-- The first-phase keys by row and slot, read from a history. -/
@[wire_rule] def firstKey (u : g.Hist f) : g.Charts f (book₁ f) :=
  fun j i => (u i j).2.1

open scoped Classical in
/-- The second-phase keys by row and slot, read from a history. -/
@[wire_rule] def secondKey (u : g.Hist f) : g.Charts f (book₂ f) :=
  fun j i => (u i j).2.2

open scoped Classical in
/-- The link tags read from a history: the slot recorded at the jump row. -/
@[wire_rule] def addr (u : g.Hist f) : LinkTags f :=
  fun t i => (u i (g.jump t)).1

open scoped Classical in
lemma firstKey_record :
    g.firstKey f (g.record f K H π) = g.chart f σ K := rfl
open scoped Classical in
lemma secondKey_record :
    g.secondKey f (g.record f K H π) = g.chart f σ H := rfl
open scoped Classical in
lemma addr_record :
    g.addr f (g.record f K H π) = g.tags f σ := rfl

open scoped Classical in
lemma pockets_at (i : Slot f) :
    g.pockets f x K (g.passport f K H π) (σ i) =
      g.pocket f x true (π i) :=
  g.drift_step f K π (g.truthful f K H π) _ _

open scoped Classical in
@[wire_rule] lemma backbone_gates :
    Gates (fun p : _ × _ × _ × _ => g.backbone f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ ⌜200000⌝) := by
  unfold backbone
  wire
  oom

open scoped Classical in
@[wire_rule] lemma pockets_gates :
    Gates (fun p : _ × _ × _ => g.pockets f p.1 p.2.1 p.2.2)
      (f.hop * c.S ^ ⌜200000⌝) := by
  unfold pockets
  wire
  oom

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
