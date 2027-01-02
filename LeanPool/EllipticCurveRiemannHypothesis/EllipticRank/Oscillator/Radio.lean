/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Packet

/-! # Radio parameters and feed types -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq
open scoped Rack

namespace Radio

/-- The `echoes` parameter of the radio rack. -/
@[internal] def echoes : ℕˢ := ★[r := rack](r.radio.echoes)
/-- The `flips` parameter of the radio rack. -/
@[internal] def flips : ℕˢ := ★[r := rack](r.radio.flips)
/-- The `slips` parameter of the radio rack. -/
@[internal] def slips : ℕˢ := ★[r := rack](r.radio.slips)
/-- The `rooms` parameter of the radio rack. -/
@[internal] def rooms : ℕˢ := ★[r := rack](r.radio.rooms)
/-- The `aepBatch` parameter of the radio rack. -/
@[internal] def aepBatch : ℕˢ := ★[r := rack](r.radio.aepBatch)
/-- The `replicas` parameter of the radio rack. -/
@[internal] def replicas : ℕˢ := ★[r := rack](r.radio.replicas)
/-- The `dirty` parameter of the radio rack. -/
@[internal] def dirty : ℕˢ := ★[r := rack](r.radio.dirty)

theorem echoes_eq : echoes = QN 890 := by
  unfold echoes rack radioCfg; standardize; rfl
theorem flips_eq : flips = QN 975 := by
  unfold flips rack radioCfg; standardize; rfl
theorem slips_eq : slips = QN 1100000 := by
  unfold slips rack radioCfg; standardize; rfl
theorem rooms_eq : rooms = QN 995 := by
  unfold rooms rack radioCfg; standardize; rfl
theorem aepBatch_eq : aepBatch = QN 1400000 := by
  unfold aepBatch rack radioCfg; standardize; rfl
theorem replicas_eq : replicas = SlackN 690000000 := by
  unfold replicas rack radioCfg; standardize; rfl
theorem dirty_eq : dirty = QN 50000 := by
  unfold dirty rack radioCfg; standardize; rfl

@[trop_trigger hnatCast] theorem echoes_cast : (echoes : ℝˢ) = Q 890 := by
  rw [echoes_eq]; rfl
@[trop_trigger hnatCast] theorem flips_cast : (flips : ℝˢ) = Q 975 := by
  rw [flips_eq]; rfl
@[trop_trigger hnatCast] theorem slips_cast : (slips : ℝˢ) = Q 1100000 := by
  rw [slips_eq]; rfl
@[trop_trigger hnatCast] theorem rooms_cast : (rooms : ℝˢ) = Q 995 := by
  rw [rooms_eq]; rfl
@[trop_trigger hnatCast] theorem aepBatch_cast : (aepBatch : ℝˢ) = Q 1400000 := by
  rw [aepBatch_eq]; rfl
@[trop_trigger hnatCast] theorem replicas_cast : (replicas : ℝˢ) = Slack 690000000 := by
  rw [replicas_eq]; rfl
@[trop_trigger hnatCast] theorem dirty_cast : (dirty : ℝˢ) = Q 50000 := by
  rw [dirty_eq]; rfl

/-- The hyperfinite index type of size `2 ^ dirty`. -/
abbrev Dirt := HFin (2 ^ dirty)
/-- The hyperfinite index type of size `2 ^ flips`. -/
abbrev Coin := HFin (2 ^ flips)
/-- A function assigning two pairs of coins to each slip. -/
abbrev Bank := HFin slips ⟶ᵢ ((Coin ×ᵢ Coin) ×ᵢ (Coin ×ᵢ Coin))

instance : Nonempty Dirt := by standardize; infer_instance
instance : Nonempty Coin := by standardize; infer_instance

end Radio

variable (E : EC.Env)

/-- A function assigning to each echo a residue modulo `masterN E`. -/
abbrev Soundings := HFin Radio.echoes ⟶ᵢ HZMod (masterN E)
/-- Pairs of marks and soundings. -/
abbrev Annex := Marks E ×ᵢ Soundings E

namespace Radio

/-- Pairs of a packet and a bank of coins. -/
abbrev Feed := Packet E ×ᵢ Bank

/-- The radio rack feedstock object for the job of `E`. -/
@[internal] def Feedstock : Obj := ★[r := rack, u := job E](Rack.Radio.Feedstock r u)

private theorem finite_feedstock (E : EC.Env) (r : Rack) (u : EC.Job E) :
    Finite (Rack.Radio.Feedstock r u) := by
  have : Finite (Rack.Radio.Feed r u) := inferInstance
  exact inferInstanceAs (Finite (Rack.Radio.Feed r u × (Fin r.radio.rooms → Rack.Radio.Feed r u)))

instance : HFinite (Feedstock E) := by standardize; exact finite_feedstock _ _ _
instance : Nonempty (Feedstock E) := by standardize; infer_instance

/-- The radio rack word length for the job of `E`. -/
@[internal] def wordLength : ℕˢ := ★[r := rack, u := job E](Rack.Radio.wordLength r u)

/-- The hyperfinite index type of size `wordLength`. -/
abbrev Button := HFin (wordLength E)
/-- The `XTR` packets over the button set. -/
abbrev Blob := XTR.Packet (Button E)
/-- The `XTR` lanes over the button set with `replicas` copies. -/
abbrev Reel := XTR.Lane (Button E) replicas

variable {E}

/-- The feedstock permutation induced by a packet permutation. -/
@[internal] def feed (p : HPerm (Packet E)) : HPerm (Feedstock E) :=
  ★(Rack.Radio.feed _ _ p)

/-- Packet recoding pulled to reel. -/
@[internal] def hear (p : HPerm (Packet E)) : HPerm (Reel E) :=
  XTR.relay (XTR.AEP.hact (Feedstock E) (Blob E) aepBatch (feed p))

/-- The pod formed from a dirt value and a reel. -/
@[internal] def duo (d : Dirt) (ω : Reel E) : Pod E := ★((d, ω))
/-- The split of a pod into its dirt and reel components. -/
@[internal] def peel (b : Pod E) : Dirt ×ᵢ Reel E := ★(b)

theorem hearPod_duo (p : HPerm (Packet E)) (d : Dirt) (ω : Reel E) :
    hearPod p (duo d ω) = duo d (hear p ω) := by
  standardize; rfl

end Radio

end OAI.NumberTheory.RankCircuits.Igneous
