/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Mobile.Spec
public import LeanPool.OddZetaValues.MixedTate.LoopD.Lower
import Mathlib.Tactic.IrreducibleDef

/-!
# Label game via mobile sensor: statements

We state the two laws deduced from the `MobilePrinciple` and
`AmpPrinciple` respectively. The first is for qualitative rigidity
(and feeds into P5), while the second is for quantitation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)

/-- Budget of smaller-order logarithmic errors (e.g. dimension costs). -/
def overhead (s : ℕ) (B : ℝ) : ℝ :=
  exp ((s:ℝ)^25000) * B

theorem overhead_def (s : ℕ) (B : ℝ) : overhead s B = exp ((s:ℝ)^25000) * B := rfl

/-- The `LoopD` value assembled from `alphabet s n := level s p ℓ := overhead s B`. -/
abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B

lemma cfg_s (s p B) : (cfg s p B).s = s := rfl
lemma cfg_k (s p B) : (cfg s p B).k = alphabet s := rfl
lemma cfg_n (s p B) : (cfg s p B).n = level s p := rfl
lemma cfg_ell (s p B) : (cfg s p B).ℓ = overhead s B := rfl

/-- Move height ceiling. -/
def hcap (s : ℕ) (B : ℝ) : ℝ :=
  precision s * B / exp ((s:ℝ)^90)

theorem hcap_def (s : ℕ) (B : ℝ) : hcap s B = precision s * B / exp ((s:ℝ)^90) := rfl

/-- World conditions at which we can apply both laws. -/
structure WorldInputs {s p B}
    {K : IntermediateField ℚ ℂ}
    {b : Type} [Fintype b] [DecidableEq b]
    {J : Type} [Fintype J] [DecidableEq J]
    (w : World b (cfg s p B) J) (gal : GK K →* GL b (ZMod (level s p))) : Prop where
  card_le : (Fintype.card J : ℝ) ≤ exp (overhead s B)
  valid : w.Valid
  capped : w.H ≤ hcap s B
  localizes : w.Localizes
  remarks : ∀ σ : GK K, w.Remarks σ (gal σ)

/-- If a world has good behavior, there is a label game obstruction. -/
def WorldLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    WorldInputs w gal → w.Good → Obstacle s p K (w.P false) gal B

/-- Large frame budget (amplification only). -/
def ampFrame (s : ℕ) : ℝ := (s:ℝ)^12000

theorem ampFrame_def (s : ℕ) : ampFrame s = (s:ℝ)^12000 := rfl

/-- Allows grid separation even a bit below requested precision! -/
def ampU (s : ℕ) (B : ℝ) : ℝ := 2 * (precision s * B)

/-- A world good for amplification excludes borderline readings.
Combined with `lower_of_ne` and worlds at variable height scales,
this leads to actual lower bounds on nonvanishing readings. -/
def AmpLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    p.val ≤ s → Continuous gal →
    WorldInputs w gal → w.GoodAmp (ampFrame s) (ampU s B) →
    ∀ f e, Admissible s K B f e →
      ‖reading (w.P false) f e‖ ≠ exp (-(precision s * B))

end OAI.NumberTheory.Transcendence.LoopD
