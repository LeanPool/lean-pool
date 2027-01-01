/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sampling.Register
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sampling.Walk

/-! # The correction built from a regular panel -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} (k : Setup z)

open Sampling

open scoped Classical in
theorem smallG : z.G.Mod k.reg.panel.d := by trop only [k.reg.small]

open scoped Classical in
/-- The correction on `z.roof` whose samples are walks in the regular panel and whose primes are
remote. -/
def corr : Correction z.roof where
  remote := k.remote
  subset := fun _ h => (mem_remote.mp h).has
  samples := k.reg.panel.Walk (Panel.steps z.G)
  finite := inferInstance
  nonempty := inferInstance
  test := k.reg.panel.walk_test _ (smallG k)
  hist := by
    have : Testable (HP.D z.G ⟶ᵢ k.reg.panel.Walk (Panel.steps z.G)) :=
      z.G.pocket_fun _ _ (k.reg.panel.walk_log _ (smallG k))
    have : Testable (HP.D z.G ⟶ᵢ HP.Row z.G) :=
      z.G.pocket_fun _ _ (by
        unfold HP.Row; rw [log_card_IPred, show hlog 2 = std (Real.log 2) by standardize; rfl];
            trop [(Scale.Small.mod : z.G.Mod (hcard (HP.D z.G)))])
    unfold HP.Hist
    infer_instance
  c := (z.G.res k.m)⁻¹
  nn := by rtrop
  le_one := by rtrop

open scoped Classical in
/-- The number field elements obtained by lifting the panel paint of the walk `d`. -/
def dial (d : k.corr.samples) : k.corr.Idx ⟶ᵢ z.k.K :=
  k.reg.lift (k.reg.panel.paint (Panel.steps z.G) d)

open scoped Classical in
@[legal] theorem legal_dial : Legal k.dial := by unfold dial; legal

open scoped Classical in
theorem dial_whole (d : k.corr.samples) (i : k.corr.Idx) : NF.Whole (k.dial d i) :=
  k.reg.whole _ i

open scoped Classical in
theorem remote_prime (i : k.corr.Idx) : k.Remote (k.corr.prime i) :=
  mem_remote.mp (k.corr.in_remote i)

open scoped Classical in
theorem dial_height (d : k.corr.samples) (i : k.corr.Idx) :
    k.J.Mod (NF.home (k.dial d i) / z.n) :=
  k.reg.height _ i

open scoped Classical in
theorem agrees_diff {p : HPrime} {a b : z.k.K} (h : k.agrees p a b) :
    ∃ c : z.k.K, NF.Whole c ∧ z.scalar a - z.scalar b =
      z.powMat p (k.depth p) * z.scalar c := by
  unfold Params.powMat
  simp only [← z.scalar_mul]
  standardize with h
  obtain ⟨c,i,e⟩ := h
  exact ⟨c, i, by rw [← sub_smul, e, Nat.cast_pow, zpow_natCast]⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup
