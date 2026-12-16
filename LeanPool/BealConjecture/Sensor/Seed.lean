/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Profile.Rules
public import LeanPool.BealConjecture.Bose.Existence

/-!
# Hinge reading on common seed

The bound
`ScaledModel.win_seed` is in fact equality by the general defect bound.
The only error, the seed shortfall, vanishes under zoom.
-/

public section
noncomputable section


namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Asymptotic Filter Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ)

variable {b : L.I → ℝ} (hb : ∃ g > 0, ∀ i, L.b i = g * b i)

include hb

private theorem loss (h : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => Seed.loss v.resPrime h (b i) (s / L.b i)) L.u (𝓝 0) := by
  obtain ⟨g, hg, hbg⟩ := hb
  have beq i : L.b i / g = b i := by rw [hbg, mul_div_cancel_left₀ _ hg.ne']
  have bt : Tendsto b L.u atTop := (L.tendsto_b.atTop_div_const hg).congr beq
  refine Bose.tends_seed_loss _ _ bt (div_pos hs hg) (.of_forall fun i => ?_)
  exact le_of_eq (by
    rw [← beq]
    have hp := L.b_pos i
    field_simp)

variable [L.WindowLaws]

theorem win_seed (I : Sector)
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (σ : F →+* L.B)
    (h : ℝ) {s : ℝ} (hs : 0 < s) :
    let P := L.win I .id 0 (fun r => max 0 (h - s / r))
    P.len ≤
      (P.read (fun j x => L.red j (σ (Seed.value F x))) :
        Read L.series (fun j => Env.atom I (Seed (b j.1)))).cost := by
  let d i := Seed.loss v.resPrime h (b i) (s / L.b i)
  have h0 : Asymptotic.pack L.u (LocalModel.U L.B) (fun i => const _ (d i)) = 0 := by
    rw [pack_const, mk_eq_zero.mpr (L.loss hb h hs), map_zero]
  dsimp only
  rw [win_hinge hs, up_zero,
    ← Read.pack_read (A := fun i _ => Env.atom I (Seed (b i)))
      (f := fun i k x => (L.lab i).red k (σ (Seed.value F x)))
      _ (.of_forall fun _ => .of_forall fun _ => Env.typed_atom),
    ← add_zero (Read.cost _), ← h0, Probe.len_pack]
  let R (i : L.I) : Read (L.lab i).series (fun _ => Env.atom I (Seed (b i))) :=
    ((L.lab i).query I .id 0 (up h) (s / L.b i)).read
      (fun k x => (L.lab i).red k (σ (Seed.value F x)))
  change _ ≤ (Read.pack L.u R).cost + _
  rw [Read.cost_pack L.u R, ← pack_add]
  refine monotone_pack fun i => ?_
  simpa only [Probe.cap_zero] using
    (L.lab i).bose.ask_seed I h (b i) σ (div_pos hs (L.b_pos i))

end OAI.NumberTheory.Beal.ScaledModel
