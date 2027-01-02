/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Request
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Model
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.IntegralAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveIntegral

/-!
# Simultaneous packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits

/-- Simultaneous packets at all widths. -/
structure Transmitter (F : NF) (M : WeightPlan) (C : ℝ)
    (S : Sys M.scale (weight F)) where
  /-- The local model at each finite place `v`. -/
  model (v : FinPlace F) : Model v.1 (S.L v)
  /-- The cut chosen in the arithmetic lattice for request `R` and modulus `N`. -/
  cut (R : Request F M) (N : Modulus) : (S.arith (R.reg N)).L
  len_cut (R N) : len (cut R N) ≤ R.mass
  ht_ne_top (R N) : (S.arith _).ht (cut R N) ≠ ⊤
  pull_id (R) {N N' : Modulus} (h : N.width ≤ N'.width) :
    pullObj ((Op.id _ _).eval N N') (cut R N') = cut R N
  pull_radix (R) (q : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) {N N' : Modulus}
      (h : N.width + s ≤ N'.width) :
    pullObj ((Op.scalar _ _ (radix q s).val).eval N N') (cut R N') = cut R N
  spec (R : Request F M) (N v) {t} (ht : 0 ≤ t) :
    (model v).beta (v.2.comp R.σ) R.d N R.B t ≤ (S.arith _).spec v (cut R N) t

  ht_loss (R N) (h : len (cut R N) = R.mass)
      (V : Finset (FinPlace F)) (t : FinPlace F → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    (S.arith _).ht (cut R N) +
      (↑(∑ v ∈ V, weight F v *
        (t v * R.mass - len ((model v).beta (v.2.comp R.σ) R.d N R.B (t v)))) : WithTop ℝ)
        ≤ R.budget C N.width

theorem Transmitter.ht_cut {F M C S} (T : Transmitter F M C S)
    (R N) (h : len (T.cut R N) = R.mass) :
    (S.arith _).ht (T.cut R N) ≤ R.budget C N.width := by
  simpa using T.ht_loss R N h ∅ 0 (by simp)

end OAI.NumberTheory.BSD.RADCOM.Tape
