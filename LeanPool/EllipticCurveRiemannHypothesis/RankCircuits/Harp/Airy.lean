/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Cache
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Flaw
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Mist

/-! # Airy draws from pools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Cache

open NSA Growth ScaleSeq EC Igneous

variable {E : Env} {I : Obj.{0}} {D : ℕˢ}
open Pattern

lemma draw_mist [fin : HFinite I] (P : Pool E I) (v : Slant I) (L : Counts I)
    (p : Weight I) (le : ∀ i, p i ≤ depthN E)
    (small : ∀ b i, |(v b i : ℝˢ)| + 1 ≤ L i)
    (m : ℕˢ)
    (deep : ∀ i, 4 * ((hcard I * (L i : ℝˢ) ^ 2 + 1) * m)
      ≤ 2 * (octave E (p i) : ℝˢ) ^ 2)
    (lm : m ≤ limit D) :
    Buys (oneBook (tiltLine (P.rod v) ^ m))
      (pages (tileColor E) (cable 1 1 0 0) p P.root D 0)
      (pages (tileColor E) (cable 1 1 0 0) p P.root D m) := by
  have pos : 0 < primeBase E := by trop
  unfold pages
  standardize with fin le small deep lm pos
  let := Fintype.ofFinite I
  refine Spectral.Bank.mist ⟨Prod.fst,P.1,P.2⟩ v L p (by exact_mod_cast pos) le
    (fun b i => by exact_mod_cast small b i) m (fun i => ?_) lm
  unfold Spectral.Exterior.copies
  specialize deep i
  rw [Nat.card_eq_fintype_card] at deep
  exact_mod_cast deep

end OAI.NumberTheory.RankCircuits.Harp.Cache
