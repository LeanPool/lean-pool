/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: retain ordinary sale syntax only. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Lanes
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Batch

/-! # Reading integer coordinates modulo prime powers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField DeskTheory Sharp

namespace Sale

variable {K L : Type} [Field K] [NumberField K]
  {S : Scene} {P : Setup K S}

/-- The `i`-th integer coordinate of the vector `z σ`, reduced modulo `p ^ m`. -/
def read (kt : Kit K) (p : Nat.Primes) (m : ℕ) (z : Gal(K/ℚ) → L → 𝓞 K)
    (σ : Gal(K/ℚ)) (i : L × Arch K) : ZMod (p.val ^ m) :=
  kt.coord L (z σ) i

variable [Fintype L]

/-- All color tags hold on z upon adding a common error y - A(σ)x. -/
def Masked (s : Band) (n : ℕ) (A : Gal(K/ℚ) → Matrix L L K)
    {α : Type} (d : Desk P α) (z : α → Gal(K/ℚ) → L → 𝓞 K) : Prop :=
  ∃ x y : α → L → 𝓞 K, ∀ σ i, PowerTag σ.toAlgHom.toRingHom s n d
    (fun a => z a σ i + y a i - Track.act (A σ) (x a) i)

/-- At depth h, adding a request for m digits of any masked signal costs
at most the naive cost h × m log p × channels, less savings. -/
def Discount (P : Setup K S) (kt : Kit K) (s : Band) (n : ℕ) (p : Nat.Primes)
    (A : Gal(K/ℚ) → Matrix L L K) (h : ℝ) (m : ℕ) (saving : ℝ) : Prop :=
  ∃ r : FinEmb K p → ℝ, saving ≤ ∑ v, wt K * r v ∧
    ∀ v {α : Type} (d : Desk P α) (z : α → Gal(K/ℚ) → L → 𝓞 K),
      Masked s n A d z → ∀ t,
      d.ctx.Q (some ⟨p,v⟩) 0 (t + Flow.Test.exact h (read kt p m ∘ z)) ≤
        d.ctx.Q (some ⟨p,v⟩) 0 t +
          (h * (m * Real.log p.val *
            ((Module.finrank ℚ K : ℝ)^2 * Fintype.card L)) - r v)

end Sale

end OAI.NumberTheory.RankCircuits.Square
