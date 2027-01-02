/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gaze.Tick
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Clay.Armory

/-! # Terseness of schemas and grids -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

variable {E : EC.Env}

namespace Bands

private theorem two_columns {G : Type} [AddCommGroup G] {n : ℕ} [NeZero n]
    {a b : G ≃+ (ZMod n × ZMod n)}
    (w : a.symm (1, 0) = b.symm (1, 0))
    (e : a.symm (0, 1) = b.symm (0, 1)) : a = b := by
  suffices a.symm = b.symm by simpa using congrArg AddEquiv.symm this
  apply AddEquiv.ext
  rintro ⟨x,y⟩
  rw [show ((x,y) : ZMod n × ZMod n) = x.val • (1,0) + y.val • (0,1) by
        ext <;> simp,
      map_add,map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,w,e]

private theorem fits (a : Schema E) :
    HFinite (Schema E) ∧ info (Schema E) ≤ info (Letters E ×ᵢ Letters E) := by
  let f : Schema E ⟶ᵢ (Letters E ×ᵢ Letters E) :=
    ★(fun b => (fun r => (b r).symm (1,0), fun r => (b r).symm (0,1)))
  have i : ∀ {b c}, f b = f c → b = c := by
    standardize; intro b c h
    funext r
    exact two_columns (congrFun (Prod.mk.inj h).1 r) (congrFun (Prod.mk.inj h).2 r)
  have ne : Nonempty (Schema E) := ⟨a⟩
  standardize with i ne
  have := Finite.of_injective _ (@i)
  exact ⟨this, Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ (@i))⟩

@[brief] theorem schema_terse (a : Schema E) : Terse a := by
  obtain ⟨_,b⟩ := fits a
  refine terse_info (by brief) ?_ _
  rw [info_prod] at b
  trop [info_nonneg (Schema E),info_letters_bound E]

theorem grid_terse (z : GridM E) : Terse z :=
  terse_info (by brief) (by rw [GridM,info_grid,master_cast]; trop) z

end Bands
end OAI.NumberTheory.RankCircuits.Ramp
