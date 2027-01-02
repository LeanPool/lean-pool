/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Testable
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Height
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ResetProof

/-! # Interface lemmas for resetting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Feasible

variable {S : Bare ν} {T : Tests S} {q : Quotes S}
variable (hq : Feasible T q)

/-- Reset at a feasible family. -/
@[implicit_reducible] def reset (_hq : Feasible T q) : Stage ν where
  toBare := S
  h := (ResetAPI.exists_height _hq).choose
  isHeight := (ResetAPI.exists_height _hq).choose_spec.1

lemma witnessed : Witnessed T hq.reset.h :=
  (ResetAPI.exists_height hq).choose_spec.2.1

lemma robust : Robust hq.reset :=
  ResetAPI.robust hq.reset T hq.witnessed

lemma reset_le {A : S.F} {x : S.X A} {a : ℝ} (hx : q x a) :
    hq.reset.h x ≤ ↑a :=
  (ResetAPI.exists_height hq).choose_spec.2.2 hx

lemma reset_le_wt {A : S.F} {x : S.X A} {c : WithTop ℝ}
    (h : ∀ a : ℝ, c = a → q x a) :
    hq.reset.h x ≤ c := by
  cases c with
  | top => exact le_top
  | coe a => exact hq.reset_le (h a rfl)

end Feasible

namespace Stage

variable (S : Stage ν)

/-- The quotes of a stage: `x` is quoted at `a` when its height is at most `a`. -/
def quotes : Quotes S.toBare :=
  fun x a => S.h x ≤ ↑a

lemma feasible : Feasible S.tests S.quotes where
  zero _ := S.h_zero.le
  ticks A I f := (Bare.Testable.height (.stack I (fun _ => .anchor ..)) S.isHeight).le
  ten := by
    intro _ _ _ _ _ _ hx hy
    rw [quotes, S.h_ten, WithTop.coe_add]
    exact add_le_add hx hy
  fee_le := by
    rintro _ x _ hx s - _ _ ⟨hm, rfl⟩
    exact WithTop.coe_le_coe.mp ((S.arith.fee s x _ (hm.height S.isHeight)).trans hx)

/-- Reset a stage, quoting all its finite heights, with minimal tests. -/
@[implicit_reducible] def reset : Stage ν :=
  S.feasible.reset

lemma reset_le {A : S.F} (x : S.X A) : S.reset.h x ≤ S.h x :=
  S.feasible.reset_le_wt (fun _ e => e.le)

lemma reset_witnessed : Witnessed S.tests S.reset.h := S.feasible.witnessed
lemma reset_robust : Robust S.reset := S.feasible.robust

end OAI.NumberTheory.HeckeWeil.G.Stage
