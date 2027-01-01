/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Drum.Form
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Spirit

/-! # Typed and colorful beams -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
variable {ι : Type} [Fintype ι] {E : Studio ι}

open scoped Classical in
/-- The family of `k`-bit values given by the values of `y`. -/
abbrev lamp (k : ℕ) (y : E.Ω → Dig) : E.Ω → Bits k := fun t => (y t).val

variable {k : ℕ}

open scoped Classical in
/-- Project the product of cyclic wire and fuel bit to one sector. -/
abbrev beam (j : Sector ι) (x : E.Ω → Bits k) (y : E.Ω → Dig) : E.Ω → Bits k :=
  proj j (x * lamp k y)

namespace beam
variable {x x' : E.Ω → Bits k} {y : E.Ω → Dig} (j : Sector ι)

open scoped Classical in
lemma typed (tx : Colorful x) (ty : Colorful y) :
    Typed j (beam j x y) :=
  proj_typed j (tx.mul (ty.map fun d => (d.val : Bits k)))

open scoped Classical in
lemma live (tx : Colorful x) (ty : Colorful y) {τ : E.lex.Trace} {X : Exact E.Ω}
    (h : τ.Live X x) (g : τ.Live X y) :
    τ.Live X (beam j x y) :=
  proj_live j (tx.mul (ty.map fun d => (d.val : Bits k))) (h.map₂ g (fun a b => a * b.val))

open scoped Classical in
/-- Propagate taps according to all paths of momentum addition. -/
lemma holds {s t : Sector ι} (tx : Typed s x) (ty : Typed t y)
    {R : Realm E} {a b c : ℝ} (h : R.Held x a) (g : R.Held y b)
    (eq : ∀ p ∈ s.cone, ∀ q ∈ t.cone, p + q ∈ j.cone → (p + q) none = 1 →
      c ≤ a * p none + b * q none) :
    R.Held (beam j x y) c :=
  h.product_vert (g.map fun d => (d.val : Bits k)) tx (ty.map fun d => (d.val : Bits k)) eq

open scoped Classical in
lemma zero :
    Agree (beam (k := k) j 0 y) 0 := by
  unfold beam
  rw [zero_mul, agree_zero]
  exact proj_zero j

open scoped Classical in
lemma add (tx : Colorful x) (tx' : Colorful x') (ty : Colorful y) :
    Agree (beam j (x + x') y) (beam j x y + beam j x' y) := by
  unfold beam
  rw [add_mul]
  exact proj_add j (tx.mul (ty.map fun d => (d.val : Bits k)))
      (tx'.mul (ty.map fun d => (d.val : Bits k)))

open scoped Classical in
lemma neg (tx : Colorful x) (ty : Colorful y) :
    Agree (beam j (-x) y) (-(beam j x y)) := by
  unfold beam
  rw [neg_mul]
  exact proj_neg j (tx.mul (ty.map fun d => (d.val : Bits k)))

open scoped Classical in
lemma mul (tx : Colorful x) (ty : Colorful y) (a : Bits k) :
    Agree (beam j (fun t => a * x t) y) (fun t => a * beam j x y t) := by
  unfold beam
  have h := proj_map j (tx.mul (ty.map fun d => (d.val : Bits k))) (AddMonoidHom.mulLeft a)
  rwa [show (fun t => a * x t) * lamp k y = fun t => a * (x * lamp k y) t from
    funext fun t => mul_assoc ..]

open scoped Classical in
lemma fin {I : Type} [Finite I] {x : I → E.Ω → Bits k}
    (tx : ∀ i, Colorful (x i)) (ty : Colorful y) :
    Agree (beam j (∑ᶠ i, x i) y) (∑ᶠ i, beam j (x i) y) := by
  let := Fintype.ofFinite I
  unfold beam
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact proj_sum j fun i _ => (tx i).mul (ty.map fun d => (d.val : Bits k))

end beam
end OAI.NumberTheory.EllipticRank.Gate
