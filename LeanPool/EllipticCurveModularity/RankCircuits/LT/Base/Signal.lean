/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Dispatch

/-! # Good primes and local uniformizers -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open scoped Classical in
/-- A prime `p` larger than the degree of `K` whose inertia group fixes every embedding of `K`. -/
structure Good (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Prop where
  large : Module.finrank ℚ K < p.val
  fixed : ∀ g ∈ inertia p, ∀ a : Emb K, loc p g • a = a

open scoped Classical in
/-- The diagonal embedding `Kˣ →* (B K r)ˣ` on unit groups. -/
abbrev B.diagU (r : Row) : Kˣ →* (B K r)ˣ := Units.map (B.diag r).toMonoidHom
open scoped Classical in
/-- The unit group homomorphism `(B K r)ˣ →* (B L r)ˣ` induced by `f`. -/
abbrev B.mapU (r : Row) (f : K →+* L) : (B K r)ˣ →* (B L r)ˣ :=
  Units.map (B.map r f).toMonoidHom

open scoped Classical in
/-- The diagonal embedding of `Kˣ` into the ideles. -/
abbrev Ade.diagU : Kˣ →* (Ade K)ˣ := Units.map Ade.diag.toMonoidHom
open scoped Classical in
/-- The projection of an idele to its component at row `r`. -/
abbrev Ade.getU (r : Row) : (Ade K)ˣ →* (B K r)ˣ := Units.map (Ade.get r).toMonoidHom
open scoped Classical in
/-- The embedding of the units at row `r` into the ideles, with component one elsewhere. -/
abbrev Ade.postU (r : Row) : (B K r)ˣ →* (Ade K)ˣ := Units.map (Ade.post r)
open scoped Classical in
/-- The idele homomorphism induced by a field homomorphism `f`. -/
abbrev Ade.mapU (f : K →+* L) : (Ade K)ˣ →* (Ade L)ˣ := Units.map (Ade.map f).toMonoidHom

open scoped Classical in
/-- The unit group homomorphism reading an idele in the completion at the place `v`. -/
abbrev Place.readU (v : Place K) := Units.map v.read.toMonoidHom
open scoped Classical in
/-- The embedding of `v.Fˣ` into the ideles, with component one away from `v`. -/
abbrev Place.postU (v : Place K) := Units.map v.post

namespace Spot

open scoped Classical in
/-- The unit group homomorphism induced by the diagonal embedding of `K` into `v.F`. -/
abbrev diagU (v : Spot K r) := Units.map v.diag.toMonoidHom
open scoped Classical in
/-- The unit group homomorphism from `(B K r)ˣ` to `v.Fˣ` reading the component at `v`. -/
abbrev readU (v : Spot K r) := Units.map v.read.toMonoidHom
open scoped Classical in
/-- The embedding of `v.Fˣ` into `(B K r)ˣ`, with component one at other places. -/
abbrev postU (v : Spot K r) := Units.map v.post
open scoped Classical in
/-- The unit group homomorphism induced by the local field map from `v` to the place `w` above it.
-/
abbrev mapU {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v) :=
  Units.map (map f h).toMonoidHom

open scoped Classical in
/-- The normalized absolute value `‖x‖ ^ v.deg` at the place `v`. -/
@[expose] def mass (v : Spot K r) (x : v.F) : ℝ := ‖x‖ ^ v.deg

variable (v : Spot K (some p))

open scoped Classical in
/-- The number `p ^ v.deg`. -/
@[expose] def size : ℕ := p.val ^ v.deg

open scoped Classical in
/-- The prime `p`, viewed as a unit of the completion `v.F`. -/
def pi : v.Fˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero)

open scoped Classical in
@[simp] lemma coe_pi : (v.pi : v.F) = p.val := by rfl

open scoped Classical in
/-- The idele equal to `p` at the place `v` and one elsewhere. -/
@[expose] def P : (Ade K)ˣ := v.place.postU v.pi

end Spot

open scoped Classical in
/-- The product over all embeddings `a` of the norms `‖x a‖`. -/
@[expose] def B.mass (x : B K r) : ℝ :=
  ∏ a : Emb K, ‖x a‖

open scoped Classical in
/-- The product over all rows of the local masses of an idele. -/
@[expose] def Ade.mass (x : (Ade K)ˣ) : ℝ :=
  ∏ᶠ r : Row, (x.val r).mass

open scoped Classical in
/-- The idele whose real component is `exp t` and whose other components are one. -/
@[expose] def Ade.dial (K : Type) [Field K] [NumberField K] (t : ℝ) : (Ade K)ˣ :=
  Ade.postU none (Units.map (algebraMap ℝ (B K none)).toMonoidHom
    (Units.mk0 (Real.exp t) (Real.exp_ne_zero _)))

open scoped Classical in
/-- Flight is always cyclic of prime degree. -/
structure Flight (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] where
  /-- The degree of the extension, the order of `σ`. -/
  d : ℕ
  prime : d.Prime
  /-- The embedding of the base field `F` into the extension `E`. -/
  i : F →+* E
  /-- The automorphism of `E` whose fixed field is the image of `F`. -/
  σ : E ≃+* E
  order : orderOf σ = d
  fixed : ∀ x, σ x = x ↔ ∃ y, i y = x

namespace Flight

variable (t : Flight K L)
open scoped Classical in
/-- The automorphism `σ` as a ring homomorphism. -/
abbrev job : L →+* L := t.σ.toRingHom

open scoped Classical in
/-- There is a moved spot above. In this case they will be permuted freely. -/
@[expose] def Split (v : Spot K r) : Prop :=
  ∃ w : Spot L r, w.under t.i = v ∧ w.under t.job ≠ w

open scoped Classical in
/-- The number `1` if the place `v` splits, and the degree `t.d` otherwise. -/
@[expose] def stretch (v : Spot K r) : ℕ := if t.Split v then 1 else t.d

end Flight

end OAI.NumberTheory.RankCircuits.LT
