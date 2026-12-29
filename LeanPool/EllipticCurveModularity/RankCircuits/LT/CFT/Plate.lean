/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.BillNorm
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Seal

/-! # Invariants and coinvariants of the rotor action on tokens -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {S : Parcel} (b : Breath L S)

open scoped Classical in
/-- The fixed points of the rotor group in the action `b.action`. -/
abbrev Plate := b.action.fixed (rotor t)
open scoped Classical in
/-- The `plus` construction of the action `b.action` for the rotor group. -/
abbrev plus := b.action.plus (rotor t)
open scoped Classical in
/-- The `Plus` group of `faces` for the rotor group. -/
abbrev Scale := faces.Plus (rotor t)
open scoped Classical in
/-- An additive homomorphism from the `Plus` group of `b.action` to `Scale t`. -/
abbrev Mark := b.action.Plus (rotor t) →+ Scale t

open scoped Classical in
/-- The token obtained by lifting the unit `x` of `K` along `t.i`. -/
abbrev liftTok (x : Kˣ) := Token.lift t.i (Additive.ofMul x)

open scoped Classical in
/-- The lifted token of `x`, viewed as a fixed point of the rotor action. -/
@[expose] def plate (x : Kˣ) (hx : liftTok t x ∈ b.U) : Plate t b :=
  ⟨_, (rotor_cover t).secure b _ hx⟩

open scoped Classical in
lemma plate_surj (z : Plate t b) : ∃ x h, plate t b x h = z := by
  have eq : t.σ z.val.val.raw = z.val.val.raw :=
    (motor_apply t _).symm.trans (congrArg (fun z : b.U => z.val.raw) (z.prop _ (motor_mem t)))
  obtain ⟨x,e⟩ := (t.fixed _).mp eq
  have h : x ≠ 0 := (map_ne_zero _).mp (e.symm ▸ z.val.val.ne)
  have j : liftTok t (Units.mk0 x h) = z.val.val := Token.ext e
  exact ⟨_, j.symm ▸ z.val.prop, Subtype.ext (Subtype.ext j)⟩

open scoped Classical in
/-- The image under `plus` of the fixed point determined by the unit `x`. -/
abbrev press (x : Kˣ) (hx : liftTok t x ∈ b.U) :=
  plus t b (plate t b x hx)

open scoped Classical in
lemma press_all (z) : ∃ x h, press t b x h = z := by
  obtain ⟨w,rfl⟩ := b.action.plus_surj _ z
  obtain ⟨x,h,rfl⟩ := plate_surj t b w
  exact ⟨_,_,rfl⟩

open scoped Classical in
lemma sweep_made (x : Kˣ)
    (e : ∃ y : b.U, (b.action.sweep (rotor t) y).val = liftTok t x) :
    ∃ y, t.NU y = x := by
  obtain ⟨y,e⟩ := e
  let f : b.U →+ Additive Lˣ := b.U.subtype
  refine ⟨y.val.toMul, Units.ext (t.i.injective ?_)⟩
  change t.i (t.N y.val.raw) = (liftTok t x).raw
  have sum_raw (z : ℕ → b.U) :
      (∑ j ∈ Finset.range t.d, z j).val.raw = ∏ j ∈ Finset.range t.d, (z j).val.raw := by
    change Units.val (f _).toMul = _
    rw [map_sum,toMul_sum]
    exact map_prod (Units.coeHom _) _ _
  rw [← e,sweep_range,sum_raw,t.i_N]
  refine Finset.prod_congr rfl fun j _ => ?_
  change _ = asHom (motor t ^ j) _
  rw [motor_pow,t.deck_iterate]
  rfl

open scoped Classical in
lemma mark_extend (s : Kˣ →* Multiplicative (Scale t)) (kill : ∀ y, s (t.NU y) = 1) :
    ∃ σ : Mark t b, ∀ x h, σ (press t b x h) = (s x).toAdd := by
  choose x hx e using press_all t b
  let f z := (s (x z)).toAdd
  have val (u) (m) : f (press t b u m) = (s u).toAdd := by
    let z := press t b u m
    have he : plus t b (plate t b (x z) (hx z) - plate t b u m) = 0 :=
      (map_sub ..).trans (sub_eq_zero.mpr (e z))
    obtain ⟨y,ey⟩ := (b.action.plus_zero ..).mp he
    obtain ⟨w,ew⟩ := sweep_made t b (x z / u) ⟨y,by
      rw [ey]; exact (map_sub (Token.lift t.i) (Additive.ofMul (x z)) (Additive.ofMul u)).symm⟩
    have eq := kill w
    rw [ew,map_div,div_eq_one] at eq
    exact congrArg Multiplicative.toAdd eq
  have add (u v) : f (u+v) = f u + f v := by
    let w := x u * x v
    have a : liftTok t w = liftTok t (x u) + liftTok t (x v) :=
      map_add (Token.lift t.i) _ _
    have m : liftTok t w ∈ b.U := a.symm ▸ add_mem (hx u) (hx v)
    have b' : press t b w m = u + v :=
      (congrArg (plus t b) (Subtype.ext (Subtype.ext a))).trans
        ((map_add (plus t b) (plate t b (x u) (hx u)) (plate t b (x v) (hx v))).trans
          (congrArg₂ _ (e u) (e v)))
    rw [← b',val]
    exact congrArg Multiplicative.toAdd (map_mul s _ _)
  exact ⟨⟨⟨f, by simpa using (add 0 0).symm⟩,add⟩,val⟩

open scoped Classical in
/-- Needed archimedean sign homomorphism onto the Tate group of archimedean
places. -/
@[expose] def Flag : Prop :=
  ∃ s : (B K none)ˣ →* Multiplicative (Scale t),
    (∀ᶠ x in 𝓝 1, s x = 1) ∧
    (∀ y, s (t.NBU none y) = 1) ∧
    Function.Surjective s

end OAI.NumberTheory.RankCircuits.LT.CFT
