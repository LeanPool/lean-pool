/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality, wire/station signatures;
mah_digit_le. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Fly
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Tariff
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Mahler.Bounds

/-! # Prime digits and hyperfinite denominators -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace HX.Hom

open NSA Growth
variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj} {f g : X ⟶ₕ X}

lemma Bijective.of_comp_outer (h : (f.comp g).Bijective) : f.Bijective := by
  apply Surjective.bijective _ le_rfl
  rw [surjective_iff]; intro y
  obtain ⟨x,hx⟩ := surjective_iff.mp h.2 y
  exact ⟨g x, by rwa [comp_apply] at hx⟩

lemma Bijective.of_comp_inner (h : (f.comp g).Bijective) : g.Bijective := by
  apply Injective.bijective _ le_rfl
  intro _ x y e
  apply h.1
  rw [comp_apply, comp_apply, e]

end HX.Hom

namespace Square.Plates
open NSA Growth HX Params

/-- The internal `p`-adic valuation of the hypernatural `n`. -/
@[internal] def hdigit (p : HPrime) (n : ℕˢ) : ℕˢ := ★(padicValNat p.val n)

lemma split_digit (p : HPrime) {n : ℕˢ} (hn : 0 < n) :
    ∃ k : ℕˢ, p.nat ^ hdigit p n * k = n ∧ ¬p.nat ∣ k := by
  standardize with hn
  rw [Nat.padicValNat_def]
  obtain ⟨k,hk⟩ := pow_multiplicity_dvd p.val n
  refine ⟨k,hk.symm, fun d => pow_succ_multiplicity_not_dvd (p := p.val) hn.ne' ?_⟩
  rw [pow_succ]
  exact dvd_trans (mul_dvd_mul_left _ d) (dvd_of_eq hk.symm)

variable {plain : Bool} (z : Plates plain)

lemma digit_inverse (p : HPrime) {n : ℕˢ} (hn : 0 < n) :
    ∃ A : z.mat, z.k.IntegralAt p A ∧
      z.natMat n * A = z.powMat p (hdigit p n) := by
  obtain ⟨k,hk,hu⟩ := split_digit p hn
  refine ⟨z.scalar (z.k.nn k)⁻¹, ?_, ?_⟩
  · standardize with hu
    classical
    intro σ i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · rw [mul_one, map_inv₀, map_natCast, norm_inv, cp_norm_nat_unit.mpr hu, inv_one]
    · simp
  · generalize hdigit p n = e at hk ⊢
    rw [powMat_ofNat, ← hk]
    have fin := z.finite
    standardize with hu fin
    classical
    let := @Fintype.ofFinite _ fin
    have k0 : k ≠ 0 := fun h => hu (h ▸ dvd_zero _)
    rw [smul_mul_assoc, one_mul, smul_smul, Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k0), mul_one]

variable [FlightPage z] [HotPage z]
variable {s : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)

include hs hp hm

lemma powY_bij {e : ℕˢ} (he : z.fare p e ≺ₐ[z.G.v] 1) :
    (z.powY s p m e).Bijective := by
  apply Hom.Surjective.bijective _ le_rfl
  rw [Hom.surjective_iff_dim_le_rank, Hom.rank, z.dim_powY hs hp hm (by trop),
      (z.free_Y_mass hs hp hm).dim]
  have eq : z.G.res (z.fare p e * s.nu) = 0 := by
    apply Scale.res_eq; rw [Scale.R.val_zero]; trop
  rw [eq]
  exact le_of_eq (by ring)

lemma natY_bij_of_digit {n : ℕˢ} (hn : 0 < n) (h : z.fare p (hdigit p n) ≺ₐ[z.G.v] 1) :
    (z.verY s p m m (z.natMat n)).Bijective := by
  obtain ⟨A,hA,eq⟩ := z.digit_inverse p hn
  apply Hom.Bijective.of_comp_outer (g := z.verY s p m m A)
  rw [← z.verY_mul hs hp hm hm hm ((z.ok_natMat _).flies ..) (z.fliesV hA ..), eq]
  exact z.powY_bij hs hp hm h

omit hs hm hp [FlightPage z] [HotPage z] in
lemma fare_digit_le {n k : ℕˢ} (h : p.nat ^ hdigit p n ≤ k) :
    z.fare p (hdigit p n) ≤ z.logSize k := by
  rw [← logSize_power]
  unfold logSize
  apply div_le_div_of_nonneg_right _ (by trop)
  standardize with h
  have p0 := p.prop.pos
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma natY_bij {n : ℕˢ} (hn : 0 < n) (h : z.logSize n ≺ₐ[z.G.v] 1) :
    (z.verY s p m m (z.natMat n)).Bijective := by
  apply z.natY_bij_of_digit hs hp hm hn
  have d := z.fare_digit_le (n := n) (k := n) (p := p) (by
    standardize with hn
    exact Nat.le_of_dvd hn (Nat.padicValNat_def ▸ pow_multiplicity_dvd ..))
  have nn : 0 ≤ z.fare p (hdigit p n) := by
    unfold fare; push_cast
    trop
  trop only [d,h,nn]

end Square.Plates

open NSA Square Growth

namespace Pas

/-- The internal absolute value of the denominator `denom k`. -/
@[internal] def mahDenom (k : ℕˢ) : ℕˢ := ★((denom k).natAbs)

end Pas

namespace Square.Plates

open Params
variable {plain : Bool} (z : Plates plain)

lemma mah_digit_le (p) {k} (hk : 0 < k) :
    z.fare p (hdigit p (Pas.mahDenom k)) ≤ z.logSize k := by
  apply z.fare_digit_le
  standardize with hk
  rw [Pas.padic_denom p.prop]
  exact Nat.pow_log_le_self _ hk.ne'

variable [FlightPage z] [HotPage z]

lemma mahY_bij {s p m} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
    {k} (hk : 0 < k) (h : z.logSize k ≺ₐ[z.G.v] 1) :
    (z.verY s p m m (z.natMat (Pas.mahDenom k))).Bijective := by
  apply z.natY_bij_of_digit hs hp hm
  · standardize; exact Int.natAbs_pos.mpr (Pas.denom_pos k).ne'
  have d := z.mah_digit_le p hk
  have nn : 0 ≤ z.fare p (hdigit p (Pas.mahDenom k)) := by
    unfold fare; push_cast
    trop
  trop only [d,h,nn]

end Square.Plates
end OAI.NumberTheory.RankCircuits
