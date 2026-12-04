/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Matrix.Corner
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Idempotents in the Jacobson radical

The one elementary fact that `J(R)` contains no nonzero idempotent.  It is used both by
`DartLean/Slop/Injectivity/NakayamaPermutation.lean` (where it was originally proved under a
    superfluous
`[IsSemiprimaryRing R]` hypothesis, via nilpotency of `J(R)`) and by
`DartLean/Slop/Regular/PiRegular.lean`, so it lives here rather than in either.  Neither Mathlib nor
TauCeti carries it; TauCeti's
`Ring.mem_jacobson_iff_isUnit_one_add_mul_right` is what makes the general proof one line of
algebra, with no chain condition on `R`.
-/

@[expose] public section

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]



/-- **An idempotent lying in the Jacobson radical is zero.**  No finiteness or chain hypothesis
on `R` is needed: `f ∈ J(R)` makes `1 - f` a unit, and `f * (1 - f) = 0`. -/
theorem eq_zero_of_isIdempotentElem_of_mem_jacobson {f : R} (hf : IsIdempotentElem f)
    (hmem : f ∈ Ring.jacobson R) : f = 0 := by
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hmem (-1)
  have hz : f * (1 + f * (-1)) = 0 := by
    noncomm_ring
    simp [hf.eq]
  have := hu ▸ congrArg (· * ((u⁻¹ : Rˣ) : R)) hz
  simpa using this

/-- The kernel of `Rᵐᵒᵖ → (R ⧸ J(R))ᵐᵒᵖ` is exactly `J(Rᵐᵒᵖ)`. -/
theorem ker_op_quotient_mk (R : Type u) [Ring R] :
    RingHom.ker (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) = Ring.jacobson Rᵐᵒᵖ := by
  ext x
  obtain ⟨r, rfl⟩ : ∃ r : R, op r = x := ⟨unop x, rfl⟩
  rw [RingHom.mem_ker]
  change op (Ideal.Quotient.mk _ r) = 0 ↔ _
  rw [← op_zero, op_inj, Ideal.Quotient.eq_zero_iff_mem,
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]

/-- A left-right *symmetric* description of the Jacobson radical: `x ∈ J(R)` iff `1 + y * x * z`
is a unit for all `y z`. Mathlib's `Ideal.mem_jacobson_iff` is the left-handed version of this
(only `y` appears, and only a left inverse is produced).

The one-sided characterisation comes from TauCeti
(`Ring.mem_jacobson_iff_isUnit_one_add_mul_left`); the two-sided form follows because
`Ring.jacobson R` is a two-sided ideal. -/
theorem mem_jacobson_iff_isUnit {R : Type u} [Ring R] {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y z : R, IsUnit (1 + y * x * z) := by
  refine ⟨fun hx y z => by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      (Ideal.mul_mem_right z _ (Ideal.mul_mem_left _ y hx)) 1, fun h => ?_⟩
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_
  simpa using h y 1

/-- **`J(eRe) ⊆ J(R)`, for *any* idempotent `e`** (no fullness needed) — read through the
corner's embedding `he.Corner → R`. This is the classical fact `J(eRe) = e J(R) e` (Lam, *A First
Course in Noncommutative Rings*, (21.10)); only the inclusion callers need is proved here, via the
two-sided `1 + a*b`-unit characterisation of the Jacobson radical
(`TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left/right`) and the swap identity
`TauCeti.isUnit_one_add_mul_comm`.

Pulled out of `DartLean/Slop/RingProperties/P6/Meta.lean`'s `MP7_P6`, where it was first proved
inline, specialized to the `Ring.jacobson R = ⊥` case that property needed — the derivation below
never actually uses that hypothesis, only membership in `Ring.jacobson he.Corner` itself. -/
theorem mem_jacobson_of_corner_mem_jacobson {e : R} (he : IsIdempotentElem e) {q : he.Corner}
    (hq : q ∈ Ring.jacobson he.Corner) : q.val ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hex : e * q.val = q.val := Corner.mul_val he q
  have hxe : q.val * e = q.val := Corner.val_mul he q
  have hpval : (Corner.proj he y).val = e * y * e := Corner.proj_val he y
  have hq'val : (q * Corner.proj he y).val = q.val * y * e := by
    change q.val * (Corner.proj he y).val = q.val * y * e
    rw [hpval]
    calc q.val * (e * y * e) = q.val * e * y * e := by noncomm_ring
      _ = q.val * y * e := by rw [hxe]
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hq (Corner.proj he y)
  have hu1w : (↑u : he.Corner).val = e + q.val * y * e := by
    rw [hu]
    change ((1 : he.Corner) + q * Corner.proj he y).val = e + q.val * y * e
    rw [← hq'val]
    rfl
  have hprod1 : (↑u : he.Corner).val * (↑u⁻¹ : he.Corner).val = e :=
    congrArg Subtype.val u.mul_inv
  have hprod2 : (↑u⁻¹ : he.Corner).val * (↑u : he.Corner).val = e :=
    congrArg Subtype.val u.inv_mul
  set v : R := (↑u⁻¹ : he.Corner).val with hv
  have hve : e * v = v := Corner.mul_val he (↑u⁻¹ : he.Corner)
  have hve' : v * e = v := Corner.val_mul he (↑u⁻¹ : he.Corner)
  have hew : e * (q.val * y * e) = q.val * y * e := by
    calc e * (q.val * y * e) = e * q.val * y * e := by noncomm_ring
      _ = q.val * y * e := by rw [hex]
  have hwe : q.val * y * e * e = q.val * y * e := by
    calc q.val * y * e * e = q.val * y * (e * e) := by noncomm_ring
      _ = q.val * y * e := by rw [he.eq]
  have hunit : IsUnit ((1 : R) + q.val * y * e) := by
    refine ⟨⟨1 + q.val * y * e, (1 - e) + v, ?_, ?_⟩, rfl⟩
    · have h1 : (q.val * y * e) * ((1 : R) - e) = 0 := by
        have hrw : (q.val * y * e) * ((1 : R) - e) = (q.val * y * e) - (q.val * y * e) * e := by
          noncomm_ring
        rw [hrw, hwe, sub_self]
      calc (1 + q.val * y * e) * (1 - e + v)
          = ((1 : R) - e) + (q.val * y * e) * ((1 : R) - e) + v + (q.val * y * e) * v := by
            noncomm_ring
        _ = ((1 : R) - e) + (v + (q.val * y * e) * v) := by rw [h1]; noncomm_ring
        _ = ((1 : R) - e) + (e + q.val * y * e) * v := by
            rw [show v + (q.val * y * e) * v = e * v + (q.val * y * e) * v from by rw [hve]]
            noncomm_ring
        _ = ((1 : R) - e) + (↑u : he.Corner).val * v := by rw [hu1w]
        _ = 1 := by rw [hprod1]; noncomm_ring
    · have h1 : ((1 : R) - e) * (q.val * y * e) = 0 := by
        have hrw : ((1 : R) - e) * (q.val * y * e) = (q.val * y * e) - e * (q.val * y * e) := by
          noncomm_ring
        rw [hrw, hew, sub_self]
      calc (1 - e + v) * (1 + q.val * y * e)
          = ((1 : R) - e) + ((1 : R) - e) * (q.val * y * e) + v + v * (q.val * y * e) := by
            noncomm_ring
        _ = ((1 : R) - e) + (v + v * (q.val * y * e)) := by rw [h1]; noncomm_ring
        _ = ((1 : R) - e) + v * (e + q.val * y * e) := by
            rw [show v + v * (q.val * y * e) = v * e + v * (q.val * y * e) from by rw [hve']]
            noncomm_ring
        _ = ((1 : R) - e) + v * (↑u : he.Corner).val := by rw [hu1w]
        _ = 1 := by rw [hprod2]; noncomm_ring
  have hstep1 : IsUnit ((1 : R) + e * (q.val * y)) := by
    have := (TauCeti.isUnit_one_add_mul_comm (a := q.val * y) (b := e)).mp
    have heq : (q.val * y) * e = q.val * y * e := by noncomm_ring
    rw [heq] at this
    exact this hunit
  have hstep2 : IsUnit ((1 : R) + q.val * y) := by
    have heq : e * (q.val * y) = q.val * y := by
      calc e * (q.val * y) = (e * q.val) * y := by noncomm_ring
        _ = q.val * y := by rw [hex]
    rwa [heq] at hstep1
  exact (TauCeti.isUnit_one_add_mul_comm (a := q.val) (b := y)).mp hstep2

/-- **`e J(R) e ⊆ J(eRe)`, for *any* idempotent `e`** (no fullness needed) — the reverse inclusion
to `mem_jacobson_of_corner_mem_jacobson`, together completing Lam's equality `J(eRe) = e J(R) e`
(Lam, *A First Course in Noncommutative Rings*, (21.10)). For `q1 : he.Corner`, `1 + q.1 * q1.1` is
a unit of `R` (from `q.1 ∈ Ring.jacobson R`); its `R`-inverse `v`, projected into the corner via
`e * v * e`, is a two-sided inverse of `e + q.1 * q1.1 = (1 : he.Corner) + q * q1` computed inside
`eRe`. -/
theorem corner_mem_jacobson_of_mem_jacobson {e : R} (he : IsIdempotentElem e) {q : he.Corner}
    (hq : q.val ∈ Ring.jacobson R) : q ∈ Ring.jacobson he.Corner := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro q1
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hq q1.val
  set v : R := (↑u⁻¹ : R) with hv
  have hex : e * q.val = q.val := Corner.mul_val he q
  have hye : q1.val * e = q1.val := Corner.val_mul he q1
  have he1 : e * (1 + q.val * q1.val) = e + q.val * q1.val := by
    have h : e * (1 + q.val * q1.val) = e + (e * q.val) * q1.val := by noncomm_ring
    rw [h, hex]
  have he2 : (1 + q.val * q1.val) * e = e + q.val * q1.val := by
    have h : (1 + q.val * q1.val) * e = e + q.val * (q1.val * e) := by noncomm_ring
    rw [h, hye]
  have he3 : (e + q.val * q1.val) * e = e + q.val * q1.val := by
    have h : (e + q.val * q1.val) * e = e * e + q.val * (q1.val * e) := by noncomm_ring
    rw [h, he.eq, hye]
  have he4 : e * (e + q.val * q1.val) = e + q.val * q1.val := by
    have h : e * (e + q.val * q1.val) = e * e + (e * q.val) * q1.val := by noncomm_ring
    rw [h, he.eq, hex]
  have hprod1 : (1 + q.val * q1.val) * v = 1 := by rw [hv, ← hu]; exact u.mul_inv
  have hprod2 : v * (1 + q.val * q1.val) = 1 := by rw [hv, ← hu]; exact u.inv_mul
  have hstep1 : (e + q.val * q1.val) * v = e := by
    rw [← he1, mul_assoc, hprod1, mul_one]
  have hstep2 : v * (e + q.val * q1.val) = e := by
    rw [← he2, ← mul_assoc, hprod2, one_mul]
  have hval1 : (e + q.val * q1.val) * (e * v * e) = e := by
    have step : (e + q.val * q1.val) * (e * v * e) = ((e + q.val * q1.val) * e) * v * e := by
      noncomm_ring
    rw [step, he3, hstep1, he.eq]
  have hval2 : (e * v * e) * (e + q.val * q1.val) = e := by
    have step : (e * v * e) * (e + q.val * q1.val) = e * (v * (e * (e + q.val * q1.val))) := by
      noncomm_ring
    rw [step, he4, hstep2, he.eq]
  refine ⟨⟨(1 : he.Corner) + q * q1, Corner.proj he v, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    change ((1 : he.Corner) + q * q1).val * (Corner.proj he v).val = (1 : he.Corner).val
    rw [Corner.proj_val]
    exact hval1
  · apply Subtype.ext
    change (Corner.proj he v).val * ((1 : he.Corner) + q * q1).val = (1 : he.Corner).val
    rw [Corner.proj_val]
    exact hval2

/-- **`J(eRe) = e J(R) e`, for *any* idempotent `e`** (Lam, *A First Course in Noncommutative
Rings*, (21.10)), spelled as membership of `q : he.Corner`: `q ∈ Ring.jacobson he.Corner` iff
`q.1 ∈ Ring.jacobson R`. Combines `mem_jacobson_of_corner_mem_jacobson` and
`corner_mem_jacobson_of_mem_jacobson`. -/
theorem mem_corner_jacobson_iff {e : R} (he : IsIdempotentElem e) {q : he.Corner} :
    q ∈ Ring.jacobson he.Corner ↔ q.val ∈ Ring.jacobson R :=
  ⟨mem_jacobson_of_corner_mem_jacobson he, corner_mem_jacobson_of_mem_jacobson he⟩

/-- **Membership transports along the corner embedding for powers of the Jacobson radical**: if
`q : he.Corner` lies in `(Ring.jacobson he.Corner) ^ m`, then `q.1` lies in `(Ring.jacobson R) ^ m`.
The base case is trivial (`^0 = ⊤`); the successor case uses `mem_jacobson_of_corner_mem_jacobson`
on the new factor together with the induction hypothesis on the rest, mirroring `P20`'s own `key`
induction (`DartLean/RingProperties/P20/Def.lean`) for `Rᵐᵒᵖ`. -/
theorem val_mem_jacobson_pow_of_mem_jacobson_pow {e : R} (he : IsIdempotentElem e) :
    ∀ (m : ℕ) {q : he.Corner}, q ∈ Ring.jacobson he.Corner ^ m → q.val ∈ Ring.jacobson R ^ m := by
  intro m
  induction m with
  | zero => intro q _; simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ m ih =>
    intro q hq
    rw [Ideal.IsTwoSided.pow_succ] at hq
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro a ha b hb
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (mem_jacobson_of_corner_mem_jacobson he ha) (ih hb)
    · intro x y hx hy
      exact add_mem hx hy

/-- **`J(R)` nilpotent ⟹ `J(eRe)` nilpotent, for *any* idempotent `e`** (no fullness needed): if
`(Ring.jacobson R) ^ n = 0` then the same exponent kills `Ring.jacobson he.Corner`, via
`val_mem_jacobson_pow_of_mem_jacobson_pow` plus injectivity of the corner's value map. -/
theorem isNilpotent_jacobson_corner_of_isNilpotent {e : R} (he : IsIdempotentElem e)
    (hn : IsNilpotent (Ring.jacobson R)) : IsNilpotent (Ring.jacobson he.Corner) := by
  obtain ⟨n, hn⟩ := hn
  rw [Submodule.zero_eq_bot] at hn
  refine ⟨n, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro q hq
  have h := val_mem_jacobson_pow_of_mem_jacobson_pow he n hq
  rw [hn, Ideal.mem_bot] at h
  exact Subtype.ext h

/-! ## The corner of `R ⧸ J(R)` at the image idempotent

For `e` idempotent in `R`, write `π : R →+* R ⧸ Ring.jacobson R` for the quotient map and
`ē := π e` (idempotent, `IsIdempotentElem.map`). `Corner.quotJacobsonEquiv` identifies
`eRe ⧸ J(eRe)` with the corner `ē (R ⧸ J(R)) ē`, for *any* idempotent `e` — no fullness needed. -/

theorem mem_corner_of_quotient_mk {e : R} (he : IsIdempotentElem e) (q : he.Corner) :
    Ideal.Quotient.mk (Ring.jacobson R) q.val ∈
      Subsemigroup.corner (Ideal.Quotient.mk (Ring.jacobson R) e) := by
  rw [Subsemigroup.mem_corner_iff (he.map (Ideal.Quotient.mk (Ring.jacobson R)))]
  refine ⟨?_, ?_⟩
  · rw [← map_mul]; congr 1; exact Corner.mul_val he q
  · rw [← map_mul]; congr 1; exact Corner.val_mul he q

/-- The corner ring hom `eRe → ē (R ⧸ J(R)) ē`, `q ↦ π q.1`. -/
def Corner.quotHom {e : R} (he : IsIdempotentElem e) :
    he.Corner →+* (he.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner where
  toFun q := ⟨Ideal.Quotient.mk (Ring.jacobson R) q.val, mem_corner_of_quotient_mk he q⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- **`Corner.quotHom` is surjective.** Every element of `ē (R ⧸ J(R)) ē` lifts along `π`, and its
lift projects into `eRe` (`Corner.proj`) to a preimage. -/
theorem Corner.quotHom_surjective {e : R} (he : IsIdempotentElem e) :
    Function.Surjective (Corner.quotHom he) := by
  intro s
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective s.val
  refine ⟨Corner.proj he r, Subtype.ext ?_⟩
  have hmem := (Subsemigroup.mem_corner_iff (he.map (Ideal.Quotient.mk (Ring.jacobson R)))).mp
    s.property
  change Ideal.Quotient.mk (Ring.jacobson R) (Corner.proj he r).val = s.val
  rw [Corner.proj_val, map_mul, map_mul, hr, hmem.1, hmem.2]

/-- **`ker (Corner.quotHom he) = Ring.jacobson he.Corner`.** Combines `mem_corner_jacobson_iff`
with `Ideal.Quotient.eq_zero_iff_mem`. -/
theorem Corner.ker_quotHom {e : R} (he : IsIdempotentElem e) :
    RingHom.ker (Corner.quotHom he) = Ring.jacobson he.Corner := by
  ext q
  simp only [RingHom.mem_ker, mem_corner_jacobson_iff he]
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h)

/-- **`eRe ⧸ J(eRe) ≃+* ē (R ⧸ J(R)) ē`, for *any* idempotent `e`** (no fullness needed).
Completes Lam's corner-quotient identification: `mem_corner_jacobson_iff` gives `J(eRe) = e J(R) e`
and this promotes it to an actual ring isomorphism between the quotient of the corner and the
corner of the quotient, via the first isomorphism theorem applied to the surjection
`Corner.quotHom`. -/
noncomputable def Corner.quotJacobsonEquiv {e : R} (he : IsIdempotentElem e) :
    he.Corner ⧸ Ring.jacobson he.Corner ≃+* (he.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
  (Ideal.quotEquivOfEq (Corner.ker_quotHom he).symm).trans
    (RingHom.quotientKerEquivOfSurjective (Corner.quotHom_surjective he))

end DartLean
