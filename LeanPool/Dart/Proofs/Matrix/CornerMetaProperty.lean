/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import Mathlib.Tactic.Linter.Style

/-! # A generic `MP8` (full corner) bridge for commutative-only properties

`MP8` asks: if `e` is a **full** idempotent of `R` (`TwoSidedIdeal.span {e} = ⊤`, i.e. `ReR = R`)
and `R` has the property, does the corner ring `eRe` have it too?

For a *central* idempotent fullness is extremely restrictive: the set `{x | e * x = x}` is already
a two-sided ideal containing `e`, so it contains all of `ReR = R`, and in particular `e * 1 = 1`,
i.e. **`e = 1`** (`eq_one_of_full_of_central`).  Then `eRe = R` on the nose
(`cornerRingEquivOfEqOne`), and `RingProperty.well_defined` transports the property back.

Consequently **every property that forces its ring to be commutative satisfies `MP8`
vacuously**: the only full idempotent available is `e = 1`.  DART marks 58 of the properties this
repo formalizes `commutative_only: true`, and this repo formalizes those through
`SymmetricRingProperty.ofCommRingProperty` / `ofFieldProperty`, which existentially quantify the
commutativity witness inside `toPred` — so `MP8_of_isMulCommutative` / `MP8_of_isField` apply to
all of them.

This mirrors `DartLean/Slop/Framework/CenterMetaProperty.lean`'s `MP10_of_isMulCommutative`, and
    the two
shortcuts are independent: `MP10` is free because `Subring.center R = ⊤`, `MP8` is free because
the only full idempotent is `1`.

**Warning: the analogous shortcut does *not* exist for `MP7`.**  `MP7` drops the fullness
hypothesis, so `e = 0` is allowed, and `0R0` is the zero ring — which fails every property whose
definition includes nontriviality (a field, a domain, …).  Fullness is exactly what rules `e = 0`
out (`TwoSidedIdeal.span {0} = ⊥ ≠ ⊤` in a nontrivial ring).
-/

@[expose] public section

universe u

namespace DartLean



/-- **A full central idempotent is `1`.**  `{x | e * x = x}` is a two-sided ideal (this is where
centrality is used: `e * (x * y) = (e * x) * y` needs nothing, but `e * (x * y) = x * (e * y)`
needs `e` to commute past `x`), and it contains `e`, hence contains
`TwoSidedIdeal.span {e} = ⊤ ∋ 1`. -/
theorem eq_one_of_full_of_central {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)
    (hc : ∀ x : R, e * x = x * e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) : e = 1 := by
  set I : TwoSidedIdeal R := TwoSidedIdeal.mk' {x : R | e * x = x}
    (by simp)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [mul_add, hx, hy])
    (fun {x} hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_neg, hx])
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [← mul_assoc, hc x, mul_assoc, hy])
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [← mul_assoc, hx]) with hI
  have hmem : e ∈ I := by
    rw [hI, TwoSidedIdeal.mem_mk']
    exact he.eq
  have h1 : (1 : R) ∈ I := by
    have htop : (1 : R) ∈ TwoSidedIdeal.span ({e} : Set R) := by rw [hfull]; trivial
    exact TwoSidedIdeal.mem_span_iff.1 htop I (by
      simpa only [Set.singleton_subset_iff, SetLike.mem_coe] using hmem)
  rw [hI, TwoSidedIdeal.mem_mk'] at h1
  simpa using h1

/-- `R ≃+* eRe` when the idempotent `e` is `1` — the corner is then all of `R`. -/
def cornerRingEquivOfEqOne {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e) (h1 : e = 1) :
    R ≃+* he.Corner where
  toFun x := ⟨x, by
    show x ∈ Subsemigroup.corner e
    rw [Subsemigroup.mem_corner_iff he, h1, one_mul, mul_one]
    exact ⟨rfl, rfl⟩⟩
  invFun q := q.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

namespace Corner

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-! ### Light element-level API for `eRe`

`Corner.lean` has the full development, but it drags in Osofsky's theorem and the von Neumann
regular machinery.  The handful of `rfl`-lemmas below are all the "elementwise" `MP8` proofs
need, and they cost nothing to import. -/

theorem val_inj {q p : he.Corner} (h : q.val = p.val) : q = p := Subtype.ext h

@[simp] theorem coe_mul (q p : he.Corner) : (q * p).val = q.val * p.val := rfl
@[simp] theorem coe_add (q p : he.Corner) : (q + p).val = q.val + p.val := rfl
@[simp] theorem coe_zero : (0 : he.Corner).val = 0 := rfl
@[simp] theorem coe_one : (1 : he.Corner).val = e := rfl

/-- The Peirce projection `r ↦ e * r * e`, valued in the corner.  (`Corner.lean` has the same map
under the name `Corner.proj`; this copy exists so the elementwise `MP8` proofs do
not have to import the whole von Neumann regular development.) -/
def embed (r : R) : he.Corner := ⟨e * r * e, ⟨r, rfl⟩⟩

@[simp] theorem coe_embed (r : R) : (embed he r).val = e * r * e := rfl

@[simp] theorem embed_zero : embed he 0 = 0 := Subtype.ext (by simp)

theorem embed_add (r r' : R) : embed he (r + r') = embed he r + embed he r' :=
  Subtype.ext (by simp [mul_add, add_mul])

theorem embed_neg (r : R) : embed he (-r) = -embed he r := Subtype.ext (by
  change e * (-r) * e = -(e * r * e)
  simp)

@[simp] theorem embed_one : embed he 1 = 1 := Subtype.ext (by simp [he.eq])

theorem e_mul_coe (q : he.Corner) : e * q.val = q.val :=
  ((Subsemigroup.mem_corner_iff he).1 q.property).1

theorem coe_mul_e (q : he.Corner) : q.val * e = q.val :=
  ((Subsemigroup.mem_corner_iff he).1 q.property).2

@[simp] theorem coe_pow (q : he.Corner) : ∀ n : ℕ, 0 < n → (q ^ n).val = q.val ^ n
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ, coe_mul, coe_pow q (n + 1) n.succ_pos, ← pow_succ]

/-- Nilpotence in the corner is nilpotence in `R`: the corner shares `R`'s multiplication and
zero, and bumping the exponent by one sidesteps the degenerate `n = 0` case. -/
theorem isNilpotent_coe_iff {q : he.Corner} : IsNilpotent q.val ↔ IsNilpotent q := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, val_inj he ?_⟩
    rw [coe_pow he q (n + 1) n.succ_pos, coe_zero, pow_succ, hn, zero_mul]
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [← coe_pow he q (n + 1) n.succ_pos, pow_succ, hn, zero_mul, coe_zero]

end Corner

/-- **A full idempotent is `1` whenever the ring has no idempotents besides `0` and `1`.**
`e = 0` cannot be full unless `R` is trivial — and in a trivial ring `0 = 1` anyway — so the only
option left is `e = 1`.  This is the noncommutative half of the "`MP8` is vacuous" shortcut: it
covers every *domain*-flavoured property, commutative or not. -/
theorem one_eq_zero_of_full_zero {R : Type u} [Ring R]
    (hfull : TwoSidedIdeal.span (({0} : Set R)) = ⊤) : (1 : R) = 0 := by
  have htop : (1 : R) ∈ TwoSidedIdeal.span (({0} : Set R)) := by rw [hfull]; trivial
  have hbot : TwoSidedIdeal.span (({0} : Set R)) = ⊥ := by
    refine le_antisymm (TwoSidedIdeal.span_le.2 ?_) bot_le
    simp
  rw [hbot] at htop
  exact (TwoSidedIdeal.mem_bot R).1 htop

/-- **A full idempotent of a nontrivial ring is nonzero.** -/
theorem ne_zero_of_full {R : Type u} [Ring R] [Nontrivial R] {e : R}
    (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) : e ≠ 0 := by
  rintro rfl
  exact one_ne_zero (one_eq_zero_of_full_zero hfull)

theorem eq_one_of_full_of_idempotents_trivial {R : Type u} [Ring R] {e : R}
    (htriv : ∀ x : R, IsIdempotentElem x → x = 0 ∨ x = 1)
    (he : IsIdempotentElem e) (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) : e = 1 := by
  rcases htriv e he with rfl | h1
  · exact (one_eq_zero_of_full_zero hfull).symm
  · exact h1

/-- **`MP8` for any property that forces `IsDomain`.**  A domain has no idempotents but `0` and
`1` (`x * (x - 1) = 0`), and a full idempotent cannot be `0`, so `eRe = R`. -/
theorem MP8_of_isDomain (P : RingProperty)
    (hdom : ∀ {R : Type u} [Ring R], P.toPred R → IsDomain R) : MP8 P := by
  dsimp [MP8, RingProperty.left]
  intro R _ e he hfull h
  have := hdom h
  have htriv : ∀ x : R, IsIdempotentElem x → x = 0 ∨ x = 1 := by
    intro x hx
    have : x * (x - 1) = 0 := by rw [mul_sub, mul_one, hx.eq, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h0)
  exact P.well_defined (cornerRingEquivOfEqOne he (eq_one_of_full_of_idempotents_trivial htriv he
    hfull)) h

/-- **`MP8` for any property that forces commutativity.**  In a commutative ring every idempotent
is central, so a full idempotent is `1` and the corner is the whole ring. -/
theorem MP8_of_isMulCommutative (P : RingProperty)
    (hcomm : ∀ {R : Type u} [Ring R], P.toPred R → IsMulCommutative R) : MP8 P := by
  dsimp [MP8, RingProperty.left]
  intro R _ e he hfull h
  have hc := hcomm h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have h1 : e = 1 := eq_one_of_full_of_central he (fun x => mul_comm e x) hfull
  exact P.well_defined (cornerRingEquivOfEqOne he h1) h

/-- **`MP8` for any property that forces `IsField`.**  The `ofFieldProperty` companion of
`MP8_of_isMulCommutative`. -/
theorem MP8_of_isField (P : RingProperty)
    (hfield : ∀ {R : Type u} [Ring R], P.toPred R → IsField R) : MP8 P :=
  MP8_of_isMulCommutative P fun h ↦ by
    let _ := (hfield h).toField
    exact CommMagma.to_isCommutative

end DartLean

namespace DartLean.SerialSemiprimeSI

/-- The value map of a corner commutes with finite sums. -/
theorem val_sum {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e) {ι : Type*}
    (s : Finset ι) (g : ι → he.Corner) :
    (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val :=
  map_sum ({ toFun := fun q => q.val, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    he.Corner →+ R) g s

end DartLean.SerialSemiprimeSI
