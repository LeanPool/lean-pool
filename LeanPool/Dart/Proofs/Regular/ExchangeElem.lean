/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StableRange

/-! # Exchange (suitable) elements, elementwise

Nicholson's *suitable* elements (W. K. Nicholson, *Lifting idempotents and exchange rings*,
Trans. Amer. Math. Soc. **229** (1977), 269–278, Proposition 1.1): `a` is suitable when the
idempotent `a` of `R ⧸ R(a - a²)` lifts to `R`.  Nicholson's criteria (1) and (4) are

1. `∃ e² = e` with `e - a ∈ R (a - a²)`;
4. `∃ e² = e ∈ R a` with `1 - e ∈ R (1 - a)`,

and `R` is an exchange ring exactly when every element is suitable.  Form (1) is the one that
*composes along a tower of ideals* — the point of `isSuitableElem_of_quotient` below and the
engine of the semi-Artinian induction in `DartLean/Slop/Socle/LoewySeries.lean` — while form (4) is
DART's `P47` up to sides.

Contents:

* `IsSuitableElem` — criterion (1), and `isSuitableElem_iff_exists_left_witnesses` for (1) ↔ (4);
* `isExchange_of_forall_isSuitableElem` — all elements suitable ⟹ `P47` (`IsExchange`), via the
  left-right symmetry of `P47`;
* `isSuitableElem_of_isNilpotent` — if `a - a²` is nilpotent then `a` is suitable (idempotents
  lift modulo nil ideals, in the *strong* form `e - a ∈ R(a - a²)`), by the Newton step
  `a ↦ 3a² - 2a³`;
* `isSuitableElem_of_regular` — if `a - a²` is von Neumann regular then `a` is suitable;
* `isSuitableElem_of_quotient` — suitability descends along `R → R ⧸ I` as soon as every `z`
  with `z - z² ∈ I` is suitable.  This is what makes criterion (1) transitive along ideals.
-/

@[expose] public section

universe u

namespace DartLean



namespace ExchangeElem

variable {R : Type u} [Ring R]

/-- **Nicholson's criterion (1)**: `a` is *suitable* if the idempotent that `a` becomes in
`R ⧸ R(a - a²)` lifts to an idempotent of `R`, i.e. there is an idempotent `e` with
`e - a ∈ R (a - a²)`. -/
def IsSuitableElem (a : R) : Prop :=
  ∃ e : R, IsIdempotentElem e ∧ ∃ y : R, e - a = y * (a - a * a)

/-- Criterion (1) ⟹ criterion (4): `e ∈ Ra` and `1 - e ∈ R(1-a)`, with explicit witnesses
`e = (1 + y(1-a))a` and `1 - e = (1 - ya)(1-a)`. -/
theorem IsSuitableElem.exists_left_witnesses {a : R} (h : IsSuitableElem a) :
    ∃ e r s : R, IsIdempotentElem e ∧ e = r * a ∧ 1 - e = s * (1 - a) := by
  obtain ⟨e, he, y, hy⟩ := h
  have hea : e = a + y * (a - a * a) := by
    have := sub_eq_iff_eq_add.mp hy
    rw [this]; abel
  exact ⟨e, 1 + y * (1 - a), 1 - y * a, he, by rw [hea]; noncomm_ring, by rw [hea]; noncomm_ring⟩

/-- Criterion (4) ⟹ criterion (1): from `e = r a` idempotent with `1 - e = s (1-a)` one gets
`e - a = (r - s)(a - a²)`. -/
theorem isSuitableElem_of_left_witnesses {a e r s : R} (he : IsIdempotentElem e)
    (her : e = r * a) (hes : 1 - e = s * (1 - a)) : IsSuitableElem a := by
  refine ⟨e, he, r - s, ?_⟩
  have h1 : r * (a - a * a) = e - e * a := by
    rw [show a - a * a = a * (1 - a) by noncomm_ring, ← mul_assoc, ← her]; noncomm_ring
  have h2 : s * (a - a * a) = a - e * a := by
    rw [show a - a * a = (1 - a) * a by noncomm_ring, ← mul_assoc, ← hes]; noncomm_ring
  rw [sub_mul, h1, h2]; abel

/-- The two criteria agree. -/
theorem isSuitableElem_iff_exists_left_witnesses {a : R} :
    IsSuitableElem a ↔
      ∃ e r s : R, IsIdempotentElem e ∧ e = r * a ∧ 1 - e = s * (1 - a) :=
  ⟨IsSuitableElem.exists_left_witnesses, fun ⟨_, _, _, he, her, hes⟩ =>
    isSuitableElem_of_left_witnesses he her hes⟩

/-- **If every element is suitable then `R` is an exchange ring** (`P47`).

The elementwise criterion produced here is the *left*-handed one (`e ∈ Ra`), while DART's `P47`
is the right-handed one; the two are equivalent by Nicholson's left-right symmetry theorem,
which is `P47`'s `symmetric` field. -/
theorem isExchange_of_forall_isSuitableElem (h : ∀ a : R, IsSuitableElem a) : IsExchange R := by
  refine (SymmetricRingProperty.symmetric_iff R P47).mpr ?_
  intro α β hαβ
  obtain ⟨a, rfl⟩ : ∃ a : R, α = MulOpposite.op a := ⟨MulOpposite.unop α, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : R, β = MulOpposite.op b := ⟨MulOpposite.unop β, rfl⟩
  have hab : a + b = 1 := by
    rw [← MulOpposite.op_add, ← MulOpposite.op_one] at hαβ
    exact MulOpposite.op_injective hαβ
  have hb : b = 1 - a := by rw [← hab]; abel
  obtain ⟨e, r, s, he, her, hes⟩ := (h a).exists_left_witnesses
  refine ⟨MulOpposite.op r, MulOpposite.op s, ?_, ?_, ?_⟩
  · change MulOpposite.op (r * a * (r * a)) = MulOpposite.op (r * a)
    rw [← her, he.eq]
  · change MulOpposite.op (s * b * (s * b)) = MulOpposite.op (s * b)
    rw [hb, ← hes, he.one_sub.eq]
  · change MulOpposite.op (r * a) + MulOpposite.op (s * b) = 1
    rw [← her, hb, ← hes, ← MulOpposite.op_add, add_sub_cancel, MulOpposite.op_one]

/-- **Conversely, if `R` is an exchange ring then every element is suitable** — the converse of
`isExchange_of_forall_isSuitableElem` above. Apply the exchange condition at `(a, 1-a)` to get
*right* witnesses, convert to *left* witnesses via `P47`'s own left-right symmetry
(`P47.left_exchange_of_right`, the KLN machinery in `DartLean/Slop/RingProperties/P47/Def.lean`),
then package as criterion (1) via `isSuitableElem_of_left_witnesses`.

Pulled out of `DartLean/Slop/RingProperties/P47/Meta.lean`'s `MP7_P47`, which needed this to
show corners of exchange rings are exchange — a generic fact about `IsExchange`, not specific to
that one metaproperty. -/
theorem isSuitableElem_of_isExchange (hex : IsExchange R) (a : R) : IsSuitableElem a := by
  obtain ⟨r, s, hr, hs, hsum⟩ := hex a (1 - a) (by abel)
  obtain ⟨r', s', hr', -, hsum'⟩ :=
    P47.left_exchange_of_right (a := a) (b := 1 - a) (by abel) ⟨r, s, hr, hs, hsum⟩
  exact isSuitableElem_of_left_witnesses hr' rfl (eq_sub_of_add_eq' hsum').symm

/-- **A von Neumann regular `a - a²` makes `a` suitable.**

If `d c d = d` with `d = a - a²` then `e := a - a c d` is idempotent and `e - a = -(ac) d`.
(Conceptually: `Rd = Rq` is then a direct summand, `Ra ∩ R(1-a) = Rd`, and complementing `Rd`
inside `Ra` splits `R = Re ⊕ R(1-a)`.  The identity below is that argument, contracted.) -/
theorem isSuitableElem_of_regular {a c : R} (hc : (a - a * a) * c * (a - a * a) = a - a * a) :
    IsSuitableElem a := by
  refine ⟨a - a * c * (a - a * a), ?_, -(a * c), by noncomm_ring⟩
  have key : (a - a * c * (a - a * a)) * (a - a * c * (a - a * a)) - (a - a * c * (a - a * a))
      = (1 + a * c * a) * ((a - a * a) * c * (a - a * a) - (a - a * a)) := by
    noncomm_ring
  have hzero : (a - a * c * (a - a * a)) * (a - a * c * (a - a * a))
      - (a - a * c * (a - a * a)) = 0 := by
    rw [key, hc, sub_self, mul_zero]
  exact sub_eq_zero.mp hzero

section Nil

/-- One Newton step `z ↦ 3z² - 2z³` moves `z` inside `R(z - z²)` and squares the defect. -/
private theorem newton_step (z : R) :
    (3 * (z * z) - 2 * (z * z * z)) - z = (2 * z - 1) * (z - z * z) ∧
      (3 * (z * z) - 2 * (z * z * z)) - (3 * (z * z) - 2 * (z * z * z)) *
          (3 * (z * z) - 2 * (z * z * z))
        = (z - z * z) * (z - z * z) * (3 + 4 * (z - z * z)) := by
  constructor <;> noncomm_ring

private theorem isSuitableElem_of_pow_two_pow :
    ∀ (n : ℕ) (z : R), (z - z * z) ^ 2 ^ n = 0 → IsSuitableElem z := by
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero, pow_one] at hz
    refine ⟨z, ?_, 0, by rw [hz]; simp⟩
    exact (sub_eq_zero.mp hz).symm
  | succ n ih =>
    intro z hz
    set t : R := z - z * z with ht
    set z' : R := 3 * (z * z) - 2 * (z * z * z) with hz'
    obtain ⟨hstep1, hstep2⟩ := newton_step z
    have hcomm : Commute (t * t) (3 + 4 * t) := by
      refine Commute.add_right (Commute.ofNat_right _ _) (Commute.mul_right ?_ ?_)
      · exact Commute.ofNat_right _ _
      · exact (Commute.refl t).mul_left (Commute.refl t)
    have hzero : (z' - z' * z') ^ 2 ^ n = 0 := by
      rw [hstep2, hcomm.mul_pow, ← sq, ← pow_mul, ← pow_succ', hz, zero_mul]
    obtain ⟨e, he, w, hw⟩ := ih z' hzero
    refine ⟨e, he, w * (t * (3 + 4 * t)) + (2 * z - 1), ?_⟩
    have : e - z = (e - z') + (z' - z) := by abel
    rw [this, hw, hstep1, hstep2, ht]
    noncomm_ring

end Nil

/-- **Idempotents lift modulo a nil element, strongly**: if `a - a²` is nilpotent then `a` is
suitable.  (Classical; the point is the *strong* conclusion `e - a ∈ R(a - a²)`, which is what
composes along ideal towers.) -/
theorem isSuitableElem_of_isNilpotent {a : R} (h : IsNilpotent (a - a * a)) :
    IsSuitableElem a := by
  obtain ⟨n, hn⟩ := h
  refine isSuitableElem_of_pow_two_pow n a ?_
  exact pow_eq_zero_of_le (Nat.le_of_lt (Nat.lt_two_pow_self)) hn

/-- **Suitability descends along a quotient.**

If every `z` with `z - z² ∈ I` is suitable in `R` (i.e. idempotents lift modulo `I` in the strong
sense of criterion (1)), and the image of `a` is suitable in `R ⧸ I`, then `a` is suitable in `R`.

This is the transitivity that Nicholson's criterion (1) buys: `z := a + y(a - a²)` is congruent to
`a` modulo the *left* ideal `R(a - a²)`, and `z - z²` lands in that same left ideal, so the
correction supplied by `I` never leaves `R(a - a²)`. -/
theorem isSuitableElem_of_quotient {I : Ideal R} [I.IsTwoSided]
    (hI : ∀ z : R, z - z * z ∈ I → IsSuitableElem z) {a : R}
    (ha : IsSuitableElem (Ideal.Quotient.mk I a)) : IsSuitableElem a := by
  obtain ⟨e', he', y', hy'⟩ := ha
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have hzq : Ideal.Quotient.mk I (a + y * (a - a * a)) = e' := by
    have h := sub_eq_iff_eq_add.mp hy'
    simp only [map_add, map_mul, map_sub]
    rw [h]; abel
  have hzI : (a + y * (a - a * a)) - (a + y * (a - a * a)) * (a + y * (a - a * a)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_mul, hzq]
    rw [he'.eq]; abel
  obtain ⟨e, he, w, hw⟩ := hI _ hzI
  have hzd : (a + y * (a - a * a)) - (a + y * (a - a * a)) * (a + y * (a - a * a))
      = (1 + y - a * y - y * a - y * (a - a * a) * y) * (a - a * a) := by
    noncomm_ring
  refine ⟨e, he, w * (1 + y - a * y - y * a - y * (a - a * a) * y) + y, ?_⟩
  have hsplit : e - a = (e - (a + y * (a - a * a))) + y * (a - a * a) := by abel
  rw [hsplit, hw, hzd]
  noncomm_ring

end ExchangeElem

end DartLean
