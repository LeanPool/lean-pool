/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.AraExchange
public import LeanPool.Dart.Proofs.Regular.CleanMatrix
public import LeanPool.Dart.Proofs.Radicals.MatrixJacobson
public import LeanPool.Dart.Proofs.Regular.Semiregular
public import LeanPool.Dart.Proofs.RingProperties.P14.Meta

/-! # Semiregularity passes to matrix rings

DART's `MP2` for `P50` (semiregular rings): if `R` is semiregular — idempotents lift modulo
`J(R)` and `R ⧸ J(R)` is von Neumann regular (W. K. Nicholson, *Semiregular modules and rings*,
Canad. J. Math. **28** (1976), 1105–1120) — then so is `Mₙ(R)`.

Semiregularity is Morita invariant, but Nicholson's proof of that runs through *semiregular
modules* (`R` semiregular ↔ every projective module is semiregular ⟹ `End(P)` is a semiregular
ring for projective `P`), which is a large module-theoretic development.  This file instead proves
matrix-stability directly, by the same **Peirce-corner induction** that
    `DartLean/Slop/Regular/CleanMatrix.lean`
uses for clean rings, with a gluing theorem of independent interest:

* `liftRad_of_corners` — if `e` is an idempotent of `S`, idempotents lift modulo the radical in
  **both** corners `eSe` and `(1-e)S(1-e)`, and `S ⧸ J(S)` is von Neumann regular, then
  idempotents lift modulo `J(S)`.  Hence `p50_of_corners`: `S` is semiregular.

## Why the two corners suffice

The half of semiregularity that does not glue by itself is the lifting of idempotents.  The
missing ingredient is supplied by the regular quotient `T = S ⧸ J(S)`, through the **exchange
refinement** already formalized elementwise in `DartLean/Slop/Regular/AraExchange.lean`:

* `exists_right_witnesses_of_isVonNeumannRegular` — in a von Neumann regular ring every element
  is right suitable in Nicholson's sense (`e² = e ∈ cT`, `1 - e ∈ (1-c)T`); this is the mirror of
  `ExchangeElem.isSuitableElem_of_regular`, and it is exactly the input that
  `AraExchange.exchange₂_of` needs (that file's `exchange₂` fed it strong π-regularity instead).
* `exists_conj_blockDiag` — consequently, in a regular ring `T`, *every* idempotent `u` is
  conjugate to a **block-diagonal** idempotent `a + b` with `a ∈ gBarTgBar` and `b ∈
  (1-gBar)T(1-gBar)`, for
  any prescribed idempotent `gBar`: the exchange refinement splits `T = Tu ⊕ T(q₁ + q₂)` with
  `qᵢ` in the two corners, the projection idempotent `p` of that decomposition satisfies
  `Tp = Tu` and `T(1-p) = T(q₁+q₂)`, and idempotents generating the same principal left ideal are
  conjugate by the square-zero trick `v = 1 + (b - a)` (`exists_conj_of_mul_eq`).

Given that, lifting an idempotent `ū ∈ T` is routine: conjugate it to `a + b`, lift `a` and `b`
separately inside the two corners (`J(eSe) = eJ(S)e`,
    `DartLean/Slop/Radicals/JacobsonIdempotent.lean`,
identifies `eSe ⧸ J(eSe)` with `ē T ē`), add the two lifts — they are orthogonal — and conjugate
back by a unit of `S` lifting the unit of `T` (units lift because `J(S)` is the radical,
`isUnit_of_mul_sub_one_mem_jacobson`).

For `S = Mₙ₊₁(R)` the two corners of the block idempotent `diag(1,0)` are `Mₙ(R)` and `R`
(`DartLean/Slop/Regular/CleanMatrix.lean`'s `cornerEquivLeft`/`cornerEquivRight`), and
`Mₙ₊₁(R) ⧸ J(Mₙ₊₁(R)) ≅ Mₙ₊₁(R ⧸ J(R))` is regular by `MP2_P14`
(`DartLean/Slop/Radicals/MatrixJacobson.lean`), so the induction closes.
-/

@[expose] public section

universe u

namespace DartLean



open AraExchange

section Regular

variable {T : Type u} [Ring T]

/-- **Nicholson's suitability criterion (4) on the right holds in a von Neumann regular ring**:
for every `c` there is an idempotent `e ∈ cT` with `1 - e ∈ (1-c)T`.

This is the mirror image of `ExchangeElem.isSuitableElem_of_regular` (which produces the *left*
witnesses `e ∈ Tc`, `1 - e ∈ T(1-c)`): with `d = c - c²` and `d z d = d`, the element
`e = c - d z c` is idempotent because
`e² - e = (d z d - d) * (1 + c z c)`, and `e = c * (1 - (1-c) z c)`,
`1 - e = (1 - c) * (1 + c z c)`. -/
theorem exists_right_witnesses_of_isVonNeumannRegular (hreg : IsVonNeumannRegular T) (c : T) :
    ∃ e r s : T, e * e = e ∧ e = c * r ∧ 1 - e = (1 - c) * s := by
  obtain ⟨z, hz⟩ := hreg (c - c * c)
  have hzero : (c - c * c) * z * (c - c * c) - (c - c * c) = 0 := sub_eq_zero.mpr hz.symm
  refine ⟨c - (c - c * c) * z * c, 1 - (1 - c) * z * c, 1 + c * z * c, ?_, by noncomm_ring,
    by noncomm_ring⟩
  have key : (c - (c - c * c) * z * c) * (c - (c - c * c) * z * c)
        - (c - (c - c * c) * z * c)
      = ((c - c * c) * z * (c - c * c) - (c - c * c)) * (1 + c * z * c) := by noncomm_ring
  exact sub_eq_zero.mp (by rw [key, hzero, zero_mul])

/-- **Idempotents generating the same principal left ideal are conjugate.**  If `a * b = a` and
`b * a = b` (i.e. `T a = T b`) then `d = b - a` squares to zero, so `v = 1 + d` is a unit, and
`v a v⁻¹ = b`. -/
theorem exists_conj_of_mul_eq {a b : T} (ha : a * a = a) (hb : b * b = b)
    (hab : a * b = a) (hba : b * a = b) :
    ∃ v v' : T, v * v' = 1 ∧ v' * v = 1 ∧ v * a * v' = b := by
  have hd : (b - a) * (b - a) = 0 := by
    have h : (b - a) * (b - a) = b * b - b * a - (a * b - a * a) := by noncomm_ring
    rw [h, ha, hb, hab, hba]; abel
  have had : a * (b - a) = 0 := by rw [mul_sub, hab, ha, sub_self]
  have hda : (b - a) * a = b - a := by rw [sub_mul, hba, ha]
  refine ⟨1 + (b - a), 1 - (b - a), ?_, ?_, ?_⟩
  · have h : (1 + (b - a)) * (1 - (b - a)) = 1 - (b - a) * (b - a) := by noncomm_ring
    rw [h, hd, sub_zero]
  · have h : (1 - (b - a)) * (1 + (b - a)) = 1 - (b - a) * (b - a) := by noncomm_ring
    rw [h, hd, sub_zero]
  · have h : (1 + (b - a)) * a * (1 - (b - a))
        = a - a * (b - a) + ((b - a) * a - (b - a) * a * (b - a)) := by noncomm_ring
    rw [h, had, hda, hd]; abel

/-- **Every idempotent of a von Neumann regular ring is conjugate to a block-diagonal one.**

Fix idempotents `g` and `u` of a regular ring `T`.  Then there are idempotents `a ∈ gTg` and
`b ∈ (1-g)T(1-g)`, orthogonal to each other, and a unit `v` of `T`, with `v (a + b) v⁻¹ = u`.

The exchange refinement `AraExchange.exchange₂_of` (Nicholson, *Lifting idempotents and exchange
rings*, Trans. AMS **229** (1977), Theorem 2.1) applied at `g := 1`, `m := u`, `t₁ := g`,
`t₂ := 1 - g` gives idempotents `q₁ ∈ gTg`, `q₂ ∈ (1-g)T(1-g)` with `T = Tu ⊕ T(q₁+q₂)`; the
projection idempotent `p` of that decomposition has `Tp = Tu` and `T(1-p) = T(q₁+q₂)`, so `u` is
conjugate to `p` and `1 - (q₁+q₂) = (g - q₁) + ((1-g) - q₂)` is conjugate to `p` as well. -/
theorem exists_conj_blockDiag (hreg : IsVonNeumannRegular T) {g u : T}
    (hg : g * g = g) (hu : u * u = u) :
    ∃ a b v v' : T, a * a = a ∧ b * b = b ∧ g * a = a ∧ a * g = a ∧
      (1 - g) * b = b ∧ b * (1 - g) = b ∧
      v * v' = 1 ∧ v' * v = 1 ∧ v * (a + b) * v' = u := by
  have hg' : (1 - g) * (1 - g) = 1 - g := by
    have h : (1 - g) * (1 - g) = 1 - g - g + g * g := by noncomm_ring
    rw [h, hg]; abel
  have hgg' : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hg, sub_self]
  have hg'g : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hg, sub_self]
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁₂, hq₂₁, hgq₁, hq₁g, hfq₂, hq₂f, hinf, hsup⟩ :=
    exchange₂_of (exists_right_witnesses_of_isVonNeumannRegular hreg) (g := 1) (m := u)
      (t₁ := g) (t₂ := 1 - g) (one_mul 1) hu (mul_one u) hg hg' hgg' hg'g (by abel)
  set q : T := q₁ + q₂ with hqdef
  have hq : q * q = q := add_idem_of_ortho hq₁ hq₂ hq₁₂ hq₂₁
  -- the projection idempotent of the decomposition `T = T u ⊕ T q`
  have hmem : (1 : T) ∈ (Ideal.span {u} : Ideal T) ⊔ Ideal.span {q} := by
    rw [hsup, Ideal.span_singleton_one]; trivial
  obtain ⟨p, hp, p', hp', hpp'⟩ := Submodule.mem_sup.mp hmem
  have hpu : p * u = p := (mem_span_idem hu).mp hp
  have hp'q : p' * q = p' := (mem_span_idem hq).mp hp'
  have hsplit : ∀ x : T, x * p + x * p' = x := by
    intro x; rw [← mul_add, hpp', mul_one]
  have hbot : ∀ x : T, x ∈ (Ideal.span {u} : Ideal T) → x ∈ (Ideal.span {q} : Ideal T) →
      x = 0 := by
    intro x h1 h2
    have : x ∈ (⊥ : Ideal T) := by rw [← hinf]; exact ⟨h1, h2⟩
    simpa using this
  have hkey : ∀ x : T, x * u = x → x * p = x := by
    intro x hx
    have hxp' : x * p' = x - x * p := by
      have := hsplit x; linear_combination (norm := noncomm_ring) this
    have h1 : x * p' ∈ (Ideal.span {u} : Ideal T) := by
      rw [hxp']
      exact Submodule.sub_mem _ ((mem_span_idem hu).mpr hx)
        ((mem_span_idem hu).mpr (by rw [mul_assoc, hpu]))
    have h2 : x * p' ∈ (Ideal.span {q} : Ideal T) :=
      (mem_span_idem hq).mpr (by rw [mul_assoc, hp'q])
    have h0 := hbot _ h1 h2
    have := hsplit x
    rw [h0, add_zero] at this
    exact this
  have hkey' : ∀ y : T, y * q = y → y * p' = y := by
    intro y hy
    have hyp : y * p = y - y * p' := by
      have := hsplit y; linear_combination (norm := noncomm_ring) this
    have h1 : y * p ∈ (Ideal.span {u} : Ideal T) :=
      (mem_span_idem hu).mpr (by rw [mul_assoc, hpu])
    have h2 : y * p ∈ (Ideal.span {q} : Ideal T) := by
      rw [hyp]
      exact Submodule.sub_mem _ ((mem_span_idem hq).mpr hy)
        ((mem_span_idem hq).mpr (by rw [mul_assoc, hp'q]))
    have h0 := hbot _ h1 h2
    have := hsplit y
    rw [h0, zero_add] at this
    exact this
  have hpp : p * p = p := hkey p hpu
  have hup : u * p = u := hkey u hu
  have hp'p' : p' * p' = p' := hkey' p' hp'q
  have hqp' : q * p' = q := hkey' q hq
  -- `u` is conjugate to `p`, and `1 - q` is conjugate to `p`
  obtain ⟨v, v', hvv', hv'v, hvp⟩ := exists_conj_of_mul_eq hpp hu hpu hup
  obtain ⟨w, w', hww', hw'w, hwp⟩ := exists_conj_of_mul_eq hp'p' hq hp'q hqp'
  have hp'eq : p' = 1 - p := by rw [← hpp']; abel
  have hwq : w * p * w' = 1 - q := by
    rw [hp'eq] at hwp
    have h : w * (1 - p) * w' = w * w' - w * p * w' := by noncomm_ring
    rw [h, hww'] at hwp
    rw [← hwp]; abel
  have hpback : w' * (1 - q) * w = p := by
    rw [← hwq]
    calc w' * (w * p * w') * w = (w' * w) * p * (w' * w) := by simp only [mul_assoc]
      _ = p := by rw [hw'w, one_mul, mul_one]
  refine ⟨g - q₁, (1 - g) - q₂, v * w', w * v', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (g - q₁) * (g - q₁) = g * g - g * q₁ - (q₁ * g - q₁ * q₁) := by noncomm_ring
    rw [h, hg, hgq₁, hq₁g, hq₁]; abel
  · have h : ((1 - g) - q₂) * ((1 - g) - q₂)
        = (1 - g) * (1 - g) - (1 - g) * q₂ - (q₂ * (1 - g) - q₂ * q₂) := by noncomm_ring
    rw [h, hg', hfq₂, hq₂f, hq₂]; abel
  · rw [mul_sub, hg, hgq₁]
  · rw [sub_mul, hg, hq₁g]
  · rw [mul_sub, hg', hfq₂]
  · rw [sub_mul, hg', hq₂f]
  · calc (v * w') * (w * v') = v * (w' * w) * v' := by simp only [mul_assoc]
      _ = 1 := by rw [hw'w, mul_one, hvv']
  · calc (w * v') * (v * w') = w * (v' * v) * w' := by simp only [mul_assoc]
      _ = 1 := by rw [hv'v, mul_one, hww']
  · have hsum : (g - q₁) + ((1 - g) - q₂) = 1 - q := by rw [hqdef]; abel
    calc (v * w') * ((g - q₁) + ((1 - g) - q₂)) * (w * v')
        = v * (w' * (1 - q) * w) * v' := by rw [hsum]; simp only [mul_assoc]
      _ = v * p * v' := by rw [hpback]
      _ = u := hvp

end Regular

section Gluing

variable {S : Type u} [Ring S]

/-- **Lifting an idempotent of `ē (S ⧸ J(S)) ē` into the corner `eSe`.**  If idempotents lift
modulo the radical in the corner `eSe`, then every idempotent `a` of `S ⧸ J(S)` fixed by `ē` on
both sides is the image of an idempotent of `S` lying in `eSe`.

The bridge is `J(eSe) = e J(S) e` (`mem_corner_jacobson_iff`,
`DartLean/Slop/Radicals/JacobsonIdempotent.lean`): the corner projection `e z e` of any preimage
    `z` of `a`
is idempotent modulo `J(eSe)` precisely because it is idempotent modulo `J(S)`. -/
theorem exists_idem_lift_corner {e : S} (he : IsIdempotentElem e)
    (h : P50.LiftRad he.Corner) {a : S ⧸ Ring.jacobson S} (ha : a * a = a)
    (hga : Ideal.Quotient.mk (Ring.jacobson S) e * a = a)
    (hag : a * Ideal.Quotient.mk (Ring.jacobson S) e = a) :
    ∃ E : S, E * E = E ∧ e * E = E ∧ E * e = E ∧
      Ideal.Quotient.mk (Ring.jacobson S) E = a := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective a
  set q₀ : he.Corner := Corner.proj he z with hq₀def
  have hq₀val : q₀.val = e * z * e := rfl
  have hmk₀ : Ideal.Quotient.mk (Ring.jacobson S) q₀.val = a := by
    rw [hq₀val, map_mul, map_mul, hz, hga, hag]
  have hidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson he.Corner) q₀) := by
    change Ideal.Quotient.mk (Ring.jacobson he.Corner) q₀ *
      Ideal.Quotient.mk (Ring.jacobson he.Corner) q₀ = _
    rw [← map_mul, Ideal.Quotient.eq, mem_corner_jacobson_iff he]
    have hval : (q₀ * q₀ - q₀).val = q₀.val * q₀.val - q₀.val := rfl
    rw [hval, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hmk₀, ha, sub_self]
  obtain ⟨q, hq, hqmk⟩ := h q₀ hidem
  have hqsub : (q - q₀).val ∈ Ring.jacobson S := by
    rw [← mem_corner_jacobson_iff he]
    exact Ideal.Quotient.eq.mp hqmk
  refine ⟨q.val, congrArg Subtype.val hq, Corner.mul_val he q, Corner.val_mul he q, ?_⟩
  have hval : (q - q₀).val = q.val - q₀.val := rfl
  rw [hval, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk₀, sub_eq_zero] at hqsub
  exact hqsub

/-- **Idempotents lift modulo `J(S)` as soon as they lift in two complementary corners and
`S ⧸ J(S)` is von Neumann regular.**

Conjugate the idempotent `ū` of `T = S ⧸ J(S)` into block-diagonal form `a + b` relative to `ē`
(`exists_conj_blockDiag`, using regularity of `T`), lift `a` and `b` separately inside `eSe` and
`(1-e)S(1-e)` (`exists_idem_lift_corner`), add the two lifts — they are orthogonal, living in
complementary Peirce corners — and conjugate back by a unit of `S` lifting the conjugating unit of
`T` (units lift because the kernel `J(S)` is the radical:
`isUnit_of_mul_sub_one_mem_jacobson`). -/
theorem liftRad_of_corners {e : S} (he : IsIdempotentElem e)
    (hreg : IsVonNeumannRegular (S ⧸ Ring.jacobson S))
    (h1 : P50.LiftRad he.Corner) (h2 : P50.LiftRad he.one_sub.Corner) :
    P50.LiftRad S := by
  intro x hx
  obtain ⟨a, b, v, v', ha, hb, hga, hag, hfb, hbf, hvv', hv'v, hconj⟩ :=
    exists_conj_blockDiag hreg (g := Ideal.Quotient.mk (Ring.jacobson S) e)
      (u := Ideal.Quotient.mk (Ring.jacobson S) x) (he.map (Ideal.Quotient.mk (Ring.jacobson S))) hx
  obtain ⟨E₁, hE₁, heE₁, hE₁e, hmkE₁⟩ := exists_idem_lift_corner he h1 ha hga hag
  obtain ⟨E₂, hE₂, hfE₂, hE₂f, hmkE₂⟩ := exists_idem_lift_corner he.one_sub h2 hb
    (by rw [map_sub, map_one]; exact hfb) (by rw [map_sub, map_one]; exact hbf)
  have h12 : E₁ * E₂ = 0 := by
    calc E₁ * E₂ = (E₁ * e) * ((1 - e) * E₂) := by rw [hE₁e, hfE₂]
      _ = E₁ * (e * (1 - e)) * E₂ := by simp only [mul_assoc]
      _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul]
  have h21 : E₂ * E₁ = 0 := by
    calc E₂ * E₁ = (E₂ * (1 - e)) * (e * E₁) := by rw [hE₂f, heE₁]
      _ = E₂ * ((1 - e) * e) * E₁ := by simp only [mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul]
  have hE : (E₁ + E₂) * (E₁ + E₂) = E₁ + E₂ := add_idem_of_ortho hE₁ hE₂ h12 h21
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨w₀, hw₀⟩ := Ideal.Quotient.mk_surjective v'
  have hunit : IsUnit w := by
    refine isUnit_of_mul_sub_one_mem_jacobson (v := w₀) ?_ ?_
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hw, hw₀, hvv', sub_self]
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hw, hw₀, hv'v, sub_self]
  obtain ⟨U, hU⟩ := hunit
  have hwW : w * ((U⁻¹ : Sˣ) : S) = 1 := by rw [← hU]; exact U.mul_inv
  have hWw : ((U⁻¹ : Sˣ) : S) * w = 1 := by rw [← hU]; exact U.inv_mul
  have hmkW : Ideal.Quotient.mk (Ring.jacobson S) ((U⁻¹ : Sˣ) : S) = v' := by
    have h1' : Ideal.Quotient.mk (Ring.jacobson S) ((U⁻¹ : Sˣ) : S) * v = 1 := by
      rw [← hw, ← map_mul, hWw, map_one]
    calc Ideal.Quotient.mk (Ring.jacobson S) ((U⁻¹ : Sˣ) : S)
        = Ideal.Quotient.mk (Ring.jacobson S) ((U⁻¹ : Sˣ) : S) * (v * v') := by
          rw [hvv', mul_one]
      _ = (Ideal.Quotient.mk (Ring.jacobson S) ((U⁻¹ : Sˣ) : S) * v) * v' := by
          rw [mul_assoc]
      _ = v' := by rw [h1', one_mul]
  refine ⟨w * (E₁ + E₂) * ((U⁻¹ : Sˣ) : S), ?_, ?_⟩
  · change _ * _ = _
    calc (w * (E₁ + E₂) * ((U⁻¹ : Sˣ) : S)) * (w * (E₁ + E₂) * ((U⁻¹ : Sˣ) : S))
        = w * (E₁ + E₂) * (((U⁻¹ : Sˣ) : S) * w) * (E₁ + E₂) * ((U⁻¹ : Sˣ) : S) := by
          simp only [mul_assoc]
      _ = w * ((E₁ + E₂) * (E₁ + E₂)) * ((U⁻¹ : Sˣ) : S) := by
          rw [hWw, mul_one]; simp only [mul_assoc]
      _ = w * (E₁ + E₂) * ((U⁻¹ : Sˣ) : S) := by rw [hE]
  · rw [map_mul, map_mul, hw, hmkW, map_add, hmkE₁, hmkE₂]
    exact hconj

/-- **Semiregularity glues across a pair of complementary Peirce corners**, given regularity of
the radical quotient: if `eSe` and `(1-e)S(1-e)` are semiregular and `S ⧸ J(S)` is von Neumann
regular, then `S` is semiregular (DART's `PROP_000050`).

The regularity hypothesis on `S ⧸ J(S)` cannot be dropped: it is *not* implied by regularity of
the two corner quotients (the formal triangular matrix ring `[[K, V], [0, K]]` over a field has
regular corners but a non-regular — though still semiregular — total ring). For matrix rings it
comes free from `MP2_P14`. -/
theorem p50_of_corners {e : S} (he : IsIdempotentElem e)
    (hreg : IsVonNeumannRegular (S ⧸ Ring.jacobson S))
    (h1 : P50 he.Corner) (h2 : P50 he.one_sub.Corner) : P50 S :=
  ⟨liftRad_of_corners he hreg h1.1 h2.1, hreg⟩

end Gluing

section Matrices

variable {R : Type u} [Ring R]

/-- Matrix rings over a von Neumann regular ring are regular, for an arbitrary nonempty finite
index type — `MP2_P14` reindexed along `Fintype.equivFin`. -/
theorem isVonNeumannRegular_matrix {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : IsVonNeumannRegular R) : IsVonNeumannRegular (Matrix ι ι R) := by
  classical
  have hfin : IsVonNeumannRegular (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R) :=
    MP2_P14 (Fintype.card ι) Fintype.card_pos h
  exact P14.well_defined (Matrix.reindexRingEquiv (R := R) (Fintype.equivFin ι).symm) hfin

/-- **`Mₙ(R) ⧸ J(Mₙ(R))` is von Neumann regular whenever `R ⧸ J(R)` is**, via
`Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))` (`matrixQuotJacobsonEquiv`). -/
theorem isVonNeumannRegular_quot_matrix {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : IsVonNeumannRegular (R ⧸ Ring.jacobson R)) :
    IsVonNeumannRegular (Matrix ι ι R ⧸ Ring.jacobson (Matrix ι ι R)) :=
  P14.well_defined (matrixQuotJacobsonEquiv (R := R) (n := ι)).symm
    (isVonNeumannRegular_matrix h)

/-- **Semiregularity passes to matrix rings** (DART's `MP2` for `PROP_000050`).

Induction on `n`, exactly as in `IsClean.matrix`: inside
`Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R` the block-diagonal idempotent `diag(1,0)` has corners
`Mₙ(R)` (semiregular by induction) and `R`, and the radical quotient is regular by
`isVonNeumannRegular_quot_matrix`, so `p50_of_corners` applies. -/
theorem P50.matrix (hR : P50 R) : ∀ n : ℕ, 0 < n → P50 (Matrix (Fin n) (Fin n) R) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      exact P50.well_defined matrixFin1Equiv.symm hR
    · have hleft : P50 (E0_idem (l := Fin n) (m := Fin 1) (R := R)).Corner :=
        P50.well_defined cornerEquivLeft (ih hnpos)
      have hright : P50 (E0_idem (l := Fin n) (m := Fin 1) (R := R)).one_sub.Corner :=
        P50.well_defined (matrixFin1Equiv.symm.trans cornerEquivRight) hR
      have hsum : P50 (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R) :=
        p50_of_corners (E0_idem (l := Fin n) (m := Fin 1) (R := R))
          (isVonNeumannRegular_quot_matrix hR.2) hleft hright
      exact P50.well_defined (Matrix.reindexAlgEquiv ℕ R finSumFinEquiv).toRingEquiv hsum

end Matrices

end DartLean
