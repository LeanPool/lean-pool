/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.RealAlgebra.RealClosed
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Signs at a cut

* `Polynomial.pos_eval₂_iff_of_cut`: over a real closed field `F`, the sign of a polynomial at a
  point `t` of an ordered field extension depends only on the cut of `t` over `F`, when `t` is not
  in `F`: the polynomial factors into its leading coefficient, linear factors `X - r` with `r ∈ F`,
  whose signs at `t` are given by the cut, and irreducible quadratics, positive everywhere
  (irreducible factors have degree at most two, `Polynomial.natDegree_le_two_of_irreducible`; the
  discriminant of an irreducible quadratic is minus a nonzero square in `F`).
* `IsRealClosed.exists_strictMono_adjoin_of_cut`: let `S` be a real closed subfield of an ordered
  field `M` and `t ∈ M` transcendental over `S`. A ring hom `j : S →+* U` into an ordered field and
  a point `t'` of `U`, not in the range of `j`, in the same cut over `S` as `t`, give a strictly
  monotone ring hom on `S⟮t⟯` extending `j`: `S⟮t⟯` is the field of rational functions evaluated
  at `t` (`RatFunc.algEquivOfTranscendental`), evaluation at `t'` is defined on it as no nonzero
  polynomial vanishes at `t'`, and a rational function is positive at `t` iff it is positive at
  `t'`.
-/

@[expose] public section

namespace Polynomial

section Helpers

variable {F K K₁ K₂ : Type*} [Field F] [Field K] [Field K₁] [Field K₂]

/-- Two elements of ordered fields with the same positivity and negativity have the same sign. -/
private theorem sign_eq_sign_of_iff [LinearOrder K₁] [LinearOrder K₂] {a : K₁} {b : K₂}
    (hpos : 0 < a ↔ 0 < b) (hneg : a < 0 ↔ b < 0) : SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [sign_neg hb, sign_neg (hneg.2 hb)]
  · have : a = 0 := le_antisymm (not_lt.1 (by simpa using hpos)) (not_lt.1 (by simpa using hneg))
    simp [this]
  · rw [sign_pos hb, sign_pos (hpos.2 hb)]

/-- If `0 < a * b` then `b` has the sign of `a`. -/
private theorem sign_eq_of_mul_pos [LinearOrder K] [IsStrictOrderedRing K] {a b : K}
    (h : 0 < a * b) : SignType.sign b = SignType.sign a :=
  sign_eq_sign_of_iff (pos_iff_pos_of_mul_pos h).symm (neg_iff_neg_of_mul_pos h).symm

/-- A polynomial of degree one, evaluated: `q(t) = a (t - r)`. -/
private theorem eval₂_eq_of_natDegree_eq_one (i : F →+* K) {q : F[X]} (hq : q.natDegree = 1)
    (t : K) : q.eval₂ i t = i (q.coeff 1) * (t - i (-q.coeff 0 / q.coeff 1)) := by
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have ha : q.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hq0
    rwa [leadingCoeff, hq] at this
  have ha' : i (q.coeff 1) ≠ 0 := (_root_.map_ne_zero i).2 ha
  rw [eval₂_eq_sum_range' i (n := 2) (by omega) t]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_div₀, map_neg]
  field_simp
  ring

/-- The sign of `t - r` is given by the cut of `t`. -/
private theorem sign_sub_eq [LinearOrder K₁] [IsStrictOrderedRing K₁] [LinearOrder K₂]
    [IsStrictOrderedRing K₂] {i₁ : F →+* K₁} {i₂ : F →+* K₂} {t₁ : K₁} {t₂ : K₂}
    (hcut : ∀ a : F, i₁ a < t₁ ↔ i₂ a < t₂) (h₁ : ∀ a : F, i₁ a ≠ t₁) (h₂ : ∀ a : F, i₂ a ≠ t₂)
    (r : F) : SignType.sign (t₁ - i₁ r) = SignType.sign (t₂ - i₂ r) := by
  refine sign_eq_sign_of_iff ?_ ?_
  · rw [sub_pos, sub_pos, hcut]
  · rw [sub_neg, sub_neg, ← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq, hcut r]
    simp [h₁ r, h₂ r]

variable [IsRealClosed F] [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder K₁]
  [IsStrictOrderedRing K₁] [LinearOrder K₂] [IsStrictOrderedRing K₂]

/-- Over a real closed field, `c` maps to a positive element of an ordered field iff it is a
nonzero square. -/
private theorem pos_map_iff (i : F →+* K) (c : F) : 0 < i c ↔ IsSquare c ∧ c ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, fun hc => by simp [hc] at h⟩
    by_contra hsq
    obtain ⟨d, hd⟩ := IsRealClosed.isSquare_neg_of_not_isSquare hsq
    have : i (-c) = i d * i d := by rw [hd, map_mul]
    rw [map_neg] at this
    nlinarith [mul_self_nonneg (i d)]
  · rintro ⟨⟨d, rfl⟩, hc⟩
    rw [map_mul]
    exact mul_self_pos.2 ((_root_.map_ne_zero i).2 (by rintro rfl; simp at hc))

/-- The sign of the image of a constant does not depend on the ordered field. -/
private theorem sign_map_eq (i₁ : F →+* K₁) (i₂ : F →+* K₂) (c : F) :
    SignType.sign (i₁ c) = SignType.sign (i₂ c) := by
  refine sign_eq_sign_of_iff ?_ ?_
  · rw [pos_map_iff, pos_map_iff]
  · rw [← neg_pos, ← map_neg, pos_map_iff, ← neg_pos, ← map_neg, pos_map_iff]

/-- An irreducible quadratic over a real closed field has the sign of its leading coefficient at
every point of every ordered field. -/
private theorem pos_mul_eval₂_of_natDegree_eq_two (i : F →+* K) {q : F[X]} (hq : Irreducible q)
    (h2 : q.natDegree = 2) (t : K) : 0 < i (q.coeff 2) * q.eval₂ i t := by
  have := i.charZero
  have hroot : ∀ x : F, q.coeff 2 * (x * x) + q.coeff 1 * x + q.coeff 0 ≠ 0 := by
    intro x hx
    have hx' : q.IsRoot x := by
      rw [IsRoot, eval_eq_sum_range' (n := 3) (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      linear_combination hx
    have := natDegree_eq_of_degree_eq_some (n := 1) (degree_eq_one_of_irreducible_of_root hq hx')
    omega
  have hc2 : q.coeff 2 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hq.ne_zero
    rwa [leadingCoeff, h2] at this
  have hnsq : ¬IsSquare (discrim (q.coeff 2) (q.coeff 1) (q.coeff 0)) := fun hsq => by
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hc2 hsq
    exact hroot x hx
  obtain ⟨s, hs⟩ := IsRealClosed.isSquare_neg_of_not_isSquare hnsq
  have hs0 : i s ≠ 0 := by
    refine (_root_.map_ne_zero i).2 fun h => hnsq ⟨0, ?_⟩
    rw [h, mul_zero, neg_eq_zero] at hs
    rw [hs, mul_zero]
  have hd : i (q.coeff 1) ^ 2 - 4 * i (q.coeff 2) * i (q.coeff 0) = -(i s * i s) := by
    have := congrArg i hs
    simp only [discrim, map_neg, map_sub, map_mul, map_pow, map_ofNat] at this
    linear_combination -this
  rw [eval₂_eq_sum_range' i (n := 3) (by omega) t]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  nlinarith [sq_nonneg (2 * i (q.coeff 2) * t + i (q.coeff 1)), mul_self_pos.2 hs0]

/-- The sign of an irreducible polynomial at a point is given by the cut of the point. -/
private theorem sign_eval₂_of_irreducible {i₁ : F →+* K₁} {i₂ : F →+* K₂} {t₁ : K₁} {t₂ : K₂}
    (hcut : ∀ a : F, i₁ a < t₁ ↔ i₂ a < t₂) (h₁ : ∀ a : F, i₁ a ≠ t₁) (h₂ : ∀ a : F, i₂ a ≠ t₂)
    {q : F[X]} (hq : Irreducible q) :
    SignType.sign (q.eval₂ i₁ t₁) = SignType.sign (q.eval₂ i₂ t₂) := by
  have h1 : 0 < q.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hq)
  have h2 := q.natDegree_le_two_of_irreducible hq
  obtain h | h : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  · rw [eval₂_eq_of_natDegree_eq_one i₁ h, eval₂_eq_of_natDegree_eq_one i₂ h, sign_mul, sign_mul,
      sign_map_eq i₁ i₂, sign_sub_eq hcut h₁ h₂]
  · rw [sign_eq_of_mul_pos (pos_mul_eval₂_of_natDegree_eq_two i₁ hq h t₁),
      sign_eq_of_mul_pos (pos_mul_eval₂_of_natDegree_eq_two i₂ hq h t₂), sign_map_eq i₁ i₂]

end Helpers

/-- Over a real closed field, the sign of a polynomial at a point of an ordered field extension,
not in the field, depends only on the cut of the point. -/
theorem pos_eval₂_iff_of_cut {F K₁ K₂ : Type*} [Field F] [IsRealClosed F] [Field K₁]
    [LinearOrder K₁] [IsStrictOrderedRing K₁] [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂]
    (i₁ : F →+* K₁) (i₂ : F →+* K₂) {t₁ : K₁} {t₂ : K₂} (hcut : ∀ a : F, i₁ a < t₁ ↔ i₂ a < t₂)
    (h₁ : ∀ a : F, i₁ a ≠ t₁) (h₂ : ∀ a : F, i₂ a ≠ t₂) (p : F[X]) :
    0 < p.eval₂ i₁ t₁ ↔ 0 < p.eval₂ i₂ t₂ := by
  suffices h : SignType.sign (p.eval₂ i₁ t₁) = SignType.sign (p.eval₂ i₂ t₂) by
    rw [← sign_eq_one_iff, h, sign_eq_one_iff]
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
    simpa only [eval₂_C] using sign_map_eq i₁ i₂ c
  | mul a q _ hq ih =>
    rw [eval₂_mul, eval₂_mul, sign_mul, sign_mul, ih, sign_eval₂_of_irreducible hcut h₁ h₂ hq]

end Polynomial

namespace IsRealClosed

open Polynomial

/-- A point in the same cut as a transcendental `t` gives a strictly monotone ring hom on `S⟮t⟯`
extending a ring hom on the real closed subfield `S`. -/
theorem exists_strictMono_adjoin_of_cut {M U : Type*} [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [Field U] [LinearOrder U] [IsStrictOrderedRing U] (S : Subfield M)
    [IsRealClosed S] {t : M} (ht : Transcendental S t) (j : S →+* U) {t' : U}
    (hcut : ∀ a : S, (a : M) < t ↔ j a < t') (hne : ∀ a : S, j a ≠ t') :
    ∃ φ : (IntermediateField.adjoin S {t}).toSubfield →+* U,
      StrictMono φ ∧ ∀ c : S, φ ⟨c, (IntermediateField.adjoin S {t}).algebraMap_mem c⟩ = j c := by
  have h₁ : ∀ a : S, algebraMap S M a ≠ t := fun a ha => ht (ha ▸ isAlgebraic_algebraMap a)
  have hsign : ∀ p : S[X], 0 < aeval t p ↔ 0 < p.eval₂ j t' := fun p => by
    rw [aeval_def]
    exact pos_eval₂_iff_of_cut (algebraMap S M) j hcut h₁ hne p
  have hsign' : ∀ p : S[X], aeval t p < 0 ↔ p.eval₂ j t' < 0 := fun p => by
    simpa using hsign (-p)
  have hne0 : ∀ p : S[X], p ≠ 0 → p.eval₂ j t' ≠ 0 := fun p hp h0 => by
    rcases lt_trichotomy (aeval t p) 0 with h | h | h
    · exact ((hsign' p).1 h).ne h0
    · exact hp (transcendental_iff.1 ht p h)
    · exact ((hsign p).1 h).ne' h0
  have hψ : nonZeroDivisors S[X] ≤ (nonZeroDivisors U).comap (eval₂RingHom j t') := fun p hp =>
    Submonoid.mem_comap.2 (mem_nonZeroDivisors_of_ne_zero (hne0 p (nonZeroDivisors.ne_zero hp)))
  let ψ := RatFunc.liftRingHom (eval₂RingHom j t') hψ
  let e := RatFunc.algEquivOfTranscendental t ht
  have hrat : ∀ r : RatFunc S, 0 < (e r : M) ↔ 0 < ψ r := fun r => by
    rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.liftRingHom_apply, coe_eval₂RingHom,
      div_pos_iff, div_pos_iff, hsign, hsign, hsign', hsign']
  have hpos : ∀ z : IntermediateField.adjoin S {t}, 0 < (z : M) ↔ 0 < ψ (e.symm z) := fun z => by
    rw [← hrat, AlgEquiv.apply_symm_apply]
  refine ⟨ψ.comp e.symm.toRingEquiv.toRingHom, fun x y hxy => ?_, fun c => ?_⟩
  · rw [← sub_pos, ← map_sub]
    exact (hpos (y - x)).1 (sub_pos.2 hxy)
  · have hc : e.symm (algebraMap S (IntermediateField.adjoin S {t}) c) = RatFunc.C c := by
      rw [AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
    change ψ (e.symm (algebraMap S (IntermediateField.adjoin S {t}) c)) = j c
    rw [hc, RatFunc.liftRingHom_C, coe_eval₂RingHom, eval₂_C]

end IsRealClosed
