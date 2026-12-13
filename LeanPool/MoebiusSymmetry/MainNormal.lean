/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.MainChecks
public import LeanPool.MoebiusSymmetry.CountStatements
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Normal forms of Möbius and anti-Möbius maps

Helper lemmas for `MainTheorem.lean`.

* `exists_diagonal`: a Möbius map of finite order is conjugate to `z ↦ a z`.
* `pullback_congr`, `antiPullback_congr`: matrices of the same map give proportional pullbacks.
* `mobius_ne_antiMobius`: a Möbius map is never anti-Möbius.
* `isNormalForm_of_conj`: a map that conjugates `z ↦ b z` to `z ↦ c z`, `c ≠ 1`, is in normal form.
-/

@[expose] public section

namespace MoebiusSymmetry.Main

open MvPolynomial OnePoint
open CurveSymmetry (rotate dilationMatrix inversionMatrix)

theorem det_ne_zero' (g : GL (Fin 2) ℂ) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  have := g.det_ne_zero
  rwa [Matrix.det_fin_two] at this

theorem mobius_infty_eq {g : GL (Fin 2) ℂ} (h : mobius g ∞ = ∞) : g 1 0 = 0 := by
  by_contra hc
  rw [mobius_infty, ite_eq_right hc] at h
  exact OnePoint.coe_ne_infty _ h

theorem mobius_infty_eq_zero {g : GL (Fin 2) ℂ} (h : mobius g ∞ = ((0 : ℂ) : OnePoint ℂ)) :
    g 0 0 = 0 ∧ g 1 0 ≠ 0 := by
  by_cases hc : g 1 0 = 0
  · rw [mobius_infty, ite_eq_left hc] at h
    exact absurd h (OnePoint.infty_ne_coe _)
  · rw [mobius_infty, ite_eq_right hc, OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left hc] at h
    exact ⟨h, hc⟩

theorem mobius_zero_eq_zero {g : GL (Fin 2) ℂ}
    (h : mobius g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) : g 0 1 = 0 := by
  rw [mobius_coe] at h
  simp only [mul_zero, zero_add] at h
  split_ifs at h with hc
  · exact absurd h (OnePoint.infty_ne_coe _)
  · rwa [OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left hc] at h

theorem mobius_zero_eq_infty {g : GL (Fin 2) ℂ}
    (h : mobius g ((0 : ℂ) : OnePoint ℂ) = ∞) : g 1 1 = 0 := by
  rw [mobius_coe] at h
  simp only [mul_zero, zero_add] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd h (OnePoint.coe_ne_infty _)

theorem rotMap_coe (a : ℂˣ) (z : ℂ) :
    rotMap a (z : OnePoint ℂ) = ((a * z : ℂ) : OnePoint ℂ) := by
  change mobius (dilationMatrix a a.ne_zero) z = _
  rw [mobius_coe]
  change (if (0 : ℂ) * z + 1 = 0 then ∞
      else ((((a : ℂ) * z + 0) / (0 * z + 1) : ℂ) : OnePoint ℂ)) = _
  simp

theorem rotMap_infty (a : ℂˣ) : rotMap a ∞ = ∞ := by
  change mobius (dilationMatrix a a.ne_zero) ∞ = _
  rw [mobius_infty]; exact ite_eq_left rfl

theorem invMap_coe (a : ℂˣ) (z : ℂ) :
    invMap a (z : OnePoint ℂ) = if z = 0 then ∞ else ((a / z : ℂ) : OnePoint ℂ) := by
  change mobius (inversionMatrix a a.ne_zero) z = _
  rw [mobius_coe]
  change (if (1 : ℂ) * z + 0 = 0 then ∞
      else ((((0 : ℂ) * z + a) / (1 * z + 0) : ℂ) : OnePoint ℂ)) = _
  simp

theorem invMap_infty (a : ℂˣ) : invMap a ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  change mobius (inversionMatrix a a.ne_zero) ∞ = _
  rw [mobius_infty]
  change (if (1 : ℂ) = 0 then ∞ else (((0 : ℂ) / 1 : ℂ) : OnePoint ℂ)) = _
  simp

/-- A Möbius map fixing `0` and `∞` is `z ↦ a z`. -/
theorem eq_rotMap {g : GL (Fin 2) ℂ}
    (h0 : mobius g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) (hi : mobius g ∞ = ∞) :
    ∃ a : ℂˣ, (a : ℂ) = g 0 0 / g 1 1 ∧ mobius g = rotMap a := by
  have e01 := mobius_zero_eq_zero h0
  have e10 := mobius_infty_eq hi
  have hd := det_ne_zero' g
  rw [e01, zero_mul, sub_zero] at hd
  obtain ⟨h00, h11⟩ := mul_ne_zero_iff.mp hd
  refine ⟨Units.mk0 _ (div_ne_zero h00 h11), rfl, ?_⟩
  ext p
  cases p using OnePoint.rec with
  | infty => rw [hi, rotMap_infty]
  | coe z =>
    rw [rotMap_coe, mobius_coe, e01, e10, zero_mul, zero_add, add_zero, ite_eq_right h11,
      Units.val_mk0, mul_div_right_comm]

/-- A Möbius map exchanging `0` and `∞` is `z ↦ a / z`. -/
theorem eq_invMap {g : GL (Fin 2) ℂ} (h0 : mobius g ((0 : ℂ) : OnePoint ℂ) = ∞)
    (hi : mobius g ∞ = ((0 : ℂ) : OnePoint ℂ)) : ∃ a : ℂˣ, mobius g = invMap a := by
  have e11 := mobius_zero_eq_infty h0
  obtain ⟨e00, h10⟩ := mobius_infty_eq_zero hi
  have hd := det_ne_zero' g
  rw [e00, zero_mul, zero_sub, neg_ne_zero] at hd
  have h01 := (mul_ne_zero_iff.mp hd).1
  refine ⟨Units.mk0 _ (div_ne_zero h01 h10), ?_⟩
  ext p
  cases p using OnePoint.rec with
  | infty => rw [hi, invMap_infty]
  | coe z =>
    rw [invMap_coe, mobius_coe, e00, e11, zero_mul, zero_add, add_zero, Units.val_mk0, div_div]
    simp only [mul_eq_zero, h10, false_or]

/-! ## Diagonalization -/

theorem exists_fixed (g : GL (Fin 2) ℂ) : ∃ p, mobius g p = p := by
  by_cases hc : g 1 0 = 0
  · exact ⟨∞, by rw [mobius_infty, ite_eq_left hc]⟩
  · obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := g 1 0) (b := g 1 1 - g 0 0) (c := -g 0 1) hc
      (IsAlgClosed.isSquare _)
    have hne : g 1 0 * x + g 1 1 ≠ 0 := by
      intro h
      refine det_ne_zero' g ?_
      linear_combination g 0 0 * h + g 1 0 * hx - g 1 0 * x * h
    refine ⟨(x : OnePoint ℂ), ?_⟩
    rw [mobius_coe, ite_eq_right hne, OnePoint.coe_eq_coe, div_eq_iff hne]
    linear_combination -hx

theorem exists_map_infty (p : OnePoint ℂ) : ∃ k : GL (Fin 2) ℂ, mobius k ∞ = p := by
  cases p using OnePoint.rec with
  | infty => exact ⟨1, by rw [mobius_one]; rfl⟩
  | coe z =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![z, -1; 1, 0] (by simp [Matrix.det_fin_two]),
      ?_⟩
    rw [mobius_infty]
    change (if (1 : ℂ) = 0 then ∞ else ((z / 1 : ℂ) : OnePoint ℂ)) = _
    simp

theorem mobius_inv (g : GL (Fin 2) ℂ) : mobius g⁻¹ = (mobius g)⁻¹ := map_inv _ g

/-- A Möbius map of finite order fixing `∞` is conjugate to `z ↦ a z` by a translation. -/
theorem exists_diagonal_of_infty {g : GL (Fin 2) ℂ} (hi : mobius g ∞ = ∞)
    (hf : IsOfFinOrder (mobius g)) :
    ∃ (k : GL (Fin 2) ℂ) (a : ℂˣ), mobius k⁻¹ * mobius g * mobius k = rotMap a := by
  have e10 := mobius_infty_eq hi
  have hd := det_ne_zero' g
  rw [e10, mul_zero, sub_zero] at hd
  obtain ⟨-, h11⟩ := mul_ne_zero_iff.mp hd
  have hz : ∀ z : ℂ, mobius g (z : OnePoint ℂ) = ((g 0 0 * z + g 0 1) / g 1 1 : ℂ) := by
    intro z
    rw [mobius_coe, e10, zero_mul, zero_add, ite_eq_right h11]
  -- a finite fixed point
  obtain ⟨w, hw⟩ : ∃ w : ℂ, mobius g (w : OnePoint ℂ) = w := by
    by_cases h : g 0 0 = g 1 1
    · have hpow : ∀ m : ℕ, (mobius g ^ m) ((0 : ℂ) : OnePoint ℂ) =
          ((m * (g 0 1 / g 1 1) : ℂ) : OnePoint ℂ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hz, h]
          congr 1
          push_cast
          field_simp
      obtain ⟨m, hm, h1⟩ := hf.exists_pow_eq_one
      have h2 := hpow m
      rw [h1, Equiv.Perm.one_apply, OnePoint.coe_eq_coe, eq_comm, mul_eq_zero,
        or_iff_right (Nat.cast_ne_zero.mpr hm.ne')] at h2
      exact ⟨0, by rw [hz, mul_zero, zero_add, h2]⟩
    · have h' : g 1 1 - g 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      refine ⟨g 0 1 / (g 1 1 - g 0 0), ?_⟩
      rw [hz, OnePoint.coe_eq_coe]
      field_simp
      ring
  -- translate it to `0`
  let k : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, w; 0, 1] (by simp [Matrix.det_fin_two])
  have k0 : mobius k ((0 : ℂ) : OnePoint ℂ) = w := by
    rw [mobius_coe]
    change (if (0 : ℂ) * 0 + 1 = 0 then ∞
      else ((((1 : ℂ) * 0 + w) / (0 * 0 + 1) : ℂ) : OnePoint ℂ)) = _
    simp
  have ki : mobius k ∞ = ∞ := by rw [mobius_infty]; exact ite_eq_left rfl
  obtain ⟨a, -, ha⟩ := eq_rotMap (g := k⁻¹ * g * k)
    (by rw [mobius_mul, mobius_mul, mobius_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, k0, hw,
      Equiv.Perm.inv_eq_iff_eq, k0])
    (by rw [mobius_mul, mobius_mul, mobius_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ki, hi,
      Equiv.Perm.inv_eq_iff_eq, ki])
  exact ⟨k, a, by rw [← ha, mobius_mul, mobius_mul]⟩

/-- A Möbius map of finite order is conjugate to `z ↦ a z`. -/
theorem exists_diagonal {g : GL (Fin 2) ℂ} (hf : IsOfFinOrder (mobius g)) :
    ∃ (k : GL (Fin 2) ℂ) (a : ℂˣ), mobius k⁻¹ * mobius g * mobius k = rotMap a := by
  obtain ⟨p, hp⟩ := exists_fixed g
  obtain ⟨k, hk⟩ := exists_map_infty p
  have hi : mobius (k⁻¹ * g * k) ∞ = ∞ := by
    rw [mobius_mul, mobius_mul, mobius_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk, hp,
      Equiv.Perm.inv_eq_iff_eq, hk]
  have hf' : IsOfFinOrder (mobius (k⁻¹ * g * k)) := by
    obtain ⟨m, hm, h1⟩ := hf.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    have := conj_pow (i := m) (a := (mobius k)⁻¹) (b := mobius g)
    rw [inv_inv, h1, mul_one, inv_mul_cancel] at this
    rw [mobius_mul, mobius_mul, mobius_inv, this]
  obtain ⟨l, a, h⟩ := exists_diagonal_of_infty hi hf'
  refine ⟨k * l, a, ?_⟩
  rw [← h]
  simp only [mobius_mul, mobius_inv, mul_inv_rev, mul_assoc]

/-! ## Matrices of the same map -/

theorem scalar_of_mobius_eq_one {m : GL (Fin 2) ℂ} (h : mobius m = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ m 0 0 = c ∧ m 1 1 = c ∧ m 0 1 = 0 ∧ m 1 0 = 0 := by
  have h0 : mobius m ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by rw [h]; rfl
  have hi : mobius m ∞ = ∞ := by rw [h]; rfl
  obtain ⟨a, ha, hm⟩ := eq_rotMap h0 hi
  have h1 := rotMap_coe a 1
  rw [← hm, h, Equiv.Perm.one_apply, OnePoint.coe_eq_coe, mul_one, ha] at h1
  have h11 : m 1 1 ≠ 0 := by
    intro h11; rw [h11, div_zero] at h1; exact one_ne_zero h1
  exact ⟨m 1 1, h11, ((div_eq_one_iff_eq h11).mp h1.symm), rfl, mobius_zero_eq_zero h0,
    mobius_infty_eq hi⟩

theorem pullback_of_mobius_eq_one {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {m : GL (Fin 2) ℂ} (h : mobius m = 1) : ∃ μ : ℂ, μ ≠ 0 ∧ pullback n m P = C μ * P := by
  obtain ⟨c, hc, e00, e11, e01, e10⟩ := scalar_of_mobius_eq_one h
  have hs : star c ≠ 0 := star_ne_zero.mpr hc
  refine ⟨(c * star c) ^ n, pow_ne_zero _ (mul_ne_zero hc hs), ?_⟩
  refine eq_of_eval_eq (den_ne_zero m) fun x y hxy => ?_
  rw [eval_den] at hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [eval_pullback hP m hx hy, map_mul, eval_C, e00, e11, e01, e10]
  simp only [star_zero, zero_mul, zero_add, add_zero, mul_div_cancel_left₀ _ hc,
    mul_div_cancel_left₀ _ hs]

theorem pullback_congr {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {g g' : GL (Fin 2) ℂ} (h : mobius g = mobius g') :
    ∃ μ : ℂ, μ ≠ 0 ∧ pullback n g' P = C μ * pullback n g P := by
  have h1 : mobius (g⁻¹ * g') = 1 := by rw [mobius_mul, mobius_inv, h, inv_mul_cancel]
  obtain ⟨μ, hμ, e⟩ := pullback_of_mobius_eq_one (biDeg_pullback hP g) h1
  exact ⟨μ, hμ, by rw [← e, pullback_pullback hP, mul_inv_cancel_left]⟩

theorem antiPullback_congr {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {g g' : GL (Fin 2) ℂ} (h : mobius g = mobius g') :
    ∃ μ : ℂ, μ ≠ 0 ∧ antiPullback n g' P = C μ * antiPullback n g P := by
  obtain ⟨μ, hμ, e⟩ := pullback_congr hP h
  exact ⟨μ, hμ, by rw [antiPullback_eq_flip, e, flip_C_mul, ← antiPullback_eq_flip]⟩

/-- A Möbius map is not anti-Möbius. -/
theorem mobius_ne_antiMobius (g g' : GL (Fin 2) ℂ) : mobius g ≠ antiMobius g' := by
  intro h
  have hm : mobius (g'⁻¹ * g) = conj := by
    rw [mobius_mul, mobius_inv, h, antiMobius, inv_mul_cancel_left]
  obtain ⟨a, -, ha⟩ := eq_rotMap (g := g'⁻¹ * g) (by rw [hm, conj_coe, star_zero])
    (by rw [hm, conj_infty])
  have h1 := rotMap_coe a 1
  have h2 := rotMap_coe a Complex.I
  rw [← ha, hm, conj_coe, OnePoint.coe_eq_coe] at h1 h2
  rw [star_one, mul_one] at h1
  rw [← h1, one_mul] at h2
  have := congrArg Complex.im h2
  norm_num at this

/-- What a symmetry of the form `z ↦ a z` with `|a| = 1` says about the equation. -/
theorem IsSymmetry.rotate_eq {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) {a : ℂˣ}
    (ha : ‖(a : ℂ)‖ = 1) (h : IsSymmetry n P (rotMap a)) :
    ∃ μ : ℂ, rotate (a : ℂ) P = C μ * P := by
  rcases h with ⟨g, hg, μ, -, e⟩ | ⟨g, hg, -⟩
  · obtain ⟨ν, -, e'⟩ := pullback_congr hP (g' := dilationMatrix a a.ne_zero) hg.symm
    exact ⟨ν * μ, by rw [← pullback_dilation n a.ne_zero ha, e', e, C_mul, mul_assoc]⟩
  · exact absurd hg (mobius_ne_antiMobius (dilationMatrix a a.ne_zero) g)

/-- What a symmetry of the form `z ↦ a z̄` says about the equation. -/
theorem IsSymmetry.antiSwap_eq {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) {a : ℂˣ}
    (h : IsSymmetry n P (conjRotMap a)) : ∃ μ : ℂ, antiSwap (a : ℂ) P = C μ * P := by
  rcases h with ⟨g, hg, -⟩ | ⟨g, hg, μ, -, e⟩
  · exact absurd hg.symm (mobius_ne_antiMobius g (dilationMatrix a a.ne_zero))
  · have hg' : mobius g = mobius (dilationMatrix a a.ne_zero) := mul_right_cancel hg.symm
    obtain ⟨ν, -, e'⟩ := antiPullback_congr hP hg'
    exact ⟨ν * μ, by rw [← antiPullback_dilation n a.ne_zero, e', e, C_mul, mul_assoc]⟩

/-! ## Maps that normalize the rotations -/

/-- `z ↦ a z` as a homomorphism. -/
noncomputable def rotHom : ℂˣ →* Equiv.Perm (OnePoint ℂ) :=
  MonoidHom.mk' rotMap fun a b => (Count.rotMap_mul a b).symm

theorem orderOf_rotMap (a : ℂˣ) : orderOf (rotMap a) = orderOf a :=
  orderOf_injective rotHom Count.rotMap_injective a

theorem eq_of_rotMap_fixed {c : ℂˣ} (hc : c ≠ 1) {p : OnePoint ℂ} (h : rotMap c p = p) :
    p = ((0 : ℂ) : OnePoint ℂ) ∨ p = ∞ := by
  cases p using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z =>
    left
    rw [rotMap_coe, OnePoint.coe_eq_coe] at h
    have h1 : ((c : ℂ) - 1) * z = 0 := by linear_combination h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (Units.ext (by rw [sub_eq_zero.mp h2, Units.val_one])) hc
    · rw [h2]

theorem mobius_normal_form {g : GL (Fin 2) ℂ}
    (h0 : mobius g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∨
      mobius g ((0 : ℂ) : OnePoint ℂ) = ∞)
    (hi : mobius g ∞ = ((0 : ℂ) : OnePoint ℂ) ∨ mobius g ∞ = ∞) :
    ∃ a : ℂˣ, mobius g = rotMap a ∨ mobius g = invMap a := by
  have hne : mobius g ((0 : ℂ) : OnePoint ℂ) ≠ mobius g ∞ := fun h =>
    OnePoint.coe_ne_infty _ ((mobius g).injective h)
  rcases h0 with h0 | h0 <;> rcases hi with hi | hi
  · exact absurd (h0.trans hi.symm) hne
  · obtain ⟨a, -, h⟩ := eq_rotMap h0 hi
    exact ⟨a, Or.inl h⟩
  · obtain ⟨a, h⟩ := eq_invMap h0 hi
    exact ⟨a, Or.inr h⟩
  · exact absurd (h0.trans hi.symm) hne

/-- A Möbius or anti-Möbius map `f` with `f ∘ (z ↦ b z) = (z ↦ c z) ∘ f` and `c ≠ 1` is one of
`a z`, `a / z`, `a z̄`, `a / z̄`. -/
theorem isNormalForm_of_conj {f : Equiv.Perm (OnePoint ℂ)}
    (hf : (∃ g, f = mobius g) ∨ ∃ g, f = antiMobius g) {b c : ℂˣ} (hc : c ≠ 1)
    (h : f * rotMap b = rotMap c * f) : IsNormalForm f := by
  have h0 : f ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∨ f ((0 : ℂ) : OnePoint ℂ) = ∞ := by
    refine eq_of_rotMap_fixed hc ?_
    rw [← Equiv.Perm.mul_apply, ← h, Equiv.Perm.mul_apply, rotMap_coe, mul_zero]
  have hi : f ∞ = ((0 : ℂ) : OnePoint ℂ) ∨ f ∞ = ∞ := by
    refine eq_of_rotMap_fixed hc ?_
    rw [← Equiv.Perm.mul_apply, ← h, Equiv.Perm.mul_apply, rotMap_infty]
  rcases hf with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨a, ha | ha⟩ := mobius_normal_form h0 hi
    · exact ⟨a, Or.inl ha⟩
    · exact ⟨a, Or.inr (Or.inl ha)⟩
  · rw [antiMobius, Equiv.Perm.mul_apply, conj_coe, star_zero] at h0
    rw [antiMobius, Equiv.Perm.mul_apply, conj_infty] at hi
    obtain ⟨a, ha | ha⟩ := mobius_normal_form h0 hi
    · exact ⟨a, Or.inr (Or.inr (Or.inl (by rw [antiMobius, ha]; rfl)))⟩
    · exact ⟨a, Or.inr (Or.inr (Or.inr (by rw [antiMobius, ha]; rfl)))⟩

end MoebiusSymmetry.Main
