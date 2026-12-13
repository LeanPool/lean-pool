/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.MainChecks
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Transport of the curve and of its symmetries under a Möbius map

Helper lemmas for `MainTheorem.lean`. If `P` is the equation of a real irreducible curve of bidegree
`(n, n)`, so is `pullback n k P`, and conjugation by `mobius k` takes symmetries of the first curve
to symmetries of the second.
-/

@[expose] public section

namespace MoebiusSymmetry.Main

open MvPolynomial OnePoint

/-- Bidegree at most `(a, b)`. -/
def BiDeg₂ (a b : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b

/-- `pullback` for polynomials of bidegree at most `(a, b)`. -/
noncomputable def pullback₂ (a b : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ s ∈ P.support, C (P.coeff s) *
    ((C (g 0 0) * X 0 + C (g 0 1)) ^ s 0 * (C (g 1 0) * X 0 + C (g 1 1)) ^ (a - s 0)) *
    ((C (star (g 0 0)) * X 1 + C (star (g 0 1))) ^ s 1 *
      (C (star (g 1 0)) * X 1 + C (star (g 1 1))) ^ (b - s 1))

theorem pullback₂_self (n : ℕ) (g : GL (Fin 2) ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    pullback₂ n n g P = pullback n g P := rfl

theorem eval_pullback₂ {a b : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg₂ a b P)
    (g : GL (Fin 2) ℂ) {x y : ℂ} (hx : g 1 0 * x + g 1 1 ≠ 0)
    (hy : star (g 1 0) * y + star (g 1 1) ≠ 0) :
    eval ![x, y] (pullback₂ a b g P) =
      (g 1 0 * x + g 1 1) ^ a * (star (g 1 0) * y + star (g 1 1)) ^ b *
        eval ![(g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1),
          (star (g 0 0) * y + star (g 0 1)) / (star (g 1 0) * y + star (g 1 1))] P := by
  simp only [pullback₂, map_sum, map_mul, map_pow, map_add, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [eval_eq' _ P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h0 : (g 1 0 * x + g 1 1) ^ a =
      (g 1 0 * x + g 1 1) ^ (a - s 0) * (g 1 0 * x + g 1 1) ^ s 0 := by
    rw [← pow_add, Nat.sub_add_cancel ((monomial_le_degreeOf 0 hs).trans hP.1)]
  have h1 : (star (g 1 0) * y + star (g 1 1)) ^ b =
      (star (g 1 0) * y + star (g 1 1)) ^ (b - s 1) *
        (star (g 1 0) * y + star (g 1 1)) ^ s 1 := by
    rw [← pow_add, Nat.sub_add_cancel ((monomial_le_degreeOf 1 hs).trans hP.2)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
  rw [h0, h1]
  generalize g 1 0 * x + g 1 1 = u at hx ⊢
  generalize star (g 1 0) * y + star (g 1 1) = v at hy ⊢
  field_simp

theorem biDeg₂_pullback₂ {a b : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg₂ a b P)
    (g : GL (Fin 2) ℂ) : BiDeg₂ a b (pullback₂ a b g P) := by
  have hp : ∀ (c d : ℂ) (i j : Fin 2) (k : ℕ),
      ((C c * X i + C d : MvPolynomial (Fin 2) ℂ) ^ k).degreeOf j ≤ if j = i then k else 0 := by
    intro c d i j k
    refine (degreeOf_pow_le _ _ _).trans
      ((Nat.mul_le_mul_left k (degreeOf_linear_le c d i j)).trans ?_)
    split_ifs <;> simp
  have hterm : ∀ j : Fin 2, ∀ s ∈ P.support, (C (P.coeff s) *
      ((C (g 0 0) * X 0 + C (g 0 1)) ^ s 0 * (C (g 1 0) * X 0 + C (g 1 1)) ^ (a - s 0)) *
      ((C (star (g 0 0)) * X 1 + C (star (g 0 1))) ^ s 1 *
        (C (star (g 1 0)) * X 1 + C (star (g 1 1))) ^ (b - s 1)) :
          MvPolynomial (Fin 2) ℂ).degreeOf j ≤
      0 + ((if j = 0 then s 0 else 0) + (if j = 0 then a - s 0 else 0)) +
        ((if j = 1 then s 1 else 0) + (if j = 1 then b - s 1 else 0)) := fun j s _ =>
    (degreeOf_mul_le _ _ _).trans (add_le_add ((degreeOf_mul_le _ _ _).trans
      (add_le_add (degreeOf_C _ _).le ((degreeOf_mul_le _ _ _).trans
        (add_le_add (hp _ _ _ _ _) (hp _ _ _ _ _)))))
      ((degreeOf_mul_le _ _ _).trans (add_le_add (hp _ _ _ _ _) (hp _ _ _ _ _))))
  constructor
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => (hterm 0 s hs).trans ?_)
    have := (monomial_le_degreeOf 0 hs).trans hP.1
    simp; omega
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => (hterm 1 s hs).trans ?_)
    have := (monomial_le_degreeOf 1 hs).trans hP.2
    simp; omega

/-- The pullback is multiplicative when the bidegree bounds add up. -/
theorem pullback₂_mul {a b a' b' : ℕ} {A B : MvPolynomial (Fin 2) ℂ} (hA : BiDeg₂ a b A)
    (hB : BiDeg₂ a' b' B) (g : GL (Fin 2) ℂ) :
    pullback₂ (a + a') (b + b') g (A * B) = pullback₂ a b g A * pullback₂ a' b' g B := by
  refine eq_of_eval_eq (den_ne_zero g) fun x y hxy => ?_
  rw [eval_den] at hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  have hAB : BiDeg₂ (a + a') (b + b') (A * B) :=
    ⟨(degreeOf_mul_le _ _ _).trans (add_le_add hA.1 hB.1),
      (degreeOf_mul_le _ _ _).trans (add_le_add hA.2 hB.2)⟩
  rw [map_mul, eval_pullback₂ hAB g hx hy, eval_pullback₂ hA g hx hy, eval_pullback₂ hB g hx hy,
    map_mul, pow_add, pow_add]
  ring

theorem degreeOf_of_isUnit {U : MvPolynomial (Fin 2) ℂ} (hU : IsUnit U) (i : Fin 2) :
    U.degreeOf i = 0 := by
  obtain ⟨c, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hU
  exact degreeOf_C c i

theorem isUnit_of_degreeOf {U : MvPolynomial (Fin 2) ℂ} (h0 : U ≠ 0) (hx : U.degreeOf 0 = 0)
    (hy : U.degreeOf 1 = 0) : IsUnit U := by
  have hU : U = C (U.coeff 0) := by
    ext s
    rw [coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra hs
      have hs' := mem_support_iff.mpr hs
      have h1 := (monomial_le_degreeOf 0 hs').trans hx.le
      have h2 := (monomial_le_degreeOf 1 hs').trans hy.le
      refine h ?_
      ext i; fin_cases i
      · simpa using (Nat.le_zero.mp h1).symm
      · simpa using (Nat.le_zero.mp h2).symm
  rw [hU] at h0 ⊢
  exact (isUnit_iff_ne_zero.mpr fun h => h0 (by rw [h, C_0])).map C

theorem pullback_inv_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) : pullback n g⁻¹ (pullback n g P) = P := by
  rw [pullback_pullback hP, mul_inv_cancel, pullback_one hP]

/-- If the pullback `Q` of an irreducible `P` factors as `A B` within bidegrees `(a, b)` and
`(a', b')` adding up to `(n, n)`, then one of the two bidegree bounds is `(0, 0)`. -/
theorem factor_bound {n a b a' b' : ℕ} {P A B : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (hirr : Irreducible P) (hX : P.degreeOf 0 = n) (hY : P.degreeOf 1 = n) (g : GL (Fin 2) ℂ)
    (hA : BiDeg₂ a b A) (hB : BiDeg₂ a' b' B) (ha : a + a' = n) (hb : b + b' = n)
    (hQ : pullback n g P = A * B) : (a = 0 ∧ b = 0) ∨ (a' = 0 ∧ b' = 0) := by
  have h : P = pullback₂ a b g⁻¹ A * pullback₂ a' b' g⁻¹ B := by
    rw [← pullback₂_mul hA hB, ha, hb, pullback₂_self, ← hQ, pullback_inv_pullback hP]
  have dA := biDeg₂_pullback₂ hA g⁻¹
  have dB := biDeg₂_pullback₂ hB g⁻¹
  have e0 := degreeOf_mul_le 0 (pullback₂ a b g⁻¹ A) (pullback₂ a' b' g⁻¹ B)
  have e1 := degreeOf_mul_le 1 (pullback₂ a b g⁻¹ A) (pullback₂ a' b' g⁻¹ B)
  rw [← h, hX] at e0
  rw [← h, hY] at e1
  obtain ⟨dA0, dA1⟩ := dA
  obtain ⟨dB0, dB1⟩ := dB
  rcases hirr.isUnit_or_isUnit h with hu | hu
  · rw [degreeOf_of_isUnit hu] at e0 e1
    left; omega
  · rw [degreeOf_of_isUnit hu] at e0 e1
    right; omega

theorem pullback_ne_zero {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) (h0 : P ≠ 0)
    (g : GL (Fin 2) ℂ) : pullback n g P ≠ 0 := by
  intro h
  refine h0 ?_
  rw [← pullback_inv_pullback hP g, h]
  simp [pullback, substitute]

theorem degreeOf_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : IsRealCurve n P)
    (g : GL (Fin 2) ℂ) (i : Fin 2) : (pullback n g P).degreeOf i = n := by
  have hd := biDeg_pullback hP.biDeg g
  have hn := hP.two_le
  have one : ∀ a b : ℕ, BiDeg₂ a b (1 : MvPolynomial (Fin 2) ℂ) := fun a b => by
    have h : ∀ i, (1 : MvPolynomial (Fin 2) ℂ).degreeOf i = 0 := fun i => by
      rw [← C_1]; exact degreeOf_C 1 i
    exact ⟨(h 0).trans_le (Nat.zero_le _), (h 1).trans_le (Nat.zero_le _)⟩
  have key := fun a b a' b' hA ha hb => factor_bound (a := a) (b := b) (a' := a') (b' := b')
    hP.biDeg hP.irreducible hP.degreeOf_X hP.degreeOf_Y g hA (one a' b') ha hb (mul_one _).symm
  have h0 := hd 0
  have h1 := hd 1
  fin_cases i
  · rcases key _ n (n - (pullback n g P).degreeOf 0) 0 ⟨le_rfl, h1⟩ (by omega) (by omega)
      with h | h
    · omega
    · simp only [Fin.zero_eta]; omega
  · rcases key n _ 0 (n - (pullback n g P).degreeOf 1) ⟨h0, le_rfl⟩ (by omega) (by omega)
      with h | h
    · omega
    · simp only [Fin.mk_one]; omega

theorem irreducible_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : IsRealCurve n P)
    (g : GL (Fin 2) ℂ) : Irreducible (pullback n g P) := by
  have hn := hP.two_le
  have hne := pullback_ne_zero hP.biDeg hP.irreducible.ne_zero g
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := degreeOf_of_isUnit hu 0
    rw [degreeOf_pullback hP] at this
    omega
  · rw [hAB] at hne
    obtain ⟨hA0, hB0⟩ := mul_ne_zero_iff.mp hne
    have h0 := degreeOf_pullback hP g 0
    have h1 := degreeOf_pullback hP g 1
    rw [hAB, degreeOf_mul_eq hA0 hB0] at h0 h1
    rcases factor_bound hP.biDeg hP.irreducible hP.degreeOf_X hP.degreeOf_Y g ⟨le_rfl, le_rfl⟩
      ⟨le_rfl, le_rfl⟩ h0 h1 hAB with h | h
    · exact Or.inl (isUnit_of_degreeOf hA0 h.1 h.2)
    · exact Or.inr (isUnit_of_degreeOf hB0 h.1 h.2)

theorem eval_dagger (P : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    eval ![x, y] (dagger P) = star (eval ![star y, star x] P) := by
  rw [show dagger P = flip (map (starRingEnd ℂ) P) from rfl, eval_flip, eval_map]
  have h := eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) ![star y, star x] P
  rw [show star (eval ![star y, star x] P) = (starRingEnd ℂ) (eval ![star y, star x] P) from rfl,
    eval, coe_eval₂Hom, h, RingHom.comp_id]
  congr 1
  ext i; fin_cases i <;> simp

theorem biDeg_dagger {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P) :
    BiDeg n (dagger P) := by
  refine biDeg_flip fun i => ?_
  refine (degreeOf_le_iff.mpr fun s hs => ?_)
  refine hP.le ?_ i
  rw [mem_support_iff, coeff_map] at hs
  exact mem_support_iff.mpr fun h => hs (by rw [h, map_zero])

theorem dagger_pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    (g : GL (Fin 2) ℂ) : dagger (pullback n g P) = pullback n g (dagger P) := by
  refine eq_of_eval_eq (den_ne_zero g) fun x y hxy => ?_
  rw [eval_den] at hxy
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  have hx' : g 1 0 * star y + g 1 1 ≠ 0 := by
    simpa using star_ne_zero.mpr hy
  have hy' : star (g 1 0) * star x + star (g 1 1) ≠ 0 := by
    simpa using star_ne_zero.mpr hx
  rw [eval_dagger, eval_pullback hP g hx' hy', eval_pullback (biDeg_dagger hP) g hx hy,
    eval_dagger]
  simp only [star_mul', star_pow, star_add, star_div₀, star_star]
  ring

/-- The image of the curve under a Möbius map satisfies the same hypotheses. -/
theorem IsRealCurve.pullback {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : IsRealCurve n P)
    (g : GL (Fin 2) ℂ) : IsRealCurve n (Main.pullback n g P) := by
  obtain ⟨lam, hl, h⟩ := hP.real
  exact ⟨hP.two_le, degreeOf_pullback hP g 0, degreeOf_pullback hP g 1, irreducible_pullback hP g,
    lam, hl, by rw [dagger_pullback hP.biDeg, h, pullback_C_mul hP.biDeg]⟩

/-- Conjugation by `mobius k` takes symmetries of `P` to symmetries of `pullback n k P`. -/
theorem IsSymmetry.conjugate {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : BiDeg n P)
    {f : Equiv.Perm (OnePoint ℂ)} (hf : IsSymmetry n P f) (k : GL (Fin 2) ℂ) :
    IsSymmetry n (Main.pullback n k P) (mobius k⁻¹ * f * mobius k) := by
  rcases hf with ⟨g, rfl, μ, hμ, h⟩ | ⟨g, rfl, μ, hμ, h⟩
  · refine Or.inl ⟨k⁻¹ * g * k, by rw [mobius_mul, mobius_mul], μ, hμ, ?_⟩
    rw [pullback_pullback hP, ← pullback_C_mul hP, ← h, pullback_pullback hP]
    congr 1; group
  · refine Or.inr ⟨k⁻¹ * g * bar k, by rw [mobius_mul_antiMobius, antiMobius_mul_mobius], μ, hμ, ?_⟩
    rw [antiPullback_pullback hP, ← pullback_C_mul hP, ← h, pullback_antiPullback hP]
    congr 1; group

end MoebiusSymmetry.Main
