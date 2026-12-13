/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.Statements

/-!
# Frozen statements, milestone M6, first part (Section 6 of the note, necessity)

Frozen on 2026-12-11 (commit eed2c55), before any proof. The statements and the
definition `invAct` are unchanged since; only proof bodies and the helpers in
namespace `MoebiusSymmetry.Axial` were added, the same day. Rule 5 of `ONBOARDING_PROMPT.md`: a
frozen statement that turns out false is dropped and reported, never silently
edited.

Coefficient model, as in M1: `P` is real-normalized (`P† = P`, hypothesis
`hdag`), `rotate ω P` is the action of `r_θ : z ↦ ω z` and `antiSwap ω P` that of
`v_θ : z ↦ ω z̄` (`|ω| = 1`), and `invAct κ n P = XⁿYⁿ P(κ/X, κ̄/Y)` that of
`z ↦ κ / z`. "`g` preserves `C`" is, as in M1, "`g` sends `P` to a multiple of
`P`"; "`g ∉ G_C`" is "`g` sends `P` to no multiple of `P`".

Assumed (not formalized): Lemma 14 (1) and (2) of the note, which need the
dictionary between `P` and functions on the sphere. Lemma 14 (1) (a reflection in
`G` has character `1`) enters as hypotheses of the form `antiSwap ω P = P`.

* `lemma14_3`: a character with values `±1` is trivial on squares
  (`h_{π/N}² = r_{2π/N}` gives `χ(r) = 1`).
* `lemma14_4`: two reflections `v_θ`, `v_{θ+2π/N}` with character `1` force
  `c = 0`, that is `N ∣ i - j` on the support.
* `lemma15_phase`: a common phase of the off-diagonal coefficients gives a
  reflection fixing `P`.
* `lemma16_swap`: in the band `m = n - 1` there is a map `z ↦ κ/z` preserving `C`.
* Theorem 17, necessity: `thm17_CN` (type `C_N`), `thm17_DN` (type `D_N`), and
  `thm17_reflections` (the bound `N ≤ n` for `C_Nv`, `D_Nd`, `D_Nh`).
-/

@[expose] public section

namespace MoebiusSymmetry

open MvPolynomial
open CurveSymmetry (BPoly rotate exponent conjugateSwap)

/-- `XⁿYⁿ P(κ/X, κ̄/Y)` for `P` of bidegree at most `(n, n)`: the action of
`z ↦ κ / z` on coefficients, `p_ij ↦ κ^{n-i} κ̄^{n-j} p_{n-i,n-j}`. -/
noncomputable def invAct (κ : ℂ) (n : ℕ) (P : BPoly) : BPoly :=
  ∑ s ∈ P.support, monomial (exponent (n - s 0) (n - s 1)) (κ ^ s 0 * star κ ^ s 1 * P.coeff s)

/-! ## Proof helpers (added after freezing) -/

namespace Axial

open CurveSymmetry (Exponent coeff_rotate coeff_conjugateSwap)

lemma antiSwap_monomial (a : ℂ) (s : Exponent) (c : ℂ) :
    antiSwap a (monomial s c) =
      monomial (exponent (s 1) (s 0)) (c * (a ^ s 0 * star a ^ s 1)) := by
  conv_lhs => rw [M1.exponent_self s, CurveSymmetry.monomial_exponent]
  rw [CurveSymmetry.monomial_exponent]
  simp only [antiSwap, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', Fin.isValue, ite_true,
    one_ne_zero, ite_false]
  ring

lemma coeff_antiSwap (a : ℂ) (P : BPoly) (i j : ℕ) :
    (antiSwap a P).coeff (exponent i j) = P.coeff (exponent j i) * (a ^ j * star a ^ i) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [antiSwap_monomial, coeff_monomial, coeff_monomial]
    by_cases h : s = exponent j i
    · subst h
      simp
    · have h' : exponent (s 1) (s 0) ≠ exponent i j := by
        intro he
        rw [M1.exponent_inj] at he
        apply h
        rw [M1.exponent_self s, he.1, he.2]
      simp [h, h']
  | add p q hp hq =>
    rw [map_add, M1.coeff_add', M1.coeff_add', hp, hq]
    ring

lemma norm_root {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) : ‖ζ‖ = 1 := by
  have h := congrArg norm hζ.pow_eq_one
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h

lemma star_root {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) : star ζ = ζ⁻¹ :=
  (eq_inv_of_mul_eq_one_right (M1.mul_star_of_norm_one (norm_root hN hζ)))

lemma dagger_coeff {P : BPoly} (hdag : conjugateSwap P = P) (i j : ℕ) :
    P.coeff (exponent j i) = star (P.coeff (exponent i j)) := by
  have h := coeff_conjugateSwap P i j
  rwa [hdag] at h

/-- `c = 0` gives `rotate ζ P = P`. -/
lemma rotate_eq_of_dvd {P : BPoly} {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N)
    (hc : ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1) : rotate ζ P = C 1 * P := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  ext s
  rw [coeff_rotate, coeff_C_mul, one_mul]
  by_cases hs : s ∈ P.support
  · rw [M1.weight_zpow hζ0, (hζ.zpow_eq_one_iff_dvd _).mpr (hc s hs), mul_one]
  · rw [notMem_support_iff.mp hs, zero_mul]

end Axial

namespace Axial

open CurveSymmetry (Exponent coeff_rotate coeff_conjugateSwap)

lemma coeff_invAct {κ : ℂ} {n : ℕ} {P : BPoly} (hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n)
    (i j : ℕ) :
    (invAct κ n P).coeff (exponent i j) =
      if i ≤ n ∧ j ≤ n then
        κ ^ (n - i) * star κ ^ (n - j) * P.coeff (exponent (n - i) (n - j)) else 0 := by
  classical
  unfold invAct
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (exponent (n - i) (n - j))]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [M1.exponent_inj]; simp; omega))]
      simp
    · intro b hb' hne
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      intro he
      rw [M1.exponent_inj] at he
      apply hne
      have := hb b hb'
      rw [M1.exponent_self b, M1.exponent_inj]
      omega
    · intro hn
      rw [notMem_support_iff.mp hn]
      simp
  · apply Finset.sum_eq_zero
    intro b hb'
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    intro he
    rw [M1.exponent_inj] at he
    have := hb b hb'
    omega

/-- An `n`-th root of an element of norm `ρ`... : existence of `κ` in Lemma 16. -/
lemma exists_kappa {m : ℕ} (hm : 0 < m) {a0 a1 : ℂ} (ha0 : a0 ≠ 0) (ha1 : a1 ≠ 0) :
    ∃ κ : ℂ, κ ^ m = ((‖a0‖ / ‖a1‖ : ℝ) : ℂ) ^ (m + 1) * star a1 / a0 ∧
      κ * star κ = ((‖a0‖ / ‖a1‖ : ℝ) : ℂ) ^ 2 := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq
    (((‖a0‖ / ‖a1‖ : ℝ) : ℂ) ^ (m + 1) * star a1 / a0) hm
  refine ⟨κ, hκ, ?_⟩
  have hn0 : 0 < ‖a0‖ := norm_pos_iff.mpr ha0
  have hn1 : 0 < ‖a1‖ := norm_pos_iff.mpr ha1
  have hr : 0 < ‖a0‖ / ‖a1‖ := div_pos hn0 hn1
  have hnorm : ‖κ‖ = ‖a0‖ / ‖a1‖ := by
    have h := congrArg norm hκ
    rw [norm_pow, norm_div, norm_mul, norm_pow, Complex.norm_real, norm_star,
      Real.norm_of_nonneg hr.le] at h
    have hc : ‖a1‖ * (‖a0‖ / ‖a1‖) = ‖a0‖ := by field_simp
    have h2 : (‖a0‖ / ‖a1‖) ^ (m + 1) * ‖a1‖ / ‖a0‖ = (‖a0‖ / ‖a1‖) ^ m := by
      rw [div_eq_iff hn0.ne', pow_succ]
      linear_combination ((‖a0‖ / ‖a1‖) ^ m) * hc
    rw [h2] at h
    exact (pow_left_inj₀ (norm_nonneg _) hr.le hm.ne').mp h
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  push_cast
  ring

end Axial

/-- Lemma 14 (3), character part: `χ(h²) = χ(h)² = 1`. -/
theorem lemma14_3 {G : Type*} [Group G] (χ : G →* ℤˣ) (h : G) : χ (h ^ 2) = 1 := by
  rw [map_pow]
  exact Int.units_sq (χ h)

/-- Lemma 14 (4), coefficient form: if `v_θ` and `r ∘ v_θ = v_{θ+2π/N}` both fix
`P`, then `c = 0`. -/
theorem lemma14_4 {P : BPoly} {N : ℕ} (hN : 0 < N) {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (hω : ‖ω‖ = 1) (hv : antiSwap ω P = P) (hv' : antiSwap (ζ * ω) P = P) :
    ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1 := by
  intro s hs
  have hsz := Axial.star_root hN hζ
  have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  have hp : P.coeff (exponent (s 0) (s 1)) ≠ 0 := by
    rw [← M1.exponent_self s]; exact mem_support_iff.mp hs
  have h1 := congrArg (fun Q : BPoly => Q.coeff (exponent (s 1) (s 0))) hv
  have h2 := congrArg (fun Q : BPoly => Q.coeff (exponent (s 1) (s 0))) hv'
  simp only [Axial.coeff_antiSwap] at h1 h2
  have hw : ω ^ s 0 * star ω ^ s 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hω0) (pow_ne_zero _ (star_ne_zero.mpr hω0))
  have hone : ζ ^ s 0 * ζ⁻¹ ^ s 1 = 1 := by
    have h3 : P.coeff (exponent (s 0) (s 1)) * (ω ^ s 0 * star ω ^ s 1) *
        (ζ ^ s 0 * star ζ ^ s 1) =
        P.coeff (exponent (s 0) (s 1)) * (ω ^ s 0 * star ω ^ s 1) * 1 := by
      calc P.coeff (exponent (s 0) (s 1)) * (ω ^ s 0 * star ω ^ s 1) * (ζ ^ s 0 * star ζ ^ s 1)
          = P.coeff (exponent (s 0) (s 1)) * ((ζ * ω) ^ s 0 * star (ζ * ω) ^ s 1) := by
            rw [star_mul', mul_pow, mul_pow]; ring
        _ = P.coeff (exponent (s 1) (s 0)) := h2
        _ = P.coeff (exponent (s 0) (s 1)) * (ω ^ s 0 * star ω ^ s 1) := h1.symm
        _ = _ := by ring
    rw [← hsz]
    exact mul_left_cancel₀ (mul_ne_zero hp hw) h3
  rw [M1.weight_zpow hζ0] at hone
  exact (hζ.zpow_eq_one_iff_dvd _).mp hone

/-- Lemma 15 (`phase`): if `p_ij ū^i u^j` is real for every off-diagonal coefficient
(`u = e^{iφ}`), then `v_{-2φ} : z ↦ ū² z̄` fixes `P`. -/
theorem lemma15_phase {P : BPoly} (hdag : conjugateSwap P = P) {u : ℂ} (hu : ‖u‖ = 1)
    (hreal : ∀ i j : ℕ, i ≠ j → (P.coeff (exponent i j) * (star u ^ i * u ^ j)).im = 0) :
    antiSwap (star u ^ 2) P = P := by
  have huu : u * star u = 1 := M1.mul_star_of_norm_one hu
  ext s
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = exponent i j := ⟨s 0, s 1, M1.exponent_self s⟩
  rw [Axial.coeff_antiSwap, Axial.dagger_coeff hdag]
  rw [star_pow, star_star]
  by_cases hij : i = j
  · subst hij
    have hpr := (Axial.dagger_coeff hdag i i).symm
    rw [hpr]
    set p := P.coeff (exponent i i)
    calc p * ((star u ^ 2) ^ i * (u ^ 2) ^ i) = p * (u * star u) ^ (2 * i) := by ring
      _ = p := by rw [huu, one_pow, mul_one]
  · set p := P.coeff (exponent i j)
    have hw := Complex.conj_eq_iff_im.mpr (hreal i j hij)
    rw [← Complex.star_def, star_mul', star_mul', star_pow, star_pow, star_star] at hw
    calc star p * ((star u ^ 2) ^ j * (u ^ 2) ^ i)
        = (star p * (u ^ i * star u ^ j)) * (u ^ i * star u ^ j) := by ring
      _ = (p * (star u ^ i * u ^ j)) * (u ^ i * star u ^ j) := by rw [hw]
      _ = p * ((u * star u) ^ i * (u * star u) ^ j) := by ring
      _ = p := by rw [huu, one_pow, one_pow, mul_one, mul_one]

namespace Axial

open CurveSymmetry (Exponent exponent_zero exponent_one)

/-- For `N = n` odd, the band of a rotation of order `N` is `c = 0`. -/
lemma band_zero_of_odd {n N : ℕ} {P : BPoly} (hP : Standing n P) {ζ μ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P) (heq : N = n) (hodd : ¬ Even N) :
    ∀ s ∈ P.support, (n : ℤ) ∣ (s 0 : ℤ) - s 1 := by
  subst heq
  have hN : 0 < N := by have := hP.two_le; omega
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  intro s hs
  have hb := M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
  have h2 := M1.weight_dvd hζ hN hrot hs (M1.swap_mem hP.support_symm hs)
  simp only [exponent_zero, exponent_one] at h2
  by_cases hfull : ((s 0 : ℤ) - s 1) - ((s 1 : ℤ) - s 0) = 2 * N ∨
      ((s 0 : ℤ) - s 1) - ((s 1 : ℤ) - s 0) = -(2 * N)
  · rcases hfull with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  · rcases M1.small_multiple hNz h2 (by rw [abs_lt]; constructor <;> omega) with h | h | h
    · exact ⟨0, by omega⟩
    · omega
    · omega

/-- Case `c = 0`, `N = n` of Theorem 17: the only off-diagonal coefficients are
`p_{n0}` and `p_{0n}`, and Lemma 15 gives a reflection fixing `P`. -/
lemma refl_of_band {n : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    (hc : ∀ s ∈ P.support, (n : ℤ) ∣ (s 0 : ℤ) - s 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ antiSwap ω P = P := by
  have hn : 0 < n := by have := hP.two_le; omega
  have hoff : ∀ i j : ℕ, i ≠ j → P.coeff (exponent i j) ≠ 0 →
      (i = n ∧ j = 0) ∨ (i = 0 ∧ j = n) := by
    intro i j hij hne
    have hs : exponent i j ∈ P.support := mem_support_iff.mpr hne
    have hb' := M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
    have hd := hc _ hs
    simp only [exponent_zero, exponent_one] at hb' hd
    by_contra hcase
    have hlt : ((i : ℤ) - j).natAbs < (n : ℤ).natAbs := by omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
    omega
  suffices h : ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ i j : ℕ, i ≠ j → (P.coeff (exponent i j) * (star u ^ i * u ^ j)).im = 0 by
    obtain ⟨u, hu, hreal⟩ := h
    exact ⟨star u ^ 2, by rw [norm_pow, norm_star, hu, one_pow], lemma15_phase hdag hu hreal⟩
  obtain ⟨p, hpe⟩ : ∃ p, P.coeff (exponent n 0) = p := ⟨_, rfl⟩
  have hp0n : P.coeff (exponent 0 n) = star p := by rw [dagger_coeff hdag n 0, hpe]
  by_cases hp : p = 0
  · refine ⟨1, norm_one, fun i j hij => ?_⟩
    by_cases hne : P.coeff (exponent i j) = 0
    · rw [hne, zero_mul, Complex.zero_im]
    · exfalso
      rcases hoff i j hij hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hpe] at hne; exact hne hp
      · rw [h1, h2, hp0n, hp, star_zero] at hne; exact hne rfl
  · have hρ : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hp).ne'
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p / (‖p‖ : ℂ)) hn
    have hnu : ‖u‖ = 1 := by
      have h := congrArg norm hu
      rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hp)] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h
    have hsu : star (u ^ n) = star p / (‖p‖ : ℂ) := by
      rw [hu, Complex.star_def, map_div₀, Complex.conj_ofReal]
    have hz : p * (star p / (‖p‖ : ℂ)) = ((Complex.normSq p / ‖p‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← Complex.mul_conj, ← Complex.star_def]
      ring
    refine ⟨u, hnu, fun i j hij => ?_⟩
    by_cases hne : P.coeff (exponent i j) = 0
    · rw [hne, zero_mul, Complex.zero_im]
    rcases hoff i j hij hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hpe, pow_zero, mul_one, ← star_pow, hsu, hz, Complex.ofReal_im]
    · rw [h1, h2, hp0n, pow_zero, one_mul, hu,
        show star p * (p / (‖p‖ : ℂ)) = p * (star p / ‖p‖) by ring, hz, Complex.ofReal_im]

end Axial

/-- Lemma 16 (`swap`): if `r_{2π/N}` preserves `C` with `c = m = n - 1`, then some
`z ↦ κ / z` preserves `C`. -/
theorem lemma16_swap {n N : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P) (hNn : n < N)
    (hm : N / 2 = n - 1) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∃ lam : ℂ, lam ≠ 0 ∧ invAct κ n P = C lam * P := by
  obtain ⟨hev, hsupp⟩ := M1.long_core hP.two_le hP.degreeOf_X hP.degreeOf_Y hP.irreducible
    hP.support_symm hζ hrot hNn
  have hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n :=
    fun s hs => M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
  have hX := hP.degreeOf_X
  have hY := hP.degreeOf_Y
  have hirr := hP.irreducible
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hP.two_le; omega⟩
  have hm' : N / 2 = m := by omega
  rw [hm'] at hsupp
  have hm2 : 2 ≤ m := by omega
  have czero : ∀ i j : ℕ, ¬(i = m ∧ j = 0) → ¬(i = m + 1 ∧ j = 1) → ¬(i = 0 ∧ j = m) →
      ¬(i = 1 ∧ j = m + 1) → P.coeff (exponent i j) = 0 := by
    intro i j h1 h2 h3 h4
    by_contra hne
    have hs : exponent i j ∈ P.support := mem_support_iff.mpr hne
    have hb' := hb _ hs
    have hs' := hsupp _ hs
    simp only [CurveSymmetry.exponent_zero, CurveSymmetry.exponent_one] at hb' hs'
    omega
  obtain ⟨a0, c1⟩ : ∃ a, P.coeff (exponent m 0) = a := ⟨_, rfl⟩
  obtain ⟨a1, c2⟩ : ∃ a, P.coeff (exponent (m + 1) 1) = a := ⟨_, rfl⟩
  have c3 : P.coeff (exponent 0 m) = star a0 := by rw [Axial.dagger_coeff hdag m 0, c1]
  have c4 : P.coeff (exponent 1 (m + 1)) = star a1 := by
    rw [Axial.dagger_coeff hdag (m + 1) 1, c2]
  have ha1 : a1 ≠ 0 := by
    intro h0
    have hlt : P.degreeOf 0 < m + 1 := by
      refine (degreeOf_lt_iff (by omega)).mpr fun s hs => ?_
      have hb' := hb s hs
      rcases hsupp s hs with h | h
      · by_contra hge
        have hs0 : s 0 = m + 1 := by omega
        have hs1 : s 1 = 1 := by omega
        apply mem_support_iff.mp hs
        rw [M1.exponent_self s, hs0, hs1, c2, h0]
      · omega
    omega
  have ha0 : a0 ≠ 0 := by
    intro h0
    have hform := M1.form_of_support (by omega : 0 < m) hX hY hsupp
    have hBA : M1.partB m (m + 1) P = Polynomial.C (star a1 / a1) * M1.partA m (m + 1) P := by
      ext k
      rw [Polynomial.coeff_C_mul, M1.partA_coeff m hX, M1.partB_coeff m hY]
      rcases Nat.lt_trichotomy k 1 with hk | rfl | hk
      · obtain rfl : k = 0 := by omega
        rw [add_zero, c1, c3, h0, star_zero, mul_zero]
      · rw [c2, c4]
        field_simp
      · rw [M1.coeff_eq_zero_of_X_gt hX (a := m + k) (b := k) (by omega),
          M1.coeff_eq_zero_of_Y_gt hY (a := k) (b := m + k) (by omega),
          mul_zero]
    rw [hBA] at hform
    rw [hform] at hirr
    exact M1.not_irreducible_proportional hm2 _ _ hirr
  obtain ⟨κ, hκ, hκκ⟩ := Axial.exists_kappa (by omega : 0 < m) ha0 ha1
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ((‖a0‖ / ‖a1‖ : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hR] at hκ hκκ
  have hn0 : (‖a1‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ha1).ne'
  have hR0 : R ≠ 0 := by
    rw [hR]
    exact Complex.ofReal_ne_zero.mpr (div_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr ha1)).ne'
  have hRs : star R = R := by rw [hR, Complex.star_def, Complex.conj_ofReal]
  have hκm : κ ^ m * a0 = R ^ (m + 1) * star a1 := by rw [hκ, div_mul_cancel₀ _ ha0]
  have hsκm : star κ ^ m * star a0 = R ^ (m + 1) * a1 := by
    have h := congrArg star hκm
    rwa [star_mul', star_pow, star_mul', star_pow, hRs, star_star] at h
  have hnorm : a0 * star a0 = R ^ 2 * (a1 * star a1) := by
    rw [hR, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  refine ⟨κ, ?_, R ^ (m + 1), pow_ne_zero _ hR0, ?_⟩
  · intro h
    rw [h, zero_pow (by omega), zero_mul] at hκm
    exact mul_ne_zero (pow_ne_zero _ hR0) (star_ne_zero.mpr ha1) hκm.symm
  ext s
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = exponent i j := ⟨s 0, s 1, M1.exponent_self s⟩
  rw [Axial.coeff_invAct hb, coeff_C_mul]
  by_cases h1 : i = m ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), show i + 1 - i = 1 by omega,
      Nat.sub_zero, c4, c1]
    apply mul_right_cancel₀ (star_ne_zero.mpr ha0)
    linear_combination (κ * star κ * star a1) * hsκm + (R ^ (i + 1) * a1 * star a1) * hκκ -
      R ^ (i + 1) * hnorm
  by_cases h2 : i = m + 1 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h2
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Nat.sub_self,
      show m + 1 - 1 = m by omega, c3, c2]
    linear_combination hsκm
  by_cases h3 : i = 0 ∧ j = m
  · obtain ⟨rfl, rfl⟩ := h3
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), show j + 1 - j = 1 by omega,
      Nat.sub_zero, c2, c3]
    apply mul_right_cancel₀ ha0
    linear_combination (κ * star κ * a1) * hκm + (R ^ (j + 1) * star a1 * a1) * hκκ -
      R ^ (j + 1) * hnorm
  by_cases h4 : i = 1 ∧ j = m + 1
  · obtain ⟨rfl, rfl⟩ := h4
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Nat.sub_self,
      show m + 1 - 1 = m by omega, c1, c4]
    linear_combination hκm
  rw [czero i j h1 h2 h3 h4, mul_zero]
  split_ifs with hij
  · rw [czero (m + 1 - i) (m + 1 - j) (by omega) (by omega) (by omega) (by omega), mul_zero]
  · rfl

/-- Theorem 17, necessity, type `C_N` (`N ≥ 3`): if `G_C` contains `r_{2π/N}` but no
reflection `z ↦ ω z̄` and no map `z ↦ κ / z`, then `N ≤ n - 1`, or `N` is even and
`N ≤ 2n - 4`. -/
theorem thm17_CN {n N : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    (hN : 3 ≤ N) {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P)
    (hnoRefl : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ lam : ℂ, antiSwap ω P ≠ C lam * P)
    (hnoInv : ∀ κ : ℂ, κ ≠ 0 → ∀ lam : ℂ, invAct κ n P ≠ C lam * P) :
    N ≤ n - 1 ∨ (Even N ∧ N ≤ 2 * n - 4) := by
  rcases lt_trichotomy N n with hlt | heq | hgt
  · left; omega
  · right
    by_contra hcon
    have hodd : ¬ Even N := fun he => hcon ⟨he, by obtain ⟨k, hk⟩ := he; omega⟩
    obtain ⟨ω, hω, hv⟩ := Axial.refl_of_band hP hdag (Axial.band_zero_of_odd hP hζ hrot heq hodd)
    exact hnoRefl ω hω 1 (by rw [hv, map_one, one_mul])
  · obtain ⟨hev, hle, -⟩ := lemma2_long hP hζ hrot hgt
    right
    refine ⟨hev, ?_⟩
    obtain ⟨k, hk⟩ := hev
    by_contra hcon
    obtain ⟨κ, hκ, lam, -, hinv⟩ := lemma16_swap hP hdag hζ hrot hgt (by omega)
    exact hnoInv κ hκ lam hinv

/-- Theorem 17, necessity, type `D_N` (`N ≥ 3`): if `G_C` contains `r_{2π/N}` but no
reflection `z ↦ ω z̄`, then `N ≤ n - 1`, or `N` is even and `N ≤ 2n - 2`.
(The half-turn `u₀ ∈ D_N` is not needed for this half.) -/
theorem thm17_DN {n N : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    (hN : 3 ≤ N) {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P)
    (hnoRefl : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ lam : ℂ, antiSwap ω P ≠ C lam * P) :
    N ≤ n - 1 ∨ (Even N ∧ N ≤ 2 * n - 2) := by
  rcases lt_trichotomy N n with hlt | heq | hgt
  · left; omega
  · right
    by_contra hcon
    have hodd : ¬ Even N := fun he => hcon ⟨he, by obtain ⟨k, hk⟩ := he; omega⟩
    obtain ⟨ω, hω, hv⟩ := Axial.refl_of_band hP hdag (Axial.band_zero_of_odd hP hζ hrot heq hodd)
    exact hnoRefl ω hω 1 (by rw [hv, map_one, one_mul])
  · obtain ⟨hev, hle, -⟩ := lemma2_long hP hζ hrot hgt
    exact Or.inr ⟨hev, hle⟩

/-- Theorem 17, necessity, types `C_Nv`, `D_Nd`, `D_Nh`: these contain reflections
`v_θ` and `v_{θ+2π/N}`, which have character `1` by Lemma 14 (1) (assumed); then
`N ≤ n`. -/
theorem thm17_reflections {n N : ℕ} {P : BPoly} (hP : Standing n P) (hN : 0 < N)
    {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ N) (hω : ‖ω‖ = 1)
    (hv : antiSwap ω P = P) (hv' : antiSwap (ζ * ω) P = P) :
    N ≤ n := by
  have hc := lemma14_4 hN hζ hω hv hv'
  by_contra hlt
  have hlt' : n < N := by omega
  have hrot := Axial.rotate_eq_of_dvd hζ hN hc
  obtain ⟨-, hform⟩ := M1.long_core hP.two_le hP.degreeOf_X hP.degreeOf_Y hP.irreducible
    hP.support_symm hζ hrot hlt'
  obtain ⟨s, hs⟩ := M1.support_nonempty hP.irreducible.ne_zero
  have h1 := hc s hs
  have hN2 : 0 < N / 2 ∧ N / 2 < N := by have := hP.two_le; omega
  have hb : ((s 0 : ℤ) - s 1).natAbs = N / 2 := by
    rcases hform s hs with h | h <;> omega
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by rw [hb]; simp; omega)
  omega

end MoebiusSymmetry
