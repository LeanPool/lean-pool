/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.AxialStatements

/-!
# Frozen statements, milestone M6, second part (Theorem 17 for `C_Nh`, `S_2N`,
`D_Nh`; Theorem 20 for `S_4`, `D_2h`; necessity)

Frozen on 2026-12-11 (commit 69a7e67), before any proof. The statements and the
definition `hAct` are unchanged since; only proof bodies and the helpers in
namespace `MoebiusSymmetry.Horiz` were added, the same day. Rule 5 of `ONBOARDING_PROMPT.md`: a
frozen statement that turns out false is dropped and reported, never silently
edited.

Coefficient model as in the first part (`AxialStatements.lean`). New here is
`hAct ω n P`, the action of `h_θ : z ↦ ω / z̄` (`ω = e^{iθ}`): its coefficient at
`(i, j)` is `ω^i ω̄^j p_{n-j, n-i}`, which is `ω^{i-j} p_{n-j, n-i}` for `|ω| = 1`.
So `h_0` (`ω = 1`) is the reflection in the equator and `h_π = -1` (`ω = -1`).

Hypotheses taken from the note without proof:

* Lemma 14 (1) for `h_0`: `hAct 1 n P = P` (a reflection in `G` has character `1`),
  and, as in the first part, `antiSwap ω P = P` for the vertical reflections.
* Lemma 14 (2): `hminus`, if `-1` sends `P` to `ε P` then `ε = (-1)^n`. It needs
  the dictionary between `P` and functions on the sphere.
* For `S_2N`: the character value `ε` of `h_{π/N}` is `±1` (Section 5).
* "`G` is the full group": no reflection `z ↦ ω z̄` sends `P` to a multiple of `P`
  (`hnoRefl`), for `C_Nh` and `S_2N`.
-/

@[expose] public section

namespace MoebiusSymmetry

open MvPolynomial
open CurveSymmetry (BPoly rotate exponent conjugateSwap)

/-- `XⁿYⁿ P̄(ω/Y, ω/X)`-type action of `h : z ↦ ω / z̄` on coefficients, for `P` of
bidegree at most `(n, n)`: `p_kl` moves to `(n - l, n - k)` with factor
`ω^{n-l} ω̄^{n-k}`. -/
noncomputable def hAct (ω : ℂ) (n : ℕ) (P : BPoly) : BPoly :=
  ∑ s ∈ P.support, monomial (exponent (n - s 1) (n - s 0))
    (ω ^ (n - s 1) * star ω ^ (n - s 0) * P.coeff s)

/-! ## Proof helpers (added after freezing) -/

namespace Horiz

open CurveSymmetry (Exponent exponent_zero exponent_one)

lemma coeff_hAct {ω : ℂ} {n : ℕ} {P : BPoly} (hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n)
    (i j : ℕ) :
    (hAct ω n P).coeff (exponent i j) =
      if i ≤ n ∧ j ≤ n then ω ^ i * star ω ^ j * P.coeff (exponent (n - j) (n - i)) else 0 := by
  classical
  unfold hAct
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (exponent (n - j) (n - i))]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [M1.exponent_inj]; simp; omega))]
      simp [Nat.sub_sub_self h.1, Nat.sub_sub_self h.2]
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

/-- `c = 0` (every band divisible by `N`) forces `N ≤ n` (proof of Lemma 2). -/
lemma le_of_dvd_all {n N : ℕ} {P : BPoly} (hP : Standing n P) (hN : 0 < N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hc : ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1) :
    N ≤ n := by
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

/-- A rotation of order `N` preserving `C` has `c = 0` or `c = m = N/2`. -/
lemma band_cases {n N : ℕ} {P : BPoly} (hP : Standing n P) (hN : 0 < N) {ζ μ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P) :
    (∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1) ∨
      (N % 2 = 0 ∧ ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1 - ((N / 2 : ℕ) : ℤ)) := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨s₀, hs₀⟩ := M1.support_nonempty hP.irreducible.ne_zero
  have h2 := M1.weight_dvd hζ hN hrot hs₀ (M1.swap_mem hP.support_symm hs₀)
  simp only [exponent_zero, exponent_one] at h2
  have hdiff : ∀ s ∈ P.support, (N : ℤ) ∣ ((s 0 : ℤ) - s 1) - ((s₀ 0 : ℤ) - s₀ 1) :=
    fun s hs => M1.weight_dvd hζ hN hrot hs hs₀
  obtain ⟨d0, hd0⟩ : ∃ d : ℤ, (s₀ 0 : ℤ) - s₀ 1 = d := ⟨_, rfl⟩
  rw [hd0] at hdiff
  have h2' : (N : ℤ) ∣ 2 * d0 := by
    have : ((s₀ 0 : ℤ) - s₀ 1) - ((s₀ 1 : ℤ) - s₀ 0) = 2 * d0 := by rw [← hd0]; ring
    rwa [this] at h2
  have hr0 := Int.emod_nonneg d0 (by omega : (N : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos d0 hNz
  have hdr : (N : ℤ) ∣ d0 - d0 % N := ⟨d0 / N, by rw [Int.emod_def]; ring⟩
  obtain ⟨r, hr⟩ : ∃ r, d0 % N = r := ⟨_, rfl⟩
  rw [hr] at hr0 hr1 hdr
  have h2r : (N : ℤ) ∣ 2 * r := by
    have := dvd_sub h2' (dvd_mul_of_dvd_right hdr 2)
    convert this using 1
    ring
  rcases M1.small_multiple hNz h2r (by rw [abs_lt]; constructor <;> omega) with h | h | h
  · left
    intro s hs
    have h0 : r = 0 := by omega
    rw [h0, sub_zero] at hdr
    have := dvd_add (hdiff s hs) hdr
    simpa using this
  · right
    refine ⟨by omega, fun s hs => ?_⟩
    have := dvd_add (hdiff s hs) hdr
    have he : ((s 0 : ℤ) - s 1) - ((N / 2 : ℕ) : ℤ) = ((s 0 : ℤ) - s 1 - d0) + (d0 - r) := by
      omega
    rwa [he]
  · omega

lemma parity_zero {N : ℕ} {P : BPoly} (hev : Even N)
    (hc : ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1) :
    ∀ s ∈ P.support, (-1 : ℂ) ^ (s 0 + s 1) = 1 := by
  obtain ⟨k, hk⟩ := hev
  intro s hs
  have h2 : (2 : ℤ) ∣ (s 0 : ℤ) - s 1 := dvd_trans ⟨(k : ℤ), by rw [hk]; push_cast; ring⟩ (hc s hs)
  obtain ⟨t, ht⟩ := h2
  exact Even.neg_one_pow ⟨(s 0 + s 1) / 2, by omega⟩

lemma parity_half {N : ℕ} {P : BPoly} (hev : N % 2 = 0)
    (hc : ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1 - ((N / 2 : ℕ) : ℤ)) :
    ∀ s ∈ P.support, (-1 : ℂ) ^ (s 0 + s 1) = (-1) ^ (N / 2) := by
  intro s hs
  have h2 : (2 : ℤ) ∣ (s 0 : ℤ) - s 1 - ((N / 2 : ℕ) : ℤ) :=
    dvd_trans ⟨((N / 2 : ℕ) : ℤ), by omega⟩ (hc s hs)
  obtain ⟨t, ht⟩ := h2
  have hm : (s 0 + s 1) % 2 = (N / 2) % 2 := by omega
  rw [neg_one_pow_eq_pow_mod_two, hm, ← neg_one_pow_eq_pow_mod_two]

/-- With `h_0` of character `1`, a parity of the support gives the action of `-1`. -/
lemma hminus_of_parity {n : ℕ} {P : BPoly} (hP : Standing n P) (hh : hAct 1 n P = P)
    {σ : ℂ} (hσ : ∀ s ∈ P.support, (-1 : ℂ) ^ (s 0 + s 1) = σ) :
    hAct (-1) n P = C σ * P := by
  have hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n :=
    fun s hs => M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
  ext s
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = exponent i j := ⟨s 0, s 1, M1.exponent_self s⟩
  have h1 := congrArg (fun Q : BPoly => Q.coeff (exponent i j)) hh
  rw [coeff_hAct hb] at h1 ⊢
  rw [coeff_C_mul]
  split_ifs at h1 ⊢ with hij
  · simp only [one_pow, star_one, mul_one, one_mul] at h1
    rw [h1]
    by_cases hz : P.coeff (exponent i j) = 0
    · rw [hz, mul_zero, mul_zero]
    · have := hσ _ (mem_support_iff.mpr hz)
      simp only [exponent_zero, exponent_one] at this
      rw [star_neg, star_one, ← this, pow_add]
  · rw [← h1, mul_zero]

/-- `S_2N`: `h_{π/N}` with character `±1` forces `c = 0` (Lemma 14 (3), in coefficients). -/
lemma band_zero_of_hAct {n N : ℕ} {P : BPoly} (hP : Standing n P) (hN : 0 < N) {η ε : ℂ}
    (hη : IsPrimitiveRoot η (2 * N)) (hε : ε = 1 ∨ ε = -1) (hS : hAct η n P = C ε * P) :
    ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1 := by
  have hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n :=
    fun s hs => M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h2N : 0 < 2 * N := by omega
  have hη0 : η ≠ 0 := hη.ne_zero h2N.ne'
  have hsη : star η = η⁻¹ := Axial.star_root h2N hη
  intro s hs
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = exponent i j := ⟨s 0, s 1, M1.exponent_self s⟩
  have hij := hb _ hs
  simp only [exponent_zero, exponent_one] at hij ⊢
  have hx : P.coeff (exponent i j) ≠ 0 := mem_support_iff.mp hs
  have e1 := congrArg (fun Q : BPoly => Q.coeff (exponent i j)) hS
  have e2 := congrArg (fun Q : BPoly => Q.coeff (exponent (n - j) (n - i))) hS
  rw [coeff_hAct hb, coeff_C_mul, ite_eq_left_of_eq_true _ _ (eq_true hij)] at e1
  rw [coeff_hAct hb, coeff_C_mul, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
    Nat.sub_sub_self hij.1, Nat.sub_sub_self hij.2] at e2
  have hAB : (η ^ i * star η ^ j) * (η ^ (n - j) * star η ^ (n - i)) = 1 := by
    apply mul_right_cancel₀ hx
    linear_combination (η ^ i * star η ^ j) * e2 + ε * e1 + P.coeff (exponent i j) * hε2
  rw [hsη] at hAB
  have h1 : η ^ (i + (n - j)) * η⁻¹ ^ (j + (n - i)) = 1 := by rw [← hAB]; ring
  rw [M1.weight_zpow hη0] at h1
  have hdvd := (hη.zpow_eq_one_iff_dvd _).mp h1
  push_cast [Nat.cast_sub hij.1, Nat.cast_sub hij.2] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have h2 : (2 : ℤ) * ((i : ℤ) - j) = 2 * (N * k) := by linear_combination hk
  exact ⟨k, mul_left_cancel₀ two_ne_zero h2⟩

/-- The top band `N = n - 1` (with `2N > n`): if `p_{N,0} p̄_{N+1,1}` is real, Lemma 15
gives a reflection fixing `P`. -/
lemma refl_of_top_band {N : ℕ} {P : BPoly} (hP : Standing (N + 1) P)
    (hdag : conjugateSwap P = P) (hN : 2 ≤ N)
    (hc : ∀ s ∈ P.support, (N : ℤ) ∣ (s 0 : ℤ) - s 1)
    (hrel : (P.coeff (exponent N 0) * star (P.coeff (exponent (N + 1) 1))).im = 0) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ antiSwap ω P = P := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
  have hoff : ∀ i j : ℕ, i ≠ j → P.coeff (exponent i j) ≠ 0 →
      (i = N ∧ j = 0) ∨ (i = N + 1 ∧ j = 1) ∨ (i = 0 ∧ j = N) ∨ (i = 1 ∧ j = N + 1) := by
    intro i j hij hne
    have hs : exponent i j ∈ P.support := mem_support_iff.mpr hne
    have hb' := M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
    have hd := hc _ hs
    simp only [exponent_zero, exponent_one] at hb' hd
    rcases M1.small_multiple hNz hd (by rw [abs_lt]; constructor <;> omega) with h | h | h <;>
      omega
  obtain ⟨a, ha⟩ : ∃ a, P.coeff (exponent N 0) = a := ⟨_, rfl⟩
  obtain ⟨b, hbe⟩ : ∃ b, P.coeff (exponent (N + 1) 1) = b := ⟨_, rfl⟩
  have ha' : P.coeff (exponent 0 N) = star a := by rw [Axial.dagger_coeff hdag N 0, ha]
  have hb' : P.coeff (exponent 1 (N + 1)) = star b := by
    rw [Axial.dagger_coeff hdag (N + 1) 1, hbe]
  rw [ha, hbe] at hrel
  have hreal : ∀ z : ℂ, (z * star z).im = 0 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have hstar : ∀ w : ℂ, (star w).im = -w.im := fun w => Complex.conj_im w
  obtain ⟨q, hq0, hqa, hqb⟩ : ∃ q : ℂ, q ≠ 0 ∧ (a * star q).im = 0 ∧ (b * star q).im = 0 := by
    by_cases hb0 : b = 0
    · by_cases ha0 : a = 0
      · exact ⟨1, one_ne_zero, by simp [ha0], by simp [hb0]⟩
      · exact ⟨a, ha0, hreal a, by simp [hb0]⟩
    · exact ⟨b, hb0, hrel, hreal b⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (q / (‖q‖ : ℂ)) (by omega : 0 < N)
  have hnu : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr hq0)] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h
  have huu : star u * u = 1 := by rw [mul_comm]; exact M1.mul_star_of_norm_one hnu
  have hsu : star u ^ N = star q / (‖q‖ : ℂ) := by
    rw [← star_pow, hu, Complex.star_def, map_div₀, Complex.conj_ofReal]
  have key : ∀ z : ℂ, (z * star q).im = 0 → (z * (star q / (‖q‖ : ℂ))).im = 0 := by
    intro z hz
    rw [← mul_div_assoc, Complex.div_ofReal_im, hz, zero_div]
  have key' : ∀ z : ℂ, (z * star q).im = 0 → (star z * (q / (‖q‖ : ℂ))).im = 0 := by
    intro z hz
    have : star z * q = star (z * star q) := by rw [star_mul', star_star, mul_comm]
    rw [← mul_div_assoc, this, Complex.div_ofReal_im, hstar, hz, neg_zero, zero_div]
  refine ⟨star u ^ 2, by rw [norm_pow, norm_star, hnu, one_pow], lemma15_phase hdag hnu ?_⟩
  intro i j hij
  by_cases hne : P.coeff (exponent i j) = 0
  · rw [hne, zero_mul, Complex.zero_im]
  rcases hoff i j hij hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, ha, pow_zero, mul_one, hsu]
    exact key a hqa
  · rw [h1, h2, hbe, show star u ^ (N + 1) * u ^ 1 = star u ^ N by
      linear_combination star u ^ N * huu, hsu]
    exact key b hqb
  · rw [h1, h2, ha', pow_zero, one_mul, hu]
    exact key' a hqa
  · rw [h1, h2, hb', show star u ^ 1 * u ^ (N + 1) = u ^ N by
      linear_combination u ^ N * huu, hu]
    exact key' b hqb

end Horiz

/-- Theorem 17, necessity, type `C_Nh = ⟨r, h_0⟩`, `N ≥ 3`: `N ≤ n - 2` with `N` odd
or `n` even (`c = 0`), or `N = 2m` with `m ≤ n - 2` and `m ≡ n (mod 2)` (`c = m`). -/
theorem thm17_CNh {n N : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    (hN : 3 ≤ N) {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P)
    (hh : hAct 1 n P = P)
    (hminus : ∀ ε : ℂ, hAct (-1) n P = C ε * P → ε = (-1) ^ n)
    (hnoRefl : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ lam : ℂ, antiSwap ω P ≠ C lam * P) :
    (N ≤ n - 2 ∧ (Odd N ∨ Even n)) ∨ (∃ m : ℕ, N = 2 * m ∧ m ≤ n - 2 ∧ m % 2 = n % 2) := by
  have hN0 : 0 < N := by omega
  have hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n :=
    fun s hs => M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
  have h2n := hP.two_le
  rcases Horiz.band_cases hP hN0 hζ hrot with hc | ⟨hev, hc⟩
  · left
    have hle := Horiz.le_of_dvd_all hP hN0 hζ hc
    have hne : N ≠ n := by
      rintro rfl
      obtain ⟨ω, hω, hv⟩ := Axial.refl_of_band hP hdag hc
      exact hnoRefl ω hω 1 (by rw [hv, map_one, one_mul])
    have hne1 : N ≠ n - 1 := by
      intro h1
      obtain rfl : n = N + 1 := by omega
      have h := congrArg (fun Q : BPoly => Q.coeff (exponent N 0)) hh
      rw [Horiz.coeff_hAct hb, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
        Nat.sub_zero, show N + 1 - N = 1 by omega] at h
      simp only [one_pow, star_one, mul_one, one_mul] at h
      have hrel : (P.coeff (exponent N 0) * star (P.coeff (exponent (N + 1) 1))).im = 0 := by
        rw [← h, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      obtain ⟨ω, hω, hv⟩ := Horiz.refl_of_top_band hP hdag (by omega) hc hrel
      exact hnoRefl ω hω 1 (by rw [hv, map_one, one_mul])
    refine ⟨by omega, ?_⟩
    rcases Nat.even_or_odd N with hevN | hodd
    · right
      have h1 := hminus 1 (Horiz.hminus_of_parity hP hh (Horiz.parity_zero hevN hc))
      rcases Nat.even_or_odd n with he | ho
      · exact he
      · rw [ho.neg_one_pow] at h1
        norm_num at h1
    · exact Or.inl hodd
  · right
    have h1 := hminus _ (Horiz.hminus_of_parity hP hh (Horiz.parity_half hev hc))
    have hpar : (N / 2) % 2 = n % 2 := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n)] at h1
      rcases Nat.mod_two_eq_zero_or_one (N / 2) with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> rw [h, h'] at h1 <;> norm_num at h1 <;>
        omega
    have hm1 : N / 2 ≤ n - 1 := by
      by_cases hNn : n < N
      · obtain ⟨-, hle, -⟩ := lemma2_long hP hζ hrot hNn
        omega
      · omega
    exact ⟨N / 2, by omega, by omega, hpar⟩

/-- Theorem 17, necessity, type `S_2N = ⟨h_{π/N}⟩`, stated for `N ≥ 2` (so it also
covers `S_4`, `N = 2`): `N ≤ n - 2`. Here `η = e^{iπ/N}`. -/
theorem thm17_S2N {n N : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    (hN : 2 ≤ N) {η ε : ℂ} (hη : IsPrimitiveRoot η (2 * N)) (hε : ε = 1 ∨ ε = -1)
    (hS : hAct η n P = C ε * P)
    (hnoRefl : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ lam : ℂ, antiSwap ω P ≠ C lam * P) :
    N ≤ n - 2 := by
  have hN0 : 0 < N := by omega
  have h2N : 0 < 2 * N := by omega
  have hb : ∀ s ∈ P.support, s 0 ≤ n ∧ s 1 ≤ n :=
    fun s hs => M1.support_bound hP.degreeOf_X hP.degreeOf_Y hs
  have hζ : IsPrimitiveRoot (η ^ 2) N := hη.pow h2N rfl
  have hc := Horiz.band_zero_of_hAct hP hN0 hη hε hS
  have hle := Horiz.le_of_dvd_all hP hN0 hζ hc
  have hne : N ≠ n := by
    rintro rfl
    obtain ⟨ω, hω, hv⟩ := Axial.refl_of_band hP hdag hc
    exact hnoRefl ω hω 1 (by rw [hv, map_one, one_mul])
  by_contra hcon
  obtain rfl : n = N + 1 := by omega
  have ηN : η ^ N = -1 := (hη.pow h2N (by ring : 2 * N = N * 2)).eq_neg_one_of_two_right
  have h := congrArg (fun Q : BPoly => Q.coeff (exponent N 0)) hS
  rw [Horiz.coeff_hAct hb, coeff_C_mul, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
    Nat.sub_zero, show N + 1 - N = 1 by omega, ηN] at h
  have hbb : (P.coeff (exponent (N + 1) 1) * star (P.coeff (exponent (N + 1) 1))).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have hrel : (P.coeff (exponent N 0) * star (P.coeff (exponent (N + 1) 1))).im = 0 := by
    rcases hε with rfl | rfl
    · have ha : P.coeff (exponent N 0) = -P.coeff (exponent (N + 1) 1) := by
        linear_combination -h
      rw [ha, neg_mul, Complex.neg_im, hbb, neg_zero]
    · have ha : P.coeff (exponent N 0) = P.coeff (exponent (N + 1) 1) := by
        linear_combination h
      rw [ha, hbb]
  obtain ⟨ω, hω, hv⟩ := Horiz.refl_of_top_band hP hdag hN hc hrel
  exact hnoRefl ω hω 1 (by rw [hv, map_one, one_mul])

/-- Theorem 17, necessity, type `D_Nh`, the parity condition: if `N` is even, then
`-1 = r^{N/2} h_0 ∈ G` has character `1`, so `n` is even. Stated for `N ≥ 1`, so it
also covers `D_2h` (`N = 2`). -/
theorem thm17_DNh_parity {n N : ℕ} {P : BPoly} (hP : Standing n P) (hN : 0 < N)
    {ζ ω : ℂ} (hζ : IsPrimitiveRoot ζ N) (hω : ‖ω‖ = 1)
    (hv : antiSwap ω P = P) (hv' : antiSwap (ζ * ω) P = P) (hh : hAct 1 n P = P)
    (hminus : ∀ ε : ℂ, hAct (-1) n P = C ε * P → ε = (-1) ^ n) (hev : Even N) :
    Even n := by
  have hc := lemma14_4 hN hζ hω hv hv'
  have h1 := hminus 1 (Horiz.hminus_of_parity hP hh (Horiz.parity_zero hev hc))
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h1
    norm_num at h1

/-- Theorem 20, necessity, `S_4` (`= S_2N` with `N = 2`): `n ≥ 4`. -/
theorem thm20_S4 {n : ℕ} {P : BPoly} (hP : Standing n P) (hdag : conjugateSwap P = P)
    {η ε : ℂ} (hη : IsPrimitiveRoot η 4) (hε : ε = 1 ∨ ε = -1)
    (hS : hAct η n P = C ε * P)
    (hnoRefl : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ lam : ℂ, antiSwap ω P ≠ C lam * P) :
    4 ≤ n := by
  have := thm17_S2N (N := 2) hP hdag le_rfl hη hε hS hnoRefl
  omega

/-- Theorem 20, necessity, `D_2h`: three reflections `v_θ`, `v_{θ+π}`, `h_0` with
character `1`, and `-1` their product, force `n` even. -/
theorem thm20_D2h {n : ℕ} {P : BPoly} (hP : Standing n P) {ω : ℂ} (hω : ‖ω‖ = 1)
    (hv : antiSwap ω P = P) (hv' : antiSwap (-ω) P = P) (hh : hAct 1 n P = P)
    (hminus : ∀ ε : ℂ, hAct (-1) n P = C ε * P → ε = (-1) ^ n) :
    Even n := by
  exact thm17_DNh_parity hP (by norm_num : 0 < 2) (IsPrimitiveRoot.neg_one 0 (by norm_num)) hω
    hv (by rw [neg_one_mul]; exact hv') hh hminus ⟨1, rfl⟩

end MoebiusSymmetry
