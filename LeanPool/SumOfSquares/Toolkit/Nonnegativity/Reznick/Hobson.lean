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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Laplacian
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Hermite
public import LeanPool.SumOfSquares.Toolkit.Distributions.Basic
public import LeanPool.SumOfSquares.Nat

/-!
# Hobson's formula in Gaussian form

For a standard Gaussian vector `g` and indeterminates `x`, write `⟨g, x⟩ = ∑ᵢ xᵢ gᵢ`
(`SoS.pairing`), a polynomial in `g` with coefficients in `ℝ[x]`, and `h(x)` for a polynomial `h`
in `g` evaluated at `g = x` (`SoS.Reznick.diag`).

* **Hobson's formula** (`SoS.Reznick.expect_mul_pairing_pow`): for `h` homogeneous of degree `e`
  in `g` and `N + e` even,
  `E_g[h(g) ⟨g, x⟩^N] = ∑_j N!/(2^t t! 2^j j!) |x|^{2t} (Δʲh)(x)`, `t = (N + 2j - e)/2`, over the
  `j` with `N + 2j ≥ e`.
* **The squared norm** (`SoS.Reznick.expect_normSq_mul`): `E_g[|g|² K(g)] = (n + k) E_g[K(g)]` for
  `K` homogeneous of degree `k` in `g`, `n = |ι|`.
* **Gaussian moments of a linear form** (`SoS.Gaussian.expect_pairing_pow`):
  `E_g ⟨g, x⟩^{2t} = (2t - 1)!! |x|^{2t}`, Hobson's formula for `h = 1` and `N = 2t`, with
  `(2t - 1)!! = (2t)!/(2^t t!)` (`SoS.Gaussian.doubleFactorial_two_mul_sub_one_eq`).

**Proof.** Both by Gaussian integration by parts `E[gᵢ F] = E[∂ᵢ F]` and Euler's identity
`∑ᵢ gᵢ ∂ᵢ K = k K`. For the squared norm, `E[gᵢ gᵢ K] = E[K + gᵢ ∂ᵢ K]`. For Hobson's formula,
by induction on `N`: `E[h ⟨g, x⟩^N] = E[h' ⟨g, x⟩^{N-1}] + (N - 1) |x|² E[h ⟨g, x⟩^{N-2}]` with
`h' = ∑ᵢ xᵢ ∂ᵢ h` of degree `e - 1` and `(Δʲh')(x) = (e - 2j) (Δʲh)(x)`; at `N = 0`,
`e E[h] = E[Δ h]`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

open scoped Nat

namespace Reznick

variable {ι : Type*} [Fintype ι]

/-- Setting `g = x` in a polynomial in `g` with coefficients in `ℝ[x]`. -/
noncomputable def diag : MvPolynomial ι (MvPolynomial ι ℝ) →ₐ[MvPolynomial ι ℝ] MvPolynomial ι ℝ :=
  aeval X

/-- The coefficient `N!/(2^t t! 2^j j!)`, `t = (N + 2j - e)/2`, in Hobson's formula, and `0` when
`N + 2j < e`. -/
noncomputable def hobsonCoeff (N e j : ℕ) : ℝ :=
  if e ≤ N + 2 * j then
    (N ! : ℝ) / (2 ^ ((N + 2 * j - e) / 2) * ((N + 2 * j - e) / 2)! * 2 ^ j * j !)
  else 0

/-- `⟨g, x⟩^N` is homogeneous of degree `N` in `g`. -/
theorem isHomogeneous_pairing_pow (N : ℕ) :
    (pairing ^ N : MvPolynomial ι (MvPolynomial ι ℝ)).IsHomogeneous N := by
  have h : (pairing : MvPolynomial ι (MvPolynomial ι ℝ)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i
  simpa using h.pow N

omit [Fintype ι] in
/-- `q(x) = q` for a polynomial `q` in `g` with constant coefficients. -/
theorem diag_map (q : MvPolynomial ι ℝ) :
    diag (q.map (algebraMap ℝ (MvPolynomial ι ℝ))) = q := by
  rw [diag, aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp, ← aeval_def,
    aeval_X_left_apply]

/-- **The squared norm**: `E_g[|g|² K(g)] = (n + k) E_g[K(g)]` for `K` homogeneous of degree `k`
in `g`. -/
theorem expect_normSq_mul {R : Type*} [CommRing R] [Algebra ℝ R] {K : MvPolynomial ι R} {k : ℕ}
    (hK : K.IsHomogeneous k) :
    Gaussian.expect (normSq * K) = ((Fintype.card ι + k : ℕ) : ℝ) • Gaussian.expect K := by
  have hi : ∀ i, Gaussian.expect (X i ^ 2 * K) =
      Gaussian.expect K + Gaussian.expect (X i * pderiv i K) := fun i ↦ by
    rw [sq, mul_assoc, Gaussian.expect_X_mul, pderiv_mul, pderiv_X_self, one_mul,
      Gaussian.expect_add]
  have he : ∑ i, Gaussian.expect (X i * pderiv i K) = (k : ℝ) • Gaussian.expect K := by
    rw [← Gaussian.expect_sum, hK.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ,
      Gaussian.expect_smul]
  rw [normSq, sum_mul, Gaussian.expect_sum]
  simp only [hi, sum_add_distrib]
  rw [he, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, Nat.cast_add]

/-! ### Hobson's formula -/

/-- The derivative `h' = ∑ᵢ xᵢ ∂ᵢ h` of `h` in the direction `x`. -/
private noncomputable def hder (h : MvPolynomial ι (MvPolynomial ι ℝ)) :
    MvPolynomial ι (MvPolynomial ι ℝ) :=
  ∑ i, C (X i) * pderiv i h

/-- The right side `∑_j c_{N,e,j} |x|^{2t} (Δʲh)(x)` of Hobson's formula. -/
private noncomputable def hobsonSum (N e : ℕ) (h : MvPolynomial ι (MvPolynomial ι ℝ)) :
    MvPolynomial ι ℝ :=
  ∑ j ∈ range (e / 2 + 1),
    hobsonCoeff N e j • (normSq ^ ((N + 2 * j - e) / 2) * diag ((lap ^ j) h))

omit [Fintype ι] in
private theorem diag_C (a : MvPolynomial ι ℝ) : diag (C a) = a := by
  rw [diag, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

omit [Fintype ι] in
private theorem diag_X (i : ι) : diag (X i : MvPolynomial ι (MvPolynomial ι ℝ)) = X i :=
  aeval_X _ _

private theorem mul_pairing (F : MvPolynomial ι (MvPolynomial ι ℝ)) :
    F * pairing = ∑ i, C (X i) * (X i * F) := by
  rw [pairing, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The recursion `E[h ⟨g, x⟩^{M+1}] = E[h' ⟨g, x⟩^M] + M |x|² E[h ⟨g, x⟩^{M-1}]`. -/
private theorem expect_mul_pairing_pow_succ (h : MvPolynomial ι (MvPolynomial ι ℝ)) (M : ℕ) :
    Gaussian.expect (h * pairing ^ (M + 1)) = Gaussian.expect (hder h * pairing ^ M) +
      (M : ℝ) • (normSq * Gaussian.expect (h * pairing ^ (M - 1))) := by
  have hd : ∀ i, pderiv i (h * pairing ^ M) =
      pderiv i h * pairing ^ M + C (X i) * ((M : ℝ) • (h * pairing ^ (M - 1))) := fun i ↦ by
    rw [pderiv_mul, pderiv_pow, pderiv_pairing, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    ring
  have hs : Gaussian.expect (hder h * pairing ^ M) =
      ∑ i, X i * Gaussian.expect (pderiv i h * pairing ^ M) := by
    rw [hder, sum_mul, Gaussian.expect_sum]
    simp only [mul_assoc, Gaussian.expect_C_mul]
  rw [pow_succ, ← mul_assoc, mul_pairing, Gaussian.expect_sum, hs, normSq, sum_mul, smul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Gaussian.expect_C_mul, Gaussian.expect_X_mul, hd, Gaussian.expect_add,
    Gaussian.expect_C_mul, Gaussian.expect_smul, mul_add, mul_smul_comm, mul_smul_comm,
    ← mul_assoc, ← sq]

private theorem isHomogeneous_hder {h : MvPolynomial ι (MvPolynomial ι ℝ)} {e : ℕ}
    (hh : h.IsHomogeneous e) : (hder h).IsHomogeneous (e - 1) :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ (hh.pderiv (i := i)).C_mul (X i)

private theorem hder_eq_zero {h : MvPolynomial ι (MvPolynomial ι ℝ)} (hh : h.IsHomogeneous 0) :
    hder h = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hh
  rw [hder, hh]
  simp

/-- `(Δʲh')(x) = (e - 2j) (Δʲh)(x)` for `h` homogeneous of degree `e`. -/
private theorem diag_lap_pow_hder {h : MvPolynomial ι (MvPolynomial ι ℝ)} {e : ℕ}
    (hh : h.IsHomogeneous e) (j : ℕ) :
    diag ((lap ^ j) (hder h)) = ((e - 2 * j : ℕ) : MvPolynomial ι ℝ) * diag ((lap ^ j) h) := by
  have h1 : (lap ^ j) (hder h) = ∑ i, C (X i) * pderiv i ((lap ^ j) h) := by
    rw [hder, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [C_mul', C_mul', map_smul, pderiv_lap_pow]
  have h2 : diag (∑ i, C (X i) * pderiv i ((lap ^ j) h)) =
      diag (∑ i, X i * pderiv i ((lap ^ j) h)) := by
    simp only [map_sum, map_mul, diag_C, diag_X]
  rw [h1, h2, (isHomogeneous_lap_pow hh j).sum_X_mul_pderiv, map_nsmul, nsmul_eq_mul]

/-- `2^m m! E[h] = (Δᵐh)(x)` for `h` homogeneous of degree `2m`. -/
private theorem natCast_smul_expect {h : MvPolynomial ι (MvPolynomial ι ℝ)} {m : ℕ}
    (hh : h.IsHomogeneous (2 * m)) :
    ((2 ^ m * m ! : ℕ) : ℝ) • Gaussian.expect h = diag ((lap ^ m) h) := by
  induction m generalizing h with
  | zero =>
    rw [mul_zero, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hh
    rw [hh]
    simp [Gaussian.expect_C]
  | succ m ih =>
    have hlap : ((2 * (m + 1) : ℕ) : ℝ) • Gaussian.expect h = Gaussian.expect (lap h) := by
      rw [← Gaussian.expect_smul, Nat.cast_smul_eq_nsmul, ← hh.sum_X_mul_pderiv,
        Gaussian.expect_sum, lap_apply, Gaussian.expect_sum]
      simp only [Gaussian.expect_X_mul]
    have hl := isHomogeneous_lap hh
    rw [show 2 * (m + 1) - 2 = 2 * m by lia] at hl
    rw [show (lap ^ (m + 1)) h = (lap ^ m) (lap h) by rw [pow_succ, mul_apply_eq_comp],
      ← ih hl, ← hlap, smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    ring

/-- Hobson's formula at `N = 0`. -/
private theorem expect_eq_hobsonSum_zero {h : MvPolynomial ι (MvPolynomial ι ℝ)} {e : ℕ}
    (hh : h.IsHomogeneous e) (he : Even e) : Gaussian.expect h = hobsonSum 0 e h := by
  obtain ⟨m, rfl⟩ := he
  rw [← two_mul] at hh ⊢
  rw [hobsonSum, sum_eq_single m (fun j hj hjm ↦ ?_) (fun hm ↦ absurd (mem_range.2 (by lia)) hm)]
  · rw [hobsonCoeff, ite_eq_left (by lia), show (0 + 2 * m - 2 * m) / 2 = 0 by lia]
    simp only [pow_zero, one_mul]
    rw [← natCast_smul_expect hh, smul_smul]
    conv_lhs => rw [← one_smul ℝ (Gaussian.expect h)]
    congr 1
    rw [Nat.factorial_zero]
    push_cast
    field_simp
  · rw [mem_range] at hj
    rw [hobsonCoeff, ite_eq_right (by lia), zero_smul]

private theorem natCast_mul_eq_smul {A : Type*} [CommRing A] [Algebra ℝ A] (k : ℕ) (Y : A) :
    (k : A) * Y = (k : ℝ) • Y := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

private theorem mul_smul_pow_mul {A : Type*} [CommRing A] [Algebra ℝ A] (P D : A) (c : ℝ)
    (s : ℕ) : P * (c • (P ^ s * D)) = c • (P ^ (s + 1) * D) := by
  rw [mul_smul_comm, ← mul_assoc, ← pow_succ']

/-- The coefficient identity `(M+1)!/(2^t t! 2^j j!) = k M!/(2^t t! 2^j j!) +
M (M-1)!/(2^{t-1} (t-1)! 2^j j!)` for `t = s + 1` and `k + 2t = M + 1`. -/
private theorem factorial_div_eq {M s j k : ℕ} (hM : M ≠ 0) (h : M + 1 = k + 2 * (s + 1)) :
    ((M + 1)! : ℝ) / (2 ^ (s + 1) * ((s + 1)! : ℝ) * 2 ^ j * j !) =
      (M ! : ℝ) / (2 ^ (s + 1) * ((s + 1)! : ℝ) * 2 ^ j * j !) * k +
        M * (((M - 1)! : ℝ) / (2 ^ s * s ! * 2 ^ j * j !)) := by
  have h' : (M : ℝ) + 1 = k + 2 * (s + 1) := by exact_mod_cast h
  rw [Nat.factorial_succ M, ← Nat.mul_factorial_pred hM, Nat.factorial_succ s]
  push_cast
  field_simp
  linear_combination (2 : ℝ) ^ s * h'

/-- One term of the recursion of Hobson's formula. -/
private theorem hobsonCoeff_step {A : Type*} [CommRing A] [Algebra ℝ A] (P D : A) {M e j : ℕ}
    (hj : 2 * j ≤ e) (hpar : Even (M + 1 + e)) :
    hobsonCoeff (M + 1) e j • (P ^ ((M + 1 + 2 * j - e) / 2) * D) =
      hobsonCoeff M (e - 1) j • (P ^ ((M + 2 * j - (e - 1)) / 2) * (((e - 2 * j : ℕ) : A) * D)) +
        (M : ℝ) • (P * (hobsonCoeff (M - 1) e j • (P ^ ((M - 1 + 2 * j - e) / 2) * D))) := by
  obtain ⟨r, hr⟩ := hpar
  simp only [hobsonCoeff]
  by_cases hle : e ≤ M + 1 + 2 * j
  swap
  · rw [ite_eq_right hle, ite_eq_right (show ¬e - 1 ≤ M + 2 * j by lia),
      ite_eq_right (show ¬e ≤ M - 1 + 2 * j by lia)]
    simp only [zero_smul, smul_zero, mul_zero, add_zero]
  obtain ⟨t, ht⟩ : ∃ t, M + 1 + 2 * j = e + 2 * t := ⟨(M + 1 + 2 * j - e) / 2, by lia⟩
  rw [ite_eq_left hle, show (M + 1 + 2 * j - e) / 2 = t by lia]
  rcases t with _ | s
  · rw [ite_eq_left (show e - 1 ≤ M + 2 * j by lia), ite_eq_right (show ¬e ≤ M - 1 + 2 * j by lia),
      show (M + 2 * j - (e - 1)) / 2 = 0 by lia, show e - 2 * j = M + 1 by lia,
      natCast_mul_eq_smul, mul_smul_comm, smul_smul, zero_smul, mul_zero, smul_zero, add_zero]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring
  · have hM : M ≠ 0 := by lia
    rw [ite_eq_left (show e ≤ M - 1 + 2 * j by lia), show (M - 1 + 2 * j - e) / 2 = s by lia,
      mul_smul_pow_mul, smul_smul]
    by_cases hk : e = 2 * j
    · rw [show e - 2 * j = 0 by lia, Nat.cast_zero, zero_mul, mul_zero, smul_zero, zero_add]
      congr 1
      rw [factorial_div_eq (k := 0) hM (by lia), Nat.cast_zero, mul_zero, zero_add]
    · rw [ite_eq_left (show e - 1 ≤ M + 2 * j by lia),
        show (M + 2 * j - (e - 1)) / 2 = s + 1 by lia, natCast_mul_eq_smul, mul_smul_comm,
        smul_smul, ← add_smul]
      congr 1
      exact factorial_div_eq hM (by lia)

/-- The recursion of the right side of Hobson's formula. -/
private theorem hobsonSum_succ {h : MvPolynomial ι (MvPolynomial ι ℝ)} {e M : ℕ}
    (hh : h.IsHomogeneous e) (hpar : Even (M + 1 + e)) :
    hobsonSum (M + 1) e h =
      hobsonSum M (e - 1) (hder h) + (M : ℝ) • (normSq * hobsonSum (M - 1) e h) := by
  have hsub : hobsonSum M (e - 1) (hder h) = ∑ j ∈ range (e / 2 + 1), hobsonCoeff M (e - 1) j •
      (normSq ^ ((M + 2 * j - (e - 1)) / 2) *
        (((e - 2 * j : ℕ) : MvPolynomial ι ℝ) * diag ((lap ^ j) h))) := by
    simp only [hobsonSum, diag_lap_pow_hder hh]
    refine sum_subset (range_subset_range.2 (by lia)) fun j hj hj' ↦ ?_
    rw [mem_range] at hj hj'
    rw [show e - 2 * j = 0 by lia, Nat.cast_zero, zero_mul, mul_zero, smul_zero]
  rw [hsub, hobsonSum, hobsonSum, mul_sum, smul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j hj ↦ hobsonCoeff_step _ _ (by rw [mem_range] at hj; lia) hpar

private theorem expect_mul_pairing_pow_eq (N : ℕ) :
    ∀ {e : ℕ} {h : MvPolynomial ι (MvPolynomial ι ℝ)}, h.IsHomogeneous e → Even (N + e) →
      Gaussian.expect (h * pairing ^ N) = hobsonSum N e h := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e h hh hN
    match N with
    | 0 =>
      rw [pow_zero, mul_one]
      exact expect_eq_hobsonSum_zero hh (by simpa using hN)
    | M + 1 =>
      rw [expect_mul_pairing_pow_succ, hobsonSum_succ hh hN]
      congr 1
      · rcases Nat.eq_zero_or_pos e with rfl | he
        · rw [hder_eq_zero hh, zero_mul, Gaussian.expect_zero]
          simp [hobsonSum]
        · obtain ⟨r, hr⟩ := hN
          exact ih M (by lia) (isHomogeneous_hder hh) ⟨r - 1, by lia⟩
      · rcases M with _ | M
        · simp
        · obtain ⟨r, hr⟩ := hN
          rw [Nat.add_sub_cancel, ih M (by lia) hh ⟨r - 1, by lia⟩]

/-- **Hobson's formula**, Gaussian form: for `h` homogeneous of degree `e` in `g` and `N + e`
even, `E_g[h(g) ⟨g, x⟩^N] = ∑_j N!/(2^t t! 2^j j!) |x|^{2t} (Δʲh)(x)`, `t = (N + 2j - e)/2`. -/
theorem expect_mul_pairing_pow {h : MvPolynomial ι (MvPolynomial ι ℝ)} {e : ℕ}
    (hh : h.IsHomogeneous e) {N : ℕ} (hN : Even (N + e)) :
    Gaussian.expect (h * pairing ^ N) =
      ∑ j ∈ range (e / 2 + 1), hobsonCoeff N e j •
        (normSq ^ ((N + 2 * j - e) / 2) * diag ((lap ^ j) h)) :=
  expect_mul_pairing_pow_eq N hh hN

end Reznick

namespace Gaussian

variable {ι : Type*} [Fintype ι]

/-- `(2m - 1)!! = (2m)!/(2^m m!)`. -/
theorem doubleFactorial_two_mul_sub_one_eq (m : ℕ) :
    ((2 * m - 1)‼ : ℝ) = (2 * m)! / (2 ^ m * m !) := by
  rw [eq_div_iff (by positivity), Nat.factorial_two_mul]
  push_cast
  ring

/-- **Gaussian moments of a linear form**: `E_g ⟨g, v⟩^{2t} = (2t - 1)!! ‖v‖^{2t}`. -/
theorem expect_pairing_pow (t : ℕ) :
    expect (pairing ^ (2 * t) : MvPolynomial ι (MvPolynomial ι ℝ)) =
      C ((2 * t - 1)‼ : ℝ) * (∑ i, X i ^ 2) ^ t := by
  have h := Reznick.expect_mul_pairing_pow (ι := ι) (isHomogeneous_one _ _) (N := 2 * t)
    (by simp)
  rw [one_mul] at h
  rw [h, doubleFactorial_two_mul_sub_one_eq]
  simp [Reznick.hobsonCoeff, Reznick.normSq, smul_eq_C_mul, Reznick.diag]

end Gaussian

end SoS
