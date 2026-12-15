/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.PairingSum
public import LeanPool.SharpSingularity.Section2.ThreeLines
public import LeanPool.SharpSingularity.Section2.Stirling
public import LeanPool.SharpSingularity.Prop14.Fourier

/-!
# The local kernel bound (9) in small modulus

For a degree-`d` pairing adjacency `A_N` on `N` vertices (`d ≥ 2`, `dN` even) and any modulus
`ℓ ≥ 1`,

  `E |ker_ℓ A_N| ≤ e (e√d)^N 2^(N + ℓ²)`.

In particular for `d = 3` and a prime `ℓ ≍ √N` this is the local bound (9),
`E |ker_ℓ A_N| ≤ C^N`. The proof is the type-sum argument of Section 2 with the group
`Γ = (ℤ/ℓ)²` and the bicharacter `W((x,y),(x',y')) = e_ℓ(xy' + x'y)`:

  `E|ker| = ℓ^{-N} ∑_{x,y} E e_ℓ(yᵀ A x) = ℓ^{-N} ∑_t E ∏_{stubs s} e_ℓ(y_{s} x_{σ s})`,

each word is bounded by the Cauchy estimate at radii `π_a^{1-1/d}` (`norm_pairingSum_le`),
`Λ_{1/d} ≤ 1` (`norm_bilinear_rpow_le`), the factorial ratio bound (`multinomial_ratio_le`),
and the words are summed by type (`sum_factorial_counts_le`).
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex

variable {n d : ℕ}

/-- The number of solutions of `A x ≡ 0 (mod ℓ)`. -/
noncomputable def kerCount (A : Matrix (Fin n) (Fin n) ℤ) (ℓ : ℕ) : ℕ :=
  Nat.card {x : Fin n → ZMod ℓ // A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ x = 0}

theorem pairMat_mulVec {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n × Fin d))
    (x : Fin n → R) (u : Fin n) :
    ((pairMat σ).map (Int.cast : ℤ → R) *ᵥ x) u = ∑ i, x (σ (u, i)).1 := by
  classical
  simp only [mulVec, dotProduct, map_apply, pairMat, pairAdj, Finset.card_filter]
  push_cast
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [Prod.ext_iff, ite_and, Finset.sum_ite_eq]

theorem dotProduct_pairMat {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n × Fin d))
    (x y : Fin n → R) :
    y ⬝ᵥ ((pairMat σ).map (Int.cast : ℤ → R) *ᵥ x) = ∑ s : Fin n × Fin d, y s.1 * x (σ s).1 := by
  simp only [dotProduct, pairMat_mulVec, mul_sum]
  rw [Fintype.sum_prod_type]

variable {ℓ : ℕ} [NeZero ℓ]

theorem kerCount_mul_pow (A : Matrix (Fin n) (Fin n) ℤ) :
    ((kerCount A ℓ : ℕ) : ℂ) * (ℓ : ℂ) ^ n =
      ∑ x : Fin n → ZMod ℓ, ∑ y : Fin n → ZMod ℓ, eM ℓ (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ x))
        := by
  classical
  simp_rw [sum_eM_dotProduct]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold kerCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of occurrences of the label `a` in the word `t`. -/
def cnt {Γ : Type*} [DecidableEq Γ] (t : Fin n → Γ) (a : Γ) : ℕ :=
  (univ.filter fun u => t u = a).card

theorem card_filter_stub {Γ : Type*} [DecidableEq Γ] (t : Fin n → Γ) (a : Γ) :
    (univ.filter fun s : Fin n × Fin d => t s.1 = a).card = d * cnt t a := by
  have : (univ.filter fun s : Fin n × Fin d => t s.1 = a) =
      (univ.filter fun u => t u = a) ×ˢ (univ : Finset (Fin d)) := by
    ext s; simp
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]
  rfl

theorem sum_cnt {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (t : Fin n → Γ) :
    ∑ a, cnt t a = n := by
  unfold cnt
  rw [← card_eq_sum_card_fiberwise (fun u _ => mem_univ (t u)), card_univ, Fintype.card_fin]

theorem card_supp_cnt_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (t : Fin n → Γ) :
    (univ.filter fun a => cnt t a ≠ 0).card ≤ n := by
  calc (univ.filter fun a => cnt t a ≠ 0).card ≤ (univ.image t).card := by
        refine card_le_card fun a ha => ?_
        rw [mem_filter] at ha
        obtain ⟨u, hu⟩ := card_ne_zero.mp ha.2
        rw [mem_filter] at hu
        exact mem_image.mpr ⟨u, mem_univ _, hu.2⟩
    _ ≤ univ.card := card_image_le
    _ = n := by rw [card_univ, Fintype.card_fin]

/-- The bicharacter on `(ℤ/ℓ)²` as a product of two half-characters. -/
noncomputable def halfChar (ℓ : ℕ) [NeZero ℓ] (a b : ZMod ℓ × ZMod ℓ) : ℂ := eM ℓ (a.2 * b.1)

theorem norm_eM (t : ZMod ℓ) : ‖eM ℓ t‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem eM_star (t : ZMod ℓ) : star (eM ℓ t) = eM ℓ (-t) := by
  rw [AddChar.map_neg_eq_conj]
  rfl

theorem sum_eM_mul (c : ZMod ℓ) : ∑ x : ZMod ℓ, eM ℓ (x * c) = if c = 0 then (ℓ : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar ℓ), ZMod.card]
  split_ifs <;> simp

theorem halfChar_orth (a a' : ZMod ℓ × ZMod ℓ) :
    ∑ b, halfChar ℓ a b * halfChar ℓ b a * star (halfChar ℓ a' b * halfChar ℓ b a') =
      if a = a' then (Fintype.card (ZMod ℓ × ZMod ℓ) : ℂ) else 0 := by
  classical
  unfold halfChar
  have h : ∀ b : ZMod ℓ × ZMod ℓ, eM ℓ (a.2 * b.1) * eM ℓ (b.2 * a.1) *
      star (eM ℓ (a'.2 * b.1) * eM ℓ (b.2 * a'.1)) =
      eM ℓ (b.1 * (a.2 - a'.2)) * eM ℓ (b.2 * (a.1 - a'.1)) := by
    intro b
    rw [star_mul', eM_star, eM_star, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul, sum_eM_mul]
  rw [Fintype.card_prod, ZMod.card]
  rcases a with ⟨a1, a2⟩
  rcases a' with ⟨b1, b2⟩
  simp only [sub_eq_zero, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem norm_halfChar_mul (a b : ZMod ℓ × ZMod ℓ) : ‖halfChar ℓ a b * halfChar ℓ b a‖ ≤ 1 := by
  unfold halfChar
  rw [norm_mul, norm_eM, norm_eM, mul_one]

theorem card_pairings_mul (N : ℕ) (hN : Even (N * d)) :
    ((pairings N d).card : ℝ) * (((N * d) / 2).factorial * 2 ^ ((N * d) / 2) : ℝ) =
      ((N * d).factorial : ℝ) := by
  rw [card_pairings]
  obtain ⟨m, hm⟩ := hN
  have h2 : N * d = 2 * m := by omega
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  unfold pairCount
  rw [ite_eq_left ⟨m, by omega⟩]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  · have hfac : (2 * m).factorial = (2 * m).doubleFactorial * (2 * m - 1).doubleFactorial := by
      have := Nat.factorial_eq_mul_doubleFactorial (2 * m - 1)
      rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
    rw [hfac, Nat.doubleFactorial_two_mul]
    push_cast
    ring

/-- The factorial ratio for one word, from `multinomial_ratio_le`. -/
theorem ratio_word_bound {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (hd : 2 ≤ d) {N : ℕ}
    (hN0 : 0 < N) (t : Fin N → Γ) :
    (∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) /
        ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a) ≤
      Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ N *
        ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) := by
  have hsum := sum_cnt t
  have h := multinomial_ratio_le (cnt t) d (by omega) (by rw [hsum]; exact hN0)
  rw [hsum, mul_comm d N] at h
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hP : 0 < ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a) := by
    refine prod_pos fun a _ => ?_
    rcases Nat.eq_zero_or_pos (cnt t a) with h0 | h0
    · rw [h0, mul_zero, pow_zero]; exact one_pos
    · exact pow_pos (by positivity) _
  have hY : 0 < (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) := by positivity
  have hk : (Real.exp 1 * Real.sqrt d) ^ (univ.filter fun a => cnt t a ≠ 0).card ≤
      (Real.exp 1 * Real.sqrt d) ^ N := by
    refine pow_le_pow_right₀ ?_ (card_supp_cnt_le t)
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
    nlinarith
  rw [div_le_iff₀ hP]
  have hX : (∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) =
      ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (((N.factorial : ℝ) / ∏ a, ((cnt t a).factorial : ℝ)) *
          ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ))) := by
    have : (0 : ℝ) < ∏ a, ((cnt t a).factorial : ℝ) := by positivity
    field_simp
  rw [hX]
  calc ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (((N.factorial : ℝ) / ∏ a, ((cnt t a).factorial : ℝ)) *
          ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ)))
      ≤ ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ (univ.filter fun a => cnt t a ≠ 0).card *
          ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a)) :=
        mul_le_mul_of_nonneg_left h hY.le
    _ ≤ ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ)) *
        (Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ N *
          ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a)) := by
        refine mul_le_mul_of_nonneg_left ?_ hY.le
        refine mul_le_mul_of_nonneg_right ?_ hP.le
        exact mul_le_mul_of_nonneg_left hk (Real.exp_pos 1).le
    _ = _ := by ring

/-- **One word.** The pairing average of `∏_s e_ℓ(y_s x_{σ s})` is at most
`ℓ^N ∏(d n_a)!/(dN)! / ∏ π_a^{(d-1) n_a}`. -/
theorem word_bound (hd : 2 ≤ d) {N : ℕ} (hN0 : 0 < N) (hN : Even (N * d))
    (t : Fin N → ZMod ℓ × ZMod ℓ) :
    ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, halfChar ℓ (t s.1) (t (σ s).1)‖ /
        (pairings N d).card ≤
      (ℓ : ℝ) ^ N * ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) /
        ∏ a, ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a)) := by
  classical
  set π : ZMod ℓ × ZMod ℓ → ℝ := fun a => (cnt t a : ℝ) / N with hπ
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hπ0 : ∀ a, 0 ≤ π a := fun a => by positivity
  have hπ1 : ∑ a, π a = 1 := by
    simp only [hπ, ← sum_div]
    rw [← Nat.cast_sum, sum_cnt, div_self hN0'.ne']
  set ρ : ZMod ℓ × ZMod ℓ → ℝ := fun a => π a ^ (1 - 1 / (d : ℝ)) with hρ
  set M : ℕ := Fintype.card (ZMod ℓ × ZMod ℓ)
  have hM : (M : ℝ) = (ℓ : ℝ) ^ 2 := by
    simp only [M, Fintype.card_prod, ZMod.card]; push_cast; ring
  set B : ℝ := (M : ℝ) ^ (1 / (d : ℝ))
  have hB : ∀ ζ : ZMod ℓ × ZMod ℓ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, halfChar ℓ a b * halfChar ℓ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ B := by
    intro ζ hζ
    have := norm_bilinear_rpow_le (fun a b => halfChar ℓ a b * halfChar ℓ b a)
      norm_halfChar_mul halfChar_orth π hπ0 hπ1 (1 / (d : ℝ)) (by positivity)
      (by rw [div_le_div_iff₀ hd0 (by norm_num)]; norm_cast; omega) ζ hζ
    convert this using 6 with a _ b _
    simp only [hρ]
    rw [← Real.mul_rpow (hπ0 a) (hπ0 b)]
  have hρpos : ∀ s : Fin N × Fin d, 0 < ρ (t s.1) := by
    intro s
    have : 0 < cnt t (t s.1) := card_pos.mpr ⟨s.1, by simp⟩
    exact Real.rpow_pos_of_pos (by positivity) _
  have key := norm_pairingSum_le (S := Fin N × Fin d) (fun s => t s.1) (halfChar ℓ) ρ
    (fun a => Real.rpow_nonneg (hπ0 a) _) hρpos B hB
  simp only [card_filter_stub, Fintype.card_prod, Fintype.card_fin] at key
  -- simplify the right-hand side
  set m := N * d / 2 with hmdef
  have hm2 : 2 * m = N * d := by obtain ⟨k, hk⟩ := hN; omega
  have hBm : B ^ m = (ℓ : ℝ) ^ N := by
    have hB0 : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hBd : B ^ d = (ℓ : ℝ) ^ 2 := by
      simp only [B, one_div]
      rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega), hM]
    refine (pow_left_inj₀ (pow_nonneg hB0 m) (by positivity) (by omega : d ≠ 0)).mp ?_
    rw [← pow_mul, mul_comm m d, pow_mul, hBd, ← pow_mul, ← pow_mul]
    congr 1
  have hρpow : ∀ a, ρ a ^ (d * cnt t a) = ((cnt t a : ℝ) / N) ^ ((d - 1) * cnt t a) := by
    intro a
    simp only [hρ, hπ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    field_simp
    push_cast
    ring
  simp only [hρpow, hBm] at key
  have hP := card_pairings_mul (d := d) N hN
  have hPpos : (0 : ℝ) < (pairings N d).card := by
    rw [card_pairings]; exact_mod_cast pairCount_pos hN
  have hfac : (0 : ℝ) < (m.factorial * 2 ^ m : ℝ) := by positivity
  rw [div_le_iff₀ hPpos]
  refine (show ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, halfChar ℓ (t s.1) (t (σ s).1)‖ ≤ _
    from key).trans (le_of_eq ?_)
  rw [← hP]
  field_simp
  rw [← hmdef]
  ring

/-- **The local kernel bound** (9) in small modulus:
`E |ker_ℓ A_N| ≤ e (e√d)^N 2^(N + ℓ²)` for degree-`d` pairings, `d ≥ 2`. -/
theorem kernel_bound (hd : 2 ≤ d) {N : ℕ} (hN0 : 0 < N) (hN : Even (N * d)) :
    pairExp N d (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) ≤
      Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ N * 2 ^ (N + ℓ ^ 2) := by
  classical
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hPpos : (0 : ℝ) < (pairings N d).card := by
    rw [card_pairings]; exact_mod_cast pairCount_pos hN
  set K : ℝ := Real.exp 1 * (Real.exp 1 * Real.sqrt d) ^ N
  -- each pairing: `|ker| = ℓ^{-N} ∑_t ∏_s halfChar`
  have hker : ∀ σ : Equiv.Perm (Fin N × Fin d), ((kerCount (pairMat σ) ℓ : ℕ) : ℂ) =
      ((ℓ : ℂ) ^ N)⁻¹ * ∑ t : Fin N → ZMod ℓ × ZMod ℓ,
        ∏ s : Fin N × Fin d, halfChar ℓ (t s.1) (t (σ s).1) := by
    intro σ
    have h := kerCount_mul_pow (ℓ := ℓ) (pairMat σ)
    have hℓ : (ℓ : ℂ) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))
    rw [eq_inv_mul_iff_mul_eq₀ hℓ, mul_comm, h]
    simp_rw [dotProduct_pairMat, addChar_map_sum]
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ fun p => ?_)
    rfl
  -- the expectation
  have hE : ((pairExp N d (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) : ℝ) : ℂ) =
      ((ℓ : ℂ) ^ N)⁻¹ * ∑ t : Fin N → ZMod ℓ × ZMod ℓ,
        (∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, halfChar ℓ (t s.1) (t (σ s).1)) /
          (pairings N d).card := by
    unfold pairExp
    push_cast
    simp_rw [hker]
    rw [← mul_sum, sum_comm, mul_div_assoc, sum_div]
  have hnn : 0 ≤ pairExp N d (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) :=
    pairExp_nonneg fun σ => Nat.cast_nonneg _
  calc pairExp N d (fun σ => (kerCount (pairMat σ) ℓ : ℝ))
      = ‖((pairExp N d (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ ≤ ((ℓ : ℝ) ^ N)⁻¹ * ∑ t : Fin N → ZMod ℓ × ZMod ℓ,
          ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, halfChar ℓ (t s.1) (t (σ s).1)‖ /
            (pairings N d).card := by
        rw [hE, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
        refine sum_congr rfl fun t _ => ?_
        rw [norm_div, Complex.norm_natCast]
    _ ≤ ((ℓ : ℝ) ^ N)⁻¹ * ∑ t : Fin N → ZMod ℓ × ZMod ℓ, (ℓ : ℝ) ^ N *
          (K * ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
        refine (word_bound hd hN0 hN t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact ratio_word_bound hd hN0 t
    _ = K * ∑ t : Fin N → ZMod ℓ × ZMod ℓ,
          (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) := by
        rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, mul_sum]
    _ ≤ K * 2 ^ (N + ℓ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sum_factorial_counts_le (Γ := ZMod ℓ × ZMod ℓ) N
        rw [Fintype.card_prod, ZMod.card, ← pow_two] at this
        exact this

/-- **The local bound (9) in degree three**: for `ℓ² ≤ 4N` (e.g. a prime `ℓ ∈ [√N, 2√N]`),
`E |ker_ℓ A_N| ≤ C^N` with `C = 2^5 e^2 √3`. -/
theorem kernel_bound_three {N : ℕ} (hN0 : 0 < N) (hN : Even (N * 3)) (hℓ : ℓ ^ 2 ≤ 4 * N) :
    pairExp N 3 (fun σ => (kerCount (pairMat σ) ℓ : ℝ)) ≤
      (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ N := by
  refine (kernel_bound (d := 3) (by norm_num) hN0 hN).trans ?_
  have h2 : (2 : ℝ) ^ (N + ℓ ^ 2) ≤ 2 ^ (5 * N) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he : Real.exp 1 ≤ (Real.exp 1) ^ N := by
    calc Real.exp 1 = Real.exp 1 ^ 1 := (pow_one _).symm
      _ ≤ Real.exp 1 ^ N := pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hN0
  calc Real.exp 1 * (Real.exp 1 * Real.sqrt 3) ^ N * 2 ^ (N + ℓ ^ 2)
      ≤ Real.exp 1 ^ N * (Real.exp 1 * Real.sqrt 3) ^ N * 2 ^ (5 * N) := by
        gcongr
    _ = (2 ^ 5 * Real.exp 1 ^ 2 * Real.sqrt 3) ^ N := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        ring

end SharpSingularity
