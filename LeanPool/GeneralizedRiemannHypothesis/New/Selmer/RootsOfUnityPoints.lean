/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.NumberTheory.Valuation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Roots of unity keeping polynomial valuations low, in any degree. One polynomial in the values of
a twist on tame inertia bounds the twisted Selmer length at all points and is sharp at a chosen one,
and finitely many integral polynomials of any degree that are little divisible at points near 1 stay
so at powers of one tuple of ℓ-power roots of unity, which then defines the twist. A degree-free
bound at some ℓ-power root of unity for one element is known and the determinant step is base change
of Fitting ideals. Related work: Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Serban, An
infinitesimal p-adic multiplicative Manin–Mumford conjecture, 2018; Kurihara, The structure of
Selmer groups of elliptic curves and modular symbols, 2014.

This file: ℓ-power roots of unity keep valuations of polynomials of any degree low. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Polynomial Filter Finset Real IsUltrametricDist NeZero Function Fint CoeffRing
variable {ℓ} [p : ThePrime ℓ] {κ : Type}

private lemma root_product_division [Fintype κ] (O : CoeffRing ℓ)
    (j a : ℕ) (η : ↑O) (hη : IsPrimitiveRoot η (ℓ ^ j.succ))
    (F Q : κ → O.val[X]) (hQ : ∀ k, ∏ i, F i = F k * Q k) (k : ℕ → κ) :
    let roots := range (ℓ ^ j.succ)
    let factor (i : ℕ) := X - C (η ^ i - 1)
    ∃ S : O.val[X],
      (∑ i ∈ roots, ∏ t ∈ roots.erase i, factor t) =
        C ((ℓ : ↑O) ^ j.succ) * (X - C (-1)) ^ (ℓ ^ j.succ - 1) ∧
      (∑ i ∈ roots, (∏ t ∈ roots.erase i, factor t) *
        (C ((F (k i)).eval (η ^ i - 1)) * Q (k i)) ^ (a * j.succ)) -
        (∑ i ∈ roots, ∏ t ∈ roots.erase i, factor t) * (∏ i, F i) ^ (a * j.succ) =
        (∏ i ∈ roots, factor i) * S := by
  dsimp only
  have derivative := congr(($(X_pow_sub_C_eq_prod hη one_le (one_pow _)).comp
    (X - C (-1))).derivative).symm
  choose S quotient using (range (ℓ ^ j.succ)).dvd_sum fun i hi ↦
    prod_erase_mul _ (fun i ↦ X - C (η ^ i - 1)) hi ▸
      mul_dvd_mul_left _ ((sub_mul _ (F (k i)) _ ▸
        (dvd_modByMonic_sub ..).mul_right (Q (k i))).trans
          (sub_dvd_pow_sub_pow _ _ (a * j.succ)))
  refine ⟨S, ?_, ?_⟩
  · simpa [-map_neg, -map_sub, -map_pow, Polynomial.prod_comp, sub_sub, ← map_add,
      derivative_prod_finset, derivative_pow, neg_add_eq_sub] using derivative
  · simpa [-map_neg, -map_sub, -map_pow, modByMonic_X_sub_C_eq_C_eval, ← hQ, mul_sub,
      ← sum_mul] using quotient

/-- Fix 0 < r < 1 with |ℓ| < r^{ℓ−1} and finitely many y_k > 0. For large N, then large O:
polynomials F_k over O of any degree with Gauss norm of radius r at least y_k have all
|F_k(ζ − 1)| ≥ r y_k for one ζ ∈ O, ζ^{ℓ^N} = 1. -/
lemma exists_root_of_unity_eval_large [Finite κ] (y : κ → ℝ) {r} (hy :
  ∀ k, 0 < y k) (h0 : 0 < r) (h1 : r < 1)
  (e : ‖(ℓ : PadicAlgCl ℓ)‖ < r ^ (ℓ - 1)) : ∀ᶠ N in atTop, ∀ᶠ O : CoeffRing ℓ in atTop, ∀ F : κ →
  O.val[X], (∀ k, ∃ i, y k ≤ ‖((F k).coeff i).val‖ * r ^ i) → ∃ ζ : ↑O, ζ ^ ℓ ^ N = 1 ∧ ∀ k,
      r * y k ≤
  ‖((F k).eval (ζ - 1)).val‖ := by
  let _ := Fintype.ofFinite κ
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (by simp [ne] : 0 < ‖(ℓ : PadicAlgCl ℓ)‖) h1
  have divergent := tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const_of_neg (log_neg h0 h1)
  refine (divergent.eventually_lt_atBot ((a : ℝ) * (∏ k, y k).log)).mono fun N J ↦ ?_
  have roots := Eventually.all (fun j : range N ↦ eventually_primitiveRoot (ℓ ^ j.val.succ))
  refine roots.mono fun O η ↦ ?_
  intro F h
  contrapose! J
  let ρ j := r ^ (↑(ℓ ^ j) : ℝ)⁻¹
  let ⟨m, ρ1⟩ : Monotone ρ ∧ ∀ j, ρ j ≤ 1 := by
    simp only [Monotone, Nat.cast_pow, rpow_le_rpow_left_iff_of_base_lt_one,
      rpow_le_one_iff_of_pos, inv_nonpos, inv_nonneg, Nat.cast_nonneg, pow_nonneg, and_true,
      ρ, h0, h1]
    bound [pos ℓ]
  let g j := (@gaussNorm_isAbsoluteValue (ρ j) O _ (.comp (NormedField.toAbsoluteValue _)
    O.val.subtype_injective) isNonarchimedean_norm (by bound)).toAbsoluteValue
  have U {j F x} : g j F ≤ x ↔ ∀ i, ‖(F.coeff i).val‖ * _ ≤ x := ⟨swap (F.le_gaussNorm _
    (by bound) · |>.trans), (exists_eq_gaussNorm ..).choose_spec.trans_le ∘ (· _)⟩
  have G k t : y k ≤ g t (F k) := (h k).rec (by grw [← U.1 le_rfl ·, ← m bot_le]; simp [ρ])
  choose Q hQ using (dvd_prod_of_mem F <| mem_univ ·)
  have Z t : 0 < ∏ k, g t (F k) := prod_pos (by grind)
  grw [sum_mul, ← sum_le_sum fun j _ ↦ ?_, sum_range_sub' fun j ↦ a * (∏ k, g j (F k)).log, ← G,
    U.2 (by bound)]
  on_goal 5 =>
    simp only [one_div, tsub_le_iff_right]
  on_goal 4 =>
    simp only [mem_univ, imp_self, implies_true, prod_pos, hy]
  on_goal 3 =>
    simp only [mem_univ, le_of_lt, imp_self, implies_true, hy]
  on_goal 2 =>
    simp only [Z]
  on_goal 1 =>
    simp only [prod_const_one, log_one, mul_zero, sub_zero, Std.le_refl]
  choose η hη using η ⟨j, ‹_›⟩
  choose k u using fun i ↦ J (η ^ i) (by grind [hη.pow_eq_one_iff_dvd, pow_dvd_pow, =_ pow_mul])
  obtain ⟨S, W, s⟩ := root_product_division O j a η hη F Q hQ k
  have K t (ht : j ≤ t) :
      g t S = (ρ t ^ ℓ ^ j.succ)⁻¹ *
        (‖(ℓ : PadicAlgCl ℓ)‖ ^ j.succ * (∏ k, g t (F k)) ^ (a * j.succ)) := by
    let factor (i : ℕ) : O.val[X] := X - C (η ^ i - 1)
    let indices := range (ℓ ^ j.succ)
    let residues (i : ℕ) : O.val[X] := C ((F (k i)).eval (η ^ i - 1)) * Q (k i)
    let product : O.val[X] := ∏ k, F k
    let sumFactors : O.val[X] := ∑ i ∈ indices, ∏ t ∈ indices.erase i, factor t
    let first : O.val[X] := ∑ i ∈ indices, (∏ t ∈ indices.erase i, factor t) *
      residues i ^ (a * j.succ)
    let second : O.val[X] := sumFactors * product ^ (a * j.succ)
    have n : IsNonarchimedean (g t) := isNonarchimedean_gaussNorm _ isNonarchimedean_norm (by bound)
    have linear (b : O.val) : g t (X - C b) = ‖b.val‖ ⊔ ρ t :=
      eq_of_forall_ge_iff (by
        intro x
        rw [U, ← Nat.and_forall_add_one, ← Nat.and_forall_add_one]
        simp only [AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, coeff_X,
          AddSubgroupClass.coe_sub, ↓reduceIte, coeff_C_zero, pow_zero, mul_one, coeff_C_succ,
          sub_zero, OneMemClass.coe_one, norm_one, zero_add, pow_one, one_mul, sup_le_iff]
        simp only [zero_ne_one, ↓reduceIte, ZeroMemClass.coe_zero, zero_sub, norm_neg,
          Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, norm_zero, zero_mul,
          forall_const, and_congr_right_iff, and_iff_left_iff_imp]
        exact fun hb _ => (norm_nonneg b.val).trans hb)
    have constantNorm (b : O.val) : g t (C b) = ‖b.val‖ := gaussNorm_C ..
    have belowRadius i := (norm_pow_sub_one_le_norm_sub_one (norm_le_one η) i).trans
      ((lt_of_pow_lt_pow_left₀ _ (by bound) (by rwa [norm_zeta_sub_one_pow (by simpa),
        Nat.totient_prime_pow_succ p.out, pow_mul,
          rpow_inv_natCast_pow h0.le out])).le.trans (m ht))
    have factorNorm i : g t (factor i) = ρ t := by
      change g t (X - C (η ^ i - 1)) = ρ t
      rw [linear]
      exact sup_eq_right.mpr (by simpa using belowRadius i)
    have derivativeNorm : g t sumFactors = ‖(ℓ : PadicAlgCl ℓ)‖ ^ j.succ := by
      change g t (∑ i ∈ indices, ∏ t ∈ indices.erase i, factor t) = _
      have oneNorm : g t (X - C (-1 : O.val)) = 1 := by
        rw [linear]
        have coeNegOne : ((-1 : O.val) : PadicAlgCl ℓ) = -1 := by simp
        rw [coeNegOne, norm_neg, norm_one, sup_eq_left.mpr (ρ1 t)]
      rw [W]
      simp only [map_mul, map_pow, oneNorm, one_pow, mul_one, constantNorm]
      exact congrArg (fun v : PadicAlgCl ℓ ↦ ‖v‖ ^ j.succ) (map_natCast O.val.subtype ℓ)
    have secondNorm : g t second =
        ‖(ℓ : PadicAlgCl ℓ)‖ ^ j.succ * (∏ k, g t (F k)) ^ (a * j.succ) := by
      simp only [second, product, map_mul, map_pow, map_prod, derivativeNorm]
    have residueBound i : g t (residues i) ≤ r * g t product := by
      change g t (C ((F (k i)).eval (η ^ i - 1)) * Q (k i)) ≤ r * g t (∏ k, F k)
      rw [map_mul, constantNorm, hQ (k i), map_mul, ← mul_assoc]
      gcongr
      exact (u i).le.trans (mul_le_mul_of_nonneg_left (G _ _) h0.le)
    have strict i : g t ((∏ x ∈ indices.erase i, factor x) * residues i ^ (a * j.succ)) <
        g t second := by
      rw [map_mul, map_prod, map_pow, secondNorm]
      simp only [factorNorm, prod_const]
      grw [pow_le_one₀ (by bound) (ρ1 t), one_mul, residueBound,
        mul_pow, pow_mul r, ha]
      all_goals
        first
        | exact pow_pos (by simpa only [product, map_prod] using Z t) _
        | simp only [product, map_prod]; exact le_rfl
    have firstSmall : g t first < g t second := by
      refine (n.apply_sum_le_sup (g := fun i ↦
        (∏ x ∈ indices.erase i, factor x) * residues i ^ (a * j.succ)) ?_).trans_lt ?_
      · exact ⟨0, mem_range.mpr (pow_pos (pos ℓ) _)⟩
      · exact (Finset.sup'_lt_iff ..).mpr fun i _ ↦ strict i
    have equality : g t ((∏ i ∈ indices, factor i) * S) = g t second := by
      rw [← s]
      rw [sub_eq_add_neg]
      change g t (first + -second) = g t second
      have remains : g t first < g t (-second) := by
        rw [map_neg_eq_map]
        exact firstSmall
      rw [n.add_eq_right_of_lt (map_neg_eq_map _) remains, map_neg_eq_map]
    apply (eq_inv_mul_iff_mul_eq₀ (by positivity)).2
    simpa [indices, factorNorm, secondNorm, mul_comm] using equality
  have radiusPos t : 0 < ρ t := rpow_pos_of_pos h0 _
  have primeNormPos : 0 < ‖(ℓ : PadicAlgCl ℓ)‖ := by simp [ne]
  have logNorm t (ht : j ≤ t) :
      log (g t S) = -(ℓ ^ j.succ : ℝ) * log (ρ t) + (j.succ : ℝ) *
        log ‖(ℓ : PadicAlgCl ℓ)‖ + (a * j.succ : ℕ) * log (∏ k, g t (F k)) := by
    have radiusPowerPos := pow_pos (radiusPos t) (ℓ ^ j.succ)
    have primePowerPos := pow_pos primeNormPos j.succ
    have productPowerPos := pow_pos (Z t) (a * j.succ)
    rw [K t ht, log_mul (inv_ne_zero radiusPowerPos.ne')
      (mul_ne_zero primePowerPos.ne' productPowerPos.ne'), log_inv,
      log_mul primePowerPos.ne' productPowerPos.ne', log_pow, log_pow, log_pow]
    push_cast
    ring
  have normPos : 0 < g j S := by
    rw [K j le_rfl]
    exact mul_pos (inv_pos.mpr (pow_pos (radiusPos j) _))
      (mul_pos (pow_pos primeNormPos _) (pow_pos (Z j) _))
  have comparison := log_le_log normPos ((@U j S _).2 (by grw [m j.le_succ, ← U]))
  rw [logNorm j le_rfl, logNorm j.succ j.le_succ] at comparison
  have pcast : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne ℓ)
  have here : (ℓ ^ j.succ : ℝ) * log (ρ j) = (ℓ : ℝ) * log r := by
    rw [show log (ρ j) = (ℓ ^ j : ℝ)⁻¹ * log r by simp [ρ, log_rpow, h0]]
    rw [pow_succ]
    field_simp [pow_ne_zero j pcast]
  have next : (ℓ ^ j.succ : ℝ) * log (ρ j.succ) = log r := by
    rw [show log (ρ j.succ) = (ℓ ^ j.succ : ℝ)⁻¹ * log r by simp [ρ, log_rpow, h0]]
    field_simp [pow_ne_zero j.succ pcast]
  rw [neg_mul, neg_mul, here, next] at comparison
  have lowerPrime : (2 : ℝ) ≤ ℓ := by exact_mod_cast p.out.two_le
  have multiplied := mul_le_mul_of_nonpos_right (show (1 : ℝ) ≤ ℓ - 1 by linarith)
    (log_neg h0 h1).le
  have divided :
      (a : ℝ) * log (∏ k, g j (F k)) - a * log (∏ k, g (j + 1) (F k)) ≤
        log r / (j + 1) := by
    apply (le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)).mpr
    push_cast at comparison
    linarith only [comparison, multiplied]
  rw [inv_mul_eq_div]
  linarith only [divided]

/-- Fix δ > 0, m, L, a, q and finitely many bounds B_k. For large N, then large O: given F_{k,d}
(1 ≤ d ≤ m) in ≤ q variables with valuation ≤ B_k at points u_{k,d}, ℓ ∣ (u − 1)^a coordinatewise,
and monic D_n of total degree ≤ L, some tuple ζ in O of ℓ^N-th roots of unity has
v(F_{k,d}(ζ^d)) ≤ δ + B_k and all v(D_n(ζ_j)) ≤ δ.

Roots of unity keeping polynomial valuations low, in any degree. -/
lemma exists_roots_of_unity_ellVal_le [Finite κ] {δ : NNReal} (hδ : 0 < δ) (m L a q : ℕ) (B : κ →
  NNReal) : ∀ᶠ N in atTop, ∀ᶠ O : CoeffRing ℓ in atTop, ∀ (σ T : Type) [Fintype σ] [Fintype T],
  Fintype.card σ ≤ q → ∀ (D : T → O.val[X]) (F : κ × Set.Icc 1 m → MvPolynomial σ _) (u : _ → _ →
      ↑O),
  (∀ n, (D n).Monic) → ∑ n, (D n).natDegree ≤ L → (∀ k j, ↑ℓ ∣ (u k j - 1) ^ a) → (∀ k,
  ellVal ((F k).eval (u k)).val ≤ B k.1) → ∃ ζ : σ → ↑O,
  (∀ k, ellVal ((F k).eval (ζ · ^ k.2.val)).val ≤
  ↑(δ + B k.1)) ∧ ∀ j, ζ j ^ ℓ ^ N = 1 ∧ ∀ n, ellVal ((D n).eval (ζ j)).val ≤ δ := by
  choose r r0 e r1 using exists_pow_btwn (x := ‖(ℓ : PadicAlgCl ℓ)‖ ⊔ ℓ ^ (-δ.toReal)) (q + L + ℓ +
    m * a).succ_ne_zero (by simp [norm_p_lt_one, rpow_lt_one_iff, Fact.out, *]) one_pos
  replace r1 := (pow_lt_one_iff_of_nonneg r0.le (Nat.succ_ne_zero _)).1 r1
  have R n (h : n ≤ _ := by grind) := max_lt_iff.1 (e.trans_le (pow_le_pow_of_le_one r0.le r1.le h))
  refine .mono (.all fun n : Set.Iic q ↦ exists_root_of_unity_eval_large (Option.rec (r ^ L) fun k :
    κ × Set.Icc 1 m ↦ ℓ ^ (-B k.1 : ℝ) * r ^ n.val) (by rintro ⟨⟩ <;> bound [pos ℓ]) r0 r1 (R _).1)
    fun N Y ↦ .mono (.all Y) fun O Y σ T _ _ hq D F u hD hL hu hB ↦ ?_
  let good (ζ : σ → ↑O) (j : σ) := ζ j ^ ℓ ^ N = 1 ∧ ∀ n, ellVal ((D n).eval (ζ j)).val ≤ δ
  have result : ∃ ζ : σ → ↑O,
      (∀ k, ℓ ^ (-B k.1 : ℝ) * r ^ #(univ : Finset σ) ≤
        ‖((F k).eval ((univ : Finset σ).piecewise (ζ · ^ k.2.val) (u k))).val‖) ∧
      ∀ j ∈ (univ : Finset σ), good ζ j := by
    refine (univ : Finset σ).induction_on
      (motive := fun s ↦ ∃ ζ : σ → ↑O, (∀ k, ℓ ^ (-B k.1 : ℝ) * r ^ #s ≤
        ‖((F k).eval (s.piecewise (ζ · ^ k.2.val) (u k))).val‖) ∧ ∀ j ∈ s, good ζ j)
      ⟨1, by simp [← ellVal_le_iff, *]⟩ fun j s outside ⟨ζ, H, h⟩ ↦ ?_
    have p d x y (h : x ^ d = (y j).val) G : (MvPolynomial.eval y G : ↑O).val = aeval (x - 1)
      (G.aeval fun i ↦ ite (i = j) ((1 + X) ^ d) (C (y i))) := by
      apply G.induction_on <;> simp +contextual [*, apply_ite]
    choose z Z W using Y ⟨_, s.card_le_univ.trans hq⟩
      (Option.rec (taylor 1 (univ.prod D)) _) (·.rec
      ⟨(univ.prod D).natDegree, by simp [leadingCoeff_prod, natDegree_prod_le, hL.trans',
      pow_le_pow_iff_right_of_lt_one₀, *]⟩ fun k ↦ (not_forall₂.1
      (mt (pow_le_norm_aeval ((X ^ k.2.val - C (u k j).val) ^ a) (O.val.val 1) r0.le)
      (by simpa [leadingCoeff_X_pow_sub_C k.2.property.1, norm_sub_rev]
      using ((dvd_iff_norm_le ..).1 (hu ..)).trans_lt (R _ (by grw [k.2.property.2]; lia)).1))).rec
      fun w ⟨hw, W⟩ ↦ (exists_norm_finsetSum_le ..).imp fun i h ↦ by
        have normBound : ‖w - 1‖ ≤ r := (lt_of_not_ge (by simpa [norm_sub_rev] using W)).le
        have root : (w ^ k.2.val - (u k j).val) ^ a = 0 := by
          simpa only [Polynomial.IsRoot, eval_pow, eval_sub, eval_X, eval_C]
            using isRoot_of_mem_roots hw
        have equation : w ^ k.2.val = (u k j).val := sub_eq_zero.mp (eq_zero_of_pow_eq_zero root)
        have evaluate := p k.2.val w (s.piecewise (ζ · ^ k.2.val) (u k))
          (by simpa [outside] using equation) (F k)
        dsimp only
        grw [H, evaluate, aeval_eq_sum_range, h.2, O.val.smul_def]
        simp only [smul_eq_mul, norm_mul, norm_pow]
        gcongr)
    have V n := ellVal_le_iff.2 <| ((dvd_iff_norm_le ..).1 (eval_dvd (dvd_prod_of_mem D
      (mem_univ n)))).trans' (by grw [(R L.succ).2, pow_succ', W none, taylor_eval_sub])
    refine ⟨update ζ j z, fun k ↦ ?_, by grind⟩
    simpa +contextual [pow_succ, mul_rotate' r, p k.2 z, piecewise, *] using
      (W k).trans congr(‖$(aeval_algebraMap_apply _ (z - 1) _)‖).ge
  obtain ⟨ζ, boundOnPolynomials, properties⟩ := result
  refine ⟨ζ, ?_, fun j ↦ properties j (mem_univ j)⟩
  intro k
  have primePositive : (0 : ℝ) < ℓ := by exact_mod_cast pos ℓ
  rw [ellVal_le_iff]
  push_cast
  rw [neg_add, rpow_add primePositive]
  calc
    _ ≤ (ℓ : ℝ) ^ (-B k.1 : ℝ) * r ^ Fintype.card σ := by
      rw [mul_comm]
      gcongr
      exact (R _ (by omega)).2.le
    _ ≤ _ := by simpa [Finset.piecewise_univ] using boundOnPolynomials k

end GRH
