/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.TypeBound
public import LeanPool.SharpSingularity.Section2.Bichar
public import LeanPool.SharpSingularity.TypeSum.Words

/-!
# The operator bound and estimate (14)

* A bicharacter matrix on a group of order `M` has `ℓ²` operator norm `√M` (Parseval).
* Its block restrictions at radii `ρ` are bounded by the minimum of the triangle bound and the
  operator bound; this is the input `β_I β_J e^{-λ_IJ}` of estimate (15).
* At radii `√π` the quadratic form is at most `√M`, which gives estimate (14) per word.
* In degree three, the geometric mean `(14)^{2/3} (15)^{1/3}` cancels the entropy.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

variable {d : ℕ}

/-- **Operator bound.** `|∑ W(a,b) u_a v_b| ≤ √M ‖u‖₂ ‖v‖₂`. -/
theorem IsBichar.norm_bilinear_le {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {W : Γ → Γ → ℂ} (hW : IsBichar W) (u v : Γ → ℂ) :
    ‖∑ a, ∑ b, W a b * u a * v b‖ ≤
      Real.sqrt (Fintype.card Γ) * Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ b, ‖v b‖ ^ 2) := by
  classical
  have h1 : ∑ a, ∑ b, W a b * u a * v b = ∑ a, u a * ft W v a := by
    refine sum_congr rfl fun a _ => ?_
    unfold ft
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [hW.symm a b]
    ring
  rw [h1]
  calc ‖∑ a, u a * ft W v a‖ ≤ ∑ a, ‖u a‖ * ‖ft W v a‖ :=
        (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => norm_mul _ _))
    _ ≤ Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ a, ‖ft W v a‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        rw [hW.parseval, Real.sqrt_mul (Nat.cast_nonneg _)]
        ring

/-- The operator bound on labels, `W(e a, e b) = φ(a,b) φ(b,a)`. -/
theorem norm_bilinear_labels {Λ G : Type*} [Fintype Λ] [AddCommGroup G]
    (e : Λ ≃ G) {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ)
    (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a) (u v : Λ → ℂ) :
    ‖∑ a, ∑ b, φ a b * φ b a * u a * v b‖ ≤
      Real.sqrt (Fintype.card Λ) * Real.sqrt (∑ a, ‖u a‖ ^ 2) * Real.sqrt (∑ b, ‖v b‖ ^ 2) := by
  classical
  have : Fintype G := Fintype.ofEquiv Λ e
  have h := hW.norm_bilinear_le (fun g => u (e.symm g)) (fun g => v (e.symm g))
  rw [Equiv.sum_comp e.symm (fun a => ‖u a‖ ^ 2), Equiv.sum_comp e.symm (fun a => ‖v a‖ ^ 2),
    ← Fintype.card_congr e] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b => ?_
  simp only [Equiv.symm_apply_apply, hφ]

/-- **Block bound.** Triangle and operator bounds for a block of the quadratic form. -/
theorem norm_block_le {Λ G : Type*} [Fintype Λ] [AddCommGroup G]
    (e : Λ ≃ G) {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ)
    (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a) {ρ : Λ → ℝ} (hρ : ∀ a, 0 ≤ ρ a)
    (P Q' : Λ → Prop) [DecidablePred P] [DecidablePred Q'] (ζ : Λ → ℂ)
    (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a ∈ univ.filter P, ∑ b ∈ univ.filter Q',
        φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      min ((∑ a ∈ univ.filter P, ρ a) * (∑ b ∈ univ.filter Q', ρ b))
        (Real.sqrt (Fintype.card Λ) * Real.sqrt (∑ a ∈ univ.filter P, ρ a ^ 2) *
          Real.sqrt (∑ b ∈ univ.filter Q', ρ b ^ 2)) := by
  classical
  have hφ1 : ∀ a b, ‖φ a b * φ b a‖ = 1 := fun a b => by rw [← hφ]; exact hW.norm_eq _ _
  refine le_min ?_ ?_
  · rw [sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (sum_le_sum fun b _ => le_of_eq ?_))
    rw [norm_mul, norm_mul, norm_mul, hφ1, hζ, hζ, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hρ a) (hρ b))]
    ring
  · set u : Λ → ℂ := fun a => if P a then (ρ a : ℂ) * ζ a else 0
    set v : Λ → ℂ := fun a => if Q' a then (ρ a : ℂ) * ζ a else 0
    have hS : ∑ a ∈ univ.filter P, ∑ b ∈ univ.filter Q',
        φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b =
        ∑ a, ∑ b, φ a b * φ b a * u a * v b := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_filter]
      by_cases ha : P a
      · simp only [ha, ite_true, u, v]
        refine sum_congr rfl fun b _ => ?_
        by_cases hb : Q' b
        · simp only [hb, ite_true]; push_cast; ring
        · simp only [hb, ite_false, mul_zero]
      · simp only [ha, ite_false, u, mul_zero, zero_mul, sum_const_zero]
    have hu : ∀ (R : Λ → Prop) [DecidablePred R],
        ∑ a, ‖(if R a then (ρ a : ℂ) * ζ a else 0)‖ ^ 2 = ∑ a ∈ univ.filter R, ρ a ^ 2 := by
      intro R _
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : R a
      · simp only [ha, ite_true, norm_mul, hζ, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hρ a)]
      · simp only [ha, ite_false, norm_zero]; norm_num
    rw [hS, ← hu P, ← hu Q']
    exact norm_bilinear_labels e hW φ hφ u v

/-- The block bound with atom bounds `ρ ≤ μ` on each block: `min(β_P β_Q,
  √M √(μ_P β_P μ_Q β_Q))`. -/
theorem norm_block_le_atoms {Λ G : Type*} [Fintype Λ] [AddCommGroup G]
    (e : Λ ≃ G) {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ)
    (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a) {ρ : Λ → ℝ} (hρ : ∀ a, 0 ≤ ρ a)
    (P Q' : Λ → Prop) [DecidablePred P] [DecidablePred Q'] {μP μQ : ℝ}
    (hμP : ∀ a, P a → ρ a ≤ μP) (hμQ : ∀ b, Q' b → ρ b ≤ μQ) (ζ : Λ → ℂ)
    (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a ∈ univ.filter P, ∑ b ∈ univ.filter Q',
        φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      min ((∑ a ∈ univ.filter P, ρ a) * (∑ b ∈ univ.filter Q', ρ b))
        (Real.sqrt (Fintype.card Λ) * Real.sqrt (μP * ∑ a ∈ univ.filter P, ρ a) *
          Real.sqrt (μQ * ∑ b ∈ univ.filter Q', ρ b)) := by
  classical
  refine (norm_block_le e hW φ hφ hρ P Q' ζ hζ).trans (min_le_min le_rfl ?_)
  have hsq : ∀ (R : Λ → Prop) [DecidablePred R] (μ : ℝ), (∀ a, R a → ρ a ≤ μ) →
      ∑ a ∈ univ.filter R, ρ a ^ 2 ≤ μ * ∑ a ∈ univ.filter R, ρ a := by
    intro R _ μ hμ
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hμ a (mem_filter.mp ha).2) (hρ a)
  have h1 := Real.sqrt_le_sqrt (hsq P μP hμP)
  have h2 := Real.sqrt_le_sqrt (hsq Q' μQ hμQ)
  gcongr

/-- **Estimate (14) per word.** Radii `√π`, quadratic form at most `√M`. -/
theorem word_sqrt_bound {Λ G : Type*} [Fintype Λ] [DecidableEq Λ] [AddCommGroup G]
    (_hd : 2 ≤ d) {N : ℕ} (hN0 : 0 < N) (hN : Even (N * d)) (e : Λ ≃ G)
    {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ) (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a)
    (t : Fin N → Λ) :
    ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ / (pairings N d).card ≤
      Real.sqrt (Fintype.card Λ) ^ (N * d / 2) *
        ((∏ a, ((d * cnt t a).factorial : ℝ)) / ((N * d).factorial : ℝ) /
          ∏ a, Real.sqrt ((cnt t a : ℝ) / N) ^ (d * cnt t a)) := by
  classical
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  set ρ : Λ → ℝ := fun a => Real.sqrt ((cnt t a : ℝ) / N) with hρ
  have hπ1 : ∑ a, (cnt t a : ℝ) / N = 1 := by
    rw [← sum_div, ← Nat.cast_sum, sum_cnt, div_self hN0'.ne']
  have hB : ∀ ζ : Λ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤
        Real.sqrt (Fintype.card Λ) := by
    intro ζ hζ
    have h := norm_bilinear_labels e hW φ hφ (fun a => (ρ a : ℂ) * ζ a) (fun a => (ρ a : ℂ) * ζ a)
    have hn : ∑ a, ‖(ρ a : ℂ) * ζ a‖ ^ 2 = 1 := by
      rw [← hπ1]
      refine sum_congr rfl fun a _ => ?_
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [hn, Real.sqrt_one, mul_one, mul_one] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    push_cast
    ring
  have hρpos : ∀ s : Fin N × Fin d, 0 < ρ (t s.1) := by
    intro s
    have : 0 < cnt t (t s.1) := card_pos.mpr ⟨s.1, by simp⟩
    exact Real.sqrt_pos.mpr (by positivity)
  have key := norm_pairingSum_le (S := Fin N × Fin d) (fun s => t s.1) φ ρ
    (fun a => Real.sqrt_nonneg _) hρpos _ hB
  simp only [card_filter_stub, Fintype.card_prod, Fintype.card_fin] at key
  set m := N * d / 2 with hmdef
  have hP := card_pairings_mul (d := d) N hN
  have hPpos : (0 : ℝ) < (pairings N d).card := by
    rw [card_pairings]; exact_mod_cast pairCount_pos hN
  have hfac : (0 : ℝ) < (m.factorial * 2 ^ m : ℝ) := by positivity
  rw [div_le_iff₀ hPpos]
  refine (show ‖∑ σ ∈ pairings N d, ∏ s : Fin N × Fin d, φ (t s.1) (t (σ s).1)‖ ≤ _
    from key).trans (le_of_eq ?_)
  rw [← hP]
  field_simp
  rw [← hmdef]
  ring

/-- `X ≤ A, X ≤ A'` gives `X ≤ A^{2/3} A'^{1/3}`. -/
theorem le_geom_two_thirds {X A A' : ℝ} (hX : 0 ≤ X) (hA : X ≤ A) (hA' : X ≤ A') :
    X ≤ A ^ (2 / 3 : ℝ) * A' ^ (1 / 3 : ℝ) := by
  have h : X = X ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add' hX (by norm_num)]; norm_num
  rw [h]
  exact mul_le_mul (Real.rpow_le_rpow hX hA (by norm_num))
    (Real.rpow_le_rpow hX hA' (by norm_num)) (Real.rpow_nonneg hX _)
    (Real.rpow_nonneg (hX.trans hA) _)

theorem rpow_cube {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 3 = x ^ (r * 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- The geometric mean in closed form. -/
theorem geom_eval {b g R S : ℝ} (hb : 0 ≤ b) (hg : 0 < g) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    (b ^ 3 * (R / g ^ 3)) ^ (2 / 3 : ℝ) * (R / g ^ 6 * S) ^ (1 / 3 : ℝ) =
      b ^ 2 * (R / g ^ 4) * S ^ (1 / 3 : ℝ) := by
  have hA : 0 ≤ b ^ 3 * (R / g ^ 3) := by positivity
  have hA' : 0 ≤ R / g ^ 6 * S := by positivity
  rw [← pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)]
  simp only [mul_pow]
  rw [rpow_cube hA, rpow_cube hA', rpow_cube hS]
  norm_num
  field_simp

/-- **Degree three: geometric mean of (14) and (15).** -/
theorem geom_three {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} (hN0 : 0 < N)
    (hN : Even (N * 3)) (t : Fin N → Λ) {X S : ℝ} (hX : 0 ≤ X) (hS : 0 ≤ S)
    (h14 : X ≤ Real.sqrt (Fintype.card Λ) ^ (N * 3 / 2) *
        ((∏ a, ((3 * cnt t a).factorial : ℝ)) / ((N * 3).factorial : ℝ) /
          ∏ a, Real.sqrt ((cnt t a : ℝ) / N) ^ (3 * cnt t a)))
    (h15 : X ≤ (∏ a, ((3 * cnt t a).factorial : ℝ)) / ((N * 3).factorial : ℝ) /
        (∏ a, ((cnt t a : ℝ) / N) ^ (3 * cnt t a)) * S) :
    X ≤ (Fintype.card Λ : ℝ) ^ ((N : ℝ) / 2) *
      (Real.exp 1 * (Real.exp 1 * Real.sqrt 3) ^ (univ.filter fun a => cnt t a ≠ 0).card *
        ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ))) * S ^ (1 / 3 : ℝ) := by
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨K, hK⟩ : Even N := by
    rcases Nat.even_mul.mp hN with h | h
    · exact h
    · exact absurd h (by decide)
  set R := (∏ a, ((3 * cnt t a).factorial : ℝ)) / ((N * 3).factorial : ℝ) with hRdef
  have hR : 0 ≤ R := by positivity
  set g := ∏ a, Real.sqrt ((cnt t a : ℝ) / N) ^ cnt t a with hgdef
  have hg : 0 < g := prod_pos fun a _ => by
    rcases Nat.eq_zero_or_pos (cnt t a) with h0 | h0
    · rw [h0, pow_zero]; exact one_pos
    · exact pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hsq : ∀ a, ((cnt t a : ℝ) / N) = Real.sqrt ((cnt t a : ℝ) / N) ^ 2 := fun a =>
    (Real.sq_sqrt (by positivity)).symm
  have hp : ∀ j : ℕ, ∏ a, Real.sqrt ((cnt t a : ℝ) / N) ^ (j * cnt t a) = g ^ j := by
    intro j
    rw [hgdef, ← prod_pow]
    refine prod_congr rfl fun a _ => ?_
    rw [← pow_mul, mul_comm]
  have hp3 : ∏ a, ((cnt t a : ℝ) / N) ^ (3 * cnt t a) = g ^ 6 := by
    rw [← hp 6]
    refine prod_congr rfl fun a _ => ?_
    conv_lhs => rw [hsq a]
    rw [← pow_mul]
    ring_nf
  have hp2 : ∏ a, ((cnt t a : ℝ) / N) ^ ((3 - 1) * cnt t a) = g ^ 4 := by
    rw [← hp 4]
    refine prod_congr rfl fun a _ => ?_
    conv_lhs => rw [hsq a]
    rw [← pow_mul]
    ring_nf
  set b := Real.sqrt (Fintype.card Λ) ^ K with hbdef
  have hb : 0 ≤ b := by positivity
  have hm : N * 3 / 2 = 3 * K := by omega
  rw [hm, hp 3, pow_mul', ← hbdef] at h14
  rw [hp3] at h15
  have hgeom := le_geom_two_thirds hX h14 h15
  rw [geom_eval hb hg hR hS] at hgeom
  refine hgeom.trans ?_
  have hb2 : b ^ 2 = (Fintype.card Λ : ℝ) ^ ((N : ℝ) / 2) := by
    rw [hbdef, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [show ((N : ℝ) / 2) = (K : ℝ) by rw [hK]; push_cast; ring, Real.rpow_natCast]
  rw [hb2]
  have hrat := ratio_supp_bound (d := 3) (by norm_num) hN0 t
  rw [hp2] at hrat
  push_cast at hrat
  gcongr

end SharpSingularity
