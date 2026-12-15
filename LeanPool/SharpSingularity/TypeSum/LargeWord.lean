/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.TypeSum.BlockBound
public import LeanPool.SharpSingularity.TypeSum.OpBound

/-!
# The large-alphabet bound per word (Section 5, degree three)

Split the labels of a word `t` into light ones (`L`: count at most `ℓ₀`, block `true`) and
heavy ones (`T`, block `false`). With `π = cnt/N`, block masses `β_I`, atom bounds
`μ_L = ℓ₀/N` and `μ_T = cap/N`, the quadratic form on the block pair `(I, J)` at radii `π` has
modulus at most `β_I β_J f_{IJ}`, `f_{IJ} = min(1, √M √(μ_I μ_J) / √(β_I β_J))` (the triangle
and operator bounds). The block-table bound (15) then gives the factor
`F₀ = min (max(f_LL, f_LT, f_TL)^{c_L/2}) (f_LL^{(c_L - c_T)/2})`, where `c_I = 3 ∑_{a ∈ I} n_a`,
and the geometric mean with (14) gives

  `|E_σ ∏ φ| ≤ M^{N/2} e (e√3)^{|supp|} (∏ n_a!/N!) F₀^{1/3}`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The block of a label: `true` for light labels. -/
def lightBlk {N : ℕ} (t : Fin N → Λ) (ℓ0 : ℕ) (a : Λ) : Bool := decide (cnt t a ≤ ℓ0)

/-- Block mass `β_I`. -/
noncomputable def blkMass {N : ℕ} (t : Fin N → Λ) (ℓ0 : ℕ) (I : Bool) : ℝ :=
  ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = I), (cnt t a : ℝ) / N

/-- Atom bound `μ_I`. -/
noncomputable def blkMu (N ℓ0 cap : ℕ) (I : Bool) : ℝ := if I then (ℓ0 : ℝ) / N else (cap : ℝ) / N

/-- The saving factor `f_{IJ}`. -/
noncomputable def blkF (M : ℝ) (β μ : Bool → ℝ) (I J : Bool) : ℝ :=
  min 1 (Real.sqrt M * Real.sqrt (μ I * μ J) / Real.sqrt (β I * β J))

/-- Block stub counts `c_I = 3 ∑_{a ∈ I} n_a`. -/
def blkCount {N : ℕ} (t : Fin N → Λ) (ℓ0 : ℕ) (I : Bool) : ℕ :=
  3 * ∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = I), cnt t a

theorem min_block_le {x y μ1 μ2 s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ1 : 0 ≤ μ1) :
    min (x * y) (s * Real.sqrt (μ1 * x) * Real.sqrt (μ2 * y)) ≤
      x * y * min 1 (s * Real.sqrt (μ1 * μ2) / Real.sqrt (x * y)) := by
  rcases (mul_nonneg hx hy).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact min_le_left _ _
  · have hx0 : 0 < x := by
      refine lt_of_le_of_ne hx ?_
      intro h
      rw [← h, zero_mul] at hpos
      exact (lt_irrefl 0) hpos
    have hy0 : 0 < y := by
      refine lt_of_le_of_ne hy ?_
      intro h
      rw [← h, mul_zero] at hpos
      exact (lt_irrefl 0) hpos
    rw [mul_min_of_nonneg _ _ hpos.le, mul_one]
    refine min_le_min le_rfl (le_of_eq ?_)
    have hxs := Real.mul_self_sqrt hx
    have hys := Real.mul_self_sqrt hy
    have ha : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hb : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    rw [Real.sqrt_mul hx y, Real.sqrt_mul hμ1 μ2, Real.sqrt_mul' μ1 hx, Real.sqrt_mul' μ2 hy,
      show x * y = Real.sqrt x * Real.sqrt x * (Real.sqrt y * Real.sqrt y) by rw [hxs, hys]]
    field_simp

theorem blkF_nonneg (M : ℝ) (β μ : Bool → ℝ) (I J : Bool) : 0 ≤ blkF M β μ I J := by
  unfold blkF
  exact le_min zero_le_one (by positivity)

theorem blkF_le_one (M : ℝ) (β μ : Bool → ℝ) (I J : Bool) : blkF M β μ I J ≤ 1 :=
  min_le_left _ _

theorem blkMass_nonneg {N : ℕ} (t : Fin N → Λ) (ℓ0 : ℕ) (I : Bool) : 0 ≤ blkMass t ℓ0 I := by
  unfold blkMass
  exact sum_nonneg fun a _ => by positivity

theorem blkMu_nonneg (N ℓ0 cap : ℕ) (I : Bool) : 0 ≤ blkMu N ℓ0 cap I := by
  unfold blkMu
  split_ifs <;> positivity

omit [Fintype Λ] in
theorem le_blkMu {N ℓ0 cap : ℕ} {t : Fin N → Λ} (hcap : ∀ a, cnt t a ≤ cap) (I : Bool) (a : Λ)
    (ha : lightBlk t ℓ0 a = I) : (cnt t a : ℝ) / N ≤ blkMu N ℓ0 cap I := by
  unfold blkMu
  unfold lightBlk at ha
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  cases I
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcap a) hN'.le
  · simp only [↓reduceIte]
    have : cnt t a ≤ ℓ0 := by simpa using ha
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) hN'.le

theorem blkMass_eq {N : ℕ} (hN : Even (N * 3)) (t : Fin N → Λ) (ℓ0 : ℕ) (I : Bool) :
    blkMass t ℓ0 I = (blkCount t ℓ0 I : ℝ) / (2 * ((N * 3 / 2 : ℕ) : ℝ)) := by
  have h2 : 2 * (N * 3 / 2) = N * 3 := Nat.two_mul_div_two_of_even hN
  have h2' : 2 * ((N * 3 / 2 : ℕ) : ℝ) = (N : ℝ) * 3 := by exact_mod_cast h2
  rw [h2']
  unfold blkMass blkCount
  push_cast
  rw [show (N : ℝ) * 3 = 3 * N by ring, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0),
    sum_div]

theorem sum_blkCount {N : ℕ} (hN : Even (N * 3)) (t : Fin N → Λ) (ℓ0 : ℕ) :
    ∑ I, blkCount t ℓ0 I = 2 * (N * 3 / 2) := by
  rw [Nat.two_mul_div_two_of_even hN]
  unfold blkCount
  rw [← mul_sum, sum_fiberwise univ (lightBlk t ℓ0) (fun a => cnt t a), sum_cnt]
  ring

/-- **Estimate (15) per word, two blocks.** -/
theorem word_15_bound {G : Type*} [AddCommGroup G] {N : ℕ}
    (hN : Even (N * 3)) (e : Λ ≃ G) {W : G → G → ℂ} (hW : IsBichar W) (φ : Λ → Λ → ℂ)
    (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a) (t : Fin N → Λ) (ℓ0 cap : ℕ)
    (hcap : ∀ a, cnt t a ≤ cap) :
    ‖∑ σ ∈ pairings N 3, ∏ s : Fin N × Fin 3, φ (t s.1) (t (σ s).1)‖ / (pairings N 3).card ≤
      (∏ a, ((3 * cnt t a).factorial : ℝ)) / ((N * 3).factorial : ℝ) /
          (∏ a, ((cnt t a : ℝ) / N) ^ (3 * cnt t a)) *
        min ((max (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true true)
            (max (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true false)
              (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) false true))) ^
              (blkCount t ℓ0 true / 2))
          ((blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true true) ^
            ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2)) := by
  classical
  set f := blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) with hf
  set Bm : Bool → Bool → ℝ := fun I J => blkMass t ℓ0 I * blkMass t ℓ0 J * f I J with hBm
  have hρ : ∀ a, 0 ≤ (cnt t a : ℝ) / N := fun a => by positivity
  have hρpos : ∀ i, 0 < (cnt t (t i) : ℝ) / N := by
    intro i
    have h1 : 0 < cnt t (t i) := card_pos.mpr ⟨i, by simp⟩
    have hN0 : 0 < N := Fin.pos i
    positivity
  have hB : ∀ I J, ∀ ζ : Λ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a ∈ univ.filter (fun a => lightBlk t ℓ0 a = I),
        ∑ b ∈ univ.filter (fun b => lightBlk t ℓ0 b = J),
          φ a b * φ b a * ((((cnt t a : ℝ) / N) * ((cnt t b : ℝ) / N) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
        Bm I J := by
    intro I J ζ hζ
    refine (norm_block_le_atoms e hW φ hφ hρ _ _ (μP := blkMu N ℓ0 cap I)
      (μQ := blkMu N ℓ0 cap J) (le_blkMu hcap I) (le_blkMu hcap J) ζ hζ).trans ?_
    exact min_block_le (blkMass_nonneg t ℓ0 I) (blkMass_nonneg t ℓ0 J) (blkMu_nonneg _ _ _ I)
  have key := word_block_bound hN φ t (lightBlk t ℓ0) (fun a => (cnt t a : ℝ) / N) hρ hρpos Bm hB
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- the pattern sum
  have hsum : ∀ β ∈ univ.filter (fun β : Fin (N * 3 / 2) × Bool → Bool =>
      ∀ I, (univ.filter fun u => β u = I).card = blkCount t ℓ0 I),
      ∏ j : Fin (N * 3 / 2), f (β (j, false)) (β (j, true)) ≤
        min ((max (f true true) (max (f true false) (f false true))) ^
              (blkCount t ℓ0 true / 2))
          ((f true true) ^ ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2)) := by
    intro β hβ
    have hβ' := (mem_filter.mp hβ).2
    obtain ⟨h1, h2⟩ := two_block_prod_le β f (blkF_nonneg _ _ _) (blkF_le_one _ _ _)
    rw [hβ' true, hβ' false] at *
    exact le_min h1 h2
  have hF0 : 0 ≤ min ((max (f true true) (max (f true false) (f false true))) ^
        (blkCount t ℓ0 true / 2))
      ((f true true) ^ ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2)) :=
    le_min (pow_nonneg (le_max_of_le_left (blkF_nonneg _ _ _ _ _)) _)
      (pow_nonneg (blkF_nonneg _ _ _ _ _) _)
  have hps := pattern_sum_le_counts (blkCount t ℓ0) (sum_blkCount hN t ℓ0) f _ hF0
    (fun β hβ => by convert hsum β (by simpa using hβ) using 1)
  refine le_of_eq_of_le ?_ hps
  refine sum_congr rfl fun β _ => prod_congr rfl fun j _ => ?_
  simp only [hBm, blkMass_eq hN]

/-- **The large-alphabet bound per word in degree three.** -/
theorem word_bound_three_large {G : Type*} [AddCommGroup G]
    {N : ℕ} (hN0 : 0 < N) (hN : Even (N * 3)) (e : Λ ≃ G) {W : G → G → ℂ} (hW : IsBichar W)
    (φ : Λ → Λ → ℂ) (hφ : ∀ a b, W (e a) (e b) = φ a b * φ b a) (t : Fin N → Λ)
    (ℓ0 cap : ℕ) (hcap : ∀ a, cnt t a ≤ cap) :
    ‖∑ σ ∈ pairings N 3, ∏ s : Fin N × Fin 3, φ (t s.1) (t (σ s).1)‖ / (pairings N 3).card ≤
      (Fintype.card Λ : ℝ) ^ ((N : ℝ) / 2) *
        (Real.exp 1 * (Real.exp 1 * Real.sqrt 3) ^ (univ.filter fun a => cnt t a ≠ 0).card *
          ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ))) *
        (min ((max (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true true)
            (max (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true false)
              (blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) false true))) ^
              (blkCount t ℓ0 true / 2))
          ((blkF (Fintype.card Λ) (blkMass t ℓ0) (blkMu N ℓ0 cap) true true) ^
            ((blkCount t ℓ0 true - blkCount t ℓ0 false) / 2))) ^ (1 / 3 : ℝ) := by
  classical
  refine geom_three hN0 hN t (by positivity) ?_ (word_sqrt_bound (by norm_num) hN0 hN e hW φ hφ t)
    (word_15_bound hN e hW φ hφ t ℓ0 cap hcap)
  exact le_min (pow_nonneg (le_max_of_le_left (blkF_nonneg _ _ _ _ _)) _)
    (pow_nonneg (blkF_nonneg _ _ _ _ _) _)

end SharpSingularity
