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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Influence
public import LeanPool.SumOfSquares.Toolkit.Graphs.SmallSetExpansion
public import Mathlib.Analysis.MeanInequalities

/-!
# Small sets expand in the noisy hypercube

For a function `f` with values in `{-1, 0, 1}` on the hypercube `ι → Bool`, given by its truth
table (the equalities `f(x)³ = f(x)`, `SoS.Cube.ternarySystem`), with `E[f²] = ∑_S f̂(S)²`
(Parseval, `SoS.Cube.sum_coeff_sq`) and the noise stability
`Stab_ρ[f] = ∑_S ρ^{|S|} f̂(S)² = E[f T_ρ f]` (`SoS.Cube.stab`):

* **Small-set expansion** (`SoS.Derives.small_set_expansion`): for `3ρ² ≤ 1` and every
  real `ε > 0`, `Stab_ρ[f] ≤ E[f²] (3ε/4 + E[f²]/(4ε³))`, in degree `4` and size
  `5 (1 + ε)⁴ 16^n / ε³`, `n = |ι|`, from the equalities alone.
* **For every noise rate** (`SoS.Derives.small_set_expansion_rpow`): for `0 < β ≤ 1/4` and
  `0 ≤ ρ ≤ 9^{-β}`, `Stab_ρ[f] ≤ E[f²] ((1 - β) ε^{4β} + β ε^{4β-4} E[f²])`, in degree `4` and
  size `6 (ε^{4β} + ε^{4β-1}) (1 + ε)⁴ 16^n / ε³`. At `β = 1/4` this is the statement above. It
  follows from it at `ρ = 9^{-1/4} = 1/√3`, coefficientwise:
  `ρ^k ≤ (1 - θ) ε^θ + θ ε^{θ-1} 3^{-k/2}` for `θ = 4β`, the tangent line of the concave
  `x ↦ x^θ` at `ε`, at `x = 3^{-k/2}`.

For an actual function, `ε = E[f²]^{1/4}` gives `Stab_ρ[f] ≤ E[f²]^{1+β}`, so
`Stab_ρ[f] ≤ E[f²]^{5/4}` for `3ρ² ≤ 1`: for the indicator of a
set of density `μ`, a `ρ`-correlated step from a point of the set leaves it with probability at
least `1 - μ^{1/4}`. Functions with values in `{0, 1}` (`f² = f`) or `±1` (`f² = 1`) satisfy
`f³ = f` modulo their own equalities, in degree `3` (`SoS.Derives.apply`).

**Optimality** (not formalized). The constants `3/4` and `1/4` cannot be decreased, already for
`f ≡ 1`. The exponent `5/4` is the best possible in degree `4` from the equalities `f³ = f`: for
the symmetric function `h = (n choose k)^{-1/2} ∑_{|S|=k} χ_S` and its fourth moment
`C = E[h⁴] ≈ 9^k`, the random translates and signs of `C^{-1/2} h` form a degree-`4`
pseudo-expectation with `E[f²] = 1/C` and `Stab_ρ[f] = ρ^k/C`. So the threshold `3ρ² ≤ 1` is also
sharp for this exponent, and, for `ρ ≥ 1/√3`, the exponent `1 + β` with `ρ = 9^{-β}` is the best
possible in degree `4`.

**Proof**, with `g = T_ρ f`:
* Young's inequality `4ε³ y z ≤ 3ε⁴ y² + z⁴` modulo `y³ = y`:
  `3ε⁴ y² + z⁴ - 4ε³ y z = (εy - z)² (2ε² y² + (εy + z)²) + (4ε³ z - 3ε⁴ y)(y³ - y)`, at
  `y = f(x)` and `z = g(x)`, averaged over `x`: `Stab_ρ[f] = E[f g] ≤ (3ε/4) E[f²] + E[g⁴]/(4ε³)`;
* `(2, 4)`-hypercontractivity (`SoS.Derives.hypercontractive` for two copies of `f`):
  `E[g⁴] ≤ E[f²]²`.

## References

* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [M. Bafna, B. Barak, P. K. Kothari, T. Schramm, and D. Steurer, *Playing unique games on certified
  small-set expanders*][BBKSS21]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Derives

/-- **Small sets expand in the noisy hypercube**: for a function `f` with values in `{-1, 0, 1}` on
the hypercube `ι → Bool`, given by its truth table, `3ρ² ≤ 1`, and `ε > 0`,
`{f(x)³ = f(x)}ₓ ⊢ Stab_ρ[f] ≤ E[f²] (3ε/4 + E[f²]/(4ε³))` with `E[f²] = ∑_S f̂(S)²`, in degree
`4` and size `5 (1 + ε)⁴ 16^n / ε³`, `n = |ι|`.

Known; SoS proof in [OZ13, Theorem 5.1] at `ρ = 1/√3`, which implies every `ρ` with `3ρ² ≤ 1`. -/
theorem small_set_expansion {ρ ε : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1) (hε : 0 < ε) :
    Derives (Cube.ternarySystem : System (ι → Bool)) 4 0
      (5 * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3)
      ((∑ S : Finset ι, Cube.coeff S ^ 2) *
          (C (3 * ε / 4) + C ((4 * ε ^ 3)⁻¹) * ∑ S : Finset ι, Cube.coeff S ^ 2) -
        Cube.stab ρ) := by
  set A : System (ι → Bool) := Cube.ternarySystem
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hNpos : (0 : ℝ) < N := by positivity
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    simp [N, Fintype.card_bool]
  have hρ1 : |ρ| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  set g : (ι → Bool) → MvPolynomial (ι → Bool) ℝ := Cube.noise ρ
  set W : MvPolynomial (ι → Bool) ℝ := ∑ S : Finset ι, Cube.coeff S ^ 2
  -- Young's inequality at every point.
  have hY := sum (univ : Finset (ι → Bool)) fun x _ ↦
    young_of_mem (Cube.X_pow_three_sub_X_mem_ternarySystem x)
    (Cube.totalDegree_noise_le ρ x) (Cube.coeffNorm1_noise_le hρ1 x) hε.le
  rw [sum_const, nsmul_eq_mul, hcard] at hY
  -- Hypercontractivity at `g = T_ρ f`.
  have hH : Derives A 4 0 (N * (2 * 4 ^ (2 * Fintype.card ι)))
      (C N * (W ^ 2 - C N⁻¹ * ∑ x, g x ^ 4)) := by
    have h := (hypercontractive (ι := ι) 2 (ρ := ρ) (by norm_num; linarith)).subst
      (fun j ↦ Cube.coeff j.2) (e := 1) (fun j ↦ Cube.totalDegree_coeff_le _) (L := 1) le_rfl
      (fun j ↦ Cube.coeffNorm1_coeff_le _)
    have hg : ∀ x, ∑ S : Finset ι, C ρ ^ S.card * C (Cube.chi S x) * Cube.coeff S = g x :=
      fun x ↦ sum_congr rfl fun S _ ↦ by rw [← map_pow]; ring
    refine (((h.of_subset (by simp)).mono (by norm_num) (by norm_num)).C_mul hNpos.le).congr ?_
    simp only [map_sub, map_sum, map_pow, map_mul, aeval_X, aeval_C, algebraMap_eq,
      Fin.prod_univ_two, hg]
    rw [← hNdef]
    simp only [W, ← pow_add]
    ring
  -- Putting the two together, and dividing by `4 ε³ N`.
  have h := (hY.add hH).C_mul (c := (4 * ε ^ 3 * N)⁻¹) (by positivity)
  refine (h.mono_size ?_).congr ?_
  · have h16 : (16 : ℝ) ^ Fintype.card ι = N ^ 4 := by
      rw [hNdef, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have h4 : (4 : ℝ) ^ (2 * Fintype.card ι) = N ^ 4 := by
      rw [pow_mul, h16.symm]
      norm_num
    have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
    have hεN : (ε + N) ^ 4 ≤ (1 + ε) ^ 4 * N ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 4
    rw [h16, h4]
    rw [show (4 * ε ^ 3 * N)⁻¹ * (N * (17 * (ε + N) ^ 4) + N * (2 * N ^ 4)) =
      (17 * (ε + N) ^ 4 + 2 * N ^ 4) / (4 * ε ^ 3) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : N ^ 4 ≤ (1 + ε) ^ 4 * N ^ 4 :=
      le_mul_of_one_le_left (pow_pos hNpos 4).le (one_le_pow₀ (by linarith))
    have hb : 0 ≤ (1 + ε) ^ 4 * N ^ 4 := by positivity
    have hA : 17 * (ε + N) ^ 4 + 2 * N ^ 4 ≤ 20 * ((1 + ε) ^ 4 * N ^ 4) := by linarith
    calc (17 * (ε + N) ^ 4 + 2 * N ^ 4) * ε ^ 3 ≤ 20 * ((1 + ε) ^ 4 * N ^ 4) * ε ^ 3 :=
          mul_le_mul_of_nonneg_right hA (pow_pos hε 3).le
      _ = 5 * (1 + ε) ^ 4 * N ^ 4 * (4 * ε ^ 3) := by ring
  · have hsq : (∑ x : ι → Bool, X x ^ 2 : MvPolynomial (ι → Bool) ℝ) = C N * W :=
      Cube.sum_X_sq_eq
    have hxg : (∑ x : ι → Bool, X x * g x : MvPolynomial (ι → Bool) ℝ) = C N * Cube.stab ρ :=
      Cube.sum_X_mul_noise ρ
    have hS : (∑ x : ι → Bool, (3 * C ε ^ 4 * X x ^ 2 + g x ^ 4 - 4 * C ε ^ 3 * X x * g x) :
        MvPolynomial (ι → Bool) ℝ) =
        3 * C ε ^ 4 * ∑ x, X x ^ 2 + ∑ x, g x ^ 4 - 4 * C ε ^ 3 * ∑ x, X x * g x := by
      rw [sum_sub_distrib, sum_add_distrib, mul_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ ↦ by ring
    have k1 : C (4 * ε ^ 3 * N)⁻¹ * (3 * C ε ^ 4 * C N) =
        (C (3 * ε / 4) : MvPolynomial (ι → Bool) ℝ) := by
      rw [← map_ofNat C 3, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      field_simp
    have k2 : C (4 * ε ^ 3 * N)⁻¹ * (4 * C ε ^ 3 * C N) = (1 : MvPolynomial (ι → Bool) ℝ) := by
      rw [← map_ofNat C 4, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← C_1]
      congr 1
      field_simp
    have k3 : C (4 * ε ^ 3 * N)⁻¹ * C N = (C (4 * ε ^ 3)⁻¹ : MvPolynomial (ι → Bool) ℝ) := by
      rw [← map_mul]
      congr 1
      field_simp
    have k4 : C N * C N⁻¹ = (1 : MvPolynomial (ι → Bool) ℝ) := by
      rw [← map_mul, mul_inv_cancel₀ hNpos.ne', C_1]
    rw [hS, hsq, hxg]
    linear_combination W * k1 - Cube.stab ρ * k2 + W ^ 2 * k3 -
      (C (4 * ε ^ 3 * N)⁻¹ * ∑ x, g x ^ 4) * k4


/-- `ρ^k ≤ (1 - θ) ε^θ + θ ε^{θ-1} σ^k` for `ρ ≤ 9^{-β}`, `σ = 9^{-1/4}`, `θ = 4β ∈ (0, 1]`: the
tangent line of `x ↦ x^θ` at `ε`, at `x = σ^k`. -/
private theorem pow_le_tangent {ρ β ε : ℝ} (hρ0 : 0 ≤ ρ) (hβ : 0 < β) (hβ4 : β ≤ 1 / 4)
    (hρ : ρ ≤ (9 : ℝ) ^ (-β)) (hε : 0 < ε) (k : ℕ) :
    ρ ^ k ≤ (1 - 4 * β) * ε ^ (4 * β) +
      4 * β * ε ^ (4 * β - 1) * ((9 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k := by
  set θ := 4 * β
  set σ : ℝ := (9 : ℝ) ^ (-(1 / 4 : ℝ)) with hσdef
  have h1 : ρ ^ k ≤ ((9 : ℝ) ^ (-β)) ^ k := pow_le_pow_left₀ hρ0 hρ k
  have h2 : ((9 : ℝ) ^ (-β)) ^ k = (σ ^ k) ^ θ := by
    rw [hσdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((9 : ℝ) ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    congr 1
    simp only [θ]
    ring
  have hσk : 0 ≤ σ ^ k := pow_nonneg (Real.rpow_nonneg (by norm_num) _) k
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
  have hθ1 : 0 ≤ 1 - θ := by simp only [θ]; linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0 hθ1 hσk hε.le (by ring)
  have he : 0 < ε ^ (θ - 1) := Real.rpow_pos_of_pos hε _
  have k1 : ε ^ (1 - θ) * ε ^ (θ - 1) = 1 := by
    rw [← Real.rpow_add hε]
    simp
  have k2 : ε * ε ^ (θ - 1) = ε ^ θ := by
    conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hε, Real.rpow_one]
  have h3 := mul_le_mul_of_nonneg_right hgm he.le
  have e : (σ ^ k) ^ θ * ε ^ (1 - θ) * ε ^ (θ - 1) = (σ ^ k) ^ θ := by
    rw [mul_assoc, k1, mul_one]
  rw [e] at h3
  calc ρ ^ k ≤ (σ ^ k) ^ θ := h1.trans (le_of_eq h2)
    _ ≤ (θ * σ ^ k + (1 - θ) * ε) * ε ^ (θ - 1) := h3
    _ = (1 - θ) * ε ^ θ + θ * ε ^ (θ - 1) * σ ^ k := by
        rw [← k2]
        ring

/-- **Small sets expand in the noisy hypercube, for every noise rate**: for a function `f` with
values in `{-1, 0, 1}` on the hypercube `ι → Bool`, given by its truth table, `0 < β ≤ 1/4`,
`0 ≤ ρ ≤ 9^{-β}`, and `ε > 0`,
`{f(x)³ = f(x)}ₓ ⊢ Stab_ρ[f] ≤ E[f²] ((1 - β) ε^{4β} + β ε^{4β-4} E[f²])` with
`E[f²] = ∑_S f̂(S)²`, in degree `4` and size `6 (ε^{4β} + ε^{4β-1}) (1 + ε)⁴ 16^n / ε³`, `n = |ι|`.
At `β = 1/4` it is `SoS.Derives.small_set_expansion`.

Extends [OZ13, Theorem 5.1] (`ρ = 1/√3`, exponent `5/4`): every `ρ ≤ 9^{-β}`, with exponent `1 + β`.
[BBHKSZ12, Theorem 6.11] (pseudo-expectations, under `f² ≤ f`, `ρ = 1 - γ`, exponent `1 + Ω(γ)`)
also allows fractional `f`; for `f² = f` it follows from the statement here, with exponent `1 + β`
for `9^{-β} = 1 - γ`. [BBKSS21, Lemma 4.3 with Theorem 5.2] is an SoS proof for every noise rate,
for Boolean `f`, in degree `8`, of the weaker bound `(1 - λ/2) 𝔼 f` on the noise stability when
`𝔼 f ≤ λ⁴/(16 · 9^k)`, for `λ = 1 - ρ^k` and an integer `k ≥ 1`. -/
theorem small_set_expansion_rpow {ρ β ε : ℝ} (hρ0 : 0 ≤ ρ) (hβ : 0 < β) (hβ4 : β ≤ 1 / 4)
    (hρ : ρ ≤ (9 : ℝ) ^ (-β)) (hε : 0 < ε) :
    Derives (Cube.ternarySystem : System (ι → Bool)) 4 0
      (6 * (ε ^ (4 * β) + ε ^ (4 * β - 1)) * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3)
      ((∑ S : Finset ι, Cube.coeff S ^ 2) *
          (C ((1 - β) * ε ^ (4 * β)) + C (β * ε ^ (4 * β - 4)) * ∑ S : Finset ι, Cube.coeff S ^ 2) -
        Cube.stab ρ) := by
  set A : System (ι → Bool) := Cube.ternarySystem
  set θ := 4 * β with hθ
  set σ : ℝ := (9 : ℝ) ^ (-(1 / 4 : ℝ)) with hσ
  set W : MvPolynomial (ι → Bool) ℝ := ∑ S : Finset ι, Cube.coeff S ^ 2
  set N : ℝ := 2 ^ Fintype.card ι
  have hσ0 : 0 ≤ σ := by positivity
  have hσ3 : 3 * σ ^ 2 ≤ 1 := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hσ1 : σ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have he : 0 < ε ^ (θ - 1) := Real.rpow_pos_of_pos hε _
  have heθ : 0 < ε ^ θ := Real.rpow_pos_of_pos hε _
  have hθ1 : 0 ≤ 1 - θ := by simp only [θ]; linarith
  set c : ℝ := θ * ε ^ (θ - 1) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by simp only [θ]; linarith) he.le
  -- Comparing Fourier weights: `Stab_ρ ≤ (1 - θ) ε^θ E[f²] + θ ε^{θ-1} Stab_σ`.
  set w : Finset ι → ℝ := fun S ↦ (1 - θ) * ε ^ θ + c * σ ^ S.card - ρ ^ S.card
  have hw : ∀ S : Finset ι, 0 ≤ w S ∧ w S ≤ (1 - θ) * ε ^ θ + c := by
    intro S
    refine ⟨by
      have := pow_le_tangent hρ0 hβ hβ4 hρ hε S.card
      simp only [w, c, θ]
      linarith, ?_⟩
    have h1 : c * σ ^ S.card ≤ c := mul_le_of_le_one_right hc0 (pow_le_one₀ hσ0 hσ1)
    have h2 : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 _
    simp only [w]
    linarith
  have hP : Derives A 4 0 (N * ((1 - θ) * ε ^ θ + c)) (∑ S, C (w S) * Cube.coeff S ^ 2) :=
    sum_C_mul_coeff_sq A (by norm_num) 0 hw
  have hS := (small_set_expansion (ι := ι) hσ3 hε).C_mul hc0
  refine ((hP.add hS).mono_size ?_).congr ?_
  · -- The size.
    set X : ℝ := (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3
    have hX : N ≤ X := by
      have hE : 1 ≤ (1 + ε) ^ 4 / ε ^ 3 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        calc ε ^ 3 ≤ (1 + ε) ^ 3 := pow_le_pow_left₀ hε.le (by linarith) 3
          _ ≤ (1 + ε) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h16 : N ≤ 16 ^ Fintype.card ι := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc N ≤ 16 ^ Fintype.card ι := h16
        _ ≤ (1 + ε) ^ 4 / ε ^ 3 * 16 ^ Fintype.card ι := le_mul_of_one_le_left (by positivity) hE
        _ = X := by simp only [X]; ring
    have hθ1' : θ ≤ 1 := by simp only [θ]; linarith
    have hcle : c ≤ ε ^ (θ - 1) := mul_le_of_le_one_left he.le hθ1'
    have hZs : 5 * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3 = 5 * X := by
      simp only [X]; ring
    have hZ : 6 * (ε ^ θ + ε ^ (θ - 1)) * (1 + ε) ^ 4 * 16 ^ Fintype.card ι / ε ^ 3 =
        6 * (ε ^ θ + ε ^ (θ - 1)) * X := by
      simp only [X]; ring
    rw [hZs, hZ]
    have hX0 : 0 ≤ X := (by positivity : (0 : ℝ) ≤ N).trans hX
    have t1 : N * ((1 - θ) * ε ^ θ) ≤ X * ε ^ θ :=
      mul_le_mul hX (mul_le_of_le_one_left heθ.le (by linarith)) (by positivity) hX0
    have t2 : N * c ≤ X * ε ^ (θ - 1) := mul_le_mul hX hcle hc0 hX0
    have t3 : c * (5 * X) ≤ ε ^ (θ - 1) * (5 * X) :=
      mul_le_mul_of_nonneg_right hcle (by positivity)
    linarith [mul_nonneg hX0 heθ.le, mul_nonneg hX0 he.le]
  · -- The identity.
    have k2 : ε * ε ^ (θ - 1) = ε ^ θ := by
      conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
      rw [Real.rpow_add hε, Real.rpow_one]
    have k3 : ε ^ (θ - 1) = ε ^ (θ - 4) * ε ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hε]
      congr 1
      push_cast
      ring
    have s1 : C ((1 - θ) * ε ^ θ) + C c * C (3 * ε / 4) =
        (C ((1 - β) * ε ^ (4 * β)) : MvPolynomial (ι → Bool) ℝ) := by
      rw [← C_mul, ← C_add]
      congr 1
      rw [← hθ, hc, ← k2]
      simp only [θ]
      ring
    have s2 : C c * C ((4 * ε ^ 3)⁻¹) =
        (C (β * ε ^ (4 * β - 4)) : MvPolynomial (ι → Bool) ℝ) := by
      rw [← C_mul]
      congr 1
      rw [hc, k3, ← hθ]
      field_simp
      exact hθ
    have hW : ∑ S : Finset ι, C (w S) * Cube.coeff S ^ 2 =
        C ((1 - θ) * ε ^ θ) * W + C c * Cube.stab σ - Cube.stab ρ := by
      simp only [W, Cube.stab, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ ↦ ?_
      simp only [w, map_sub, map_add, map_mul]
      ring
    rw [hW]
    linear_combination W * s1 + W ^ 2 * s2

end Derives

end SoS
