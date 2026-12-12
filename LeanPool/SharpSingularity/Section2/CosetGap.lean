/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.Bichar
public import LeanPool.SharpSingularity.Section2.ThreeLinesInterp

/-!
# A uniform coset gap

This is Lemma 2.1 of the earlier manuscript and an elementary variant of Lemma 7.1
of the cubic paper, with an explicit bound. See the project entry module for the source mapping.

Let `W` be a symmetric nondegenerate bicharacter on a finite abelian group `Γ` of order `M`,
and `π` a probability vector on `Γ`. For phases `ζ` put

  `B_u(ζ) = ∑_{a,b} W(a,b) (π_a π_b)^{1-u} ζ_a ζ_b`,

so that `|B_u| ≤ M^u` for `0 ≤ u ≤ 1/2`. We prove that `|B_u| ≤ (1 - c) M^u`
for `0 < u < 1/2`, with `c > 0` depending only on `δ` and `u`, unless `π` puts mass more than
`1 - δ` on a coset of a self-dual subgroup `H = H^⊥`.

We do not use the inverse theorem of Eisner–Tao. By three lines it suffices to show that
`|B_0(ζ)| ≥ 1 - s²` and `|B_{1/2}(ζ')| ≥ √M (1 - s²)` cannot both hold for a `δ`-far law
when `s = δ/1000`. The first gives `E_{a,a'∼π} |π̂(a-a')|² ≥ 1 - 4s²` (a box-norm Cauchy step).
The second says that `φ = M^{-1/2} ψ̂`, `ψ = √π ζ'`, is close to a multiple
of `star ψ`. Since
`π̂(h) = ∑_b star (φ b) * φ (b + h)`,
the law `|φ|² ≈ π` is nearly invariant under typical differences.
A spectral gap `|π̂|(1-|π̂|²) ≤ 9s` makes `S = {|π̂| ≥ 1/2}` a subgroup, `π` concentrates on a
coset of `H = S^⊥`, a translation argument gives `H ⊆ S ⊆ H^⊥`, and periodicity of
`|(ψ 1_C)^|` under `H^⊥` gives `H^⊥ ⊆ H`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- `H` is self-dual for `W`: `H = H^⊥`. -/
def IsSelfDual (W : Γ → Γ → ℂ) (H : AddSubgroup Γ) : Prop :=
  ∀ a, a ∈ H ↔ ∀ h ∈ H, W a h = 1

open Classical in
/-- `π` is `δ`-far: every coset of every self-dual subgroup has mass at most `1 - δ`. -/
def IsFar (W : Γ → Γ → ℂ) (π : Γ → ℝ) (δ : ℝ) : Prop :=
  ∀ H : AddSubgroup Γ, IsSelfDual W H → ∀ a0 : Γ,
    ∑ x ∈ univ.filter (fun x => x - a0 ∈ H), π x ≤ 1 - δ

/-- `π̂(k) = ∑_a π_a W(a,k)`. -/
noncomputable def phat (W : Γ → Γ → ℂ) (π : Γ → ℝ) (k : Γ) : ℂ := ∑ a, (π a : ℂ) * W a k

/-- `ψ_a = √π_a ζ_a`. -/
noncomputable def psiOf (π : Γ → ℝ) (ζ : Γ → ℂ) (a : Γ) : ℂ := ((Real.sqrt (π a) : ℝ) : ℂ) * ζ a

/-- The unitary transform `M^{-1/2} f̂`. -/
noncomputable def uft (W : Γ → Γ → ℂ) (f : Γ → ℂ) (b : Γ) : ℂ :=
  ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ)⁻¹ * ft W f b

/-! ### Elementary inequalities -/

theorem wjensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) : (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = w i * x i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, hw1, one_mul] at h
  exact h

theorem l1_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i ^ 2 = 1) (hv1 : ∑ i, v i ^ 2 = 1) :
    (∑ i, |u i ^ 2 - v i ^ 2|) ^ 2 ≤ 4 * ∑ i, (u i - v i) ^ 2 := by
  have e : ∀ i, |u i ^ 2 - v i ^ 2| = |u i - v i| * (u i + v i) := by
    intro i
    rw [show u i ^ 2 - v i ^ 2 = (u i - v i) * (u i + v i) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hu i) (hv i))]
  simp_rw [e]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => |u i - v i|) (fun i => u i + v i)
  have h2 : ∑ i, (u i + v i) ^ 2 ≤ 4 := by
    calc ∑ i, (u i + v i) ^ 2 ≤ ∑ i, (2 * u i ^ 2 + 2 * v i ^ 2) :=
          sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - v i)]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hu1, hv1]; norm_num
  simp only [sq_abs] at h
  calc _ ≤ _ := h
    _ ≤ (∑ i, (u i - v i) ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left h2 (sum_nonneg fun i _ => sq_nonneg _)
    _ = _ := by ring

theorem norm_sq_sub_eq (x c : ℂ) :
    ‖x - c‖ ^ 2 = ‖x‖ ^ 2 + ‖c‖ ^ 2 - 2 * (x * star c).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.star_def]

theorem norm_add_sq_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 3 / 2 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - 2 * ‖y‖), norm_nonneg x, norm_nonneg y]

theorem norm_sub_sq_le (x y z : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖z - y‖ ^ 2 := by
  have h : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
  have := norm_nonneg (x - y)
  nlinarith [sq_nonneg (‖x - z‖ - ‖z - y‖), norm_nonneg (x - z), norm_nonneg (z - y)]

theorem num_sq_le {X c : ℝ} (hX : 0 ≤ X) (hc : 0 ≤ c) (h : X ^ 2 ≤ c ^ 2) : X ≤ c :=
  (pow_le_pow_iff_left₀ hX hc two_ne_zero).mp h

theorem num_big {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h : x * (1 - x ^ 2) ≤ 9 * s)
    (hx : 1 / 2 ≤ x) : 1 - 18 * s ≤ x ^ 2 := by
  have h1p : 0 ≤ 1 - x ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hx h1p]

theorem num_big' {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h : 1 - 18 * s ≤ x ^ 2) :
    1 - 18 * s ≤ x := by nlinarith

theorem num_gap {x y s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 ≤ s)
    (hy : y * (1 - x ^ 2) ≤ 6 * s) (hle : x ≤ y + 3 * s) : x * (1 - x ^ 2) ≤ 9 * s := by
  have h1p : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1p' : 1 - x ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hle h1p]

theorem num_sq_add {u v w : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : w ≤ u + v) :
    w ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

theorem num_sq_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ x := by nlinarith

theorem starR (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

omit [DecidableEq Γ] in
theorem sum_shift (f : Γ → ℝ) (h : Γ) : ∑ b, f (b + h) = ∑ b, f b :=
  Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)

omit [DecidableEq Γ] in
theorem sum_shift' (f : Γ → ℂ) (h : Γ) : ∑ b, f (b + h) = ∑ b, f b :=
  Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)

/-! ### Properties of `π̂` -/

section

variable {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ} (hπ0 : ∀ a, 0 ≤ π a)
  (hπ1 : ∑ a, π a = 1)

include hW hπ0 hπ1 in
omit [DecidableEq Γ] in
theorem norm_phat_le (k : Γ) : ‖phat W π k‖ ≤ 1 := by
  classical
  unfold phat
  calc ‖∑ a, (π a : ℂ) * W a k‖ ≤ ∑ a, ‖(π a : ℂ) * W a k‖ := norm_sum_le _ _
    _ = ∑ a, π a := sum_congr rfl fun a _ => by
        rw [norm_mul, hW.norm_eq, mul_one, Complex.norm_real, Real.norm_of_nonneg (hπ0 a)]
    _ = 1 := hπ1

include hW hπ1 in
omit [DecidableEq Γ] in
theorem phat_zero : phat W π 0 = 1 := by
  classical
  unfold phat
  simp only [hW.zero_right, mul_one]
  exact_mod_cast hπ1

include hW in
omit [DecidableEq Γ] in
theorem phat_neg (k : Γ) : phat W π (-k) = star (phat W π k) := by
  classical
  unfold phat
  rw [star_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hW.neg_right, star_mul', starR]

include hW in
omit [DecidableEq Γ] in
theorem sum_sum_W_sub (k : Γ) :
    ∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) * W (a - a') k = ((‖phat W π k‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [bichar_sq_norm_ofReal]
  unfold phat
  rw [star_sum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [hW.sub_left, star_mul', starR]
  push_cast
  ring

include hW in
omit [DecidableEq Γ] in
theorem sum_sum_W_sub_re (k : Γ) :
    ∑ a, ∑ a', π a * π a' * (W (a - a') k).re = ‖phat W π k‖ ^ 2 := by
  classical
  have h := congrArg Complex.re (sum_sum_W_sub hW (π := π) k)
  simp only [Complex.re_sum, Complex.ofReal_re] at h
  rw [← h]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [Complex.re_ofReal_mul]

include hW hπ1 in
omit [DecidableEq Γ] in
theorem dev_eq (k : Γ) (c : ℂ) (hc : ‖c‖ = 1) :
    ∑ a, π a * ‖W a k - c‖ ^ 2 = 2 - 2 * (star c * phat W π k).re := by
  classical
  have e : ∀ a, π a * ‖W a k - c‖ ^ 2 = 2 * π a - 2 * (star c * ((π a : ℂ) * W a k)).re := by
    intro a
    rw [norm_sq_sub_eq, hW.norm_eq, hc]
    have : (star c * ((π a : ℂ) * W a k)).re = π a * (W a k * star c).re := by
      rw [show star c * ((π a : ℂ) * W a k) = (π a : ℂ) * (W a k * star c) by ring,
        Complex.re_ofReal_mul]
    rw [this]
    ring
  rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, ← mul_sum, hπ1]
  unfold phat
  rw [mul_sum, Complex.re_sum, mul_sum]
  ring

omit [AddCommGroup Γ] [DecidableEq Γ] in
theorem pair_jensen (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (x : Γ → Γ → ℝ) :
    (∑ a, ∑ a', π a * π a' * x a a') ^ 2 ≤ ∑ a, ∑ a', π a * π a' * x a a' ^ 2 := by
  classical
  have hw1 : ∑ p : Γ × Γ, π p.1 * π p.2 = 1 := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, hπ1, one_mul]
  have := wjensen univ (fun p : Γ × Γ => π p.1 * π p.2) (fun p => x p.1 p.2)
    (fun p _ => mul_nonneg (hπ0 _) (hπ0 _)) hw1
  simpa only [Fintype.sum_prod_type] using this

omit [AddCommGroup Γ] [DecidableEq Γ] in
theorem pair_sum_one (hπ1 : ∑ a, π a = 1) : ∑ a, ∑ a', π a * π a' = 1 := by
  classical
  rw [← sum_mul_sum, hπ1, one_mul]

include hW hπ0 hπ1 in
omit [DecidableEq Γ] in
/-- The box-norm step: `|B_0(ζ)|⁴ ≤ E_{a,a'} |π̂(a-a')|²`. -/
theorem box_bound (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖ ^ 4 ≤
      ∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖ ^ 2 := by
  classical
  set Z : Γ → ℂ := fun b => ∑ a, (π a : ℂ) * (W a b * ζ a) with hZdef
  have hB : ∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b =
      ∑ b, (π b : ℂ) * ζ b * Z b := by
    simp only [Z, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    push_cast
    ring
  have h1 : ‖∑ b, (π b : ℂ) * ζ b * Z b‖ ≤ ∑ b, π b * ‖Z b‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
    rw [norm_mul, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (hπ0 b)]
  have h2 : (∑ b, π b * ‖Z b‖) ^ 2 ≤ ∑ b, π b * ‖Z b‖ ^ 2 :=
    wjensen _ _ _ (fun b _ => hπ0 b) hπ1
  have hZsq : ∀ b, ((‖Z b‖ ^ 2 : ℝ) : ℂ) = ∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) *
      (ζ a * star (ζ a')) * (W a b * star (W a' b)) := by
    intro b
    rw [bichar_sq_norm_ofReal]
    simp only [Z]
    rw [star_sum, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have h3c : ((∑ b, π b * ‖Z b‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) * (ζ a * star (ζ a') * phat W π (a - a')) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hZsq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    unfold phat
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← hW.sub_left, hW.symm (a - a') b]
    push_cast
    ring
  have hnn : 0 ≤ ∑ b, π b * ‖Z b‖ ^ 2 :=
    sum_nonneg fun b _ => mul_nonneg (hπ0 b) (sq_nonneg _)
  have h3 : ∑ b, π b * ‖Z b‖ ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖ := by
    calc ∑ b, π b * ‖Z b‖ ^ 2 = ‖((∑ b, π b * ‖Z b‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) * (ζ a * star (ζ a') * phat W π (a - a'))‖ := by
          rw [h3c]
      _ ≤ ∑ a, ∑ a', ‖((π a * π a' : ℝ) : ℂ) * (ζ a * star (ζ a') * phat W π (a - a'))‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
      _ = _ := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_star, hζ, hζ, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (hπ0 a) (hπ0 a'))]
          ring
  have h4 := pair_jensen hπ0 hπ1 (fun a a' => ‖phat W π (a - a')‖)
  have hn1 : 0 ≤ ∑ b, π b * ‖Z b‖ := sum_nonneg fun b _ => mul_nonneg (hπ0 b) (norm_nonneg _)
  rw [hB]
  calc ‖∑ b, (π b : ℂ) * ζ b * Z b‖ ^ 4 ≤ (∑ b, π b * ‖Z b‖) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 4
    _ = ((∑ b, π b * ‖Z b‖) ^ 2) ^ 2 := by ring
    _ ≤ (∑ b, π b * ‖Z b‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ ≤ (∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖) ^ 2 := pow_le_pow_left₀ hnn h3 2
    _ ≤ _ := h4

end

/-! ### The unitary transform -/

section

variable {W : Γ → Γ → ℂ} (hW : IsBichar W)

theorem unit_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ (star (z / (‖z‖ : ℂ)) * z).re = ‖z‖ := by
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self hn]
  · rw [star_div₀, starR, div_mul_eq_mul_div, ← bichar_sq_norm_ofReal]
    rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) / ((‖z‖ : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) by
      field_simp
      push_cast
      ring]
    exact Complex.ofReal_re _

omit [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ] in
theorem norm_psiOf {π : Γ → ℝ} {ζ : Γ → ℂ} (hζ : ∀ a, ‖ζ a‖ = 1) (a : Γ) :
    ‖psiOf π ζ a‖ = Real.sqrt (π a) := by
  classical
  unfold psiOf
  rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

omit [DecidableEq Γ] [Fintype Γ] in
omit [AddCommGroup Γ] in
theorem norm_psiOf_sq {π : Γ → ℝ} (hπ0 : ∀ a, 0 ≤ π a) {ζ : Γ → ℂ} (hζ : ∀ a, ‖ζ a‖ = 1)
    (a : Γ) : ‖psiOf π ζ a‖ ^ 2 = π a := by
  classical
  rw [norm_psiOf hζ, Real.sq_sqrt (hπ0 a)]

omit [AddCommGroup Γ] [DecidableEq Γ] in
theorem sqrtM_sq : ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) =
    (Fintype.card Γ : ℂ) := by
  classical
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

omit [DecidableEq Γ] in
theorem sqrtM_ne_zero : ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) ≠ 0 := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  exact_mod_cast (Real.sqrt_pos.mpr hM).ne'

include hW in
omit [DecidableEq Γ] in
theorem uft_parseval (f : Γ → ℂ) : ∑ b, ‖uft W f b‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  unfold uft
  simp_rw [norm_mul, mul_pow]
  rw [← mul_sum, hW.parseval, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hM.le, ← mul_assoc,
    inv_mul_cancel₀ hM.ne', one_mul]

include hW in
omit [DecidableEq Γ] in
theorem uft_autocorr (f : Γ → ℂ) (h : Γ) :
    ∑ b, star (uft W f b) * uft W f (b + h) = ∑ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) * W x h := by
  classical
  have hM : (Fintype.card Γ : ℂ) ≠ 0 := by
    have : 0 < Fintype.card Γ := Fintype.card_pos
    exact_mod_cast this.ne'
  set r : ℂ := ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) with hr
  have hrs : star r = r := by rw [hr, Complex.star_def, Complex.conj_ofReal]
  have e : ∀ b, star (uft W f b) * uft W f (b + h) =
      (r * r)⁻¹ * (star (ft W f b) * ft W f (b + h)) := by
    intro b
    unfold uft
    rw [star_mul', star_inv₀, ← hr, hrs, mul_inv]
    ring
  simp_rw [e]
  rw [← mul_sum, hW.sum_star_ft_mul_ft_add, hr, sqrtM_sq, ← mul_assoc, inv_mul_cancel₀ hM,
    one_mul]

include hW in
omit [DecidableEq Γ] hW in
theorem B2_eq (π : Γ → ℝ) (ζ : Γ → ℂ) :
    ∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) * ζ a * ζ b =
      ((Real.sqrt (Fintype.card Γ) : ℝ) : ℂ) * ∑ b, psiOf π ζ b * uft W (psiOf π ζ) b := by
  classical
  have hr := sqrtM_ne_zero (Γ := Γ)
  unfold uft ft psiOf
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  field_simp
  push_cast
  ring

end
/-! ### The Fourier side of `Λ_{1/2}` -/

omit [DecidableEq Γ] in
theorem fourier_close {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 1000)
    (ζ' : Γ → ℂ) (hζ' : ∀ a, ‖ζ' a‖ = 1)
    (h2 : Real.sqrt (Fintype.card Γ) * (1 - s ^ 2) ≤
      ‖∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) * ζ' a * ζ' b‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∑ b, ‖uft W (psiOf π ζ') b - c * star (psiOf π ζ' b)‖ ^ 2 ≤ 2 * s ^ 2 := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hP1 := pair_sum_one hπ1
  have hphat1 := norm_phat_le hW hπ0 hπ1
  have hpp : ∀ a a', 0 ≤ π a * π a' := fun a a' => mul_nonneg (hπ0 a) (hπ0 a')
  -- Step B: the Fourier side.
  set ψ := psiOf π ζ' with hψ
  set φ := uft W ψ with hφ
  have hψ2 : ∀ b, ‖ψ b‖ ^ 2 = π b := norm_psiOf_sq hπ0 hζ'
  have hψ1 : ∑ b, ‖ψ b‖ ^ 2 = 1 := by simp_rw [hψ2]; exact hπ1
  have hφ1 : ∑ b, ‖φ b‖ ^ 2 = 1 := by rw [hφ, uft_parseval hW, hψ1]
  have hauto : ∀ h, phat W π h = ∑ b, star (φ b) * φ (b + h) := by
    intro h
    rw [hφ, uft_autocorr hW]
    unfold phat
    simp_rw [hψ2]
  obtain ⟨c, hc1, hclose⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ b, ‖φ b - c * star (ψ b)‖ ^ 2 ≤ 2 * s ^ 2 := by
    set T := ∑ b, ψ b * φ b with hT
    have hT1 : 1 - s ^ 2 ≤ ‖T‖ := by
      rw [B2_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
      exact le_of_mul_le_mul_left h2 (Real.sqrt_pos.mpr hM)
    have hT0 : T ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hT1
      nlinarith
    obtain ⟨hu1, hu2⟩ := unit_of_ne_zero hT0
    refine ⟨T / (‖T‖ : ℂ), hu1, ?_⟩
    have e : ∀ b, ‖φ b - T / (‖T‖ : ℂ) * star (ψ b)‖ ^ 2 =
        ‖φ b‖ ^ 2 + ‖ψ b‖ ^ 2 - 2 * (star (T / (‖T‖ : ℂ)) * (ψ b * φ b)).re := by
      intro b
      rw [norm_sq_sub_eq, norm_mul, norm_star, hu1, one_mul, star_mul', star_star]
      congr 3
      ring
    rw [sum_congr rfl fun b _ => e b, sum_sub_distrib, sum_add_distrib, hφ1, hψ1, ← mul_sum,
      ← Complex.re_sum, ← mul_sum, ← hT, hu2]
    linarith
  exact ⟨c, hc1, hclose⟩

omit [DecidableEq Γ] in
/-- The law `g² = |φ|²` and the spectral measure `p` of `g`. -/
theorem spectral_setup {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 1000)
    (ζ' : Γ → ℂ) (hζ' : ∀ a, ‖ζ' a‖ = 1)
    (hA : 1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖ ^ 2)
    {c : ℂ} (hc1 : ‖c‖ = 1)
    (hclose : ∑ b, ‖uft W (psiOf π ζ') b - c * star (psiOf π ζ' b)‖ ^ 2 ≤ 2 * s ^ 2) :
    ∃ g p : Γ → ℝ, (∀ b, 0 ≤ g b) ∧ ∑ b, g b ^ 2 = 1 ∧ ∑ b, |π b - g b ^ 2| ≤ 3 * s ∧
      (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      (∀ h, ∑ b, g b * g (b + h) = ∑ k, p k * (W h k).re) ∧
      1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a')) := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hP1 := pair_sum_one hπ1
  have hphat1 := norm_phat_le hW hπ0 hπ1
  have hpp : ∀ a a', 0 ≤ π a * π a' := fun a a' => mul_nonneg (hπ0 a) (hπ0 a')
  -- Step B: the Fourier side.
  set ψ := psiOf π ζ' with hψ
  set φ := uft W ψ with hφ
  have hψ2 : ∀ b, ‖ψ b‖ ^ 2 = π b := norm_psiOf_sq hπ0 hζ'
  have hψ1 : ∑ b, ‖ψ b‖ ^ 2 = 1 := by simp_rw [hψ2]; exact hπ1
  have hφ1 : ∑ b, ‖φ b‖ ^ 2 = 1 := by rw [hφ, uft_parseval hW, hψ1]
  have hauto : ∀ h, phat W π h = ∑ b, star (φ b) * φ (b + h) := by
    intro h
    rw [hφ, uft_autocorr hW]
    unfold phat
    simp_rw [hψ2]
  set g : Γ → ℝ := fun b => ‖φ b‖ with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => norm_nonneg _
  have hg1 : ∑ b, g b ^ 2 = 1 := hφ1
  have hsq : ∀ b, Real.sqrt (π b) ^ 2 = π b := fun b => Real.sq_sqrt (hπ0 b)
  have hgπ : ∑ b, (Real.sqrt (π b) - g b) ^ 2 ≤ 2 * s ^ 2 := by
    refine le_trans (sum_le_sum fun b _ => ?_) hclose
    have e : ‖c * star (ψ b)‖ = Real.sqrt (π b) := by
      rw [norm_mul, hc1, one_mul, norm_star, hψ, norm_psiOf hζ']
    have : |Real.sqrt (π b) - g b| ≤ ‖φ b - c * star (ψ b)‖ := by
      rw [← e, abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    calc (Real.sqrt (π b) - g b) ^ 2 = |Real.sqrt (π b) - g b| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hπρ : ∑ b, |π b - g b ^ 2| ≤ 3 * s := by
    have := l1_sq_le (fun b => Real.sqrt (π b)) g (fun b => Real.sqrt_nonneg _) hg0
      (by simp_rw [hsq]; exact hπ1) hg1
    simp only [hsq] at this
    have hX0 : 0 ≤ ∑ b, |π b - g b ^ 2| := sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hβ : ∀ h, ‖phat W π h‖ ≤ ∑ b, g b * g (b + h) := by
    intro h
    rw [hauto h]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
    rw [norm_mul, norm_star]
  -- The spectral measure of `g`.
  set p : Γ → ℝ := fun k => ‖ft W (fun x => (g x : ℂ)) k‖ ^ 2 / Fintype.card Γ with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k => div_nonneg (sq_nonneg _) hM.le
  have hp1 : ∑ k, p k = 1 := by
    simp only [hp]
    rw [← sum_div, hW.parseval]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hg1, mul_one, div_self hM.ne']
  have hspec : ∀ h, ∑ b, g b * g (b + h) = ∑ k, p k * (W h k).re := by
    intro h
    have e := congrArg Complex.re (hW.sum_mul_star_shift (fun x => (g x : ℂ)) h)
    have l : (∑ x, (g x : ℂ) * star ((g (x + h) : ℝ) : ℂ)).re = ∑ b, g b * g (b + h) := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← l, e]
    rw [show ((Fintype.card Γ : ℂ))⁻¹ = ((((Fintype.card Γ : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    simp only [hp]
    ring
  have hββ : 1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a')) := by
    refine hA.trans (sum_le_sum fun a _ => sum_le_sum fun a' _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hpp a a')
    have := hphat1 (a - a')
    have := hβ (a - a')
    nlinarith [norm_nonneg (phat W π (a - a'))]
  exact ⟨g, p, hg0, hg1, hπρ, hp0, hp1, hspec, hββ⟩

omit [DecidableEq Γ] in
/-- The spectral gap `|π̂|(1 - |π̂|²) ≤ 9s`. -/
theorem spectral_gap {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs0 : 0 < s)
    (g : Γ → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∑ b, g b ^ 2 = 1)
    (hπρ : ∑ b, |π b - g b ^ 2| ≤ 3 * s)
    (hββ : 1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a'))) (k : Γ) :
    ‖phat W π k‖ * (1 - ‖phat W π k‖ ^ 2) ≤ 9 * s := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hP1 := pair_sum_one hπ1
  have hphat1 := norm_phat_le hW hπ0 hπ1
  have hpp : ∀ a a', 0 ≤ π a * π a' := fun a a' => mul_nonneg (hπ0 a) (hπ0 a')
  -- Translation defects of `g` and of `ρ = g²`.
  set D : Γ → ℝ := fun h => ∑ b, |g b ^ 2 - g (b + h) ^ 2| with hD
  have hshift1 : ∀ h, ∑ b, g (b + h) ^ 2 = 1 := fun h => by
    rw [sum_shift (fun b => g b ^ 2) h]; exact hg1
  have hdef : ∀ h, ∑ b, (g b - g (b + h)) ^ 2 = 2 - 2 * ∑ b, g b * g (b + h) := by
    intro h
    have : ∀ b, (g b - g (b + h)) ^ 2 = g b ^ 2 + g (b + h) ^ 2 - 2 * (g b * g (b + h)) :=
      fun b => by ring
    rw [sum_congr rfl fun b _ => this b, sum_sub_distrib, sum_add_distrib, hg1, hshift1,
      ← mul_sum]
    ring
  have hDsq : ∀ h, D h ^ 2 ≤ 4 * ∑ b, (g b - g (b + h)) ^ 2 := fun h =>
    l1_sq_le g (fun b => g (b + h)) hg0 (fun b => hg0 _) hg1 (hshift1 h)
  have hD0 : ∀ h, 0 ≤ D h := fun h => sum_nonneg fun _ _ => abs_nonneg _
  have hDavg : ∑ a, ∑ a', π a * π a' * D (a - a') ≤ 6 * s := by
    have hj := pair_jensen hπ0 hπ1 (fun a a' => D (a - a'))
    have hb : ∑ a, ∑ a', π a * π a' * D (a - a') ^ 2 ≤ 32 * s ^ 2 := by
      calc ∑ a, ∑ a', π a * π a' * D (a - a') ^ 2
          ≤ ∑ a, ∑ a', (8 * (π a * π a') - 8 * (π a * π a' * ∑ b, g b * g (b + (a - a')))) :=
            sum_le_sum fun a _ => sum_le_sum fun a' _ => by
              have h := hDsq (a - a')
              rw [hdef] at h
              have := mul_le_mul_of_nonneg_left h (hpp a a')
              linarith
        _ = 8 * ∑ a, ∑ a', π a * π a' -
              8 * ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a')) := by
            simp only [sum_sub_distrib, mul_sum]
        _ ≤ 32 * s ^ 2 := by rw [hP1]; linarith
    have h0 : 0 ≤ ∑ a, ∑ a', π a * π a' * D (a - a') :=
      sum_nonneg fun a _ => sum_nonneg fun a' _ => mul_nonneg (hpp a a') (hD0 _)
    exact num_sq_le h0 (by positivity) (by nlinarith)
  -- The spectral gap.
  have hgap : ∀ k, ‖phat W π k‖ * (1 - ‖phat W π k‖ ^ 2) ≤ 9 * s := by
    intro k
    set ρc : Γ → ℂ := fun b => ((g b ^ 2 : ℝ) : ℂ) with hρc
    have hshiftW : ∀ d, ∑ b, ρc (b + d) * W b k = ft W ρc k * star (W d k) := by
      intro d
      have := sum_shift' (fun b => ρc b * W (b - d) k) d
      simp only [add_sub_cancel_right] at this
      rw [this]
      unfold ft
      rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [hW.sub_left]
      ring
    have hconj : ∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) * star (W (a - a') k) =
        ((‖phat W π k‖ ^ 2 : ℝ) : ℂ) := by
      have e := congrArg star (sum_sum_W_sub hW (π := π) k)
      rw [starR, star_sum] at e
      rw [← e]
      refine sum_congr rfl fun a _ => ?_
      rw [star_sum]
      refine sum_congr rfl fun a' _ => ?_
      rw [star_mul', starR]
    have hid : ft W ρc k * (((1 - ‖phat W π k‖ ^ 2 : ℝ)) : ℂ) =
        ∑ b, ((g b ^ 2 - ∑ a, ∑ a', π a * π a' * g (b + (a - a')) ^ 2 : ℝ) : ℂ) * W b k := by
      have e1 : ∀ b, ((g b ^ 2 - ∑ a, ∑ a', π a * π a' * g (b + (a - a')) ^ 2 : ℝ) : ℂ) * W b k =
          ρc b * W b k - ∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) * (ρc (b + (a - a')) * W b k) := by
        intro b
        simp only [ρc]
        push_cast
        rw [sub_mul, sum_mul]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun a' _ => by ring
      rw [sum_congr rfl fun b _ => e1 b, sum_sub_distrib]
      rw [sum_comm (s := univ) (t := univ)
        (f := fun b a => ∑ a', ((π a * π a' : ℝ) : ℂ) * (ρc (b + (a - a')) * W b k))]
      have e2 : ∀ a, ∑ b, ∑ a', ((π a * π a' : ℝ) : ℂ) * (ρc (b + (a - a')) * W b k) =
          ∑ a', ((π a * π a' : ℝ) : ℂ) * (ft W ρc k * star (W (a - a') k)) := by
        intro a
        rw [sum_comm]
        refine sum_congr rfl fun a' _ => ?_
        rw [← mul_sum, hshiftW]
      simp_rw [e2]
      have e3 : ∑ a, ∑ a', ((π a * π a' : ℝ) : ℂ) * (ft W ρc k * star (W (a - a') k)) =
          ft W ρc k * ((‖phat W π k‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hconj, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a' _ => by ring
      rw [e3]
      unfold ft
      push_cast
      ring
    have h1p : 0 ≤ 1 - ‖phat W π k‖ ^ 2 := by
      have := num_sq_le_one (norm_nonneg (phat W π k)) (hphat1 k)
      linarith [hphat1 k]
    have hn : ‖ft W ρc k‖ * (1 - ‖phat W π k‖ ^ 2) ≤ 6 * s := by
      calc ‖ft W ρc k‖ * (1 - ‖phat W π k‖ ^ 2)
          = ‖ft W ρc k * (((1 - ‖phat W π k‖ ^ 2 : ℝ)) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1p]
        _ = ‖∑ b, ((g b ^ 2 - ∑ a, ∑ a', π a * π a' * g (b + (a - a')) ^ 2 : ℝ) : ℂ) *
              W b k‖ := by rw [hid]
        _ ≤ ∑ b, |g b ^ 2 - ∑ a, ∑ a', π a * π a' * g (b + (a - a')) ^ 2| :=
            (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ => by
              rw [norm_mul, hW.norm_eq, mul_one, Complex.norm_real, Real.norm_eq_abs]))
        _ ≤ ∑ b, ∑ a, ∑ a', π a * π a' * |g b ^ 2 - g (b + (a - a')) ^ 2| :=
            sum_le_sum fun b _ => by
              have e : g b ^ 2 - ∑ a, ∑ a', π a * π a' * g (b + (a - a')) ^ 2 =
                  ∑ a, ∑ a', π a * π a' * (g b ^ 2 - g (b + (a - a')) ^ 2) := by
                have : ∑ a, ∑ a', π a * π a' * g b ^ 2 = g b ^ 2 := by
                  simp_rw [← sum_mul]
                  rw [hP1, one_mul]
                simp only [mul_sub, sum_sub_distrib]
                rw [this]
              rw [e]
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
              refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a' _ => ?_))
              rw [abs_mul, abs_of_nonneg (hpp a a')]
        _ = ∑ a, ∑ a', π a * π a' * D (a - a') := by
            rw [sum_comm]
            refine sum_congr rfl fun a _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun a' _ => ?_
            rw [hD, mul_sum]
        _ ≤ 6 * s := hDavg
    have hdiff : ‖phat W π k - ft W ρc k‖ ≤ 3 * s := by
      unfold phat ft
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) hπρ)
      rw [← sub_mul, norm_mul, hW.norm_eq, mul_one]
      simp only [ρc]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle : ‖phat W π k‖ ≤ ‖ft W ρc k‖ + 3 * s := by
      have := norm_sub_norm_le (phat W π k) (ft W ρc k)
      linarith
    exact num_gap (norm_nonneg _) (hphat1 k) hs0.le hn hle
  exact hgap k

omit [DecidableEq Γ] in
/-- Near invariance of `π` under the annihilator of the large spectrum. -/
theorem near_invariance {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 1000)
    (g p : Γ → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∑ b, g b ^ 2 = 1)
    (hπρ : ∑ b, |π b - g b ^ 2| ≤ 3 * s) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (hspec : ∀ h, ∑ b, g b * g (b + h) = ∑ k, p k * (W h k).re)
    (hββ : 1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a'))) (h0 : Γ)
    (hcond : ∀ k, 1 / 2 ≤ ‖phat W π k‖ → W h0 k = 1) :
    ∑ b, |π b - π (b + h0)| ≤ 16 * s := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hP1 := pair_sum_one hπ1
  have hphat1 := norm_phat_le hW hπ0 hπ1
  have hpp : ∀ a a', 0 ≤ π a * π a' := fun a a' => mul_nonneg (hπ0 a) (hπ0 a')
  have hpE : ∑ k, p k * ‖phat W π k‖ ^ 2 =
      ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a')) := by
    simp_rw [hspec, ← sum_sum_W_sub_re hW (π := π), mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun k _ => by ring
  have hE : ∑ k, p k * (1 - ‖phat W π k‖ ^ 2) ≤ 4 * s ^ 2 := by
    have : ∑ k, p k * (1 - ‖phat W π k‖ ^ 2) = 1 - ∑ k, p k * ‖phat W π k‖ ^ 2 := by
      simp_rw [mul_sub, mul_one]
      rw [sum_sub_distrib, hp1]
    rw [this, hpE]
    linarith
  -- Translation defects of `g` and of `ρ = g²`.
  set D : Γ → ℝ := fun h => ∑ b, |g b ^ 2 - g (b + h) ^ 2| with hD
  have hshift1 : ∀ h, ∑ b, g (b + h) ^ 2 = 1 := fun h => by
    rw [sum_shift (fun b => g b ^ 2) h]; exact hg1
  have hdef : ∀ h, ∑ b, (g b - g (b + h)) ^ 2 = 2 - 2 * ∑ b, g b * g (b + h) := by
    intro h
    have : ∀ b, (g b - g (b + h)) ^ 2 = g b ^ 2 + g (b + h) ^ 2 - 2 * (g b * g (b + h)) :=
      fun b => by ring
    rw [sum_congr rfl fun b _ => this b, sum_sub_distrib, sum_add_distrib, hg1, hshift1,
      ← mul_sum]
    ring
  have hDsq : ∀ h, D h ^ 2 ≤ 4 * ∑ b, (g b - g (b + h)) ^ 2 := fun h =>
    l1_sq_le g (fun b => g (b + h)) hg0 (fun b => hg0 _) hg1 (hshift1 h)
  have hD0 : ∀ h, 0 ≤ D h := fun h => sum_nonneg fun _ _ => abs_nonneg _
  have hDavg : ∑ a, ∑ a', π a * π a' * D (a - a') ≤ 6 * s := by
    have hj := pair_jensen hπ0 hπ1 (fun a a' => D (a - a'))
    have hb : ∑ a, ∑ a', π a * π a' * D (a - a') ^ 2 ≤ 32 * s ^ 2 := by
      calc ∑ a, ∑ a', π a * π a' * D (a - a') ^ 2
          ≤ ∑ a, ∑ a', (8 * (π a * π a') - 8 * (π a * π a' * ∑ b, g b * g (b + (a - a')))) :=
            sum_le_sum fun a _ => sum_le_sum fun a' _ => by
              have h := hDsq (a - a')
              rw [hdef] at h
              have := mul_le_mul_of_nonneg_left h (hpp a a')
              linarith
        _ = 8 * ∑ a, ∑ a', π a * π a' -
              8 * ∑ a, ∑ a', π a * π a' * ∑ b, g b * g (b + (a - a')) := by
            simp only [sum_sub_distrib, mul_sum]
        _ ≤ 32 * s ^ 2 := by rw [hP1]; linarith
    have h0 : 0 ≤ ∑ a, ∑ a', π a * π a' * D (a - a') :=
      sum_nonneg fun a _ => sum_nonneg fun a' _ => mul_nonneg (hpp a a') (hD0 _)
    exact num_sq_le h0 (by positivity) (by nlinarith)
  have hg_shift : ∑ b, (g b - g (b + h0)) ^ 2 ≤ 64 / 3 * s ^ 2 := by
    rw [hdef, hspec]
    have e : 2 - 2 * ∑ k, p k * (W h0 k).re = 2 * ∑ k, p k * (1 - (W h0 k).re) := by
      simp_rw [mul_sub, mul_one]
      rw [sum_sub_distrib, hp1]
      ring
    rw [e]
    have hpt : ∀ k, p k * (1 - (W h0 k).re) ≤ 8 / 3 * (p k * (1 - ‖phat W π k‖ ^ 2)) := by
      intro k
      have h1p : 0 ≤ 1 - ‖phat W π k‖ ^ 2 := by
        have := num_sq_le_one (norm_nonneg (phat W π k)) (hphat1 k)
        linarith [hphat1 k]
      by_cases hk : 1 / 2 ≤ ‖phat W π k‖
      · rw [hcond k hk, Complex.one_re, sub_self, mul_zero]
        have := mul_nonneg (hp0 k) h1p
        linarith
      · have hlt : ‖phat W π k‖ < 1 / 2 := lt_of_not_ge hk
        have hre : -1 ≤ (W h0 k).re := by
          have := Complex.abs_re_le_norm (W h0 k)
          rw [hW.norm_eq] at this
          linarith [neg_abs_le (W h0 k).re]
        have hq : 3 / 4 ≤ 1 - ‖phat W π k‖ ^ 2 := by
          have : ‖phat W π k‖ ^ 2 ≤ 1 / 4 := by
            have := norm_nonneg (phat W π k)
            nlinarith
          linarith
        have h2 : 1 - (W h0 k).re ≤ 8 / 3 * (1 - ‖phat W π k‖ ^ 2) := by linarith
        have := mul_le_mul_of_nonneg_left h2 (hp0 k)
        linarith
    calc 2 * ∑ k, p k * (1 - (W h0 k).re)
        ≤ 2 * ∑ k, 8 / 3 * (p k * (1 - ‖phat W π k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hpt k) (by norm_num)
      _ = 16 / 3 * ∑ k, p k * (1 - ‖phat W π k‖ ^ 2) := by rw [← mul_sum]; ring
      _ ≤ 64 / 3 * s ^ 2 := by linarith
  have hDρ : D h0 ≤ 10 * s := by
    have := hDsq h0
    exact num_sq_le (hD0 h0) (by positivity) (by nlinarith)
  have e1 : ∑ b, |π (b + h0) - g (b + h0) ^ 2| ≤ 3 * s := by
    rw [sum_shift (fun b => |π b - g b ^ 2|) h0]; exact hπρ
  calc ∑ b, |π b - π (b + h0)|
      ≤ ∑ b, (|π b - g b ^ 2| + |g b ^ 2 - g (b + h0) ^ 2| +
          |π (b + h0) - g (b + h0) ^ 2|) := sum_le_sum fun b _ => by
        have h1 := abs_sub_le (π b) (g b ^ 2) (π (b + h0))
        have h2 := abs_sub_le (g b ^ 2) (g (b + h0) ^ 2) (π (b + h0))
        rw [abs_sub_comm (g (b + h0) ^ 2) (π (b + h0))] at h2
        linarith
    _ = ∑ b, |π b - g b ^ 2| + D h0 + ∑ b, |π (b + h0) - g (b + h0) ^ 2| := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ 16 * s := by linarith

omit [DecidableEq Γ] in
private theorem largeSpectrum_add {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs1 : s ≤ 1 / 1000)
    (hS_big' : ∀ k, 1 / 2 ≤ ‖phat W π k‖ → 1 - 18 * s ≤ ‖phat W π k‖)
    (k1 k2 : Γ) (hk1 : 1 / 2 ≤ ‖phat W π k1‖) (hk2 : 1 / 2 ≤ ‖phat W π k2‖) :
    1 / 2 ≤ ‖phat W π (k1 + k2)‖ := by
  have hz1 : phat W π k1 ≠ 0 := fun h => by rw [h, norm_zero] at hk1; norm_num at hk1
  have hz2 : phat W π k2 ≠ 0 := fun h => by rw [h, norm_zero] at hk2; norm_num at hk2
  obtain ⟨hc1, hre1⟩ := unit_of_ne_zero hz1
  obtain ⟨hc2, hre2⟩ := unit_of_ne_zero hz2
  set c1 := phat W π k1 / (‖phat W π k1‖ : ℂ)
  set c2 := phat W π k2 / (‖phat W π k2‖ : ℂ)
  have hc12 : ‖c1 * c2‖ = 1 := by rw [norm_mul, hc1, hc2, one_mul]
  have d1 := dev_eq hW hπ1 k1 c1 hc1
  have d2 := dev_eq hW hπ1 k2 c2 hc2
  have d12 := dev_eq hW hπ1 (k1 + k2) (c1 * c2) hc12
  have hpt : ∀ a, ‖W a (k1 + k2) - c1 * c2‖ ^ 2 ≤
      2 * ‖W a k1 - c1‖ ^ 2 + 2 * ‖W a k2 - c2‖ ^ 2 := by
    intro a
    have e : W a (k1 + k2) - c1 * c2 = (W a k1 - c1) * W a k2 + c1 * (W a k2 - c2) := by
      rw [hW.add_right]; ring
    have : ‖W a (k1 + k2) - c1 * c2‖ ≤ ‖W a k1 - c1‖ + ‖W a k2 - c2‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hW.norm_eq, hc1, mul_one, one_mul]
    exact num_sq_add (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) this
  have hsum : ∑ a, π a * ‖W a (k1 + k2) - c1 * c2‖ ^ 2 ≤
      2 * ∑ a, π a * ‖W a k1 - c1‖ ^ 2 + 2 * ∑ a, π a * ‖W a k2 - c2‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => by
      have := mul_le_mul_of_nonneg_left (hpt a) (hπ0 a)
      linarith
  have hre12 : (star (c1 * c2) * phat W π (k1 + k2)).re ≤ ‖phat W π (k1 + k2)‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star, hc12, one_mul]
  have := hS_big' k1 hk1
  have := hS_big' k2 hk2
  rw [d1, d2, d12, hre1, hre2] at hsum
  linarith

open Classical in
omit [DecidableEq Γ] in
/-- **Coset structure.** The large spectrum is a subgroup `S`, `π` concentrates on a coset of
`H = S^⊥`, and `H` is isotropic. -/
theorem coset_structure {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 1000)
    (hA : 1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖ ^ 2)
    (hgap : ∀ k, ‖phat W π k‖ * (1 - ‖phat W π k‖ ^ 2) ≤ 9 * s)
    (hinv : ∀ h0, (∀ k, 1 / 2 ≤ ‖phat W π k‖ → W h0 k = 1) →
      ∑ b, |π b - π (b + h0)| ≤ 16 * s) :
    ∃ H : AddSubgroup Γ, (∀ a ∈ H, ∀ h ∈ H, W a h = 1) ∧
      ∃ a0, 1 - 18 * s ≤ ∑ x ∈ univ.filter (fun x => x - a0 ∈ H), π x := by
  classical
  have hM : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hP1 := pair_sum_one hπ1
  have hphat1 := norm_phat_le hW hπ0 hπ1
  have hpp : ∀ a a', 0 ≤ π a * π a' := fun a a' => mul_nonneg (hπ0 a) (hπ0 a')
  -- The large spectrum `S` is a subgroup.
  have hS_big : ∀ k, 1 / 2 ≤ ‖phat W π k‖ → 1 - 18 * s ≤ ‖phat W π k‖ ^ 2 := by
    intro k hk
    exact num_big (norm_nonneg _) (hphat1 k) (hgap k) hk
  have hS_big' : ∀ k, 1 / 2 ≤ ‖phat W π k‖ → 1 - 18 * s ≤ ‖phat W π k‖ := fun k hk =>
    num_big' (norm_nonneg _) (hphat1 k) (hS_big k hk)
  obtain ⟨S, hS⟩ : ∃ S : AddSubgroup Γ, ∀ k, k ∈ S ↔ 1 / 2 ≤ ‖phat W π k‖ :=
    ⟨{ carrier := {k | 1 / 2 ≤ ‖phat W π k‖}
       add_mem' := fun {k1 k2} h1 h2 => largeSpectrum_add hW hπ0 hπ1 hs1 hS_big' k1 k2 h1 h2
       zero_mem' := by
         change 1 / 2 ≤ ‖phat W π 0‖
         rw [phat_zero hW hπ1, norm_one]
         norm_num
       neg_mem' := fun {k} hk => by
         change 1 / 2 ≤ ‖phat W π (-k)‖
         rw [phat_neg hW, norm_star]
         exact hk }, fun k => Iff.rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : AddSubgroup Γ, ∀ a, a ∈ H ↔ ∀ k ∈ S, W a k = 1 :=
    ⟨{ carrier := {a | ∀ k ∈ S, W a k = 1}
       add_mem' := fun {a b} ha hb k hk => by
         rw [hW.add_left, ha k hk, hb k hk, one_mul]
       zero_mem' := fun k _ => hW.zero_left k
       neg_mem' := fun {a} ha k hk => by
         rw [hW.neg_left, ha k hk, star_one] }, fun a => Iff.rfl⟩
  -- Concentration on a coset of `H`.
  have hpS : ∀ k, k ∉ S → ‖phat W π k‖ < 1 / 2 := fun k hk => by
    rw [hS] at hk; exact lt_of_not_ge hk
  set Sf := univ.filter (· ∈ S) with hSf
  have hSf0 : (0 : ℝ) < Sf.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, by simp [Sf, S.zero_mem]⟩
  have hμH : 1 - 18 * s ≤ ∑ a, ∑ a', π a * π a' * (if a - a' ∈ H then 1 else 0) := by
    have hlow : (Sf.card : ℝ) * (1 - 18 * s) ≤ ∑ k ∈ Sf, ‖phat W π k‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun k hk => hS_big k ((hS k).mp (mem_filter.mp hk).2)
    have hid : ∑ k ∈ Sf, ‖phat W π k‖ ^ 2 =
        (Sf.card : ℝ) * ∑ a, ∑ a', π a * π a' * (if a - a' ∈ H then 1 else 0) := by
      simp_rw [← sum_sum_W_sub_re hW (π := π)]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a' _ => ?_
      rw [← mul_sum]
      have e := congrArg Complex.re (hW.sum_subgroup S (a - a'))
      rw [Complex.re_sum] at e
      rw [e]
      by_cases hx : a - a' ∈ H
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hH _).mp hx)), ite_eq_left_of_eq_true _ _
        (eq_true hx),
          Complex.natCast_re]
        ring
      · have hx' : ¬ ∀ k ∈ S, W (a - a') k = 1 := fun h => hx ((hH _).mpr h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx'), ite_eq_right_of_eq_false _ _ (eq_false hx)]
        simp
    have := hlow.trans hid.le
    exact le_of_mul_le_mul_left this hSf0
  obtain ⟨a0, ha0⟩ : ∃ a0, 1 - 18 * s ≤ ∑ x ∈ univ.filter (fun x => x - a0 ∈ H), π x := by
    obtain ⟨a0, ha0⟩ := Finite.exists_max
      (fun a => ∑ a', π a' * (if a - a' ∈ H then (1 : ℝ) else 0))
    refine ⟨a0, ?_⟩
    have e : ∑ x ∈ univ.filter (fun x => x - a0 ∈ H), π x =
        ∑ a', π a' * (if a0 - a' ∈ H then 1 else 0) := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      have : x - a0 ∈ H ↔ a0 - x ∈ H := by rw [← neg_sub a0 x, H.neg_mem_iff]
      by_cases hx : a0 - x ∈ H
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (this.mpr hx)), ite_eq_left_of_eq_true _ _ (eq_true
        hx),
          mul_one]
      · have hx' : ¬ x - a0 ∈ H := fun h => hx (this.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx'), ite_eq_right_of_eq_false _ _ (eq_false
          hx), mul_zero]
    rw [e]
    calc 1 - 18 * s ≤ ∑ a, ∑ a', π a * π a' * (if a - a' ∈ H then 1 else 0) := hμH
      _ = ∑ a, π a * ∑ a', π a' * (if a - a' ∈ H then 1 else 0) := by
          simp_rw [mul_sum, mul_assoc]
      _ ≤ ∑ a, π a * ∑ a', π a' * (if a0 - a' ∈ H then 1 else 0) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha0 a) (hπ0 a)
      _ = _ := by rw [← sum_mul, hπ1, one_mul]
  have hHS : ∀ h0 ∈ H, h0 ∈ S := by
    intro h0 hh0
    by_contra hnot
    have hDπ := hinv h0 (fun k hk => (hH h0).mp hh0 k ((hS k).mpr hk))
    set χ : Γ → ℝ := fun x => if x ∈ S ∧ x ∈ H then 1 else 0 with hχ
    have hχ0 : ∀ x, 0 ≤ χ x := fun x => by simp only [χ]; split_ifs <;> norm_num
    have hχ1 : ∀ x, χ x ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
    have hχsum : ∀ x, χ x + χ (x + h0) ≤ 1 := by
      intro x
      simp only [χ]
      split_ifs with ha hb
      · exact absurd (by simpa using S.sub_mem hb.1 ha.1) hnot
      all_goals norm_num
    have hχlow : ∀ x, 1 - (if x ∈ S then 0 else 1) - (if x ∈ H then 0 else 1) ≤ χ x := by
      intro x
      simp only [χ]
      by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ H <;> simp [h1, h2]
    set m0 := ∑ a, ∑ a', π a * π a' * χ (a - a') with hm0def
    set m1 := ∑ a, ∑ a', π a * π a' * χ (a - a' + h0) with hm1def
    have hm01 : m0 + m1 ≤ 1 := by
      rw [← hP1, hm0def, hm1def, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun a' _ => ?_
      have := mul_le_mul_of_nonneg_left (hχsum (a - a')) (hpp a a')
      linarith
    have hm1 : m0 - 16 * s ≤ m1 := by
      have e : m1 = ∑ a, ∑ y, π a * π (y + h0) * χ (a - y) := by
        rw [hm1def]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_shift (fun a' => π a * π a' * χ (a - a' + h0)) h0]
        refine sum_congr rfl fun y _ => ?_
        congr 2
        abel
      have h1 : m0 - ∑ a, ∑ y, π a * π (y + h0) * χ (a - y) ≤
          ∑ a, π a * ∑ y, |π y - π (y + h0)| := by
        rw [hm0def, ← sum_sub_distrib]
        refine sum_le_sum fun a _ => ?_
        rw [← sum_sub_distrib, mul_sum]
        refine sum_le_sum fun y _ => ?_
        have h2 : (π y - π (y + h0)) * χ (a - y) ≤ |π y - π (y + h0)| := by
          calc (π y - π (y + h0)) * χ (a - y) ≤ |π y - π (y + h0)| * χ (a - y) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (hχ0 _)
            _ ≤ |π y - π (y + h0)| * 1 :=
                mul_le_mul_of_nonneg_left (hχ1 _) (abs_nonneg _)
            _ = _ := mul_one _
        have := mul_le_mul_of_nonneg_left h2 (hπ0 a)
        have e2 : π a * π y * χ (a - y) - π a * π (y + h0) * χ (a - y) =
            π a * ((π y - π (y + h0)) * χ (a - y)) := by ring
        linarith
      have h3 : ∑ a, π a * ∑ y, |π y - π (y + h0)| ≤ 16 * s := by
        rw [← sum_mul, hπ1, one_mul]; exact hDπ
      rw [e]
      linarith
    have hm0 : 1 - 18 * s - 6 * s ^ 2 ≤ m0 := by
      have hSc : ∑ a, ∑ a', π a * π a' * (if a - a' ∈ S then 0 else 1) ≤ 6 * s ^ 2 := by
        calc ∑ a, ∑ a', π a * π a' * (if a - a' ∈ S then 0 else 1)
            ≤ ∑ a, ∑ a', (4 / 3 * (π a * π a') -
                4 / 3 * (π a * π a' * ‖phat W π (a - a')‖ ^ 2)) :=
              sum_le_sum fun a _ => sum_le_sum fun a' _ => by
                have hi : (if a - a' ∈ S then (0 : ℝ) else 1) ≤
                    4 / 3 * (1 - ‖phat W π (a - a')‖ ^ 2) := by
                  split_ifs with hx
                  · have := num_sq_le_one (norm_nonneg (phat W π (a - a'))) (hphat1 _)
                    linarith [hphat1 (a - a')]
                  · have hlt := hpS _ hx
                    have : ‖phat W π (a - a')‖ ^ 2 ≤ 1 / 4 := by
                      have := norm_nonneg (phat W π (a - a'))
                      nlinarith
                    linarith
                have := mul_le_mul_of_nonneg_left hi (hpp a a')
                linarith
          _ = 4 / 3 * ∑ a, ∑ a', π a * π a' -
                4 / 3 * ∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖ ^ 2 := by
              simp only [sum_sub_distrib, mul_sum]
          _ ≤ 6 * s ^ 2 := by rw [hP1]; nlinarith
      have hHc : ∑ a, ∑ a', π a * π a' * (if a - a' ∈ H then 0 else 1) ≤ 18 * s := by
        have e : ∀ a a', π a * π a' * (if a - a' ∈ H then (0 : ℝ) else 1) =
            π a * π a' - π a * π a' * (if a - a' ∈ H then 1 else 0) := by
          intro a a'; split_ifs <;> ring
        simp_rw [e]
        simp only [sum_sub_distrib]
        rw [hP1]
        linarith
      have e : ∑ a, ∑ a', π a * π a' * (1 - (if a - a' ∈ S then 0 else 1) -
            (if a - a' ∈ H then 0 else 1)) =
          ∑ a, ∑ a', π a * π a' - ∑ a, ∑ a', π a * π a' * (if a - a' ∈ S then 0 else 1) -
            ∑ a, ∑ a', π a * π a' * (if a - a' ∈ H then 0 else 1) := by
        simp only [mul_sub, mul_one, sum_sub_distrib]
      have hle : ∑ a, ∑ a', π a * π a' * (1 - (if a - a' ∈ S then 0 else 1) -
            (if a - a' ∈ H then 0 else 1)) ≤ m0 :=
        sum_le_sum fun a _ => sum_le_sum fun a' _ =>
          mul_le_mul_of_nonneg_left (hχlow _) (hpp a a')
      rw [e, hP1] at hle
      linarith
    nlinarith
  exact ⟨H, fun a ha h hh => (hH a).mp ha h (hHS h hh), a0, ha0⟩

open Classical in
omit [DecidableEq Γ] in
/-- `H^⊥ ⊆ H` when `π` concentrates on a coset of `H` and `Λ_{1/2}` is nearly extremal: the
modulus of the transform of `ψ 1_{a₀+H}` is `H^⊥`-periodic. -/
theorem perp_subset {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 1000)
    (ζ' : Γ → ℂ) (hζ' : ∀ a, ‖ζ' a‖ = 1) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hclose : ∑ b, ‖uft W (psiOf π ζ') b - c * star (psiOf π ζ' b)‖ ^ 2 ≤ 2 * s ^ 2)
    (H : AddSubgroup Γ) (a0 : Γ)
    (ha0 : 1 - 18 * s ≤ ∑ x ∈ univ.filter (fun x => x - a0 ∈ H), π x)
    (a : Γ) (ha : ∀ h ∈ H, W a h = 1) : a ∈ H := by
  classical
  by_contra hnot
  set ψ := psiOf π ζ' with hψ
  set φ := uft W ψ with hφ
  have hψ2 : ∀ b, ‖ψ b‖ ^ 2 = π b := norm_psiOf_sq hπ0 hζ'
  set ψ0 : Γ → ℂ := fun x => if x - a0 ∈ H then ψ x else 0 with hψ0
  set φ0 := uft W ψ0 with hφ0
  set C0 := univ.filter (fun x => x - a0 ∈ H) with hC0
  have hdiff : ∑ b, ‖φ0 b - φ b‖ ^ 2 ≤ 18 * s := by
    have e : ∀ b, φ0 b - φ b = uft W (fun x => ψ0 x - ψ x) b := by
      intro b
      simp only [φ0, φ, uft, ft]
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun x _ => by ring
    simp_rw [e]
    rw [uft_parseval hW]
    have e2 : ∀ x, ‖ψ0 x - ψ x‖ ^ 2 = π x - (if x - a0 ∈ H then π x else 0) := by
      intro x
      simp only [ψ0]
      split_ifs
      · simp
      · rw [zero_sub, norm_neg, hψ2]; ring
    simp_rw [e2]
    rw [sum_sub_distrib, hπ1, ← sum_filter]
    linarith
  have hper : ∀ b, ‖φ0 (b + a)‖ = ‖φ0 b‖ := by
    intro b
    have hsum : ∑ x, ψ0 x * W x (b + a) = W a0 a * ∑ x, ψ0 x * W x b := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [ψ0]
      split_ifs with hx
      · have hxa : W x a = W a0 a := by
          calc W x a = W ((x - a0) + a0) a := by rw [sub_add_cancel]
            _ = W a0 a := by rw [hW.add_left, hW.symm (x - a0) a, ha _ hx, one_mul]
        rw [hW.add_right, hxa]
        ring
      · simp
    have e : φ0 (b + a) = W a0 a * φ0 b := by
      simp only [φ0, uft, ft]
      rw [hsum]
      ring
    rw [e, norm_mul, hW.norm_eq, one_mul]
  have htot : ∑ b, ‖φ0 b‖ ^ 2 ≤ 1 := by
    rw [hφ0, uft_parseval hW, ← hπ1]
    refine sum_le_sum fun x _ => ?_
    simp only [ψ0]
    split_ifs
    · rw [hψ2]
    · simp [hπ0 x]
  have hhalf : 2 * ∑ b ∈ C0, ‖φ0 b‖ ^ 2 ≤ 1 := by
    have hA1 : ∑ b ∈ C0, ‖φ0 b‖ ^ 2 = ∑ b, (if b - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0) := by
      rw [hC0, sum_filter]
    have hA2 : ∑ b ∈ C0, ‖φ0 b‖ ^ 2 = ∑ b, (if b - a - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0) := by
      rw [hA1, ← sum_shift (fun b => if b - a - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0) a]
      refine sum_congr rfl fun b _ => ?_
      simp only [add_sub_cancel_right, hper]
    have hpt : ∀ b, (if b - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0) +
        (if b - a - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0) ≤ ‖φ0 b‖ ^ 2 := by
      intro b
      split_ifs with h1 h2
      · exfalso
        apply hnot
        have := H.sub_mem h1 h2
        rwa [show b - a0 - (b - a - a0) = a by abel] at this
      · simp
      · simp
      · simp only [add_zero]
        positivity
    calc 2 * ∑ b ∈ C0, ‖φ0 b‖ ^ 2 = ∑ b, ((if b - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0) +
          (if b - a - a0 ∈ H then ‖φ0 b‖ ^ 2 else 0)) := by
          rw [sum_add_distrib, ← hA1, ← hA2]
          ring
      _ ≤ ∑ b, ‖φ0 b‖ ^ 2 := sum_le_sum fun b _ => hpt b
      _ ≤ 1 := htot
  have hclose0 : ∑ b, ‖φ0 b - c * star (ψ b)‖ ^ 2 ≤ 36 * s + 4 * s ^ 2 := by
    calc ∑ b, ‖φ0 b - c * star (ψ b)‖ ^ 2
        ≤ ∑ b, (2 * ‖φ0 b - φ b‖ ^ 2 + 2 * ‖φ b - c * star (ψ b)‖ ^ 2) :=
          sum_le_sum fun b _ => norm_sub_sq_le _ _ _
      _ = 2 * ∑ b, ‖φ0 b - φ b‖ ^ 2 + 2 * ∑ b, ‖φ b - c * star (ψ b)‖ ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 36 * s + 4 * s ^ 2 := by linarith
  have hpt : ∀ b, π b ≤ 3 / 2 * ‖φ0 b‖ ^ 2 + 3 * ‖φ0 b - c * star (ψ b)‖ ^ 2 := by
    intro b
    have h := norm_add_sq_le (φ0 b) (c * star (ψ b) - φ0 b)
    rw [add_sub_cancel, norm_mul, hc1, one_mul, norm_star, hψ2, norm_sub_rev] at h
    exact h
  have hfin : ∑ b ∈ C0, π b ≤ 3 / 4 + 3 * (36 * s + 4 * s ^ 2) := by
    have h1 : ∑ b ∈ C0, ‖φ0 b‖ ^ 2 ≤ 1 / 2 := by linarith
    have h2 : ∑ b ∈ C0, ‖φ0 b - c * star (ψ b)‖ ^ 2 ≤ ∑ b, ‖φ0 b - c * star (ψ b)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    calc ∑ b ∈ C0, π b
        ≤ ∑ b ∈ C0, (3 / 2 * ‖φ0 b‖ ^ 2 + 3 * ‖φ0 b - c * star (ψ b)‖ ^ 2) :=
          sum_le_sum fun b _ => hpt b
      _ = 3 / 2 * ∑ b ∈ C0, ‖φ0 b‖ ^ 2 + 3 * ∑ b ∈ C0, ‖φ0 b - c * star (ψ b)‖ ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by linarith
  have : (1 : ℝ) - 18 * s ≤ 3 / 4 + 3 * (36 * s + 4 * s ^ 2) := ha0.trans hfin
  nlinarith

omit [DecidableEq Γ] in
/-- **Endpoint dichotomy.** For a `δ`-far law, `|B_0(ζ)| ≥ 1 - s²` and
`|B_{1/2}(ζ')| ≥ √M (1 - s²)` cannot both hold, `s = δ/1000`. -/
theorem coset_gap_endpoints {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hfar : IsFar W π δ) (ζ ζ' : Γ → ℂ)
    (hζ : ∀ a, ‖ζ a‖ = 1) (hζ' : ∀ a, ‖ζ' a‖ = 1)
    (h1 : 1 - (δ / 1000) ^ 2 ≤ ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖)
    (h2 : Real.sqrt (Fintype.card Γ) * (1 - (δ / 1000) ^ 2) ≤
      ‖∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) * ζ' a * ζ' b‖) :
    False := by
  classical
  set s := δ / 1000 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 1000 := by rw [hs]; linarith
  have hA : 1 - 4 * s ^ 2 ≤ ∑ a, ∑ a', π a * π a' * ‖phat W π (a - a')‖ ^ 2 := by
    have hb := box_bound hW hπ0 hπ1 ζ hζ
    have hB0 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have h4 : (1 - s ^ 2) ^ 4 ≤ ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖ ^ 4 :=
      pow_le_pow_left₀ hB0 h1 4
    have h5 : (1 - s ^ 2) ^ 4 - (1 - 4 * s ^ 2) = (s ^ 2) ^ 2 * ((s ^ 2 - 2) ^ 2 + 2) := by ring
    have h6 : 0 ≤ (s ^ 2) ^ 2 * ((s ^ 2 - 2) ^ 2 + 2) := by positivity
    linarith
  obtain ⟨c, hc1, hclose⟩ := fourier_close hW hπ0 hπ1 hs0 hs1 ζ' hζ' h2
  obtain ⟨g, p, hg0, hg1, hπρ, hp0, hp1, hspec, hββ⟩ :=
    spectral_setup hW hπ0 hπ1 hs0 hs1 ζ' hζ' hA hc1 hclose
  have hgap := spectral_gap hW hπ0 hπ1 hs0 g hg0 hg1 hπρ hββ
  have hinv := near_invariance hW hπ0 hπ1 hs0 hs1 g p hg0 hg1 hπρ hp0 hp1 hspec hββ
  obtain ⟨H, hiso, a0, ha0⟩ := coset_structure hW hπ0 hπ1 hs0 hs1 hA hgap hinv
  have hSD : IsSelfDual W H := fun a =>
    ⟨fun ha h hh => hiso a ha h hh,
      fun ha => perp_subset hW hπ0 hπ1 hs0 hs1 ζ' hζ' hc1 hclose H a0 ha0 a ha⟩
  have := hfar H hSD a0
  linarith

/-! ### The uniform coset gap -/

omit [DecidableEq Γ] in
theorem B0_le_one {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ 1 := by
  classical
  calc ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖
      ≤ ∑ a, ∑ b, ‖W a b * ((π a * π b : ℝ) : ℂ) * ζ a * ζ b‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
    _ = ∑ a, ∑ b, π a * π b := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [norm_mul, norm_mul, norm_mul, hW.norm_eq, hζ, hζ, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (hπ0 a) (hπ0 b))]
        ring
    _ = 1 := pair_sum_one hπ1

omit [DecidableEq Γ] in
theorem B12_le {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      1 * Real.sqrt (Fintype.card Γ) := by
  classical
  have h := norm_bilinear_rpow_le W hW.norm_le_one hW.orth π hπ0 hπ1 (1 / 2) (by norm_num)
    le_rfl ζ hζ
  rw [one_mul, Real.sqrt_eq_rpow]
  convert h using 6 with a _ b _
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.mul_rpow (hπ0 a) (hπ0 b),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

omit [DecidableEq Γ] in
/-- **Uniform coset gap.** If `π` is `δ`-far from every coset of every self-dual
subgroup, then for `0 ≤ u ≤ 1/2` and all phases,
`|∑ W(a,b) (π_a π_b)^{1-u} ζ_a ζ_b| ≤ (1 - (δ/1000)²)^{min(2u, 1-2u)} M^u`,
uniformly in the group and the bicharacter. -/
theorem coset_gap {W : Γ → Γ → ℂ} (hW : IsBichar W) {π : Γ → ℝ}
    (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hfar : IsFar W π δ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (ζ : Γ → ℂ) (hζ : ∀ a, ‖ζ a‖ = 1) :
    ‖∑ a, ∑ b, W a b * (((π a * π b) ^ (1 - u) : ℝ) : ℂ) * ζ a * ζ b‖ ≤
      (1 - (δ / 1000) ^ 2) ^ (min (2 * u) (1 - 2 * u)) * (Fintype.card Γ : ℝ) ^ u := by
  classical
  set ε := (δ / 1000) ^ 2 with hε
  have hε0 : 0 < 1 - ε := by
    have : δ / 1000 ≤ 1 / 1000 := by linarith
    have : 0 < δ / 1000 := by positivity
    nlinarith
  have hε1 : 1 - ε ≤ 1 := by have := sq_nonneg (δ / 1000); linarith
  have hMu : 0 ≤ (Fintype.card Γ : ℝ) ^ u := Real.rpow_nonneg (Nat.cast_nonneg _) u
  by_cases hex : ∃ ζ0 : Γ → ℂ, (∀ a, ‖ζ0 a‖ = 1) ∧
      1 - ε ≤ ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ0 a * ζ0 b‖
  · obtain ⟨ζ0, hζ0, hb0⟩ := hex
    have h1 : ∀ ζ' : Γ → ℂ, (∀ a, ‖ζ' a‖ = 1) →
        ‖∑ a, ∑ b, W a b * ((Real.sqrt (π a) * Real.sqrt (π b) : ℝ) : ℂ) * ζ' a * ζ' b‖ ≤
          (1 - ε) * Real.sqrt (Fintype.card Γ) := by
      intro ζ' hζ'
      by_contra hc
      push Not at hc
      exact coset_gap_endpoints hW hπ0 hπ1 hδ0 hδ1 hfar ζ0 ζ' hζ0 hζ' hb0
        (by rw [mul_comm]; exact hc.le)
    have h := norm_bilinear_rpow_le_interp W hW.norm_le_one π hπ0 hπ1 1 (1 - ε) one_pos hε0
      (B0_le_one hW hπ0 hπ1) h1 u hu0 hu1 ζ hζ
    rw [Real.one_rpow, one_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hMu)
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_left _ _)
  · push Not at hex
    have h0 : ∀ ζ0 : Γ → ℂ, (∀ a, ‖ζ0 a‖ = 1) →
        ‖∑ a, ∑ b, W a b * ((π a * π b : ℝ) : ℂ) * ζ0 a * ζ0 b‖ ≤ 1 - ε :=
      fun ζ0 hζ0 => (hex ζ0 hζ0).le
    have h := norm_bilinear_rpow_le_interp W hW.norm_le_one π hπ0 hπ1 (1 - ε) 1 hε0 one_pos
      h0 (B12_le hW hπ0 hπ1) u hu0 hu1 ζ hζ
    rw [Real.one_rpow, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hMu)
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_right _ _)

end SharpSingularity
