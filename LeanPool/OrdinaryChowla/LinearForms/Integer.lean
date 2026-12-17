/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LinearForms.Field
public import LeanPool.OrdinaryChowla.LinearForms.Phase
public import LeanPool.OrdinaryChowla.Progressions.Geometry.SupportedCubeEquivTransport
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Transport from integral windows to prime fields

The centered representatives agree with every specified integer argument.
Pair sums lift on the two windows, so both interval norms retain their
intrinsic integer normalization.
-/

@[expose] public section

/-! ## Two estimates for the sampled progression

The first estimate controls a change in the distinguished weight on p,
with the p and v windows normalized explicitly. The second controls a
field character of p by the norm of the starting function on v. A separate
estimate includes the case with no other shift.
-/

section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Normalization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Take the cutoff out of an expectation and retain its exact density. -/
theorem expect_restrict_mul (Q : Finset X) (f g : X → ℂ) :
    (𝔼 x, restrictTo Q f x * g x) =
      (Q.card : ℂ) / Fintype.card X * 𝔼 x ∈ Q, f x * g x := by
  have he (x : X) : restrictTo Q f x * g x = restrictTo Q (fun y => f y * g y) x := by
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  simp_rw [he]
  rw [expect_restrictTo, ← Finset.card_mul_expect, div_mul_eq_mul_div]

/-- Exact translation from two zero extensions to the normalized averages
    on their respective windows. Also holds when either window is empty. -/
theorem norm_restrict_two (S T : Finset X) (f b : X → ℂ) (F : X → X → ℂ) :
    ‖𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)‖ =
      (S.card : ℝ) / Fintype.card X * ((T.card : ℝ) / Fintype.card X) *
        ‖𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)‖ := by
  have he : (𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)) =
      (S.card : ℂ) / Fintype.card X * ((T.card : ℂ) / Fintype.card X) *
        (𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)) := by
    simp_rw [← Finset.mul_expect]
    rw [expect_restrict_mul, mul_assoc]
    congr 1
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro p _
    rw [expect_restrict_mul, mul_left_comm]
  rw [he, norm_mul, norm_mul, norm_div, norm_div]
  simp only [Complex.norm_natCast]

end Normalization

section One

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The case of just the starting word, with any admissible linear twist. -/
theorem start_only_bound {s : ℕ} (hs : 2 ≤ s) {T : Finset G} {θ : G → ℂ}
    (hθ : IsFreimanPhase T θ) (f : G → ℂ) :
    (T.card : ℝ) / Fintype.card G * ‖𝔼 v ∈ T, θ v * f v‖ ≤
      restrictedGowersNorm s T f := by
  have h := norm_expect_le_gowersNorm (s - 1) (restrictTo T (fun v => θ v * f v))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), expect_restrictTo, ← Finset.card_mul_expect,
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← div_mul_eq_mul_div] at h
  exact h.trans ((gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f))

end One

section Prime

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- Prime-weight comparison. There are k + 1 shifted functions, including b
    at the starting coordinate. The prime weight f may be unbounded. -/
theorem prime_window_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    {S : Finset R} (T : Finset R) {χ : R → ℂ} (hχ : IsFreimanPhase S χ)
    (f b : R → ℂ) (g : Fin k → R → ℂ)
    (hb : ∀ x ∈ T, ‖b x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (S.card : ℝ) / Fintype.card R * ((T.card : ℝ) / Fintype.card R) *
      ‖𝔼 p ∈ S, 𝔼 v ∈ T, (χ p * f p) * (b v * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm (k + 1) S f := by
  let H : Fin (k + 1) → R := Fin.cons 0 h
  let B : Fin (k + 1) → R → ℂ := Fin.cons (restrictTo T b) g
  have hB (i : Fin (k + 1)) (x : R) : ‖B i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero =>
      change ‖restrictTo T b x‖ ≤ 1
      by_cases hx : x ∈ T
      · simpa only [restrictTo, ite_eq_left hx] using hb x hx
      · simp [restrictTo, hx]
    | succ i => exact hg i x
  have hprod (p v : R) : (∏ i, B i (v + H i * p)) =
      restrictTo T b v * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [B, H, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  have hmain := progression_bound (Nat.succ_pos k) H
    (restrictTo S (fun p => χ p * f p)) B hB
  simp only [hprod] at hmain
  rw [norm_restrict_two S T _ _ (fun p v => ∏ i, g i (v + h i * p))] at hmain
  exact hmain.trans ((gowersNorm_le_restricted (Nat.succ_pos k) _ _).trans_eq
    (restrictedGowersNorm_mul_phase (by omega : 2 ≤ k + 1) hχ f))

end Prime

section Start

variable {K : Type*} [Field K] [Fintype K]

/-- Absorb the field character of p into the starting coordinate v and a
    single shifted coordinate v + hⱼ p. The distinguished starting function
    need not itself be bounded. -/
theorem character_start_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    (b : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, χ p * (b v * ∏ i, g i (v + h i * p))‖ ≤ gowersNorm s b := by
  let j : Fin k := ⟨0, hk⟩
  let C : K → ℂ := fun v => χ (-v / h j)
  let G : Fin k → K → ℂ := fun i x =>
    (if i = j then χ (x / h j) else 1) * g i x
  have hC (x y : K) : C (x + y) = C x * C y := by
    unfold C
    rw [neg_add, add_div, hχ]
  have hG (i : Fin k) (x : K) : ‖G i x‖ ≤ 1 := by
    unfold G
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hg i x)
    split <;> simp [hu]
  have hprod (p v : K) : (∏ i, G i (v + h i * p)) =
      χ ((v + h j * p) / h j) * ∏ i, g i (v + h i * p) := by
    unfold G
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hfactor (p v : K) : C v * χ ((v + h j * p) / h j) = χ p := by
    unfold C
    rw [← hχ, ← add_div, neg_add_cancel_left, mul_comm, mul_div_cancel_right₀ _ (hn j)]
  have hpoint (p v : K) : C v * b v * (∏ i, G i (v + h i * p)) =
      χ p * (b v * ∏ i, g i (v + h i * p)) := by
    rw [hprod, ← hfactor p v]
    ring
  have H := (progression_start_bound hk 0 h (fun i => (hn i).symm)
    (fun v => C v * b v) G hG).trans (gowersNorm_mono hk hks _)
  simp only [zero_mul, add_zero, hpoint] at H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact H.trans_eq (gowersNorm_mul_character n C b hC (fun _ => hu _))

variable [DecidableEq K]

/-- Normalized starting-window estimate including a Freiman twist of the
    starting word and an arbitrary field character of p. -/
theorem character_window_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    {T : Finset K} {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (T.card : ℝ) / Fintype.card K *
      ‖𝔼 p, 𝔼 v ∈ T, χ p * ((θ v * f v) * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm s T f := by
  have he := norm_restrict_two Finset.univ T χ (fun v => θ v * f v)
    (fun p v => ∏ i, g i (v + h i * p))
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hχ' : restrictTo Finset.univ χ = χ := by
    funext x
    simp [restrictTo]
  rw [hχ', Finset.card_univ, div_self hc, one_mul] at he
  rw [← he]
  refine (character_start_bound hk hs hks h hn χ hχ hu _ g hg).trans ?_
  exact (gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f)

end Start

end Chowla.LinearForms

end

/-! ## A finite comparison with two Fourier approximations

The model for the prime weight and both finite Fourier sums are parameters.
The first approximation is uniform on the prime window, with arbitrary
real frequencies allowed there. The second uses field characters with a
mean absolute error over the field. All normalization factors are explicit.
-/

section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- Sum a finite set of test estimates, charging the mean absolute error
    of the approximation against a bounded observable. -/
theorem finite_test_bound {X I : Type*} [Fintype I] (Q : Finset X)
    (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (w : X → ℂ) (a : I → ℂ) (E : I → X → ℂ)
    {t B : ℝ} (ht : 0 ≤ t) (hE : ∀ i, t * ‖𝔼 x ∈ Q, E i x * z x‖ ≤ B)
    (err : X → ℝ) (he : ∀ x ∈ Q, ‖w x - ∑ i, a i * E i x‖ ≤ err x) :
    t * ‖𝔼 x ∈ Q, w x * z x‖ ≤ (∑ i, ‖a i‖) * B + t * 𝔼 x ∈ Q, err x := by
  let v := fun x => ∑ i, a i * E i x
  have hlin : (𝔼 x ∈ Q, v x * z x) = ∑ i, a i * (𝔼 x ∈ Q, E i x * z x) := by
    simp only [v, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
  have hmain : t * ‖𝔼 x ∈ Q, v x * z x‖ ≤ (∑ i, ‖a i‖) * B := by
    rw [hlin, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
  have herr : ‖𝔼 x ∈ Q, (w x - v x) * z x‖ ≤ 𝔼 x ∈ Q, err x := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz x)).trans (he x hx)
  have hsplit : (𝔼 x ∈ Q, w x * z x) =
      (𝔼 x ∈ Q, v x * z x) + (𝔼 x ∈ Q, (w x - v x) * z x) := by
    simp_rw [sub_mul, Finset.expect_sub_distrib, add_sub_cancel]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left herr ht)

section Sample

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The starting word and its shifted copies, averaged on T. -/
noncomputable def sample {k : ℕ} (h : Fin k → K) (T : Finset K)
    (θ f : K → ℂ) (g : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v ∈ T, (θ v * f v) * ∏ i, g i (v + h i * p)

omit [Fintype K] [DecidableEq K] in
theorem norm_sample_le {k : ℕ} (h : Fin k → K) {T : Finset K} {θ : K → ℂ}
    (hθ : IsFreimanPhase T θ) (f : K → ℂ) (g : Fin k → K → ℂ)
    (hf : ∀ x ∈ T, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) (p : K) :
    ‖sample h T θ f g p‖ ≤ 1 := by
  by_cases hT : T.Nonempty
  · apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le hT
    intro v hv
    rw [norm_mul, norm_mul, hθ.unit v hv, one_mul, norm_prod]
    apply (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hf v hv)).trans
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i _)
  · simp [sample, Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Compare a weight W to a model M on S in the sampled progression.
    The coefficients a approximate the external factor A on S. The
    coefficients b approximate the entire zero-extended model A M.
    The difference W − M may take arbitrarily large values. -/
theorem sampled_comparison {I J : Type*} [Fintype I] [Fintype J]
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0) (S T : Finset K)
    {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hf : ∀ x ∈ T, ‖f x‖ ≤ 1)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (W M A : K → ℂ)
    (a : I → ℂ) (χ : I → K → ℂ) (hχ : ∀ i, IsFreimanPhase S (χ i))
    (b : J → ℂ) (ψ : J → K → ℂ) (hψ : ∀ j x y, ψ j (x + y) = ψ j x * ψ j y)
    (hu : ∀ j x, ‖ψ j x‖ = 1)
    {ε : ℝ} (hA : ∀ p ∈ S, ‖A p - ∑ i, a i * χ i p‖ ≤ ε) :
    (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
      ‖𝔼 p ∈ S, A p * W p * sample h T θ f g p‖ ≤
      ((∑ i, ‖a i‖) * restrictedGowersNorm (k + 1) S (fun p => W p - M p) +
        (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
          (ε * 𝔼 p ∈ S, ‖W p - M p‖)) +
      ((∑ j, ‖b j‖) * restrictedGowersNorm s T f +
        (T.card : ℝ) / Fintype.card K *
          𝔼 p, ‖restrictTo S (fun x => A x * M x) p - ∑ j, b j * ψ j p‖) := by
  let z := sample h T θ f g
  have hz : ∀ p, ‖z p‖ ≤ 1 := norm_sample_le h hθ f g hf hg
  let d := (S.card : ℝ) / Fintype.card K
  let e := (T.card : ℝ) / Fintype.card K
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let D := fun p => W p - M p
  let R := fun p => A p * M p
  have h₁ (i : I) : d * e * ‖𝔼 p ∈ S, χ i p * D p * z p‖ ≤
      restrictedGowersNorm (k + 1) S D := by
    have hθf (x : K) (hx : x ∈ T) : ‖θ x * f x‖ ≤ 1 := by
      rw [norm_mul, hθ.unit x hx, one_mul]
      exact hf x hx
    simpa only [z, sample, d, e, Finset.mul_expect] using
      prime_window_bound hk h T (hχ i) D (fun x => θ x * f x) g hθf hg
  have h₂ (j : J) : e * ‖𝔼 p, ψ j p * z p‖ ≤ restrictedGowersNorm s T f := by
    simpa only [z, sample, e, Finset.mul_expect] using
      character_window_bound hk hs hks h hn (ψ j) (hψ j) (hu j) hθ f g hg
  have herr (p : K) (hp : p ∈ S) :
      ‖A p * D p - ∑ i, a i * (χ i p * D p)‖ ≤ ε * ‖D p‖ := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _)
  have hfirst := finite_test_bound S z hz (fun p => A p * D p) a
    (fun i p => χ i p * D p) (mul_nonneg hd he) h₁ (fun p => ε * ‖D p‖) herr
  rw [← Finset.mul_expect] at hfirst
  have hsecond := finite_test_bound Finset.univ z hz (restrictTo S R) b ψ he h₂
    (fun p => ‖restrictTo S R p - ∑ j, b j * ψ j p‖) (fun _ _ => le_rfl)
  rw [expect_restrict_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← mul_assoc, mul_comm e] at hsecond
  have hsplit : (𝔼 p ∈ S, A p * W p * z p) =
      (𝔼 p ∈ S, A p * D p * z p) + (𝔼 p ∈ S, R p * z p) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro p _
    unfold D R
    ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hd he)).trans ?_
  rw [mul_add]
  exact add_le_add hfirst hsecond

end Sample

end Chowla.LinearForms

end

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- The centered integer representative of a residue class. -/
def Centered (q : ℕ) (x : ℤ) : Prop := x * 2 ∈ Set.Ioc (-(q : ℤ)) q

/-- Conditions ensuring the centered representatives and the Gowers cubes
    on the window are the same before and after reduction modulo q. -/
structure Fits (q : ℕ) (Q : Finset ℤ) : Prop where
  centered : ∀ x ∈ Q, Centered q x
  reflects : ReflectsPairSums (Int.castAddHom (ZMod q)) (Q : Set ℤ)

variable {q : ℕ} {Q : Finset ℤ}

theorem centered_of_small {x : ℤ} (hx : 2 * |x| < (q : ℤ)) : Centered q x := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  exact ⟨by omega, by omega⟩

theorem fits_of_small (h : ∀ x ∈ Q, 4 * |x| < (q : ℤ)) : Fits q Q := by
  constructor
  · intro x hx
    apply centered_of_small
    have := h x hx
    omega
  · intro a ha b hb c hc d hd he
    have heq : ((a + b : ℤ) : ZMod q) = ((c + d : ℤ) : ZMod q) := by
      rw [Int.cast_add, Int.cast_add]
      exact he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
    have hbnd (x : ℤ) (hx : x ∈ Q) : - (q : ℤ) < 4 * x ∧ 4 * x < (q : ℤ) := by
      have := h x hx
      have := le_abs_self x
      have := neg_le_abs x
      omega
    have := hbnd a ha
    have := hbnd b hb
    have := hbnd c hc
    have := hbnd d hd
    have he₀ := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega

variable [NeZero q]

theorem Centered.val {x : ℤ} (h : Centered q x) : (x : ZMod q).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h⟩

namespace Fits

theorem lift_value (h : Fits q Q) {x : ℤ} (hx : x ∈ Q) :
    (Int.castAddHom (ZMod q) x).valMinAbs = x :=
  (h.centered x hx).val

theorem mem_lift (h : Fits q Q) {u : ZMod q} (hu : u ∈ Q.image (Int.castAddHom (ZMod q))) :
    u.valMinAbs ∈ Q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [h.lift_value hx]
  exact hx

theorem restrict_lift (h : Fits q Q) (f : ℤ → ℂ) :
    restrictTo (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      imageExtension (Int.castAddHom (ZMod q)) Q f := by
  funext u
  by_cases hu : u ∈ Q.image (Int.castAddHom (ZMod q))
  · rw [restrictTo, ite_eq_left hu]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [h.lift_value hx, imageExtension_apply h.reflects.injOn f hx]
  · rw [restrictTo, ite_eq_right hu]
    exact (imageExtension_eq_zero f (by
      rintro ⟨x, hx, rfl⟩
      exact hu (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).symm

theorem norm_lift (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    restrictedGowersNorm s (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      finiteSupportGowersNorm s Q f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  unfold restrictedGowersNorm
  rw [h.restrict_lift f, restrictTo_imageExtension]

theorem gowersNorm_le (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    gowersNorm s (imageExtension (Int.castAddHom (ZMod q)) Q f) ≤
      finiteSupportGowersNorm s Q f := by
  rw [← h.restrict_lift, ← h.norm_lift hs]
  exact gowersNorm_le_restricted hs _ _

theorem phase_lift (h : Fits q Q) {θ : ℤ → ℂ} (hθ : IsFreimanPhase Q θ) :
    IsFreimanPhase (Q.image (Int.castAddHom (ZMod q))) (fun u => θ u.valMinAbs) := by
  refine ⟨fun _ hu => hθ.unit _ (h.mem_lift hu), ?_⟩
  intro t x y hx hxt hy hyt
  have he : x.valMinAbs + (y + t).valMinAbs = y.valMinAbs + (x + t).valMinAbs := by
    apply h.reflects _ (h.mem_lift hx) _ (h.mem_lift hyt) _ (h.mem_lift hy) _ (h.mem_lift hxt)
    simp only [Int.coe_castAddHom, ZMod.coe_valMinAbs]
    abel
  let d := (x + t).valMinAbs - x.valMinAbs
  have hdx : x.valMinAbs + d = (x + t).valMinAbs := by unfold d; omega
  have hdy : y.valMinAbs + d = (y + t).valMinAbs := by unfold d; omega
  have hi := hθ.parallel d x.valMinAbs y.valMinAbs (h.mem_lift hx)
    (hdx.symm ▸ h.mem_lift hxt) (h.mem_lift hy) (hdy.symm ▸ h.mem_lift hyt)
  simpa only [hdx, hdy] using hi

end Fits

end Chowla.LinearForms
