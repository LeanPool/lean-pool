/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Jensen

/-!
# Section 10 continuation: generic calculus and expectation lemmas

General-purpose calculus and finite-expectation lemmas used across Section 10:
* Second-derivative and first-derivative sign propagation from an interior zero
(`pos_of_deriv2_pos`,
  `sign_of_deriv_pos`), used on the correlation windows `[b, y_1]` and `[b, c]` in Lemmas 10.9,
  10.12, and 10.13 (`(M)` l. 3552, 3657, 3694; `(C)` l. 556–562).
* Hermite–Hadamard (midpoint/trapezoid) and monotone endpoint enclosures for interval integrals
  (`hermite_hadamard_subinterval`, `integral_mono_endpoints`), used for the quadrature enclosure of
  `J(t) = ∫_0^t e(s) ds` (`(M)` Remark 10.15, l. 3877; `(C)` l. 523–529).
* Jensen's inequality on the discrete cube (`jensen_cube`), used in Lemma 10.11 (`(M)` l. 3610).
* The split Cauchy–Schwarz inequality (`weighted_cs_split`), used in Lemma 10.12 (`(M)` l.
3676–3683).
* The quadratic inequality bound (`quad_root_bound`), used in Lemma 10.14 (`(M)` l. 3743–3747).
-/

@[expose] public section

namespace QStab.Cont

open Set Real

/-! ## Derivative sign propagation on windows (`(M)` l. 3552, 3657, 3694; `(C)` l. 556–562) -/

/-- If `g(ρ) = g'(ρ) = 0` at `ρ ∈ [a, b]` and `g'' > 0` on `[a, b]`, then `g(x) > 0` for all
`x ∈ [a, b] \ {ρ}` (`(M)` Lemmas 10.9 and 10.12, l. 3552, 3657; `(C)` l. 556–560).

Proof plan: apply `strictMonoOn_of_deriv_pos` to `g'` on `[a, b]` (using `convex_Icc`), obtaining
`g' < 0` on `[a, ρ)` and `g' > 0` on `(ρ, b]`, then apply `strictAntiOn_of_deriv_neg` /
`strictMonoOn_of_deriv_pos` to `g` on `[a, ρ]` and `[ρ, b]`. -/
theorem pos_of_deriv2_pos {g g' g'' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hg'0 : g' ρ = 0)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g'' x) :
    ∀ x ∈ Icc a b, x ≠ ρ → 0 < g x := by
  have hcont_g : ContinuousOn g (Icc a b) := fun z hz => (hd1 z hz).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Icc a b) := fun z hz => (hd2 z
    hz).continuousAt.continuousWithinAt
  have hmono_g' : StrictMonoOn g' (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_g' fun z hz => by
      have hz' : z ∈ Icc a b := interior_subset hz
      rw [(hd2 z hz').deriv]
      exact hpos z hz'
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn g (Icc a ρ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a ρ)
        (hcont_g.mono (Icc_subset_Icc_right hρ.2)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz_ab : z ∈ Icc a b := ⟨hz.1.le, hz.2.le.trans hρ.2⟩
      rw [(hd1 z hz_ab).deriv, ← hg'0]
      exact hmono_g' hz_ab hρ hz.2
    rw [← hg0]
    exact hanti ⟨hx.1, hlt.le⟩ ⟨hρ.1, le_rfl⟩ hlt
  · have hmono : StrictMonoOn g (Icc ρ b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ρ b)
        (hcont_g.mono (Icc_subset_Icc_left hρ.1)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz_ab : z ∈ Icc a b := ⟨hρ.1.trans hz.1.le, hz.2.le⟩
      rw [(hd1 z hz_ab).deriv, ← hg'0]
      exact hmono_g' hρ hz_ab hz.1
    rw [← hg0]
    exact hmono ⟨le_rfl, hρ.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- Nonnegative corollary of `pos_of_deriv2_pos`: `g(x) ≥ 0` on the whole interval `[a, b]`. -/
theorem nonneg_of_deriv2_pos {g g' g'' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hg'0 : g' ρ = 0)
    (hd1 : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g'' x) :
    ∀ x ∈ Icc a b, 0 ≤ g x := by
  intro x hx
  rcases eq_or_ne x ρ with rfl | hne
  · linarith
  · exact (pos_of_deriv2_pos hρ hg0 hg'0 hd1 hd2 hpos x hx hne).le

/-- If `g(ρ) = 0` at `ρ ∈ [a, b]` and `g' > 0` on `[a, b]`, then `g < 0` on `[a, ρ)` and `g > 0` on
`(ρ, b]` (`(M)` Lemma 10.13, l. 3694; `(C)` l. 561).

Proof plan: `strictMonoOn_of_deriv_pos` on `Icc a b`. -/
theorem sign_of_deriv_pos {g g' : ℝ → ℝ} {a b ρ : ℝ} (hρ : ρ ∈ Icc a b)
    (hg0 : g ρ = 0) (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 < g' x) :
    (∀ x ∈ Ico a ρ, g x < 0) ∧ (∀ x ∈ Ioc ρ b, 0 < g x) := by
  have hcont : ContinuousOn g (Icc a b) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun z hz => by
      have hz' : z ∈ Icc a b := interior_subset hz
      rw [(hd z hz').deriv]
      exact hpos z hz'
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hg0]
    exact hmono ⟨hx.1, hx.2.le.trans hρ.2⟩ hρ hx.2
  · rw [← hg0]
    exact hmono hρ ⟨hρ.1.trans hx.1.le, hx.2⟩ hx.1

/-! ## Quadrature enclosures (`(C)` l. 523–529) -/

/-- Hermite–Hadamard midpoint and trapezoid bounds on `[a, b]` for a continuous convex function `f`
(`(M)` Remark 10.15, l. 3877; `(C)` l. 524–525). -/
theorem hermite_hadamard_subinterval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    f ((a + b) / 2) * (b - a) ≤ (∫ s in a..b, f s) ∧
      (∫ s in a..b, f s) ≤ (f a + f b) / 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hmaps : Set.MapsTo (fun s : ℝ => a + b - s) (Icc a b) (Icc a b) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont_refl : ContinuousOn (fun s => f (a + b - s)) (Icc a b) :=
    hcont.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hf_refl : IntervalIntegrable (fun s => f (a + b - s)) MeasureTheory.volume a b :=
    hcont_refl.intervalIntegrable_of_Icc hab
  have hrefl_int : (∫ s in a..b, f (a + b - s)) = ∫ s in a..b, f s := by
    rw [intervalIntegral.integral_comp_sub_left f (a + b)]
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2]
  have hsum_int : (∫ s in a..b, (f s + f (a + b - s))) = 2 * (∫ s in a..b, f s) := by
    rw [intervalIntegral.integral_add hf hf_refl, hrefl_int, two_mul]
  have hmid_pt : ∀ s ∈ Icc a b, 2 * f ((a + b) / 2) ≤ f s + f (a + b - s) := by
    intro s hs
    have hs' : a + b - s ∈ Icc a b := hmaps hs
    have h := hconv.2 hs hs' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    have heq : 1 / 2 * s + 1 / 2 * (a + b - s) = (a + b) / 2 := by ring
    rw [heq] at h
    linarith
  have htrap_pt : ∀ s ∈ Icc a b, f s + f (a + b - s) ≤ f a + f b := by
    intro s hs
    have hba : 0 < b - a := sub_pos.mpr hlt
    set t := (b - s) / (b - a)
    set u := (s - a) / (b - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.2) hba.le
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hs.1) hba.le
    have htu : t + u = 1 := by
      dsimp [t, u]
      rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have h1 := hconv.2 ha_mem hb_mem ht hu htu
    have h2 := hconv.2 ha_mem hb_mem hu ht (by linarith)
    simp only [smul_eq_mul] at h1 h2
    have heq1 : t * a + u * b = s := by
      dsimp [t, u]
      field_simp [hba.ne']
      ring
    have heq2 : u * a + t * b = a + b - s := by
      dsimp [t, u]
      field_simp [hba.ne']
      ring
    rw [heq1] at h1
    rw [heq2] at h2
    have h3 : (t + u) * f a + (u + t) * f b = f a + f b := by
      rw [htu, add_comm u t, htu, one_mul, one_mul]
    linarith
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hf.add hf_refl) hmid_pt
  have hhi := intervalIntegral.integral_mono_on hab (hf.add hf_refl)
    intervalIntegrable_const htrap_pt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  rw [hsum_int] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Endpoint enclosure for the integral of a monotone continuous function on `[a, b]`
(`(C)` l. 528). -/
theorem integral_mono_endpoints {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn f (Icc a b)) (hcont : ContinuousOn f (Icc a b)) :
    f a * (b - a) ≤ (∫ s in a..b, f s) ∧ (∫ s in a..b, f s) ≤ f b * (b - a) := by
  have hf : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hf
    (fun s hs => hmono ⟨le_rfl, hab⟩ hs hs.1)
  have hhi := intervalIntegral.integral_mono_on hab hf intervalIntegrable_const
    (fun s hs => hmono hs ⟨hab, le_rfl⟩ hs.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-! ## Cube expectation and algebraic inequalities (`(M)` l. 3610, 3676–3683, 3743–3747) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jensen's inequality for the uniform expectation `E` on the cube: if `Φ` is convex on `ℝ`, then
`Φ (E X) ≤ E (Φ ∘ X)` (`(M)` Lemma 10.11, l. 3610).

Proof plan: apply `ConvexOn.map_sum_le` with uniform weights `2^{-|ι|}`. -/
theorem jensen_cube {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ univ Φ) (X : (ι → Bool) → ℝ) :
    Φ (E X) ≤ E (fun x => Φ (X x)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hw0 : ∀ x ∈ (Finset.univ : Finset (ι → Bool)), (0 : ℝ) ≤ 1 / (2 : ℝ) ^ Fintype.card ι :=
    fun _ _ => by positivity
  have hw1 : ∑ x ∈ (Finset.univ : Finset (ι → Bool)), (1 / (2 : ℝ) ^ Fintype.card ι) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel h2pos.ne'
  have h := hΦ.map_sum_le hw0 hw1 (fun x _ => mem_univ (X x))
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  simpa only [E, one_div_mul_eq_div] using h

/-- The split Cauchy–Schwarz inequality of `(M)` Lemma 10.12 (l. 3676–3683):
for any event `A = {x | P x}` with complement measure `E[1_{A^c}] ≤ π_0` and any `β > 0`,
`(E X)^2 ≤ E[(1_A (1 + β) + 1_{A^c} (1 + 1/β) π_0) X^2]`. -/
theorem weighted_cs_split (P : (ι → Bool) → Prop) [DecidablePred P] (X : (ι → Bool) → ℝ)
    {β π_0 : ℝ} (hβ : 0 < β) (hπ : E (fun x => if P x then (0 : ℝ) else 1) ≤ π_0) :
    (E X) ^ 2 ≤ E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := by
  let XA : (ι → Bool) → ℝ := fun x => if P x then X x else 0
  let XB : (ι → Bool) → ℝ := fun x => if P x then 0 else X x
  let IB : (ι → Bool) → ℝ := fun x => if P x then 0 else 1
  have hsplit : X = fun x => XA x + XB x := by
    funext x; dsimp [XA, XB]; split_ifs <;> ring
  have hEX : E X = E XA + E XB := by rw [hsplit, E_add]
  have hquad : (E XA + E XB) ^ 2 ≤ (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 := by
    have h0 : 0 ≤ β * (E XA - 1 / β * E XB) ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
    have hid : (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 - (E XA + E XB) ^ 2 =
        β * (E XA - 1 / β * E XB) ^ 2 := by
      field_simp [hβ.ne']
      ring
    linarith
  have hcs_E (u v : (ι → Bool) → ℝ) :
      (E (fun x => u x * v x)) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => v x ^ 2) := by
    simp only [E]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have hA : (E XA) ^ 2 ≤ E (fun x => XA x ^ 2) := by
    have h1 := hcs_E XA (fun _ => 1)
    simp only [mul_one, one_pow, E_const] at h1
    exact h1
  have hB : (E XB) ^ 2 ≤ E (fun x => XB x ^ 2) * π_0 := by
    have h1 : E XB = E (fun x => XB x * IB x) := by
      congr 1; funext x; dsimp [XB, IB]; split_ifs <;> ring
    have h2 := hcs_E XB IB
    rw [← h1] at h2
    have h3 : (fun x => IB x ^ 2) = IB := by
      funext x; dsimp [IB]; split_ifs <;> ring
    rw [h3] at h2
    have hXB_nn : 0 ≤ E (fun x => XB x ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left hπ hXB_nn)
  have hβ1 : 0 ≤ 1 + β := by linarith
  have hβ2 : 0 ≤ 1 + 1 / β := by positivity
  have hcomb : (1 + β) * E (fun x => XA x ^ 2) + (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) =
      E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := by
    rw [show (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) =
        ((1 + 1 / β) * π_0) * E (fun x => XB x ^ 2) by ring,
      ← E_smul, ← E_smul, ← E_add]
    congr 1; funext x; dsimp [XA, XB]; split_ifs <;> ring
  calc (E X) ^ 2 = (E XA + E XB) ^ 2 := by rw [hEX]
    _ ≤ (1 + β) * (E XA) ^ 2 + (1 + 1 / β) * (E XB) ^ 2 := hquad
    _ ≤ (1 + β) * E (fun x => XA x ^ 2) + (1 + 1 / β) * (E (fun x => XB x ^ 2) * π_0) :=
      add_le_add (mul_le_mul_of_nonneg_left hA hβ1) (mul_le_mul_of_nonneg_left hB hβ2)
    _ = E (fun x => (if P x then 1 + β else (1 + 1 / β) * π_0) * X x ^ 2) := hcomb

end Cube

/-- The quadratic inequality step at the end of `(M)` Lemma 10.14 (l. 3743–3747):
if `z, A, B, c_0 ≥ 0` and `z^2 ≤ (A + c_0 B) z + B^2`, then
`z ≤ A + ((c_0 + √(c_0^2 + 4)) / 2) B`. -/
theorem quad_root_bound {z A B c0 : ℝ} (hz : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc0 : 0 ≤ c0)
    (h : z ^ 2 ≤ (A + c0 * B) * z + B ^ 2) :
    z ≤ A + (c0 + Real.sqrt (c0 ^ 2 + 4)) / 2 * B := by
  have _ := hz
  set S := Real.sqrt (c0 ^ 2 + 4)
  have hS_pos : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = c0 ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hc0_le_S : c0 ≤ S := by
    rw [← Real.sqrt_sq hc0]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (2 * z - (A + c0 * B)) ^ 2 ≤ (A + c0 * B) ^ 2 + 4 * B ^ 2 := by nlinarith
  have h2 : (A + c0 * B) ^ 2 + 4 * B ^ 2 ≤ (A + S * B) ^ 2 := by
    have h3 : (A + S * B) ^ 2 - ((A + c0 * B) ^ 2 + 4 * B ^ 2) =
        B ^ 2 * (S ^ 2 - (c0 ^ 2 + 4)) + 2 * A * B * (S - c0) := by ring
    have h4 : 0 ≤ 2 * A * B * (S - c0) := by
      have : 0 ≤ S - c0 := sub_nonneg.mpr hc0_le_S
      positivity
    rw [hS_sq, sub_self, mul_zero, zero_add] at h3
    linarith
  have h3 : (2 * z - (A + c0 * B)) ^ 2 ≤ (A + S * B) ^ 2 := h1.trans h2
  have hR_nonneg : 0 ≤ A + S * B := by positivity
  have h4 : 2 * z - (A + c0 * B) ≤ A + S * B := by
    by_contra! hlt
    nlinarith
  linarith

end QStab.Cont
