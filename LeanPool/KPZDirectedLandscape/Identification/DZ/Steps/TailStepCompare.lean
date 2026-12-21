/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Interp
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepCrude
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepGood

/-!
# The deterministic comparison in DZ Lemma 3.10

On the good events (`TailStepLGood`, `TailStepColGood`, `TailStepPairGood`) and for a horizon with
`R 0 = 0`, `R x ≤ α|x| + Λ`, the interpolations (23) at times `0 ≤ s < t ≤ 1` satisfy
`|M_s - M_t| ≤ 3 ρ · tailStepErr (t - s) (b + b₂ + |y|)` with `b = tailStepRadius α Λ ρ y`,
`b₂ = tailStepRadius₂ ρ y b` (`tailStep_interp_compare`). Each supremum is compared termwise with
the other one: outside the box of radius `b` a term is below the reference value
`tailStepRef ρ y`, hence below one explicit term of the other supremum; inside the box the two
interpolations differ by one shape error in each of `L` and `M` on the window `[s, t]`.
-/

public section

open Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport

/-- Termwise comparison of two suprema up to an error `E` and arbitrarily small slack. -/
theorem tailStep_abs_iSup_sub_le {ι κ : Type*} [Nonempty ι] [Nonempty κ] {F : ι → ℝ} {G : κ → ℝ}
    {E : ℝ} (hF : BddAbove (range F)) (hG : BddAbove (range G))
    (hFG : ∀ i, ∀ ε > 0, ∃ j, F i ≤ G j + E + ε) (hGF : ∀ j, ∀ ε > 0, ∃ i, G j ≤ F i + E + ε) :
    |(⨆ i, F i) - ⨆ j, G j| ≤ E := by
  have h1 : (⨆ i, F i) ≤ (⨆ j, G j) + E := by
    refine ciSup_le fun i => le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := hFG i ε hε
    linarith [le_ciSup hG j]
  have h2 : (⨆ j, G j) ≤ (⨆ i, F i) + E := by
    refine ciSup_le fun j => le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨i, hi⟩ := hGF j ε hε
    linarith [le_ciSup hF i]
  rw [abs_le]
  constructor <;> linarith

/-- The data of the comparison, for one horizon coordinate `R` and one endpoint `y`. -/
structure TailStepData (α Λ ρ y : ℝ) (R : C(ℝ, ℝ)) (L : Field) : Prop where
  hα : 0 ≤ α
  hΛ : 0 ≤ Λ
  hρ : 0 < ρ
  zero : R 0 = 0
  growth : ∀ x, R x ≤ α * |x| + Λ
  good : TailStepLGood ρ L

variable {α Λ ρ y : ℝ} {R : C(ℝ, ℝ)} {L : Field}

/-- The crude upper bound of a field value on the good event. -/
theorem TailStepData.upper (h : TailStepData α Λ ρ y R L) {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (hb : b ≤ 1) (x w : ℝ) :
    fieldAt L a b hab x w ≤ -(x - w) ^ 2 + ρ * tailStepKappa (|x| + |w|) :=
  tailStep_upper_of_abs_le (sub_pos.mpr hab) (by linarith) (by positivity) h.hρ.le
    (h.good.1 a b hab ha hb x w)

theorem tailStepColGood_upper {u : ℝ} {C : C(ℝ, ℝ)} (hρ : 0 ≤ ρ) (hC : TailStepColGood ρ u y C)
    (hu : 0 ≤ u) (hu1 : u < 1) (z : ℝ) :
    C z ≤ -(z - y) ^ 2 + ρ * tailStepKappa (|z| + |y|) :=
  tailStep_upper_of_abs_le (sub_pos.mpr hu1) (by linarith) (by positivity) hρ (hC z)

theorem tailStep_kappa_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ tailStepKappa u := by
  unfold tailStepKappa; linarith

/-- The reference term of an interior time `u`: the path `(0,0) → (u y, u) → (y, 1)`. -/
theorem TailStepData.ref_mid (h : TailStepData α Λ ρ y R L) {u : ℝ} {C : C(ℝ, ℝ)}
    (hC : TailStepColGood ρ u y C) (hu : 0 < u) (hu1 : u < 1) :
    tailStepRef ρ y ≤ R 0 + fieldAt L 0 u hu 0 (u * y) + C (u * y) := by
  have h1 := (abs_le.mp (h.good.1 0 u hu le_rfl hu1.le 0 (u * y))).1
  have h2 := (abs_le.mp (hC (u * y))).1
  have hρ := h.hρ.le
  have huy : |u * y| ≤ |y| := by
    rw [abs_mul, abs_of_pos hu]
    exact mul_le_of_le_one_left (abs_nonneg _) hu1.le
  have k1 := mul_le_mul_of_nonneg_left (tailStepErr_le_lin (d := u - 0) (u := |(0 : ℝ)| + |u * y|)
    (by linarith) (by linarith) (by positivity)) hρ
  have k2 := mul_le_mul_of_nonneg_left (tailStepErr_le_lin (d := 1 - u) (u := |u * y| + |y|)
    (by linarith) (by linarith) (by positivity)) hρ
  have hρy := mul_le_mul_of_nonneg_left huy hρ
  have hρy0 := mul_nonneg hρ (abs_nonneg y)
  have e1 : (0 - u * y) ^ 2 / (u - 0) = u * y ^ 2 := by
    rw [sub_zero]; field_simp; ring
  have hne : 1 - u ≠ 0 := by linarith
  have e2 : (u * y - y) ^ 2 / (1 - u) = (1 - u) * y ^ 2 := by
    field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_zero, zero_add] at h1 k1
  rw [h.zero]
  unfold tailStepRef
  linarith

/-- The reference term at an endpoint: the direct step `(0, 0) → (y, 1)`. -/
theorem tailStep_ref_end (hρ : 0 ≤ ρ) (hR : R 0 = 0) {v : ℝ}
    (hv : |v + (0 - y) ^ 2 / (1 - 0)| ≤ ρ * tailStepErr (1 - 0) (|(0 : ℝ)| + |y|)) :
    tailStepRef ρ y ≤ R 0 + v := by
  have h1 := (abs_le.mp hv).1
  have k1 := mul_le_mul_of_nonneg_left (tailStepErr_le_lin (d := 1 - 0) (u := |(0 : ℝ)| + |y|)
    (by norm_num) (by norm_num) (by positivity)) hρ
  have hρy0 := mul_nonneg hρ (abs_nonneg y)
  rw [abs_zero, zero_add] at h1 k1
  rw [hR]
  unfold tailStepRef
  norm_num at h1 k1
  linarith

/-- A three-step chain bounds a horizon value plus three crude steps. -/
theorem TailStepData.chain (h : TailStepData α Λ ρ y R L) {x z w l₁ l₂ l₃ : ℝ}
    (h1 : l₁ ≤ -(x - z) ^ 2 + ρ * tailStepKappa (|x| + |z|))
    (h2 : l₂ ≤ -(z - w) ^ 2 + ρ * tailStepKappa (|z| + |w|))
    (h3 : l₃ ≤ -(w - y) ^ 2 + ρ * tailStepKappa (|w| + |y|)) :
    R x + l₁ + l₂ + l₃ ≤ tailStepChain α Λ ρ y x z w := by
  have := h.growth x
  unfold tailStepChain
  linarith

theorem TailStepData.stay (h : TailStepData α Λ ρ y R L) (z : ℝ) :
    (0 : ℝ) ≤ -(z - z) ^ 2 + ρ * tailStepKappa (|z| + |z|) := by
  have := mul_nonneg h.hρ.le (tailStep_kappa_nonneg (u := |z| + |z|) (by positivity))
  simpa using this

end KPZIdentification.DZ

end
