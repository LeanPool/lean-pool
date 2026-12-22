/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance.Finite

/-! # A monotone test function for covariance -/

@[expose] public section

namespace Halving.Covariance

open Finset

/-- The phi given by `min (max t (min 0 (-(κ * (R + t))))) (max 0 (κ * (R - t)))`. -/
noncomputable def phi (κ R t : ℝ) : ℝ :=
  min (max t (min 0 (-(κ * (R + t))))) (max 0 (κ * (R - t)))

section Slopes

variable {c : ℝ} {f g : ℝ → ℝ}

theorem mono_min_add (hf : Monotone fun t => f t + c * t) (hg : Monotone fun t => g t + c * t) :
    Monotone fun t => min (f t) (g t) + c * t := by
  intro x y hxy
  have h1 : f x + c * x ≤ f y + c * y := hf hxy
  have h2 : g x + c * x ≤ g y + c * y := hg hxy
  change min (f x) (g x) + c * x ≤ min (f y) (g y) + c * y
  rcases le_total (f y) (g y) with h | h
  · rw [min_eq_left h]; have := min_le_left (f x) (g x); linarith
  · rw [min_eq_right h]; have := min_le_right (f x) (g x); linarith

theorem mono_max_add (hf : Monotone fun t => f t + c * t) (hg : Monotone fun t => g t + c * t) :
    Monotone fun t => max (f t) (g t) + c * t := by
  intro x y hxy
  have h1 : f x + c * x ≤ f y + c * y := hf hxy
  have h2 : g x + c * x ≤ g y + c * y := hg hxy
  change max (f x) (g x) + c * x ≤ max (f y) (g y) + c * y
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h]; have := le_max_right (f y) (g y); linarith
  · rw [max_eq_left h]; have := le_max_left (f y) (g y); linarith

theorem mono_sub_min (hf : Monotone fun t => t - f t) (hg : Monotone fun t => t - g t) :
    Monotone fun t => t - min (f t) (g t) := by
  intro x y hxy
  have h1 : x - f x ≤ y - f y := hf hxy
  have h2 : x - g x ≤ y - g y := hg hxy
  change x - min (f x) (g x) ≤ y - min (f y) (g y)
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h]; have := min_le_left (f y) (g y); linarith
  · rw [min_eq_right h]; have := min_le_right (f y) (g y); linarith

theorem mono_sub_max (hf : Monotone fun t => t - f t) (hg : Monotone fun t => t - g t) :
    Monotone fun t => t - max (f t) (g t) := by
  intro x y hxy
  have h1 : x - f x ≤ y - f y := hf hxy
  have h2 : x - g x ≤ y - g y := hg hxy
  change x - max (f x) (g x) ≤ y - max (f y) (g y)
  rcases le_total (f y) (g y) with h | h
  · rw [max_eq_right h]; have := le_max_right (f x) (g x); linarith
  · rw [max_eq_left h]; have := le_max_left (f x) (g x); linarith

end Slopes

section Phi

variable {κ R : ℝ}

theorem phi_add_mono (hκ : 0 ≤ κ) : Monotone fun t => phi κ R t + κ * t := by
  have hid : Monotone fun t : ℝ => t + κ * t := fun x y h => by
    change x + κ * x ≤ y + κ * y
    nlinarith [mul_le_mul_of_nonneg_left h hκ]
  have h0 : Monotone fun t : ℝ => (0 : ℝ) + κ * t := fun x y h => by
    change 0 + κ * x ≤ 0 + κ * y
    nlinarith [mul_le_mul_of_nonneg_left h hκ]
  have hneg : Monotone fun t : ℝ => -(κ * (R + t)) + κ * t := fun x y _ => by
    change -(κ * (R + x)) + κ * x ≤ -(κ * (R + y)) + κ * y
    have : -(κ * (R + x)) + κ * x = -(κ * (R + y)) + κ * y := by ring
    exact this.le
  have hpos : Monotone fun t : ℝ => κ * (R - t) + κ * t := fun x y _ => by
    change κ * (R - x) + κ * x ≤ κ * (R - y) + κ * y
    have : κ * (R - x) + κ * x = κ * (R - y) + κ * y := by ring
    exact this.le
  change Monotone fun t => min (max t (min 0 (-(κ * (R + t))))) (max 0 (κ * (R - t))) + κ * t
  exact mono_min_add (f := fun t => max t (min 0 (-(κ * (R + t)))))
    (g := fun t => max 0 (κ * (R - t)))
    (mono_max_add (f := fun t => t) (g := fun t => min 0 (-(κ * (R + t)))) hid
      (mono_min_add (f := fun _ => 0) (g := fun t => -(κ * (R + t))) h0 hneg))
    (mono_max_add (f := fun _ => 0) (g := fun t => κ * (R - t)) h0 hpos)

theorem phi_sub_mono (hκ : 0 ≤ κ) : Monotone fun t => t - phi κ R t := by
  have hid : Monotone fun t : ℝ => t - t := fun x y _ => by
    change x - x ≤ y - y
    simp
  have h0 : Monotone fun t : ℝ => t - 0 := fun x y h => by
    change x - 0 ≤ y - 0
    linarith
  have hneg : Monotone fun t : ℝ => t - -(κ * (R + t)) := fun x y h => by
    change x - -(κ * (R + x)) ≤ y - -(κ * (R + y))
    nlinarith [mul_le_mul_of_nonneg_left h hκ]
  have hpos : Monotone fun t : ℝ => t - κ * (R - t) := fun x y h => by
    change x - κ * (R - x) ≤ y - κ * (R - y)
    nlinarith [mul_le_mul_of_nonneg_left h hκ]
  change Monotone fun t => t - min (max t (min 0 (-(κ * (R + t))))) (max 0 (κ * (R - t)))
  exact mono_sub_min (f := fun t => max t (min 0 (-(κ * (R + t)))))
    (g := fun t => max 0 (κ * (R - t)))
    (mono_sub_max (f := fun t => t) (g := fun t => min 0 (-(κ * (R + t)))) hid
      (mono_sub_min (f := fun _ => 0) (g := fun t => -(κ * (R + t))) h0 hneg))
    (mono_sub_max (f := fun _ => 0) (g := fun t => κ * (R - t)) h0 hpos)

theorem phi_lip (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (x y : ℝ) :
    |phi κ R x - phi κ R y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, x ≤ y → |phi κ R x - phi κ R y| ≤ y - x := by
    intro x y h
    have h1 : phi κ R x + κ * x ≤ phi κ R y + κ * y := phi_add_mono hκ0 h
    have h2 : x - phi κ R x ≤ y - phi κ R y := phi_sub_mono hκ0 h
    have h3 : κ * (y - x) ≤ y - x := by
      nlinarith [mul_nonneg (sub_nonneg.2 hκ1) (sub_nonneg.2 h)]
    rw [abs_le]
    constructor <;> nlinarith
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith [key x y h]
  · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact key y x h

theorem phi_zero : phi κ R 0 = 0 := by
  unfold phi
  rw [max_eq_left (min_le_left _ _), min_eq_left (le_max_left _ _)]

theorem phi_eq_zero (hκ : 0 ≤ κ) {t : ℝ} (ht : R ≤ |t|) : phi κ R t = 0 := by
  unfold phi
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    have h1 : κ * (R - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ (by linarith)
    rw [max_eq_left h1]
    exact min_eq_right (le_max_of_le_left h0)
  · rw [abs_of_nonpos h0] at ht
    have h1 : 0 ≤ -(κ * (R + t)) := by
      have : κ * (R + t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ (by linarith)
      linarith
    rw [min_eq_left h1, max_eq_right h0]
    exact min_eq_left (le_max_left _ _)

theorem phi_eq_zero_of_far (hκ : 0 ≤ κ) {t s : ℝ} (hs : |s| ≤ 1)
    (ht : R + 1 ≤ |t|) : phi κ R (t + s) = 0 := by
  apply phi_eq_zero hκ
  have := abs_add_le (t + s) (-s)
  rw [add_neg_cancel_right, abs_neg] at this
  linarith

theorem phi_abs_le (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 ≤ R) (t : ℝ) : |phi κ R t| ≤ R := by
  by_cases ht : R ≤ |t|
  · rw [phi_eq_zero hκ0 ht, abs_zero]
    exact hR
  · have := phi_lip (R := R) hκ0 hκ1 t 0
    rw [phi_zero, sub_zero, sub_zero] at this
    linarith [not_le.1 ht]

theorem phi_eq_self (hκ : 0 ≤ κ) {h : ℝ} (hκR : κ * (R - h) = h) {t : ℝ} (ht : |t| ≤ h) :
    phi κ R t = t := by
  rw [abs_le] at ht
  have h1 : -(κ * (R + t)) ≤ t := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) (by linarith : 0 ≤ h + t)]
  have h2 : t ≤ κ * (R - t) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) (by linarith : 0 ≤ h - t)]
  unfold phi
  rw [max_eq_left ((min_le_right _ _).trans h1), min_eq_left (h2.trans (le_max_right _ _))]

theorem abs_sub_le_one_of {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x - y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem abs_le_one_of {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg hx.1]
  exact hx.2

theorem abs_mul_le_one_of {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

theorem abs_mul_phi_sub (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 ≤ R) (x x' u u' : ℝ)
    (hx' : |x'| ≤ 1) :
    |x * phi κ R u - x' * phi κ R u'| ≤ R * |x - x'| + |u - u'| := by
  rw [show x * phi κ R u - x' * phi κ R u' =
    (x - x') * phi κ R u + x' * (phi κ R u - phi κ R u') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := phi_abs_le hκ0 hκ1 hR u
  have h2 := phi_lip (R := R) hκ0 hκ1 u u'
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x - x'))
  have h4 := mul_le_mul hx' h2 (abs_nonneg _) zero_le_one
  linarith

end Phi

/-- The covf given by `avg μ T fun ω => (a ω - ā) * phi κ R (t + a ω * Δ)`. -/
noncomputable def covf {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (T : Set Ω) (a : Ω → ℝ)
    (ā κ R Δ t : ℝ) : ℝ :=
  avg μ T fun ω => (a ω - ā) * phi κ R (t + a ω * Δ)

section Cov

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {T : Set Ω} {a : Ω → ℝ} {ā κ R : ℝ}

theorem covf_zero (hcent : avg μ T (fun ω => a ω - ā) = 0) (t : ℝ) :
    covf μ T a ā κ R 0 t = 0 := by
  unfold covf
  simp only [mul_zero, add_zero]
  rw [avg_mul_const, hcent, zero_mul]

theorem covf_far (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (hκ : 0 ≤ κ) {Δ t : ℝ}
    (hΔ : |Δ| ≤ 1) (ht : R + 1 ≤ |t|) : covf μ T a ā κ R Δ t = 0 := by
  unfold covf
  have e : avg μ T (fun ω => (a ω - ā) * phi κ R (t + a ω * Δ)) = avg μ T (fun _ => 0) :=
    avg_congr fun ω _ _ => by
      rw [phi_eq_zero_of_far hκ (abs_mul_le_one_of (abs_le_one_of (ha ω)) hΔ) ht, mul_zero]
  rw [e, avg_zero]

theorem covf_lower (hμ : ∀ ω, 0 ≤ μ ω) (hcent : avg μ T (fun ω => a ω - ā) = 0) (hκ : 0 ≤ κ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℝ) :
    -(κ * Δ * avg μ T (fun ω => (a ω - ā) * a ω)) ≤ covf μ T a ā κ R Δ t := by
  have hm : ∀ x y : ℝ, x ≤ y →
      phi κ R (t + x * Δ) + κ * (x * Δ) ≤ phi κ R (t + y * Δ) + κ * (y * Δ) := by
    intro x y hxy
    have h1 : t + x * Δ ≤ t + y * Δ := by nlinarith
    have h3 : phi κ R (t + x * Δ) + κ * (t + x * Δ) ≤ phi κ R (t + y * Δ) + κ * (t + y * Δ) :=
      phi_add_mono hκ h1
    linarith
  have hnn : 0 ≤ avg μ T (fun ω => (a ω - ā) *
      ((phi κ R (t + a ω * Δ) + κ * (a ω * Δ)) - (phi κ R (t + ā * Δ) + κ * (ā * Δ)))) := by
    apply avg_nonneg hμ
    intro ω _ _
    rcases le_total ā (a ω) with h | h
    · have h' := hm ā (a ω) h
      exact mul_nonneg (by linarith) (by linarith)
    · have h' := hm (a ω) ā h
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  have e : (fun ω => (a ω - ā) *
      ((phi κ R (t + a ω * Δ) + κ * (a ω * Δ)) - (phi κ R (t + ā * Δ) + κ * (ā * Δ)))) =
      fun ω => ((a ω - ā) * phi κ R (t + a ω * Δ) + κ * Δ * ((a ω - ā) * a ω)) -
        (phi κ R (t + ā * Δ) + κ * (ā * Δ)) * (a ω - ā) := by
    funext ω
    ring
  rw [e, avg_sub, avg_add, avg_const_mul, avg_const_mul, hcent, mul_zero, sub_zero] at hnn
  unfold covf
  linarith

theorem covf_center (hcent : avg μ T (fun ω => a ω - ā) = 0) (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    (hκ : 0 ≤ κ) {h : ℝ} (hκR : κ * (R - h) = h) {Δ t : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (ht : |t| ≤ h - 1) :
    covf μ T a ā κ R Δ t = Δ * avg μ T (fun ω => (a ω - ā) * a ω) := by
  unfold covf
  have e : ∀ ω, (a ω - ā) * phi κ R (t + a ω * Δ) = t * (a ω - ā) + Δ * ((a ω - ā) * a ω) := by
    intro ω
    have h1 : |t + a ω * Δ| ≤ h := by
      have h2 := abs_add_le t (a ω * Δ)
      have h3 : |a ω * Δ| ≤ 1 :=
        abs_mul_le_one_of (abs_le_one_of (ha ω)) (by rw [abs_of_nonneg hΔ0]; exact hΔ1)
      linarith
    rw [phi_eq_self hκ hκR h1]
    ring
  rw [show (fun ω => (a ω - ā) * phi κ R (t + a ω * Δ)) =
    fun ω => t * (a ω - ā) + Δ * ((a ω - ā) * a ω) from funext e]
  rw [avg_add, avg_const_mul, avg_const_mul, hcent, mul_zero, zero_add]

theorem var_lower (hμ : ∀ ω, 0 ≤ μ ω) (hT : 0 < mass μ T)
    (hcent : avg μ T (fun ω => a ω - ā) = 0) {J₁ J₂ : Set ℝ} {γ ω₀ : ℝ} (hγ : 0 < γ)
    (hJ : ∀ x ∈ J₁, ∀ y ∈ J₂, γ ≤ |x - y|)
    (hJ₁ : ω₀ * mass μ T ≤ mass μ (T ∩ {ω | a ω ∈ J₁}))
    (hJ₂ : ω₀ * mass μ T ≤ mass μ (T ∩ {ω | a ω ∈ J₂})) :
    ω₀ * γ ^ 2 / 4 ≤ avg μ T (fun ω => (a ω - ā) * a ω) := by
  have hV : avg μ T (fun ω => (a ω - ā) * a ω) = avg μ T (fun ω => (a ω - ā) ^ 2) := by
    have e : (fun ω => (a ω - ā) * a ω) = fun ω => (a ω - ā) ^ 2 + ā * (a ω - ā) := by
      funext ω
      ring
    rw [e, avg_add, avg_const_mul, hcent, mul_zero, add_zero]
  rw [hV]
  have key : ∀ J : Set ℝ, ω₀ * mass μ T ≤ mass μ (T ∩ {ω | a ω ∈ J}) →
      (∀ ω, a ω ∈ J → γ / 2 ≤ |a ω - ā|) →
      ω₀ * γ ^ 2 / 4 ≤ avg μ T (fun ω => (a ω - ā) ^ 2) := by
    intro J hJm hJd
    have h1 : avg μ T (fun ω => (γ / 2) ^ 2 * {ω | a ω ∈ J}.indicator (fun _ => (1 : ℝ)) ω) ≤
        avg μ T (fun ω => (a ω - ā) ^ 2) := by
      apply avg_mono hμ
      intro ω _ _
      by_cases hω : ω ∈ {ω | a ω ∈ J}
      · rw [Set.indicator_of_mem hω, mul_one]
        have h2 := hJd ω hω
        have h3 := mul_le_mul h2 h2 (by positivity) (abs_nonneg _)
        rw [abs_mul_abs_self] at h3
        nlinarith [h3]
      · rw [Set.indicator_of_notMem hω, mul_zero]
        positivity
    rw [avg_const_mul, avg_indicator_one] at h1
    have h4 : ω₀ ≤ mass μ (T ∩ {ω | a ω ∈ J}) / mass μ T := by
      rw [le_div_iff₀ hT]
      exact hJm
    have h5 : (γ / 2) ^ 2 * ω₀ ≤ (γ / 2) ^ 2 * (mass μ (T ∩ {ω | a ω ∈ J}) / mass μ T) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : ω₀ * γ ^ 2 / 4 = (γ / 2) ^ 2 * ω₀ := by ring
    linarith
  by_cases hc : ∀ ω, a ω ∈ J₁ → γ / 2 ≤ |a ω - ā|
  · exact key J₁ hJ₁ hc
  · push Not at hc
    obtain ⟨ω₁, h₁, h₁'⟩ := hc
    refine key J₂ hJ₂ fun ω hω => ?_
    have h7 := hJ (a ω₁) h₁ (a ω) hω
    have h8 := abs_sub_le (a ω₁) ā (a ω)
    rw [abs_sub_comm ā (a ω)] at h8
    linarith

end Cov

end Halving.Covariance
