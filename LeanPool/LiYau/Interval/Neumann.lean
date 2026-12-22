/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Dirichlet

/-! # The Neumann generator on the unit interval -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

theorem grad_surjective : Function.Surjective grad := by
  intro w
  obtain ⟨p,hp,hd,_,_⟩ := primitive w
  obtain ⟨v,_,hv⟩ := of_ac hp (w := w) (hd.mono fun _ hx => hx.deriv)
  exact ⟨v,hv⟩

/-- Sign convention L = d²/dx². Every form element is an admissible
global test since the interval is compact. -/
def Poisson (u : F) (b : H) : Prop :=
  ∀ v : F, (∫ x, b x * form.j v x) + form.energy u v = 0

lemma mean_zero {u : F} {b : H} (h : Poisson u b) : (∫ x, b x) = 0 := by
  let v := classical (fun _ => 1) (fun _ => 0) (fun x => hasDerivAt_const x 1) continuous_const
  have he : (∫ x, b x * form.j v x) = ∫ x, b x := by
    apply integral_congr_ae
    have hh : ∀ᵐ (x : X) ∂volume, form.j v x = 1 :=
      classical_value _ _ (fun x => hasDerivAt_const x 1) continuous_const
    filter_upwards [hh] with x hx
    rw [hx,mul_one]
  have hz : form.energy u v = 0 := by
    rw [energy_integral]
    apply integral_eq_zero_of_ae
    have hh : ∀ᵐ (x : X) ∂volume, grad v x = 0 :=
      classical_grad _ _ (fun x => hasDerivAt_const x 1) continuous_const
    filter_upwards [hh] with x hx
    exact mul_eq_zero_of_right _ hx
  simpa only [he,hz,add_zero] using h v

lemma neumann_parts {p : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval p 0 1)
    (h0 : p 0 = 0) (h1 : p 1 = 0) {b w : H}
    (hd : ∀ᵐ (x : X) ∂volume, deriv p x = b x)
    (hw : ∀ᵐ (x : X) ∂volume, w x = p x) (v : F) :
    (∫ x, b x * form.j v x) + inner ℝ w (grad v) = 0 := by
  obtain ⟨f,hf,he,hg⟩ := representative v
  have hi : inner ℝ w (grad v) = ∫ x : X, p x * deriv f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw,hg] with x hx hy
    rw [hx,hy]
    exact mul_comm _ _
  have hj : (∫ x, b x * form.j v x) = ∫ x : X, deriv p x * f x := by
    apply integral_congr_ae
    filter_upwards [he,hd] with x hx hy
    rw [hx,hy]
  rw [hi,hj,integral_interval (fun x => deriv p x * f x),
    integral_interval (fun x => p x * deriv f x),
    hp.integral_mul_deriv_eq_deriv_mul hf,h0,h1]
  ring

/-- Both endpoint conditions follow from testing the weak equation.
The right-hand side can be any L² function. -/
theorem poisson_iff (u : F) (b : H) : Poisson u b ↔
    ∃ p : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧ p 0 = 0 ∧ p 1 = 0 ∧
      (∀ᵐ (x : X) ∂volume, grad u x = p x) ∧ (∀ᵐ (x : X) ∂volume, deriv p x = b x) := by
  constructor
  · intro h
    obtain ⟨p,hp,hd,h0,h1⟩ := primitive b
    rw [mean_zero h] at h1
    let pc : C(X,ℝ) := ⟨_,acContinuous hp⟩
    have hw : ∀ᵐ (x : X) ∂volume, embed pc x = p x :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume pc
    have hd' := hd.mono fun _ hx => hx.deriv
    refine ⟨p,hp,h0,h1,?_,hd'⟩
    obtain ⟨v,hv⟩ := grad_surjective (grad u - embed pc)
    have he := h v
    rw [energy_eq] at he
    have he' := neumann_parts hp h0 h1 hd' hw v
    have hz : inner ℝ (grad u - embed pc) (grad v) = 0 := by
      rw [inner_sub_left]
      linarith
    rw [hv,real_inner_self_eq_norm_sq] at hz
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))]
    exact hw
  rintro ⟨p,hp,h0,h1,hw,hd⟩ v
  rw [energy_eq]
  exact neumann_parts hp h0 h1 hd hw v

theorem form_poisson_iff (u b : F) :
    (∀ v, form.Test univ v → form.mass v b + form.energy u v = 0) ↔ Poisson u (form.j b) := by
  simp only [form.mass_eq,Poisson]
  constructor
  · exact fun h v => h v ⟨univ,isCompact_univ,Subset.rfl,by simp⟩
  exact fun h v _ => h v

end LiYau.Interval
