/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Rays

/-!
# Classifying crossings by angular coefficients
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

variable {k l : ℕ} {D : ℤ} {V : ℝ → ℝ} {M : ℕ → ℝ → ℝ}

lemma shifted {α : ℝ} (hα : sn k α = 0) (cv : Continuous V)
    (per : ∀ x, V (x + 2 * π) = V x) (hw : Winds (w (sn k) V) D) :
    ∃ E, Int.natAbs E = D.natAbs ∧ Winds (w (sn k) (fun x => V (α + x))) E := by
  let L (s : I) := w (fun x => sn k (s * α + x)) (fun x => V (s * α + x))
  have hc : Continuous (Function.uncurry L) := by
    apply joined_cont
    · unfold sn;fun_prop
    fun_prop
  have he (s) : L s 1 = L s 0 := by
    simp [L, w, sn, per, mul_add, sin_add_nat_mul_two_pi]
  have hn : ∀ x, sn k x = 0 → V x ≠ 0 := by
    intro x h
    let j : ℤ := ⌊x / (2 * π)⌋
    let t : I := ⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have e : x = 2 * π * t + j * (2 * π) := by
      change x = 2 * π * (x / (2 * π) - j) + j * (2 * π)
      rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne'];ring
    have hv : Function.Periodic V (2 * π) := per
    rw [e, sn, mul_add, show (k : ℝ) * (j * (2 * π)) = ↑((k : ℤ) * j) * (2 * π) by push_cast;ring,
      sin_add_int_mul_two_pi] at h
    rw [e, ←zsmul_eq_mul, hv.zsmul j (2 * π * t)]
    intro hz
    exact hw.1 t (Complex.ext h hz)
  have nz (s t) : L s t ≠ 0 := fun h =>
    hn _ (congrArg Complex.re h) (congrArg Complex.im h)
  have z : L 0 = w (sn k) V := by funext t;simp [L, w]
  rw [←z, winds_homotopy L hc he nz] at hw
  change sin (k * α) = 0 at hα
  rcases sin_eq_zero_iff_cos_eq.mp hα with h|h
  · have eq : L 1 = w (sn k) (fun x => V (α + x)) := by
      funext t;simp [L, w, sn, mul_add, sin_add, hα, h]
    exact ⟨_, rfl, eq ▸ hw⟩
  have eq : (fun t => (-1 : ℂ) * starRingEnd ℂ (L 1 t)) =
      w (sn k) (fun x => V (α + x)) := by
    funext t;apply Complex.ext <;> simp [L, w, sn, mul_add, sin_add, hα, h]
  refine ⟨-D, by simp, ?_⟩
  rw [←eq];simpa only [zero_add] using (Winds.const (show (-1 : ℂ) ≠ 0 by norm_num)).mul hw.conj

/-- A circle on which the signs on the zero rays are read from the first
nonvanishing angular coefficients. Only sample signs are used. -/
theorem classify (hk : k > 0) (hl : l > 0)
    (cv : Continuous V) (per : ∀ x, V (x + 2 * π) = V x)
    (hm : ∀ p, Wave p (M p))
    (low : ∀ i < l, ∀ x, M i x = 0) (ini : ∃ c : ℝ, c ≠ 0 ∧ ∀ x, M l x = c * sn l x)
    (hf : ∀ x, sn k x = 0 → ∃ p, First M x p)
    (sg : ∀ x, sn k x = 0 → ∀ p, First M x p → 0 < V x * M p x)
    (hw : Winds (w (sn k) V) D) : Allowed (k.gcd l) D := by
  obtain ⟨α, q, hα, hq, maxq⟩ := max_contact hk hm hf
  obtain ⟨B, hB, lead⟩ := ini
  have h0 : M l 0 = 0 := by simp [lead, sn]
  obtain ⟨j, hj, H⟩ := maxq 0 (by simp [sn])
  have hlq : l < q := by
    have : l < j := by
      rcases lt_trichotomy j l with h|rfl|h
      · exact absurd (low _ h 0) H.1
      · exact absurd h0 H.1
      exact h
    omega
  obtain ⟨E, he, wE⟩ := shifted hα cv per hw
  have cs (i : ℕ) : ∃ c : ℝ, i < q → ∀ x, M i (α + x) = c * sn i x := by
    by_cases h : i < q
    · obtain ⟨b, hb⟩ := wave_sine (hm i) (hq.2 i h)
      exact ⟨b, fun _ => hb⟩
    exact ⟨0, fun hi => absurd hi h⟩
  choose c hc using cs
  have cl : c l ≠ 0 := by
    intro H
    let z := π / 2 / (l : ℝ)
    have h := hc l hlq (z - α)
    rw [add_sub_cancel, lead, H, zero_mul, sn, show (l : ℝ) * z = π / 2 by
      unfold z;rw [mul_div_cancel₀ _ (by positivity)], sin_pi_div_two, mul_one] at h
    exact hB h
  have v : Loop (fun x => V (α + x)) := ⟨by fun_prop, by simp [per]⟩
  have Z (x) (hx : sn k x = 0) : sn k (α + x) = 0 := by
    unfold sn at hα hx ⊢
    rw [mul_add, sin_add, hα, hx];ring
  obtain ⟨b, u, hb, hb'⟩ := hm q
  have late (x) (hx : sn k x = 0) (H : ∀ i < q, M i (α + x) = 0) :
      0 < V (α + x) * rot q (u - q * α) x := by
    obtain ⟨i, hi, hi'⟩ := maxq _ (Z x hx)
    have eq : i = q := hi.eq_or_lt.resolve_right (fun he => hi'.1 (H _ he))
    subst i
    have s := sg _ (Z x hx) _ hi'
    rw [hb', rot, show (q : ℝ) * (α + x) - u = q * x - (u - q * α) by ring, mul_left_comm] at s
    exact pos_of_mul_pos_right s hb
  have t := anchored (M:=fun i x => M i (α + x)) hk hlq v c cl hc _ late
    (fun x hx i _ fi => sg _ (Z x hx) i fi) wE
  rcases t with h|h
  · exact Or.inl (Int.natAbs_eq_zero.mp (he.symm.trans (Int.natAbs_eq_zero.mpr h)))
  exact Or.inr (he ▸ h)
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
