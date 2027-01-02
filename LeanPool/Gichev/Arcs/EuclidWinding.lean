/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.WaveBound

/-!
# Euclidean reduction of two frequencies and the local gcd bound
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology unitInterval Real

variable {F G : Signal} {k l : ℕ}

theorem trace_swap {s : ℝ} {d : ℤ} (h : Winds (tracePair F G s) d) :
    Winds (tracePair G F s) (-d) := by
  have hw := (Winds.const Complex.I_ne_zero).mul h.conj
  have he : (fun t => Complex.I * starRingEnd ℂ (tracePair F G s t)) = tracePair G F s := by
    funext t
    apply Complex.ext <;> simp [tracePair]
  rwa [he, zero_add] at hw

/-- A periodic shear preserves the winding on every common-zero-free loop. -/
theorem trace_shear (hf : Tone F k) (hg : Tone G l)
    (a : ℝ → ℝ) (hc : Continuous a) (hp : a (2 * π) = a 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ d : ℤ, Winds (tracePair F G s) d →
      Winds (tracePair F (fun r t => G r t - a t * F r t) s) d := by
  filter_upwards [hf.2.1, hg.2.1] with s h1 h2
  norm_num at h1 h2
  intro d hw
  let L (u : I) := tracePair F (fun r t => G r t - (u : ℝ) * a t * F r t) s
  have hL : Continuous (Function.uncurry L) := by
    have hu : Continuous (fun w : I × I => F s (2 * π * w.2)) := (hf.cont s).comp continuous_snd
    have hv : Continuous (fun w : I × I => G s (2 * π * w.2)) := (hg.cont s).comp continuous_snd
    have ha : Continuous (fun w : I × I => a (2 * π * w.2)) := hc.comp (by fun_prop)
    exact joined_cont hu (hv.sub (((show Continuous (fun w : I × I => (w.1 : ℝ))
      by fun_prop).mul ha).mul hu))
  have hl (u : I) : L u 1 = L u 0 := by simp [L, tracePair, h1, h2, hp]
  have hn (u t : I) : L u t ≠ 0 := by
    intro he
    have hr : F s (2 * π * t) = 0 := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [tracePair, Nat.cast_ofNat, hr, mul_zero, sub_zero, Complex.zero_im, L] at hi
    apply hw.1 t
    exact Complex.ext hr hi
  have he := winds_homotopy (d := d) L hL hl hn
  have h0 : L 0 = tracePair F G s := by funext t; simp [L, tracePair]
  have h' : L 1 = tracePair F (fun r t => G r t - a t * F r t) s := by
    funext t; simp [L, tracePair]
  rwa [h0, h', iff_true_intro hw, true_iff] at he

private theorem cos_reduce (x y : ℝ) : cos y - 2 * cos (y - x) * cos x = -cos (y - 2 * x) := by
  have he := cos_add (y - x) x
  have hf := cos_sub (y - x) x
  rw [sub_add_cancel] at he
  rw [show y - 2 * x = y - x - x by ring]
  linarith

private theorem phase_closed (j : ℕ) (u : ℝ) :
    cos (j * (2 * π) - u) = cos (j * 0 - u) := by
  rw [mul_zero, zero_sub, sub_eq_neg_add, Real.cos_add_nat_mul_two_pi]

private theorem diff_gcd (k l m : ℕ) (h : m + l = 2 * k ∨ l = m + 2 * k) :
    Nat.gcd k m = Nat.gcd k l := by
  have aux (d : ℕ) (hd : d ∣ k) : d ∣ m ↔ d ∣ l := by
    have hu : d ∣ 2 * k := dvd_mul_of_dvd_right hd _
    rcases h with h | h
    · rw [← h] at hu
      exact ⟨fun hm => (Nat.dvd_add_iff_right hm).mpr hu,
        fun hl => (Nat.dvd_add_iff_left hl).mpr hu⟩
    · rw [h]; exact Nat.dvd_add_iff_left hu
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left k m) ((aux _ (Nat.gcd_dvd_left k m)).mp (Nat.gcd_dvd_right k m)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left k l) ((aux _ (Nat.gcd_dvd_left k l)).mpr
      (Nat.gcd_dvd_right k l)))

private theorem reduce_tone (hf : Tone F k) (hg : Tone G l) {m : ℕ}
    (hm : m + l = 2 * k ∨ l = m + 2 * k) :
    ∃ H, Tone H m ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ d : ℤ,
      Winds (tracePair F G s) d → Winds (tracePair F H s) d := by
  obtain ⟨a, α, ha, hf'⟩ := hf.2.2
  obtain ⟨b, β, hb, hg'⟩ := hg.2.2
  let c (t : ℝ) := 2 * b / a * cos ((l * t - β) - (k * t - α))
  have hc : c (2 * π) = c 0 := by
    unfold c
    rw [cos_sub, cos_sub (↑l * 0 - β), phase_closed, phase_closed]
    have hs (j : ℕ) (u : ℝ) : sin (j * (2 * π) - u) = sin (j * 0 - u) := by
      rw [mul_zero, zero_sub, sub_eq_neg_add, Real.sin_add_nat_mul_two_pi]
    rw [hs, hs]
  refine ⟨fun s t => G s t - c t * F s t, ?_, trace_shear hf hg c (by unfold c; fun_prop) hc⟩
  refine ⟨hg.1.sub ((show ContDiff ℝ 1 (fun w : ℝ × ℝ => c w.2)
    by unfold c; fun_prop).mul hf.1), ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.2.1] with s h1 h2
    rw [h1, h2]
    norm_num [hc]
  have hev (t : ℝ) : G 0 t - c t * F 0 t =
      -b * cos ((l * t - β) - 2 * (k * t - α)) := by
    rw [hf', hg', neg_mul, ← mul_neg, ← cos_reduce]
    unfold c; field_simp
  rcases hm with hm|hm
  · refine ⟨-b, 2 * α - β, neg_ne_zero.mpr hb, fun t => ?_⟩
    have hh : (m : ℝ) + l = 2 * k := by exact_mod_cast hm
    change G 0 t - c t * F 0 t = _
    rw [hev, show (l * t - β) - 2 * (k * t - α) = -(m * t - (2 * α - β)) by
      linear_combination t * hh, cos_neg]
  · refine ⟨-b, β - 2 * α, neg_ne_zero.mpr hb, fun t => ?_⟩
    have hh : (l : ℝ) = m + 2 * k := by exact_mod_cast hm
    change G 0 t - c t * F 0 t = _
    rw [hev, hh]; congr 2; ring

/-- Euclidean descent on limiting frequencies. No hypothesis on their phases
or on the splitting of coincident nodal directions is needed. -/
theorem winding_gcd (F G : Signal) (k l : ℕ) (hf : Tone F k) (hg : Tone G l)
    (hk : 0 < k) (hl : 0 < l) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ d : ℤ, Winds (tracePair F G s) d → d.natAbs ≤ Nat.gcd k l := by
  by_cases h : l < k
  · filter_upwards [winding_gcd G F l k hg hf hl hk] with s hs
    intro d hw
    simpa only [Int.natAbs_neg, Nat.gcd_comm l k] using hs (-d) (trace_swap hw)
  by_cases hdiv : k ∣ l
  · rw [Nat.gcd_eq_left hdiv]
    exact hf.bound hg hk
  have hn : l ≠ k := fun h => hdiv (by rw [h])
  have hn' : l ≠ 2 * k := fun h => hdiv (by rw [h]; exact dvd_mul_left _ _)
  let m := (2 * k - l) + (l - 2 * k)
  have hm : m + l = 2 * k ∨ l = m + 2 * k := by unfold m; omega
  have hm' : 0 < m := by unfold m; omega
  have hs : m < l := by unfold m; omega
  obtain ⟨H, hH, he⟩ := reduce_tone hf hg hm
  filter_upwards [he, winding_gcd F H k m hf hH hk hm'] with s he hb
  intro d hw
  rw [← diff_gcd k l m hm]
  exact hb d (he d hw)
termination_by (k + l, k)
decreasing_by all_goals omega

end ForgetDB.Harmonics.Signed.Gichev
end
