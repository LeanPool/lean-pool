/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Lex

/-!
# Nodal rays and maximal order of contact
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- For positive `k`, the angle `j * π / k` of a zero ray of the k-th sine mode. -/
def ray (k j : ℕ) := (j : ℝ) * π / k

lemma all_rays {k : ℕ} (hk : k > 0) {x : ℝ} (h : sn k x = 0) :
    ∃ j : ℕ, j < 2 * k ∧ ∃ n : ℤ, x = ray k j + n * (2 * π) := by
  obtain ⟨i, hi⟩ := Real.sin_eq_zero_iff.mp h
  let a := (2 : ℤ) * k
  have P : 0 < a := by unfold a;positivity
  let j := (i%a).toNat
  have J : (j : ℤ) = i%a := Int.toNat_of_nonneg (Int.emod_nonneg _ P.ne')
  have hj : (j : ℤ) < 2 * (k : ℤ) := J.trans_lt (Int.emod_lt_of_pos _ P)
  have he : (j : ℤ) + 2 * (k : ℤ) * (i / a) = i := by rw [J];exact Int.emod_add_mul_ediv _ _
  have E : (j : ℝ) + 2 * (k : ℝ) * ↑(i / a) = (i : ℝ) := by exact_mod_cast he
  refine ⟨j, by exact_mod_cast hj, i / a, ?_⟩
  apply mul_left_cancel₀ (show (k : ℝ) ≠ 0 by positivity)
  rw [ray, mul_add, mul_div_cancel₀ _ (by positivity)]
  linear_combination -hi - π * E

lemma ray_zero {k : ℕ} (hk : k > 0) (j : ℕ) : sn k (ray k j) = 0 := by
  rw [sn, ray, mul_div_cancel₀ _ (by positivity), Real.sin_nat_mul_pi]

lemma finite_rays {k : ℕ} (hk : 0 < k) {P : ℝ → ℝ → Prop}
    (period : ∀ s x (n : ℤ), P s x → P s (x + n * (2 * π)))
    (h : ∀ x, sn k x = 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), P s x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, sn k x = 0 → P s x := by
  have all : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j ∈ range (2 * k), P s (ray k j) :=
    (eventually_all_finset _).mpr fun j _ => h _ (ray_zero hk j)
  filter_upwards [all] with s hs
  intro x hx
  obtain ⟨j, hj, n, rfl⟩ := all_rays hk hx
  exact period s _ _ (hs _ (mem_range.mpr hj))

/-- A cosine of frequency `p` with arbitrary phase and nonnegative amplitude. -/
def Wave (p : ℕ) (g : ℝ → ℝ) :=
  ∃ b u : ℝ, 0 ≤ b ∧ ∀ x, g x = b * rot p u x

lemma wave_period {p : ℕ} {g : ℝ → ℝ} (h : Wave p g) (x : ℝ) (n : ℤ) :
    g (x + n * (2 * π)) = g x := by
  obtain ⟨b, u, _, e⟩ := h
  rw [e, e, rot, rot, show (p : ℝ) * (x + n * (2 * π)) - u =
    (p * x - u) + ↑((p : ℤ) * n) * (2 * π) by push_cast;ring,
    cos_add_int_mul_two_pi]

lemma wave_sine {p : ℕ} {g : ℝ → ℝ} (h : Wave p g) {x : ℝ} (hx : g x = 0) :
    ∃ c : ℝ, ∀ t, g (x + t) = c * sn p t := by
  obtain ⟨b, u, _, e⟩ := h
  rw [e, rot] at hx
  refine ⟨-b * sin (p * x - u), fun t => ?_⟩
  rw [e, rot, sn, show (p : ℝ) * (x + t) - u = (p * x - u) + p * t by ring, cos_add]
  linear_combination cos (p * t) * hx

lemma max_contact {k : ℕ} (hk : 0 < k) {M : ℕ → ℝ → ℝ} (hm : ∀ p, Wave p (M p))
    (hf : ∀ x, sn k x = 0 → ∃ p, First M x p) :
    ∃ α q, sn k α = 0 ∧ First M α q ∧ ∀ x, sn k x = 0 → ∃ p ≤ q, First M x p := by
  choose ord ho using fun j => hf _ (ray_zero hk j)
  obtain ⟨j, hj, H⟩ := exists_max_image (range (2 * k)) ord (nonempty_range_iff.mpr (by omega))
  refine ⟨_, _, ray_zero hk j, ho j, ?_⟩
  intro x hx
  obtain ⟨a, ha, i, rfl⟩ := all_rays hk hx
  refine ⟨ord a, H _ (mem_range.mpr ha), ?_, ?_⟩
  · rw [wave_period (hm _)];exact (ho a).1
  intro p hp;rw [wave_period (hm _)];exact (ho a).2 _ hp

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
