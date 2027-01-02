/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Spectrum

/-!
# From convergent harmonic series to radial jets
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- An absolutely convergent power series represents `f` on a right neighborhood of zero,
excluding zero itself. -/
def Expansion (a : ℕ → ℝ) (f : ℝ → ℝ) :=
  (∃ R b : ℝ, 0 < R ∧ HasSum (fun i => R ^ i*|a i|) b) ∧
  ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSum (fun i => r ^ i * a i) (f r)

lemma radial_limit {a : ℕ → ℝ} {f : ℝ → ℝ} {n : ℕ}
    (h : Expansion a f) (lo : ∀ i < n, a i = 0) :
    Tendsto (fun r => f r / r ^ n) (𝓝[>] (0 : ℝ)) (𝓝 (a n)) := by
  obtain ⟨⟨R, b, hR, H⟩, E⟩ := h
  have B : Tendsto (fun r : ℝ => r / R ^ (n + 1) * b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.div_const (R ^ (n + 1))).mul_const b).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0)).tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [E, self_mem_nhdsWithin,
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr hpos hsmall
  have rp : 0 < r := hpos
  apply HasSum.norm_le_of_bounded ((hr.div_const (r ^ n)).sub (hasSum_ite_eq n (a n)))
    (H.mul_left (r / R ^ (n + 1)))
  intro i
  rcases lt_trichotomy i n with h|rfl|h
  · simp [lo i h, h.ne]
  · simp only [mul_div_cancel_left₀ _ (pow_ne_zero i rp.ne'), ↓reduceIte, sub_self, norm_zero]
    positivity
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [ite_eq_right h.ne', sub_zero, Real.norm_eq_abs, abs_div, abs_mul,
    abs_pow, abs_pow, abs_of_pos rp]
  rw [show r ^ (n + 1 + j)*|a (n + 1 + j)|/r ^ n = r * (r ^ j*|a (n + 1 + j)|) by
        rw [pow_add, pow_succ];field_simp,
      show r / R ^ (n + 1) * (R ^ (n + 1 + j)*|a (n + 1 + j)|) = r * (R ^ j*|a (n + 1 + j)|) by
        rw [pow_add R (n + 1) j];field_simp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ rp.le hsmall.le j) (abs_nonneg _)) rp.le

/-- A convergent separated harmonic expansion in the straightened chart. -/
structure HarmonicSeries (l : ℕ) (B : ℝ) (V : ℝ → ℝ → ℝ) (M : ℕ → ℝ → ℝ) : Prop where
  waves : ∀ i, Wave i (M i)
  low : ∀ i < l, ∀ x, M i x = 0
  leading : ∀ x, M l x = B * sn l x
  regular : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (V r) ∧ Function.Periodic (V r) (2 * π)
  series : ∀ x, Expansion (fun i => M i x) (fun r => V r x)

variable {k l p q : ℕ} {B : ℝ} {D : ℤ}
lemma as_jets {V M} (h : HarmonicSeries l B V M) : Jets k l B V M := by
  refine ⟨h.waves, h.low, h.leading, h.regular, ?_, fun x _ n hn => radial_limit (h.series x) hn.2⟩
  intro x _ az
  filter_upwards [(h.series x).2] with r hr
  simp only [az, mul_zero] at hr
  exact hr.unique hasSum_zero

lemma series_tri (h : l < p) (e : p < q) (B u : ℝ) :
    HarmonicSeries l B (tri l p q B u) (moments l p q B u) := by
  have J := triple_jets 1 B u h e
  refine ⟨J.waves, J.low, J.leading, J.regular, fun x => ?_⟩
  constructor
  · refine ⟨1, _, one_pos, hasSum_sum_of_ne_finset_zero (s:={l, p, q}) ?_⟩
    intro i hi
    simp at hi
    simp [moments, hi.1, hi.2.1, hi.2.2]
  refine Eventually.of_forall fun r => ?_
  have S := ((hasSum_ite_eq l (r ^ l * (B * sn l x))).add
    (hasSum_ite_eq p (r ^ p * sn p x))).add (hasSum_ite_eq q (r ^ q * rot q u x))
  convert S using 1
  · funext i
    by_cases a : i = l
    · subst i;simp [moments, h.ne, (h.trans e).ne]
    by_cases b : i = p
    · subst i;simp [moments, h.ne', e.ne]
    by_cases c : i = q
    · subst i;simp [moments, (h.trans e).ne', e.ne']
    simp [moments, a, b, c]
  rfl

theorem harmonic_spectrum (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) :
    (∃ V M, HarmonicSeries l B V M ∧ Index k V D) ↔
      D = 0 ∨ D.natAbs ∣ k.gcd l := by
  constructor
  · rintro ⟨V, M, h, I0⟩
    exact divisor_law hk hl hb (as_jets h) I0
  intro hd
  obtain ⟨p, q, u, hp, hq, h⟩ := realization hk hb hd
  exact ⟨_, _, series_tri hp hq B u, h⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
