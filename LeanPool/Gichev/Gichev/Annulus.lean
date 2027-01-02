/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Round
public import Mathlib.Analysis.Complex.Polynomial.Basic
/-!
# Stability of the winding count on an annulus
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real

/-- The path traced by a complex polynomial on the circle parametrized by `roundPath`. -/
def tracePoly (p : Polynomial ℂ) (r : ℝ) (t : I) := p.eval (roundPath r t)

theorem wind_poly (p : Polynomial ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ t, tracePoly p r t ≠ 0) : Winds (tracePoly p r) (rootCount p.roots r) := by
  have he (t : I) := (IsAlgClosed.splits p).eval_eq_prod_roots (roundPath r t)
  simp only [tracePoly, he, mul_ne_zero_iff] at h
  unfold tracePoly
  simpa only [zero_add, he] using
    (Winds.const (h 0).1).mul (wind_roots p.roots hr (fun t => (h t).2))

theorem wind_count (p : Polynomial ℂ) {r : ℝ} (hr : 0 < r) {d : ℤ}
    (h : Winds (tracePoly p r) d) : d = rootCount p.roots r := by
  exact h.unique (wind_poly p hr h.1) (p.continuous.comp (round_cont r))
    (by unfold tracePoly; rw [round_end])

theorem choose_radius (p : Polynomial ℂ) (hp : p ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ∀ t, tracePoly p r t ≠ 0 := by
  classical
  obtain ⟨r, hr, h⟩ := (Set.Ioo_infinite hab).exists_notMem_finset
    (p.roots.toFinset.image (fun z => ‖z‖))
  refine ⟨r, hr, fun t he => h (mem_image.mpr ⟨roundPath r t, ?_, round_norm (ha.trans_lt hr.1) t⟩)⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact he

variable {N k : ℕ} (p : ℝ → Polynomial ℂ) (q : Polynomial ℂ)

theorem stable_count (hc : Continuous (fun w : ℝ × ℂ => (p w.1).eval w.2))
    (h0 : ∀ z, (p 0).eval z = z ^ N * q.eval z)
    {r : ℝ} (hr : 0 < r) (h : ∀ t, tracePoly q r t ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ), rootCount (p u).roots r = N + rootCount q.roots r := by
  let F (u : ℝ) := tracePoly (p u) r
  have cf : Continuous (Function.uncurry F) :=
    hc.comp (continuous_fst.prodMk ((round_cont r).comp continuous_snd))
  have hl (u : ℝ) : F u 1 = F u 0 := by unfold F tracePoly; rw [round_end]
  have hw : Winds (F 0) (N + rootCount q.roots r) := by
    unfold F tracePoly
    simpa only [tracePoly, h0, mul_one] using
      ((round_winds hr).pow N).mul (wind_poly q hr h)
  filter_upwards [winds_near F 0 cf hl hw.1] with u hu
  exact (wind_count (p u) hr ((hu _).mp hw)).symm

/-- Count on two auxiliary circles. Zeros of the limiting polynomial
on the unit circle itself do not need to be simple or even isolated by hand. -/
theorem annulus (hc : Continuous (fun w : ℝ × ℂ => (p w.1).eval w.2))
    (h0 : ∀ z, (p 0).eval z = z ^ N * q.eval z) (hq : q ≠ 0) (hk : q.natDegree ≤ k) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ d, Winds (fun t => (p u).eval (turn t)) d →
      (N : ℤ) ≤ d ∧ d ≤ (N : ℤ) + k := by
  obtain ⟨a, ⟨ha, ha'⟩, h₁⟩ := choose_radius q hq (le_refl 0) zero_lt_one
  obtain ⟨b, ⟨hb, _⟩, h₂⟩ := choose_radius q hq zero_le_one (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [stable_count p q hc h0 ha h₁, stable_count p q hc h0 (zero_lt_one.trans hb) h₂]
    with u h₃ h₄
  intro d hw
  have hd := wind_count (p u) zero_lt_one (d := d) (by unfold tracePoly; simpa [roundPath] using hw)
  have hlo := (count_range (p u).roots ha'.le).2.1
  have hhi := (count_range (p u).roots hb.le).2.1
  obtain ⟨hn, _, hm⟩ := count_range q.roots (ha'.le.trans hb.le)
  rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots] at hm
  omega

end ForgetDB.Harmonics.Signed.Gichev
