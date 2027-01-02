/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Laurent

/-!
# Bounding the local order by the degree
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real

variable {f g : Form} {n N k : ℕ} {p : Point}

theorem clear_circle (hN : (translated p f).totalDegree ≤ N) (h : starts (translated p f) k)
    (r : ℝ) (t : I) :
    (r : ℂ) ^ k * (clear (translated p f) k N r).eval (turn t) =
       turn t ^ N * onChart f (around p r t) := by
  let a := 2 * π * (t : ℝ)
  have he : turn t = (cos a : ℂ) + sin a * Complex.I := by
    rw [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he, clear_eval hN k r (cos_sq_add_sin_sq a), mul_left_comm, ←Complex.ofReal_pow,
    ←Complex.ofReal_mul, blow_eq h, at_translate]
  rfl

theorem clear_pair (hp : starts (translated p f) k) (hq : starts (translated p g) k)
    (hN : (translated p f).totalDegree ≤ N) (hN' : (translated p g).totalDegree ≤ N)
    (r : ℝ) (t : I) :
    (r : ℂ) ^ k * (family (translated p f) (translated p g) k N r).eval (turn t) =
       turn t ^ N * pairAt f g (around p r t) := by
  rw [family_eval, mul_add, clear_circle hN hp, mul_left_comm _ Complex.I, clear_circle hN' hq,
    pairAt, Complex.mk_eq_add_mul_I]
  ring

/-- Uniform winding bound for small circles, also when the leading forms
have common real directions. Neither form needs to be harmonic. -/
theorem small_order (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hfn : f ≠ 0) (hgn : g ≠ 0) (p : Point) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d, Winds (fun t => pairAt f g (around p r t)) d →
      |d| ≤ ((min (orderAt p f) (orderAt p g) : ℕ) : ℤ) := by
  let k := min (orderAt p f) (orderAt p g)
  let N := k + (translated p f).totalDegree + (translated p g).totalDegree
  have hp : starts (translated p f) k :=
    fun d hd => (min_le_left _ _).trans (starts_at p f _ hd)
  have hq : starts (translated p g) k :=
    fun d hd => (min_le_right _ _).trans (starts_at p g _ hd)
  have hne : homogeneousComponent k (translated p f) ≠ 0 ∨
      homogeneousComponent k (translated p g) ≠ 0 := by
    rcases le_total (orderAt p f) (orderAt p g) with h|h
    · left; simpa [k, min_eq_left h] using at_order hf hfn p
    · right; simpa [k, min_eq_right h] using at_order hg hgn p
  filter_upwards [(family_winding hp hq hne N).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hpos
  have hn : (r : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0 < r from hpos).ne')
  intro d hw
  have he (t : I) : (family (translated p f) (translated p g) k N r).eval (turn t) =
      ((r : ℂ) ^ k)⁻¹ * (turn t ^ N * pairAt f g (around p r t)) := by
    rw [← clear_pair hp hq (by unfold N; omega) (by unfold N; omega), inv_mul_cancel_left₀ hn]
  have hw' := (Winds.const (inv_ne_zero hn)).mul ((turn_winds.pow N).mul hw)
  have hb := hr (N + d) (by simpa only [zero_add, mul_one, he] using hw')
  have hk : k ≤ N := by unfold N; omega
  change |d| ≤ (k : ℤ)
  rw [abs_le]
  omega

variable {P : Type} (D : Chart P n f g)

theorem shrink (i : P) {r : ℝ} (hr : 0 < r) (hr' : r ≤ D.radius i) :
    Winds (fun t => pairAt f g (around (D.center i) r t)) (D.degree i) := by
  let R (s : I) := r + s * (D.radius i - r)
  let F (s t : I) := pairAt f g (around (D.center i) (R s) t)
  have hc : Continuous (Function.uncurry F) := by
    have := pair_cont f g
    unfold Function.uncurry F R around; fun_prop
  have hl (s : I) : F s 1 = F s 0 := by unfold F; rw [around_closed]
  have hh (s t : I) : F s t ≠ 0 := by
    intro he
    have h₁ : 0 < R s := by unfold R; nlinarith [s.property.1]
    have h₂ : R s ≤ D.radius i := by unfold R; nlinarith [s.property.2]
    obtain ⟨j, hj⟩ := (D.roots _).mp ((pair_zero _ _ _).mp he)
    have h := on_circle (D.center i) (R s) t
    rw [hj] at h
    by_cases hij : i = j
    · subst j
      simp only [distanceSq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at h
      exact (sq_pos_of_pos h₁).ne h
    · have hlt : D.radius i ^ 2 < distanceSq (D.center i) (D.center j) := D.separated _ _ hij
      nlinarith
  have h0 : R 0 = r := by simp [R]
  have h1 : R 1 = D.radius i := by simp [R]
  have hw : Winds (F 1) (D.degree i) := by
    unfold F; rw [h1]; exact Winds.of_boundary (D.boundary i)
  simpa only [F, h0] using (winds_homotopy F hc hl hh).mpr hw

theorem degree_order (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hfn : f ≠ 0) (hgn : g ≠ 0) (i : P) :
    |D.degree i| ≤ ((min (orderAt (D.center i) f) (orderAt (D.center i) g) : ℕ) : ℤ) := by
  obtain ⟨r, hr, hpos, hlt⟩ := ((small_order hf hg hfn hgn (D.center i)).and
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (D.positive i)).filter_mono nhdsWithin_le_nhds))).exists
  exact hr _ (shrink D i hpos hlt.le)

end ForgetDB.Harmonics.Signed.Gichev
