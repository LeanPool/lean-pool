/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Echo

/-! # Dirichlet limits taken from an echo -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Filter Topology DirSeries

namespace Echo

variable {E F : Echo} {z w : ℂ}

open scoped Classical in
/-- `(x - 1) * E.slope x` tends to `z` as `x` decreases to `1`. -/
def Load (E : Echo) (z : ℂ) :=
  Tendsto (fun x : ℝ ↦ (x - 1 : ℂ) * E.slope x) (𝓝[>] 1) (𝓝 z)

open scoped Classical in
lemma Load.add (h : E.Load z) (g : F.Load w) : (E+F).Load (z+w) := by
  refine (Tendsto.add h g).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx' : 1 < (x:ℂ).re := hx
  rw [← mul_add]
  exact congrArg _ ((E.slope_hasSum hx').add (F.slope_hasSum hx') |>.unique
    ((slope_hasSum (E+F) hx').congr_fun fun _ ↦ by simp [add_mul]))

open scoped Classical in
lemma Load.mul (h : E.Load z) (c : ℂ) : (c • E).Load (c*z) := by
  refine (Tendsto.const_mul c h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx' : 1 < (x:ℂ).re := hx
  rw [mul_left_comm]
  exact congrArg _ (((E.slope_hasSum hx').mul_left c).unique
    ((slope_hasSum (c • E) hx').congr_fun fun _ ↦ by simp [mul_assoc]))

open scoped Classical in
lemma Load.sub (h : E.Load z) (g : F.Load w) : (E-F).Load (z-w) := by
  simpa [sub_eq_add_neg] using h.add (g.mul (-1))

open scoped Classical in
lemma load_small (h : ∀ᶠ p in cofinite, E (p, 1) = 0) : E.Load 0 := by
  have ha : Abs E.logWt (2/3) := by
    obtain ⟨B,hB,b⟩ := E.bound
    have tail : Abs (fun q ↦ if q.k = 1 then 0 else E.logWt q) (2/3) :=
      abs_of_power_bound 2 (by norm_num) (by norm_num) B hB fun q ↦ by
        split
        · simp
        · intro _
          refine ⟨by exact_mod_cast (by have := q.k_pos; omega : 2 ≤ q.k), ?_⟩
          rw [logWt,norm_div,Complex.norm_natCast]
          exact (div_le_self (norm_nonneg _) (by exact_mod_cast q.k_pos)).trans (b q)
    refine Summable.congr_cofinite tail
      ((h.image (fun p ↦ ((p,1) : PP))).subset ?_)
    rintro ⟨p,k⟩ hn
    by_cases hk : k = 1
    · subst k
      exact ⟨p,fun (he : E (p,1) = 0) ↦ hn (by simp [logWt,he]),rfl⟩
    · exact (hn (by simp [PP.k,hk])).elim
  have hc : ContinuousAt E.slope 1 :=
    ((ha.diff (by norm_num : (2:ℝ)/3 < 3/4)).hasDerivAt (by norm_num)).continuousAt
  have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
        (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1))
  simpa [Load] using (t.sub_const 1).mul (hc.tendsto.comp t)

open scoped Classical in
lemma Load.nn_all (h : E.Load z) (hn : ∀ q, 0 ≤ (E q).re) : 0 ≤ z.re := by
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hs := Complex.reCLM.hasSum (E.slope_hasSum (show 1 < (x:ℂ).re from hx))
  have hp : 0 ≤ (E.slope x).re := hs.nonneg (fun q ↦ by
    have hw : wt x (ppn q) = ↑(Real.exp (-x * Real.log (ppn q))) := by simp [wt]
    simpa [hw, Complex.mul_re, -Complex.ofReal_exp] using mul_nonneg (hn q)
      (mul_nonneg (PNT.logp_pos q.p).le (Real.exp_pos (-x * Real.log (ppn q))).le))
  simpa [Complex.mul_re] using mul_nonneg (sub_nonneg.mpr hx.le) hp

open scoped Classical in
lemma Load.nn (h : E.Load z) (hn : ∀ᶠ p in cofinite, 0 ≤ (E (p, 1)).re) : 0 ≤ z.re := by
  obtain ⟨B,hB,b⟩ := E.bound
  let F : Echo := ⟨fun q ↦ if 0 ≤ (E q).re then 0 else E q,B,hB,
    fun q ↦ by beta_reduce; split <;> [simpa; exact b q]⟩
  have hf : F.Load 0 := load_small (hn.mono fun p hp ↦ ite_eq_left hp)
  rw [← sub_zero z]
  refine (h.sub hf).nn_all fun q ↦ ?_
  change 0 ≤ (E q - if 0 ≤ (E q).re then 0 else E q).re
  split <;> simp_all

end Echo

open scoped Classical in
/-- Dirichlet score on the primes. -/
def Score (f : Nat.Primes → ℂ) (z : ℂ) : Prop :=
  ∃ E : Echo, E.Load z ∧ ∀ᶠ p in cofinite, E (p,1) = f p

namespace Score

variable {f g : Nat.Primes → ℂ} {z w : ℂ}

open scoped Classical in
lemma congr (h : Score f z) (e : f =ᶠ[cofinite] g) : Score g z :=
  let ⟨E,h,a⟩ := h; ⟨E,h, (a.and e).mono (fun _ h ↦ h.1.trans h.2)⟩

open scoped Classical in
lemma zero : Score (fun _ ↦ 0) 0 := ⟨0,Echo.load_small (by simp),by simp⟩

open scoped Classical in
lemma add (a : Score f z) (b : Score g w) : Score (fun p ↦ f p + g p) (z+w) :=
  let ⟨E,h,u⟩ := a; let ⟨F,j,v⟩ := b
  ⟨_,h.add j,(u.and v).mono fun _ k ↦ by rw [Echo.add_apply,k.1,k.2]⟩

open scoped Classical in
lemma mul (a : Score f z) (c : ℂ) : Score (fun p ↦ c * f p) (c*z) :=
  let ⟨_,h,u⟩ := a; ⟨_,h.mul c,u.mono fun _ k ↦ by rw [Echo.smul_apply,k]⟩

open scoped Classical in
lemma sum {ι : Type*} {F : ι → Nat.Primes → ℂ} {z : ι → ℂ}
    (t : Finset ι) (h : ∀ i ∈ t, Score (F i) (z i)) :
    Score (fun p ↦ ∑ i ∈ t, F i p) (∑ i ∈ t, z i) := by
  induction t using Finset.induction with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

open scoped Classical in
lemma le (a : Score f z) (b : Score g w)
    (h : ∀ᶠ p in cofinite, (f p).re ≤ (g p).re) : z.re ≤ w.re := by
  obtain ⟨E,hE,u⟩ := a
  obtain ⟨F,hF,v⟩ := b
  rw [← sub_nonneg, ← Complex.sub_re]
  apply (hF.sub hE).nn
  filter_upwards [h,u,v] with p hp hx hy
  simpa [hx,hy]

open scoped Classical in
lemma freq (h : Score f z) (pos : 0 < z.re) : ∃ᶠ p in cofinite, f p ≠ 0 :=
  fun e ↦ pos.not_ge (h.le zero (e.mono fun p hp ↦ by simp [not_ne_iff.mp hp]))

end Score

open scoped Classical in
lemma load_entire (P : Prop) (E : Echo) {f : ℂ → ℂ} (d : Differentiable ℂ f) (n : f 1 ≠ 0)
    (h : ∀ s : ℂ, 1 < s.re → f s = E.L s * (if P then s-1 else 1)) :
    E.Load (if P then 1 else 0) := by
  have t : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1))
  let c : ℂ := if P then 1 else 0
  have tz : Tendsto (fun x : ℝ ↦ c - (x-1) * (deriv f x / f x)) (𝓝[>] 1) (𝓝 c) := by
    have dc : ContinuousAt (deriv f) 1 := (d.analyticAt 1).deriv.continuousAt
    simpa [Function.comp_def] using ((t.sub_const 1).mul
      ((dc.div (d 1).continuousAt n).tendsto.comp t)).const_sub c
  refine tz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have he : f =ᶠ[𝓝 (x:ℂ)] (fun s ↦ E.L s * (if P then s-1 else 1)) :=
    (show ∀ᶠ s in 𝓝 (x:ℂ), 1 < s.re from
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx).mono h
  have hp := E.hasDerivAt (s := x) hx
  have ne := E.L_ne x
  have nx : (x:ℂ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne'
  rw [he.self_of_nhds,he.deriv_eq]
  by_cases hc : P
  · simp only [c, hc, ite_true]
    rw [(hp.fun_mul ((hasDerivAt_id' _).sub_const 1)).deriv]
    field_simp; ring
  · simp only [c, hc, ite_false,mul_one]
    rw [hp.deriv]
    field_simp; ring

end OAI.NumberTheory.RankCircuits.XL.Seed
