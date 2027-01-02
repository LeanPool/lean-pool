/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Generic

/-!
# Products and homotopy invariance of winding numbers
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real
open scoped ComplexConjugate
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- A winding certificate expressed in terms of a continuous real argument. -/
def Winds (f : I → ℂ) (d : ℤ) : Prop :=
  (∀ t, f t ≠ 0) ∧ ∃ a : I → ℝ, Continuous a ∧ a 1 - a 0 = d * (2 * π) ∧
     ∀ t, (a t : Real.Angle) = ((f t).arg : Real.Angle)

variable {f g : I → ℂ} {d e : ℤ}

theorem Winds.of_boundary (γ : Boundary) : Winds γ.path γ.degree := by
  obtain ⟨a, h, k⟩ := γ.lift
  exact ⟨γ.avoids, a, a.continuous, h, k⟩

theorem Winds.eq_degree (γ : Boundary) (h : Winds γ.path d) : γ.degree = d := by
  obtain ⟨_, a, ha, he, h⟩ := h
  have hh : (γ.degree : ℝ) = (a 1 - a 0) / (2 * π) :=
    AddCircle.windingNumber_eq_div (p := 2 * π) γ.angle ⟨a, ha⟩ (funext h)
  rw [he, mul_div_cancel_right₀ _ two_pi_pos.ne'] at hh
  exact_mod_cast hh

theorem Winds.const {x : ℂ} (h : x ≠ 0) : Winds (fun _ => x) 0 :=
  ⟨fun _ => h, fun _ => x.arg, continuous_const, by simp, fun _ => rfl⟩

theorem Winds.mul (hf : Winds f d) (hg : Winds g e) : Winds (fun t => f t * g t) (d + e) := by
  obtain ⟨hf, a, ca, ea, ha⟩ := hf
  obtain ⟨hg, b, cb, eb, hb⟩ := hg
  refine ⟨fun t => mul_ne_zero (hf t) (hg t), fun t => a t + b t, ca.add cb, ?_, fun t => ?_⟩
  · push_cast; linear_combination ea + eb
  · rw [Complex.arg_mul_coe_angle (hf t) (hg t), Angle.coe_add, ha, hb]

theorem Winds.conj (hf : Winds f d) : Winds (fun t => starRingEnd ℂ (f t)) (-d) := by
  obtain ⟨hf, a, ca, ea, ha⟩ := hf
  refine ⟨fun t => by simpa using hf t, fun t => -a t, ca.neg, ?_, fun t => ?_⟩
  · push_cast; linear_combination -ea
  · rw [Complex.arg_conj_coe_angle, Angle.coe_neg, ha]

theorem Winds.prod {ι : Type} (s : Finset ι) (F : ι → I → ℂ) (w : ι → ℤ)
    (h : ∀ i ∈ s, Winds (F i) (w i)) :
    Winds (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty, prod_empty] using (Winds.const (one_ne_zero : (1 : ℂ) ≠ 0))
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

/-- The Euclidean inner product of two complex numbers viewed as vectors in the real plane. -/
def dot (u v : ℂ) := u.re * v.re + u.im * v.im
theorem dot_self {u : ℂ} (h : u ≠ 0) : 0 < dot u u := by
  simpa [dot, Complex.normSq_apply] using Complex.normSq_pos.mpr h

theorem Winds.close (hf : Winds f d) (cf : Continuous f) (cg : Continuous g)
    (ef : f 1 = f 0) (eg : g 1 = g 0) (h : ∀ t, 0 < dot (g t) (f t)) :
    Winds g d := by
  have hg (t : I) : g t ≠ 0 := by
    intro he
    have := h t
    simp [he, dot] at this
  let a := fun t => (g t / f t).arg
  have ca : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs : g t / f t ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [Complex.div_re, ← add_div]
      exact div_pos (h t) (Complex.normSq_pos.mpr (hf.1 t))
    exact (Complex.continuousAt_arg hs).comp (f := fun u => g u / f u) (x := t)
      (cg.div cf hf.1).continuousAt
  have ea : a 1 = a 0 := by simp [a, eg, ef]
  obtain ⟨hn, b, cb, eb, hb⟩ := hf
  refine ⟨hg, fun t => a t + b t, ca.add cb, by linarith, fun t => ?_⟩
  rw [Angle.coe_add, hb, show a t = _ from rfl, Complex.arg_div_coe_angle (hg t) (hn t),
    sub_add_cancel]

theorem winds_near {T : Type} [TopologicalSpace T] (F : T → I → ℂ) (x : T)
    (hc : Continuous (Function.uncurry F)) (hl : ∀ s, F s 1 = F s 0)
    (hn : ∀ t, F x t ≠ 0) : ∀ᶠ s in 𝓝 x, ∀ d, Winds (F x) d ↔ Winds (F s) d := by
  have cs (s : T) : Continuous (F s) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have he : ∀ᶠ s in 𝓝 x, ∀ t, 0 < dot (F s t) (F x t) := by
    have h1 : Continuous (fun w : T × I => dot (F w.1 w.2) (F x w.2)) := by
      have c0 : Continuous (fun w : T × I => F w.1 w.2) := hc
      have c1 := (cs x).comp (continuous_snd (X := T))
      exact (c0.re.mul c1.re).add (c0.im.mul c1.im)
    filter_upwards [uniform_compact (t := x) isCompact_univ
      (fun s t => 0 < dot (F s t) (F x t))
      (fun t _ => h1.continuousAt.eventually (eventually_gt_nhds (dot_self (hn t))))] with s hs
    exact fun t => hs t trivial
  filter_upwards [he] with s hs
  intro d
  exact ⟨fun h => h.close (cs x) (cs s) (hl x) (hl s) hs,
    fun h => h.close (cs s) (cs x) (hl s) (hl x)
      (fun t => by simpa only [dot, mul_comm] using hs t)⟩

theorem winds_homotopy (F : I → I → ℂ) (hc : Continuous (Function.uncurry F))
    (hl : ∀ s, F s 1 = F s 0) (hn : ∀ s t, F s t ≠ 0) :
    Winds (F 0) d ↔ Winds (F 1) d := by
  exact isPreconnected_univ.induction₂ (fun x y => Winds (F x) d ↔ Winds (F y) d)
    (fun x _ => ((winds_near F x hc hl (hn x)).filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => h d)) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (Set.mem_univ _) (Set.mem_univ _)

end ForgetDB.Harmonics.Signed.Gichev
