/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfChange

/-!
# Changes of surface coordinates and orientation of the local index
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real
open scoped ContDiff

lemma cross_ne_of_injective (L : Endomorphism) (inj : Function.Injective L) :
    cross (L 1) (L Complex.I) ≠ 0 := by
  intro h
  let x := L 1
  let y := L Complex.I
  change x.re * y.im - x.im * y.re = 0 at h
  have z (p q : ℝ) (e : x.re * p + y.re * q = 0) (f : x.im * p + y.im * q = 0) : q = 0 := by
    have H : L ⟨p, q⟩ = L 0 := by
      rw [linear_coords L ⟨p, q⟩, map_zero]
      change lin x y (p, q) = 0
      apply Complex.ext <;> simp [lin, e, f]
    exact congrArg Complex.im (inj H)
  have e : x.re = 0 := z (-y.re) x.re (by ring) (by linarith)
  have f : x.im = 0 := z (-y.im) x.im (by linarith) (by ring)
  exact one_ne_zero (inj (show L 1 = L 0 by rw [map_zero]; exact Complex.ext e f))

namespace Chart

variable {S : Type*} [TopologicalSpace S] {o : S} {k : ℕ} {u v : S → ℝ}
  {D E : ℤ} {a b : Chart o}

/-- Coordinates of the second parametrization expressed in the first. -/
def transition (a b : Chart o) := a.param.symm ∘ b.param

/-- Both transition maps between the charts are smooth near the origin. -/
structure Compatible (a b : Chart o) : Prop where
  forward : SmoothMap (a.transition b)
  backward : SmoothMap (b.transition a)

lemma transition_zero (a b : Chart o) : a.transition b 0 = 0 := by
  rw [transition, Function.comp_apply, b.centre, a.back_centre]

lemma transition_param (a b : Chart o) :
    a.param ∘ a.transition b =ᶠ[𝓝 0] b.param := by
  have t := (b.param.continuousAt b.origin).tendsto
  rw [b.centre] at t
  filter_upwards [t.eventually (a.param.open_target.mem_nhds a.target)] with z hz
  exact a.param.right_inv hz

lemma pull_transition (a b : Chart o) (u : S → ℝ) :
    a.pull u ∘ a.transition b =ᶠ[𝓝 0] b.pull u := by
  filter_upwards [a.transition_param b] with z hz
  exact congrArg u hz

lemma transition_inverse (a b : Chart o) :
    b.transition a ∘ a.transition b =ᶠ[𝓝 0] id := by
  filter_upwards [a.transition_param b, b.param.open_source.mem_nhds b.origin] with z hz h
  exact (congrArg b.param.symm hz).trans (b.param.left_inv h)

lemma Compatible.jac_ne (h : a.Compatible b) : jac (a.transition b) ≠ 0 := by
  have d := h.forward.diff
  have e : DifferentiableAt ℝ (b.transition a) (a.transition b 0) := by
    rw [transition_zero]
    exact h.backward.diff
  have t := ((a.transition_inverse b).fderiv (𝕜 := ℝ)).eq_of_nhds
  rw [fderiv_comp _ e d, transition_zero, fderiv_id] at t
  apply cross_ne_of_injective
  exact Function.LeftInverse.injective (g := fderiv ℝ (b.transition a) 0)
    (fun z => congrArg (fun m : Endomorphism => m z) t)

lemma Compatible.smooth (h : a.Compatible b) (s : Smooth (a.pull u)) : Smooth (b.pull u) := by
  have q := h.forward.compose (a.transition_zero b) s
  filter_upwards [q, eventually_eventuallyEq_nhds.mpr (a.pull_transition b u)] with z hz eq
  exact hz.congr_of_eventuallyEq eq.symm

theorem change_order (h : a.Compatible b) (s : Smooth (a.pull u)) (j : a.Order u k) :
    b.Order u k ∧ b.Taylor u k = a.Taylor u k ∘ fderiv ℝ (a.transition b) 0 := by
  obtain ⟨w, e⟩ := order_change s j h.forward (a.transition_zero b) h.jac_ne
  have E := a.pull_transition b u
  refine ⟨w.congr E, ?_⟩
  change taylorTerm (b.pull u) k = _
  rw [← show taylorTerm (a.pull u ∘ a.transition b) k = taylorTerm (b.pull u) k by
    unfold taylorTerm
    rw [(E.iteratedFDeriv ℝ k).eq_of_nhds]]
  exact e

theorem change_index (h : a.Compatible b) (s : Smooth (a.pull u)) (t : Smooth (a.pull v))
    (d : a.Index u v D) : b.Index u v (sgn (jac (a.transition b)) * D) := by
  have H := degree_change (pair_cont s t) d h.forward (a.transition_zero b) h.jac_ne
  apply H.congr
  filter_upwards [a.pull_transition b u, a.pull_transition b v] with z u' v'
  exact Complex.ext u' v'

theorem absolute_index (h : a.Compatible b) (s : Smooth (a.pull u)) (t : Smooth (a.pull v))
    (d : a.Index u v D) (e : b.Index u v E) : E.natAbs = D.natAbs := by
  have eq := unique_degree (pair_cont (h.smooth s) (h.smooth t)) e (change_index h s t d)
  rw [eq]
  rcases h.jac_ne.lt_or_gt with lo|hi
  · simp [sgn, lo, not_lt.mpr lo.le]
  simp [sgn, hi]

theorem oriented_index (h : a.Compatible b) (j : 0 < jac (a.transition b))
    (s : Smooth (a.pull u)) (t : Smooth (a.pull v)) (d : a.Index u v D) : b.Index u v D := by
  simpa [sgn, j] using change_index h s t d

end Chart
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
