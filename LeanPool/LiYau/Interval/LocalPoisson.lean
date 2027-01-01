/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Cutoff

/-! # The weak Poisson equation on relative open subsets of [0,1] -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.Interval

variable {U V : Set X} {u : F} {b : H}

theorem LocalPoisson.flux (h : LocalPoisson U u b) (ho : IsOpen U)
    (hv : IsOpen V) (hs : closure V ⊆ U) : FluxOn V u b := by
  obtain ⟨χ,k,hl,ht,h1⟩ := local_cutoff ho hs
  obtain ⟨w,d,he,hd⟩ := localize_flux hl ht h
  obtain ⟨v,hv'⟩ := grad_surjective w
  have hp : Poisson v d := fun z => by rw [energy_eq,hv']; exact hd z
  obtain ⟨p,hp,h0,hp1,hw,hb⟩ := (poisson_iff v d).mp hp
  rw [hv'] at hw
  obtain ⟨c,hc⟩ := lipschitz_lift hl
  have hz := grad_local c hv (c := 1) (hc.mono fun x hx hx' => hx.trans (h1 x hx'))
  refine ⟨p,hp,h0,hp1,?_⟩
  rw [ae_restrict_iff' hv.measurableSet]
  filter_upwards [he,hw,hb,hz,slopeD_form hc] with x e a b' z s hx
  rw [e.1,h1 x hx,one_mul] at a
  rw [e.2,h1 x hx,one_mul,s,z hx,zero_mul,add_zero] at b'
  exact ⟨a,b'⟩

lemma FluxOn.parts (h : FluxOn V u b) (hv : IsOpen V) (v : F) (ht : form.Test V v) :
    (∫ x, b x * form.j v x) + form.energy u v = 0 := by
  obtain ⟨p,hp,h0,h1,he⟩ := h
  obtain ⟨K,hk,hs,hz⟩ := ht
  obtain ⟨f,hf,ha,hg⟩ := representative v
  rw [ae_restrict_iff' hv.measurableSet] at he
  have hi : (∫ x, b x * form.j v x) = ∫ x : X, deriv p x * f x := by
    apply integral_congr_ae
    filter_upwards [he,hz,ha] with x e z a
    rw [← a]
    by_cases hx : x ∈ K
    · rw [(e (hs hx)).2]
    simp [z hx]
  have hj : form.energy u v = ∫ x : X, p x * deriv f x := by
    rw [energy_integral]
    apply integral_congr_ae
    filter_upwards [he,hg,grad_local v hk.isClosed.isOpen_compl hz] with x e g z
    rw [g]
    by_cases hx : x ∈ K
    · rw [(e (hs hx)).1]
    simp [z hx]
  rw [hi,hj,integral_interval (fun x => deriv p x * f x),
    integral_interval (fun x => p x * deriv f x),
    hp.integral_mul_deriv_eq_deriv_mul hf,h0,h1]
  ring

/-- On each relatively compact open patch the weak gradient has an AC
representative with derivative b. The extension has zero endpoint values,
so a Neumann condition is imposed precisely at included physical endpoints. -/
theorem local_poisson_iff (ho : IsOpen U) :
    LocalPoisson U u b ↔ ∀ V, IsOpen V → closure V ⊆ U → FluxOn V u b := by
  refine ⟨fun h _ => h.flux ho,?_⟩
  rintro h v ⟨K,hk,hs,hz⟩
  obtain ⟨V,hv,hk',hs'⟩ := enlarge hk ho hs
  exact (h V hv hs').parts hv v ⟨K,hk,hk',hz⟩

theorem ball_poisson_iff (o : X) (r : ℝ) :
    LocalPoisson (ball o r) u b ↔ ∀ ρ, 0 < ρ → ρ < r → FluxOn (ball o ρ) u b := by
  refine ⟨fun h ρ _ hρ => h.flux isOpen_ball isOpen_ball
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ)),?_⟩
  rintro h v ⟨K,hk,hs,hz⟩
  rcases K.eq_empty_or_nonempty with hK|hn
  · subst K
    have he := stronglyLocal univ isOpen_univ u
      ⟨univ,isCompact_univ,Subset.rfl,by simp⟩ v 0 (hz.mono fun x hx _ => hx (by simp))
    rw [dirichlet.symm,he,add_zero]
    exact integral_eq_zero_of_ae (hz.mono fun x hx => mul_eq_zero_of_right _ (hx (by simp)))
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hn (continuous_id.dist continuous_const).continuousOn
    (f := fun z => dist z o)
  obtain ⟨ρ,hl,hr⟩ := exists_between (mem_ball.mp (hs hx))
  exact (h ρ (dist_nonneg.trans_lt hl) hr).parts isOpen_ball v
    ⟨K,hk,fun z hz' => mem_ball.mpr ((hm hz').trans_lt hl),hz⟩

end LiYau.Interval
