/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Jet

/-! # Commuting the time derivative with the spatial flux -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {I : Set ℝ} {U V W : Set X} {u v w : ℝ → X → ℝ} {g : ℝ → F}

/-- A mixed evaluation identity for local Poisson data using an absolutely continuous flux. -/
def Evaluates (W V : Set X) (A B : X → H →L[ℝ] ℝ) :=
  ∀ a b, LocalPoisson W a b →
    ∃ p : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧ p 0 = 0 ∧ p 1 = 0 ∧
      (∀ x : X, p x = A x b + B x (grad a)) ∧
      ∀ᵐ (x : X) ∂volume.restrict V, grad a x = p x ∧ deriv p x = b x

/-- The flux determined by a form path and its time derivative. -/
noncomputable def fluxPath (A B : X → H →L[ℝ] ℝ) (g : ℝ → F) (t : ℝ) (x : X) :=
  A x (form.j (deriv g t)) + B x (grad (g t))

variable {A B : X → H →L[ℝ] ℝ}

lemma CaloricPath.flux_dt (hg : CaloricPath I W u g) (hd : CaloricPath I W v (deriv g))
    (hi : IsOpen I) (t : ℝ) (ht : t ∈ I) (x : X) :
    HasDerivAt (fun s => fluxPath A B g s x) (fluxPath A B (deriv g) t x) t :=
  (((A x).comp form.j).hasFDerivAt.comp_hasDerivAt t (hd.diff hi ht)).fun_add
    (((B x).comp grad).hasFDerivAt.comp_hasDerivAt t (hg.diff hi ht))

lemma CaloricPath.jet (hg : CaloricPath I W u g) (hd : CaloricPath I W v (deriv g))
    (hi : IsOpen I) (hv : IsOpen V) (hs : V ⊆ W) (he : Evaluates W V A B)
    (hu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (I ×ˢ V))
    (hc : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ V))
    (ht : ∀ t ∈ I, ∀ x ∈ V, HasDerivAt (fun s => u s x) (v t x) t) :
    Jet I V u v (fluxPath A B g) ∧
      ContinuousOn (fun q : ℝ × X => fluxPath A B g q.1 q.2) (I ×ˢ V) := by
  have H (t : ℝ) (ht : t ∈ I) := he (g t) (form.j (deriv g t)) (by
    intro φ hφ
    rw [← form.mass_eq]
    exact hg.equation t ht φ hφ)
  choose! p hp h0 h1 ep dp using H
  have eq (t) (h : t ∈ I) : (fun x : X => p t x) = fluxPath A B g t :=
    funext (ep t h)
  have D (t) (h : t ∈ I) : ∀ᵐ (x : X) ∂volume.restrict V, deriv (p t) x = v t x := by
    filter_upwards [dp t h,ae_restrict_of_ae_restrict_of_subset hs (hd.matches_on t h)]
      with x hx hx'
    exact hx.2.trans hx'
  refine ⟨⟨hu,ht,?_,?_,?_,?_⟩,?_⟩
  · intro t h x hx
    obtain ⟨f,hf,ha,hf'⟩ := representative (g t)
    rw [← eq t h]
    apply ac_classical hf hv hx (acContinuous (hp t h)).continuousOn _
      (hu.comp (f := fun z => (t,z)) (by fun_prop) (fun z hz => ⟨h,hz⟩))
    · filter_upwards [ae_restrict_of_ae hf',dp t h] with z hz hz'
      exact hz.trans hz'.1
    · exact EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae ha))
        (ae_restrict_of_ae_restrict_of_subset hs (hg.matches_on t h))
  · intro t h x hx
    rw [← eq t h]
    exact ac_classical (hp t h) hv hx
      (hc.comp (f := fun z => (t,z)) (by fun_prop) (fun z hz => ⟨h,hz⟩))
      EventuallyEq.rfl (acContinuous (hp t h)).continuousOn (D t h)
  · intro t h _
    rw [← eq t h]
    exact h0 t h
  · intro t h _
    rw [← eq t h]
    exact h1 t h
  have Ht (t) (h : t ∈ I) (x : X) : ContinuousAt (fun s => p s x) t :=
    (hg.flux_dt (A := A) (B := B) hd hi t h x).continuousAt.congr
      ((hi.eventually_mem h).mono fun s h' => (ep s h' x).symm)
  exact (joint_flux hi hv hc Ht hp D).congr (fun q hq => (ep _ hq.1 _).symm)

/-- Classical heat equation through the second time derivative, with
mixed derivative and homogeneous Neumann data at the physical boundary. -/
structure HeatJet (I : Set ℝ) (V : Set X) (u v w p q : ℝ → X → ℝ) : Prop where
  base : Jet I V u v p
  next : Jet I V v w q
  cp : ContinuousOn (fun z : ℝ × X => p z.1 z.2) (I ×ˢ V)
  mixed : ∀ t ∈ I, ∀ x : X, HasDerivAt (fun s => p s x) (q t x) t

theorem Regular.classical (h : Regular I U u v) (hi : IsOpen I) (ho : IsOpen U)
    (hv : IsOpen V) (hs : closure V ⊆ U) : ∃ w p q, HeatJet I V u v w p q := by
  obtain ⟨W,hw,hs',hs''⟩ := enlarge isClosed_closure.isCompact ho hs
  obtain ⟨g,hg⟩ := h.2 W hw hs''
  obtain ⟨w,hd⟩ := h.dt hi
  obtain ⟨A,B,he⟩ := flux_eval hw hv hs'
  have sw : W ⊆ U := subset_closure.trans hs''
  have sv : V ⊆ W := subset_closure.trans hs'
  have h1 := hg.dt hi hw (vt := v) (fun t ht x hx => h.cont.2.2 t ht x (sw hx))
  have h2 := h1.dt hi hw (vt := w) (fun t ht x hx => hd.cont.2.2 t ht x (sw hx))
  have H := (h.mono Subset.rfl (sv.trans sw)).cont
  have H' := (hd.mono Subset.rfl (sv.trans sw)).cont
  obtain ⟨j,c⟩ := hg.jet h1 hi hv sv he H.1 H.2.1 H.2.2
  exact ⟨w,_,_,j,(h1.jet h2 hi hv sv he H'.1 H'.2.1 H'.2.2).1,c,hg.flux_dt h1 hi⟩

end LiYau.Interval
