/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Paths

/-! # Local regular heat solutions on product neighborhoods -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

/-- Smooth time derivatives, together with a smooth form lift satisfying the
Neumann equation on every relatively compact spatial subdomain. -/
def Regular (I : Set ℝ) (U : Set X) (v vt : ℝ → X → ℝ) : Prop :=
  (∃ w : ℕ → ℝ → X → ℝ, w 0 = v ∧ w 1 = vt ∧ ∀ k,
    ContinuousOn (fun q : ℝ × X => w k q.1 q.2) (I ×ˢ U) ∧
    ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w k s x) (w (k+1) t x) t) ∧
  ∀ V, IsOpen V → closure V ⊆ U → ∃ g, CaloricPath I V v g

/-- A regular solution on some open cylinder containing the given set. -/
def LocalSol (K : Set (ℝ × X)) (v vt : ℝ → X → ℝ) : Prop :=
  ∃ I U, IsOpen I ∧ IsOpen U ∧ K ⊆ I ×ˢ U ∧ Regular I U v vt

/-- All representatives are understood up to spatial null sets.
The flux on each interior patch vanishes at included reflecting endpoints. -/
def Spatial (U : Set X) (f b : X → ℝ) : Prop :=
  ∀ V, IsOpen V → closure V ⊆ U → ∃ a d : F,
    Matches V a f ∧ Matches V d b ∧ FluxOn V a (form.j d)

variable {I J : Set ℝ} {U V : Set X} {v vt w wt : ℝ → X → ℝ}

lemma Regular.cont (h : Regular I U v vt) :
    ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U) ∧
    ContinuousOn (fun q : ℝ × X => vt q.1 q.2) (I ×ˢ U) ∧
    ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => v s x) (vt t x) t := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  exact ⟨(hf 0).1,(hf 1).1,(hf 0).2⟩

lemma Regular.mono (h : Regular I U v vt) (hj : J ⊆ I) (hv : V ⊆ U) : Regular J V v vt := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  refine ⟨⟨f,rfl,rfl,fun k => ⟨(hf k).1.mono (prod_mono hj hv),
    fun t ht x hx => (hf k).2 t (hj ht) x (hv hx)⟩⟩,?_⟩
  intro B ho hs
  obtain ⟨g,hg⟩ := h.2 B ho (hs.trans hv)
  exact ⟨g,hg.restrict hj⟩

lemma Regular.dt (h : Regular I U v vt) (hi : IsOpen I) :
    ∃ vtt, Regular I U vt vtt := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  refine ⟨f 2,⟨fun k => f (k+1),rfl,rfl,fun k => hf (k+1)⟩,?_⟩
  intro B ho hs
  obtain ⟨g,hg⟩ := h.2 B ho hs
  exact ⟨deriv g,hg.dt hi ho fun t ht x hx => (hf 0).2 t ht x (hs (subset_closure hx))⟩

lemma Regular.add (h : Regular I U v vt) (h' : Regular I U w wt) (hi : IsOpen I) :
    Regular I U (fun t x => v t x + w t x) (fun t x => vt t x + wt t x) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  obtain ⟨f',rfl,rfl,hf'⟩ := h'.1
  refine ⟨⟨fun k t x => f k t x + f' k t x,rfl,rfl,fun k => ⟨(hf k).1.add (hf' k).1,
    fun t ht x hx => ((hf k).2 t ht x hx).fun_add ((hf' k).2 t ht x hx)⟩⟩,?_⟩
  intro B ho hs
  obtain ⟨_,hg⟩ := h.2 B ho hs
  obtain ⟨_,hg'⟩ := h'.2 B ho hs
  exact ⟨_,hg.add hg' hi⟩

lemma Regular.affine (h : Regular I U v vt) (hi : IsOpen I) (a c : ℝ) :
    Regular I U (fun t x => a * v t x + c) (fun t x => a * vt t x) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  let z := fun k t x => a * f k t x + if k = 0 then c else 0
  refine ⟨⟨z,by simp [z],by simp [z],fun k => ⟨(continuousOn_const.mul (hf k).1).add
    continuousOn_const,?_⟩⟩,?_⟩
  · intro t ht x hx
    simpa only [z,Nat.succ_ne_zero,ite_false,add_zero] using
      (((hf k).2 t ht x hx).const_mul a).add_const (if k = 0 then c else 0)
  intro B ho hs
  obtain ⟨_,hg⟩ := h.2 B ho hs
  obtain ⟨_,hc⟩ := constant_path I ho c
  exact ⟨_,(hg.smul hi a).add hc hi⟩

lemma Regular.spatial (h : Regular I U v vt) (hi : IsOpen I) (ho : IsOpen U)
    {t : ℝ} (ht : t ∈ I) : Spatial U (v t) (vt t) := by
  intro B hb hs
  obtain ⟨W,hw,hs',hs''⟩ := enlarge isClosed_closure.isCompact ho hs
  obtain ⟨g,hg⟩ := h.2 W hw hs''
  have hd := hg.dt hi hw (vt := vt) (fun r hr x hx =>
    h.cont.2.2 r hr x (hs'' (subset_closure hx)))
  have he : LocalPoisson W (g t) (form.j (deriv g t)) := by
    intro φ hφ
    rw [← form.mass_eq]
    exact hg.equation t ht φ hφ
  exact ⟨_,_,ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs') (hg.matches_on t ht),
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs') (hd.matches_on t ht),
    he.flux hw hb hs'⟩

lemma Spatial.floc {f b : X → ℝ} (h : Spatial U f b) (ho : IsOpen U) : localForm U f := by
  intro x hx
  obtain ⟨V,hv,hx',hs⟩ := enlarge (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨a,_,ha,_⟩ := h V hv hs
  exact ⟨V,hv,hx' (mem_singleton x),a,ha⟩

end LiYau.Interval
