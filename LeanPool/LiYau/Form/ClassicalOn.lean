/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassPath
public import LeanPool.LiYau.Form.LocalDomain

/-! # Local heat solutions with smooth lifts on relatively compact spatial patches -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}


/-- A local heat solution with continuous time derivatives and local form-domain lifts. -/
def ClassicalOn (D : FormData μ F) (I : Set ℝ) (U : Set X) (v vt : ℝ → X → ℝ) : Prop :=
  (∃ w : ℕ → ℝ → X → ℝ, w 0 = v ∧ w 1 = vt ∧ ∀ k,
    ContinuousOn (fun q : ℝ × X => w k q.1 q.2) (I ×ˢ U) ∧
    ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w k s x) (w (k+1) t x) t) ∧
  ∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ U → ∃ g, D.CaloricPath I V v g

/-- The restriction of a classical solution on an open product neighborhood of a spacetime set. -/
def LocalSol (D : FormData μ F) (K : Set (ℝ × X)) (v vt : ℝ → X → ℝ) : Prop :=
  ∃ I U, IsOpen I ∧ IsOpen U ∧ K ⊆ I ×ˢ U ∧ D.ClassicalOn I U v vt

/-- The weak Poisson identity on relatively compact open subdomains. -/
def WeakPoisson (D : FormData μ F) (U : Set X) (f g : X → ℝ) : Prop :=
  ∀ V, IsOpen V → V.Nonempty → IsCompact (closure V) → closure V ⊆ U →
    ∃ (a : F) (b : Lp ℝ 2 μ), D.Matches V a f ∧ ⇑b =ᵐ[μ.restrict V] g ∧
      ∀ φ, D.Test V φ → inner ℝ (D.j φ) b + D.energy a φ = 0

variable {I J : Set ℝ} {U V : Set X} {v vt w wt : ℝ → X → ℝ}
lemma ClassicalOn.cont (h : D.ClassicalOn I U v vt) :
    ContinuousOn (fun q : ℝ × X => v q.1 q.2) (I ×ˢ U) ∧
    ContinuousOn (fun q : ℝ × X => vt q.1 q.2) (I ×ˢ U) ∧
    ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => v s x) (vt t x) t := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  exact ⟨(hf 0).1,(hf 1).1,(hf 0).2⟩

lemma ClassicalOn.mono (h : D.ClassicalOn I U v vt) (hj : J ⊆ I) (hv : V ⊆ U) :
    D.ClassicalOn J V v vt := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  refine ⟨⟨f,rfl,rfl,fun k => ⟨(hf k).1.mono (prod_mono hj hv),
    fun t ht x hx => (hf k).2 t (hj ht) x (hv hx)⟩⟩,?_⟩
  intro B ho hk hs
  obtain ⟨g,hg⟩ := h.2 B ho hk (hs.trans hv)
  exact ⟨g,hg.restrict hj⟩

lemma ClassicalOn.dt [BorelSpace X] (h : D.ClassicalOn I U v vt) (hi : IsOpen I) :
    ∃ vtt, D.ClassicalOn I U vt vtt := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  refine ⟨f 2,⟨fun k => f (k+1),rfl,rfl,fun k => hf (k+1)⟩,?_⟩
  intro B ho hk hs
  obtain ⟨g,hg⟩ := h.2 B ho hk hs
  exact ⟨deriv g,hg.dt hi ho fun t ht x hx => (hf 0).2 t ht x (hs (subset_closure hx))⟩

lemma ClassicalOn.add (h : D.ClassicalOn I U v vt) (h' : D.ClassicalOn I U w wt) (hi : IsOpen I) :
    D.ClassicalOn I U (fun t x => v t x + w t x) (fun t x => vt t x + wt t x) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  obtain ⟨f',rfl,rfl,hf'⟩ := h'.1
  refine ⟨⟨fun k t x => f k t x + f' k t x,rfl,rfl,fun k => ⟨(hf k).1.add (hf' k).1,
    fun t ht x hx => ((hf k).2 t ht x hx).fun_add ((hf' k).2 t ht x hx)⟩⟩,?_⟩
  intro B ho hk hs
  obtain ⟨_,hg⟩ := h.2 B ho hk hs
  obtain ⟨_,hg'⟩ := h'.2 B ho hk hs
  exact ⟨_,hg.add hg' hi⟩

lemma ClassicalOn.affine [LocallyCompactSpace X] [BorelSpace X] (hd : D.IsDirichlet)
    (h : D.ClassicalOn I U v vt) (hi : IsOpen I) (a c : ℝ) :
    D.ClassicalOn I U (fun t x => a * v t x + c) (fun t x => a * vt t x) := by
  obtain ⟨f,rfl,rfl,hf⟩ := h.1
  let z := fun k t x => a * f k t x + if k = 0 then c else 0
  refine ⟨⟨z,by simp [z],by simp [z],fun k => ⟨(continuousOn_const.mul (hf k).1).add
    continuousOn_const,?_⟩⟩,?_⟩
  · intro t ht x hx
    simpa only [z,Nat.succ_ne_zero,ite_false,add_zero] using
      (((hf k).2 t ht x hx).const_mul a).add_const (if k = 0 then c else 0)
  intro B ho hk hs
  obtain ⟨_,hg⟩ := h.2 B ho hk hs
  obtain ⟨_,hc⟩ := constant_path hd hk I ho c
  exact ⟨_,(hg.smul hi a).add hc hi⟩


theorem LocalSol.spatial [BorelSpace X] {K : Set (ℝ × X)} (h : D.LocalSol K v vt)
    (t : ℝ) (B : Set X) (hs : {t} ×ˢ B ⊆ K) : D.WeakPoisson B (v t) (vt t) := by
  obtain ⟨I,U,hi,_,hk,r⟩ := h
  rintro V hv ⟨x,hx⟩ k i
  have ht := (hk (hs (a := (t,x)) ⟨rfl,i (subset_closure hx)⟩)).1
  have j : closure V ⊆ U := fun y hy => (hk (hs (a := (t,y)) ⟨rfl,i hy⟩)).2
  obtain ⟨g,b⟩ := r.2 V hv k j
  have e := b.dt hi hv (vt := vt) (fun s h x hx => r.cont.2.2 s h x (j (subset_closure hx)))
  exact ⟨g t,D.j (deriv g t),b.matches_on t ht,e.matches_on t ht,b.equation t ht⟩

theorem WeakPoisson.localDomain [LocallyCompactSpace X] [BorelSpace X]
    {f g : X → ℝ} (h : D.WeakPoisson U f g) (ho : IsOpen U) : D.LocalDomain U f := by
  intro x hx
  obtain ⟨V,o,m,i,k⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨a,_,e,_⟩ := h V o ⟨x,m rfl⟩ k i
  exact ⟨V,o,m rfl,a,(ae_restrict_iff' o.measurableSet).mp e⟩

end
end LiYau.FormData
