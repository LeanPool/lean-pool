/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassWeak
public import LeanPool.LiYau.Form.Version

/-! # Stationary solutions and positive continuous versions of harmonic data -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [SecondCountableTopology X] [BorelSpace X]
  {U V : Set X} {u : X → ℝ} {a : F} {R C : ℝ}

omit [SecondCountableTopology X] in
theorem WeakPoisson.harmonic_patch (q : D.WeakPoisson U u (fun _ => 0))
    (o : IsOpen V) (n : V.Nonempty) (k : IsCompact (closure V)) (j : closure V ⊆ U) :
    ∃ a : F, D.Matches V a u ∧ ∀ φ, D.Test V φ → D.energy a φ = 0 := by
  obtain ⟨a,b,e,f,g⟩ := q V o n k j
  refine ⟨a,e,?_⟩
  intro φ i
  have E := g φ i
  have h : inner ℝ (D.j φ) b = 0 := by
    obtain ⟨K,_,s,z⟩ := i
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [z,(ae_restrict_iff' o.measurableSet).mp f] with x hx hy
    by_cases h : x ∈ K
    · simp [hy (s h)]
    simp [hx h]
  rwa [h,zero_add] at E

omit [SecondCountableTopology X] [BorelSpace X] in
theorem stationary_classical (e : D.Matches V a u) (c : ContinuousOn u V)
    (q : ∀ φ, D.Test V φ → D.energy a φ = 0) :
    D.ClassicalOn univ V (fun _ => u) (fun _ _ => 0) := by
  constructor
  · let w := fun (k : ℕ) (_ : ℝ) (x : X) => if k = 0 then u x else 0
    refine ⟨w,by ext; simp [w],by ext; simp [w],fun k => ⟨?_,?_⟩⟩
    · by_cases hk : k = 0
      · simp only [w,hk,↓reduceIte]
        exact c.comp continuous_snd.continuousOn (fun _ h => h.2)
      simp only [w,hk,↓reduceIte]
      exact continuousOn_const
    intro t _ x _
    simp only [w,Nat.succ_ne_zero,↓reduceIte]
    exact hasDerivAt_const _ _
  intro O _ _ j
  refine ⟨fun _ => a,contDiffOn_const,fun _ _ =>
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans j) e,?_⟩
  rintro t _ φ ⟨K,k,i,b⟩
  simp [q φ ⟨K,k,i.trans (subset_closure.trans j),b⟩]

theorem stationary_weak (o : IsOpen V) (q : ∀ φ, D.Test V φ → D.energy a φ = 0) :
    D.Weak univ V (fun _ => ⇑(D.j a)) := by
  refine ⟨((Lp.stronglyMeasurable _).measurable.comp measurable_snd).indicator
    ((isOpen_univ.prod o).measurableSet),?_⟩
  intro J hj _ _ O _ _ j
  refine patch_of_slice (f:=fun _ => a) (g:=fun _ => 0) hj
    (Eventually.of_forall fun _ _ => Eventually.of_forall fun _ _ => rfl)
    (fun t _ => hasDerivAt_const t _) continuousOn_const ?_
  rintro _ _ φ ⟨K,k,i,b⟩
  simp [q φ ⟨K,k,i.trans (subset_closure.trans j),b⟩]

variable [ProperSpace X] [μ.IsOpenPosMeasure] [μ.Regular] [SigmaFinite μ]

theorem stationary_positive (h : D.IsDirichlet) (phi : D.WeakPHI R C) (hr : 0 < R)
    (hc : 0 < C) (o : IsOpen V) (q : ∀ φ, D.Test V φ → D.energy a φ = 0)
    (p : ∀ᵐ x ∂μ, x ∈ V → 0 < D.j a x) :
    ∃ u, D.Matches V a u ∧ ContinuousOn u V ∧ ∀ x ∈ V, 0 < u x := by
  have l := stationary_weak o q
  obtain ⟨v,_,c,e,y⟩ := l.positive_version h phi hr hc isOpen_univ o
    ((Measure.quasiMeasurePreserving_snd.ae p).mono fun _ hx hi => hx hi.2)
  have f := (ae_restrict_iff' (isOpen_univ.prod o).measurableSet).mp e
  obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod f).exists
  exact ⟨v t,(ae_restrict_iff' o.measurableSet).mpr (ht.mono fun _ hx hy => hx ⟨trivial,hy⟩),
    c.comp (f:=fun x => (t,x)) (by fun_prop) (fun _ hx => ⟨trivial,hx⟩),
    fun x hx => y (t,x) ⟨trivial,hx⟩⟩

end
end LiYau.FormData
