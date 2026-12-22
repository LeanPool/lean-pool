/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SolClass
public import LeanPool.LiYau.Form.KernelPair

/-! # Kernel sections and heat evolution of L² data in the regular class -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

namespace IsDirichlet.Kernel
variable [CompleteSpace F] [BorelSpace X] {h : D.IsDirichlet}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p)

include K in
theorem classical_section (x : X) : D.ClassicalOn (Ioi 0) univ
    (fun s y => p s x y) (fun s y => iteratedDeriv 1 (fun t => p t x y) s) := by
  let w := fun k s y => iteratedDeriv k (fun t => p t x y) s
  refine ⟨⟨w,by simp [w],rfl,?_⟩,?_⟩
  · intro k
    exact ⟨(K.point_joint k).comp (f := fun q : ℝ × X => (q.1,x,q.2)) (by fun_prop)
      (fun _ hq => ⟨hq.1,mem_univ _⟩),fun _ ht y _ => K.point_deriv k ht x y⟩
  intro V _ _ _
  refine ⟨_,K.formRow_smooth 0 x,?_,?_⟩
  · intro t ht
    have e := K.point_version 0 ht x
    simp only [iteratedDeriv_zero] at e
    exact ae_restrict_of_ae e
  intro t ht φ _
  rw [(K.formRow_deriv 0 ht x).deriv,K.formRow_equation 0 ht,add_neg_cancel]

theorem classical_pair {v : Lp ℝ 2 μ} {f : X → ℝ} (e : ⇑v =ᵐ[μ] f) :
    D.ClassicalOn (Ioi 0) univ (fun t x => ∫ y, p t x y * f y ∂μ)
      (fun t x => inner ℝ v (K.rowD 1 t x)) := by
  let w := fun k t x => if k = 0 then ∫ y, p t x y * f y ∂μ else inner ℝ v (K.rowD k t x)
  have w_eq (k : ℕ) {t : ℝ} (ht : 0 < t) (x) : w k t x = inner ℝ v (K.rowD k t x) := by
    by_cases a : k = 0
    · simp [w,a,K.pair_eq ht x e]
    simp [w,a]
  refine ⟨⟨w,by simp [w],by simp [w],?_⟩,?_⟩
  · intro k
    constructor
    · have l : ContinuousOn (fun q : ℝ × X => inner ℝ v (K.rowD k q.1 q.2)) (Ioi 0 ×ˢ univ) :=
        fun q hq => (continuousAt_const.inner
          (K.rowD_joint k continuousAt_fst continuousAt_snd hq.1)).continuousWithinAt
      exact l.congr fun q hq => w_eq _ hq.1 _
    intro t ht x _
    rw [w_eq _ ht]
    have l := (hasDerivAt_const t v).inner ℝ (K.rowD_deriv k ht x)
    rw [inner_zero_left,add_zero] at l
    exact l.congr_of_eventuallyEq ((lt_mem_nhds (show 0 < t from ht) : ∀ᶠ s in 𝓝 t, 0 < s).mono
      fun _ hs => w_eq k hs x)
  intro V _ _ _
  refine ⟨_,h.heatLift_smooth v,?_,fun _ ht φ _ => h.heatLift_slice v ht φ⟩
  intro t ht
  unfold Matches
  rw [h.j_heatLift _ ht]
  apply ae_restrict_of_ae
  filter_upwards [K.heat_version ht v] with x hx
  exact hx.trans (K.pair_eq ht x e).symm

end IsDirichlet.Kernel
end
end LiYau.FormData
