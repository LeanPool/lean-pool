/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Potential

/-! # The converse for square-integrable heat potentials requires no Li–Yau estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet.Kernel
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : Measure X} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ} (K : h.Kernel p)
  {I : Set ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

include K

theorem potential_weak (hi : IsOpen I) (hn : I.Nonempty) (hp : ∀ t ∈ I, 0 < t)
    (n : ν ≠ 0) (i : ∀ t ∈ I, ∀ x, Integrable (p t x) ν)
    (l : ∀ t ∈ I, MemLp (fun x => ∫ y, p t x y ∂ν) 2 μ)
    (m : Measurable ((I ×ˢ univ).indicator (fun q : ℝ × X => u q.1 q.2)))
    (e : ∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) :
    D.Weak I univ u ∧ Positive μ (I ×ˢ univ) u ∧ D.GlobalEnergy I u := by
  obtain ⟨v,q⟩ := K.potential_orbit hi hp i l e
  refine ⟨q.weak hi hn m,?_,q.globalEnergy hi hn⟩
  let W := I ×ˢ (univ : Set X)
  let w := W.indicator (fun z => u z.1 z.2)
  have a : MeasurableSet {z | z ∈ W → 0 < w z} := by
    simp only [imp_iff_not_or]
    change MeasurableSet (Wᶜ ∪ {z | 0 < w z})
    exact (hi.measurableSet.prod MeasurableSet.univ).compl.union
      (measurableSet_lt measurable_const m)
  have b : ∀ᵐ z ∂(volume : Measure ℝ).prod μ, z ∈ W → 0 < w z := by
    apply (Measure.ae_prod_iff_ae_ae a).mpr
    filter_upwards [e] with t he
    by_cases ht : t ∈ I
    · filter_upwards [he ht] with x hx j
      rw [show w (t,x) = u t x from indicator_of_mem j _,hx]
      have g : 0 ≤ᵐ[ν] p t x := Eventually.of_forall fun y => (K.pos _ (hp t ht) x y).le
      refine lt_of_le_of_ne (integral_nonneg_of_ae g) fun k => ?_
      let : (ae ν).NeBot := ae_neBot.mpr n
      obtain ⟨y,hy⟩ := ((integral_eq_zero_iff_of_nonneg_ae g (i t ht x)).mp k.symm).exists
      exact (K.pos _ (hp t ht) x y).ne' hy
    exact Eventually.of_forall fun _ j => False.elim (ht j.1)
  filter_upwards [b] with z hz j
  exact (hz j).trans_eq (indicator_of_mem j _)

end
end LiYau.FormData.IsDirichlet.Kernel
