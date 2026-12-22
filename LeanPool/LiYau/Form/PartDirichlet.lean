/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartDense
public import LeanPool.LiYau.Form.PartMarkov
public import LeanPool.LiYau.Form.EnergyDecay

/-! # The regular Dirichlet form and killed heat flow on an arbitrary open set -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

include h in
theorem part_dirichlet (o : IsOpen U) : (D.part o.measurableSet).IsDirichlet where
  injective := by
    intro v w e
    have j := part_norm o.measurableSet (v-w)
    rw [map_sub,e,sub_self,norm_zero,eq_comm,norm_eq_zero] at j
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply h.injective
    exact j.trans (map_zero _).symm
  dense := h.part_dense o
  symm v w := h.symm v.val w.val
  nonneg v := h.nonneg v.val
  graph v := by rw [part_norm]; exact h.graph _
  markov := h.part_markov _
  core := part_core _ _
  uniform g c k ε p := by
    obtain ⟨_,_,_,_,j⟩ := h.part_uniform_bound o c k
    obtain ⟨u,f,i,l,r,_,e⟩ := j ε p
    exact ⟨u,f,i,l,r,e⟩
  stronglyLocal := h.part_local o

/-- The heat operator for the part form on the restricted measure space. -/
def partHeat (h : D.IsDirichlet) (o : IsOpen U) (t : ℝ) :
    Lp ℝ 2 (subMeasure μ U) →L[ℝ] Lp ℝ 2 (subMeasure μ U) :=
  (h.part_dirichlet o).heatMap t

theorem partHeat_add (o : IsOpen U) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v : Lp ℝ 2 (subMeasure μ U)) :
    h.partHeat o (s+t) v = h.partHeat o s (h.partHeat o t v) :=
  (h.part_dirichlet o).heat_add hs ht v

theorem partHeat_zero (o : IsOpen U) (v : Lp ℝ 2 (subMeasure μ U)) : h.partHeat o 0 v = v :=
  (h.part_dirichlet o).heat_zero v

theorem partHeat_continuous (o : IsOpen U) (v : Lp ℝ 2 (subMeasure μ U)) :
    Continuous (fun t => h.partHeat o t v) := (h.part_dirichlet o).heat_continuous v

theorem partHeat_energy (o : IsOpen U) {t : ℝ} (ht : 0 < t) (v : D.partSpace U) :
    ∃ w : D.partSpace U, (D.part o.measurableSet).j w
      = h.partHeat o t ((D.part o.measurableSet).j v) ∧
      D.energy w.val w.val ≤ D.energy v.val v.val :=
  ⟨_,(h.part_dirichlet o).j_heatLift _ ht,(h.part_dirichlet o).energy_contract ht v⟩

end IsDirichlet
end
end LiYau.FormData
