/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EnergyMeasure

/-! # Normalization of the energy measure on the common core -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

/-- The form-domain lift of the square of a continuous core function. -/
def coreSquare (f : D.coreSpace) : F :=
  h.coreMul (h.core_bound f).choose_spec f

theorem coreSquare_ae (f : D.coreSpace) :
    ∀ᵐ x ∂μ, D.j (h.coreSquare f) x = (D.j (h.coreLift f) x)^2 := by
  simpa only [sq,coreSquare] using h.coreMul_ae (h.core_bound f).choose_spec f

/-- The energy measure representing the carré du champ of a core function. -/
def coreMeasure (f : D.coreSpace) : Measure X :=
  (h.exists_energy_measure (h.core_bound f).choose_spec (h.coreSquare_ae f)).choose

instance coreMeasure_regular (f : D.coreSpace) : (h.coreMeasure f).Regular :=
  (h.exists_energy_measure (h.core_bound f).choose_spec (h.coreSquare_ae f)).choose_spec.1

theorem coreMeasure_integral (f g : D.coreSpace) :
    (∫ x, g.val x ∂h.coreMeasure f) =
      D.energy (h.coreLift f) (h.coreMul (h.core_bound f).choose_spec g) -
        D.energy (h.coreSquare f) (h.coreLift g) / 2 :=
  (h.exists_energy_measure (h.core_bound f).choose_spec (h.coreSquare_ae f)).choose_spec.2 g

theorem coreMeasure_cutoff (f : D.coreSpace) {K : Set X} (hk : IsCompact K) :
    ∃ g : D.coreSpace, (∀ x, g.val x ∈ Icc (0:ℝ) 1) ∧ EqOn g.val 1 K ∧
      (∫ x, g.val x ∂h.coreMeasure f) = D.energy (h.coreLift f) (h.coreLift f) := by
  obtain ⟨V,o,i,_,k⟩ := exists_open_between_and_isCompact_closure
    f.val.hasCompactSupport.isCompact isOpen_univ (subset_univ _)
  obtain ⟨a,ψ,c,s,e,m,j,_⟩ := h.cutoff (hk.union k) isOpen_univ (subset_univ _)
  let g : D.coreSpace := ⟨⟨⟨ψ,c⟩,s⟩,a,e⟩
  have p : EqOn g.val 1 V := fun _ hx => j (.inr (subset_closure hx))
  refine ⟨g,m,fun _ hx => j (.inl hx),?_⟩
  have t : D.Test V (h.coreSquare f) := by
    refine ⟨_,f.val.hasCompactSupport.isCompact,i,?_⟩
    filter_upwards [h.coreSquare_ae f,h.coreLift_ae f] with x hx he hn
    rw [hx,he,image_eq_zero_of_notMem_tsupport hn,zero_pow (by decide : 2 ≠ 0)]
  have l := h.stronglyLocal V o _ t (h.coreLift g) 1 (by
    filter_upwards [h.coreLift_ae g] with x hx hi
    exact hx.trans (p hi))
  have b : h.coreMul (h.core_bound f).choose_spec g = h.coreLift f := by
    apply h.rep_unique _ (h.coreLift_ae f)
    filter_upwards [h.coreMul_ae (h.core_bound f).choose_spec g,h.coreLift_ae f,h.coreLift_ae g]
      with x hx he hg
    rw [hx,he,hg]
    by_cases hn : x ∈ tsupport f.val
    · rw [show g.val x = 1 from p (i hn),mul_one]
    rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]
  rw [h.coreMeasure_integral,b,h.symm (h.coreSquare f),l,zero_div,sub_zero]

theorem coreMeasure_le (f : D.coreSpace) :
    h.coreMeasure f univ ≤ ENNReal.ofReal (D.energy (h.coreLift f) (h.coreLift f)) := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hk => ?_
  obtain ⟨g,m,j,e⟩ := h.coreMeasure_cutoff f hk
  have t : (h.coreMeasure f).real K ≤ D.energy (h.coreLift f) (h.coreLift f) := by
    rw [← integral_indicator_one hk.measurableSet,← e]
    refine integral_mono_of_nonneg ?_ (g.val.continuous.integrable_of_hasCompactSupport
      g.val.hasCompactSupport) ?_
    · exact Eventually.of_forall fun x => Set.indicator_nonneg (s := K) (f := (1 : X
      → ℝ)) (fun _ _ => zero_le_one) x
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ K
      · exact le_of_eq ((indicator_of_mem hx _).trans (j hx).symm)
      rw [indicator_of_notMem hx]
      exact (m x).1
  simpa only [Measure.real, ENNReal.ofReal_toReal hk.measure_lt_top.ne] using
    ENNReal.ofReal_le_ofReal t

instance coreMeasure_finite (f : D.coreSpace) : IsFiniteMeasure (h.coreMeasure f) :=
  ⟨(h.coreMeasure_le f).trans_lt ENNReal.ofReal_lt_top⟩

theorem coreMeasure_mass (f : D.coreSpace) :
    (h.coreMeasure f).real univ = D.energy (h.coreLift f) (h.coreLift f) := by
  refine le_antisymm ?_ ?_
  · simpa only [Measure.real,ENNReal.toReal_ofReal (h.nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.coreMeasure_le f)
  obtain ⟨g,m,_,e⟩ := h.coreMeasure_cutoff f isCompact_empty
  rw [← e]
  simpa using integral_mono (μ := h.coreMeasure f)
    (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
    (integrable_const (1:ℝ)) (fun x => (m x).2)

end
end LiYau.FormData.IsDirichlet
