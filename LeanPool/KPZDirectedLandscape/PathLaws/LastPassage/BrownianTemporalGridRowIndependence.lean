/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceIndependence

/-! # Brownian temporal grid row independence -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

variable (b n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
variable (hb : 0 < b) (hn : 1 ≤ n)
variable (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
variable (hgap : ∀ i : Fin (N + 2), ∀ j : Fin (M + 2),
  1 / b ≤ (s₀ + (j.val : ℝ) / n) - (t₀ + (i.val : ℝ) / n))
variable (hupper : ∀ i : Fin (N + 2), ∀ j : Fin (M + 2),
  (s₀ + (j.val : ℝ) / n) - (t₀ + (i.val : ℝ) / n) ≤ 2 * b)
variable (hℓ : ∀ i : Fin (N + 2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
  -n * (t₀ + (i.val : ℝ) / n))
variable (hk : ∀ j : Fin (M + 2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
  -n * (s₀ + (j.val : ℝ) / n))

include hb hn hgap hℓ hk in
private theorem corner_row_mem (i : Fin (N + 2)) (j : Fin (M + 2))
    (r : Fin (((ℓ₀ - (i.val : ℤ)) - (k₀ - (j.val : ℤ))).toNat + 1)) :
    ℓ₀ - (i.val : ℤ) - (r.val : ℤ) ∈ Finset.Icc (k₀ - (M + 1 : ℤ)) ℓ₀ := by
  -- The positive physical gap orders the actual corner labels.
  have htime : 0 ≤ (s₀ + (j.val : ℝ) / n) - (t₀ + (i.val : ℝ) / n) :=
    le_trans (le_of_lt (one_div_pos.mpr hb)) (hgap i j)
  have hn0 : 0 ≤ n := by linarith
  have horder : k₀ - (j.val : ℤ) ≤ ℓ₀ - (i.val : ℤ) := by
    have hh := mul_nonneg hn0 htime
    have hl := hℓ i
    have hr := hk j
    exact_mod_cast (show ((k₀ - (j.val : ℤ) : ℤ) : ℝ) ≤
      ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) by nlinarith)
  -- A descending index cannot leave the ordered corner interval.
  have hr := r.isLt
  have he : (((ℓ₀ - (i.val : ℤ)) - (k₀ - (j.val : ℤ))).toNat : ℤ) =
      (ℓ₀ - (i.val : ℤ)) - (k₀ - (j.val : ℤ)) := Int.toNat_of_nonneg (sub_nonneg.mpr horder)
  simp only [Finset.mem_Icc]
  have hi := i.isLt
  have hj := j.isLt
  omega


/-- The finite row block used by every supported vertex of the physical grid. -/
abbrev brownianTemporalGridRows : Finset ℤ := Finset.Icc (k₀ - (M + 1 : ℤ)) ℓ₀

/-- Extend a finite row vector by the zero path outside its block. -/
noncomputable def brownianTemporalGridExtend
    (v : brownianTemporalGridRows ℓ₀ k₀ M → C(ℝ, ℝ)) (r : ℤ) : C(ℝ, ℝ) :=
  if h : r ∈ brownianTemporalGridRows ℓ₀ k₀ M then v ⟨r, h⟩ else 0

/-- The continuous field constructed from a finite row vector, using
`brownianTemporalGridContinuousMap` on its zero extension. -/
noncomputable def brownianTemporalGridRowMap
    (v : brownianTemporalGridRows ℓ₀ k₀ M → C(ℝ, ℝ)) :=
  brownianTemporalGridContinuousMap (fun (r : ℤ) (_ : Unit) => brownianTemporalGridExtend ℓ₀ k₀ M v
    r)
    b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ()

/-- The finite-row field map is measurable by `measurable_lastPassage_profiles` and
`measurable_temporalGridPhysicalContinuousMap`. -/
theorem measurable_brownianTemporalGridRowMap :
    Measurable (brownianTemporalGridRowMap b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk) := by
  -- Measurable finite row coordinates feed each supported last-passage readout.
  unfold brownianTemporalGridRowMap brownianTemporalGridContinuousMap
  apply measurable_temporalGridPhysicalContinuousMap
  intro z i j hi hj
  let a : Fin (N+2) := ⟨i, by omega⟩
  let c : Fin (M + 2) := ⟨j, by omega⟩
  have hrows : Measurable (fun v : brownianTemporalGridRows ℓ₀ k₀ M → C(ℝ, ℝ) =>
      fun r : Fin (((ℓ₀ - (i : ℤ)) - (k₀ - (j : ℤ))).toNat + 1) =>
        brownianTemporalGridExtend ℓ₀ k₀ M v (ℓ₀ - (i : ℤ) - r.val)) := by
    apply Measurable.of_eval
    intro r
    have hr := corner_row_mem b n t₀ s₀ ℓ₀ k₀ N M hb hn hgap hℓ hk a c r
    change ℓ₀ - (i : ℤ) - (r.val : ℤ) ∈ brownianTemporalGridRows ℓ₀ k₀ M at hr
    simpa only [brownianTemporalGridExtend, dite_eq_left hr] using
      (measurable_pi_apply (X := fun _ : brownianTemporalGridRows ℓ₀ k₀ M => C(ℝ, ℝ)) (⟨ℓ₀ - (i : ℤ)
        - r.val, hr⟩ : brownianTemporalGridRows ℓ₀ k₀ M))
  have hlast := (measurable_lastPassage_profiles
    ⟨(t₀ + (i : ℝ) / n + 2 * (z.1 : ℝ) * n ^ (-(1 : ℝ)/3),
       s₀ + (j : ℝ) / n + 2 * (z.2 : ℝ) * n ^ (-(1 : ℝ)/3)),
      grid_physical_endpoints_ordered b n z.1 z.2 _ _ hb hn (hgap a c) (hupper a c)
        (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale⟩).comp hrows
  -- Centering and deterministic scaling preserve measurability.
  have hm := (measurable_const (a := n ^ ((1 : ℝ)/6))).mul
    (hlast.sub (measurable_const (a := Real.sqrt n *
      ((s₀ + (j : ℝ) / n - (t₀ + (i : ℝ) / n)) +
       ((s₀ + (j : ℝ) / n + 2 * (z.2 : ℝ) * n ^ (-(1 : ℝ)/3)) -
        (t₀ + (i : ℝ) / n + 2 * (z.1 : ℝ) * n ^ (-(1 : ℝ)/3)))))))
  convert hm using 1
  funext v
  simp only [brownianGridVertex, dite_eq_left hi, dite_eq_left hj,
    brownianPublicGridReadout, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]


/-- The original field factors pointwise through its finite row restriction, by
`brownianGridVertex` and `brownianTemporalGridContinuousMap`. -/
theorem brownianTemporalGridRowMap_restrict {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ)) (ω : Ω) :
    brownianTemporalGridRowMap b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk
      (fun r => B r ω) =
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω := by
  -- Supported vertices have identical descending vectors, and both guards vanish elsewhere.
  have hv : brownianGridVertex
      (fun (r : ℤ) (_ : Unit) => brownianTemporalGridExtend ℓ₀ k₀ M (fun r => B r ω) r)
      b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk () =
      brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω := by
    funext i j z
    by_cases hi : i ≤ N + 1
    · by_cases hj : j ≤ M + 1
      · simp only [brownianGridVertex, dite_eq_left hi, dite_eq_left hj,
          brownianPublicGridReadout]
        congr 2
        congr 1
        funext r
        have hr := corner_row_mem b n t₀ s₀ ℓ₀ k₀ N M hb hn hgap hℓ hk
          ⟨i, by omega⟩ ⟨j, by omega⟩ r
        change ℓ₀ - (i : ℤ) - (r.val : ℤ) ∈ brownianTemporalGridRows ℓ₀ k₀ M at hr
        simp only [brownianTemporalGridExtend, dite_eq_left hr]
      · simp only [brownianGridVertex, dite_eq_left hi, dite_eq_right hj]
    · simp only [brownianGridVertex, dite_eq_right hi]
  -- The continuous maps use the same gluing function, including at cell boundaries.
  unfold brownianTemporalGridRowMap brownianTemporalGridContinuousMap
  ext p
  change temporalGridPhysicalField N M t₀ s₀ (1 / n) _ _ p =
    temporalGridPhysicalField N M t₀ s₀ (1 / n) _ _ p
  rw [hv]


variable (b' n' t₀' s₀' : ℝ) (ℓ₀' k₀' : ℤ) (N' M' : ℕ)
variable (hb' : 0 < b') (hn' : 1 ≤ n')
variable (hscale' : 2 * n' ^ (-(1 : ℝ) / 3) * (2 * b' + 1) ≤ 1 / (2 * b'))
variable (hgap' : ∀ i : Fin (N' + 2), ∀ j : Fin (M' + 2),
  1 / b' ≤ (s₀' + (j.val : ℝ) / n') - (t₀' + (i.val : ℝ) / n'))
variable (hupper' : ∀ i : Fin (N' + 2), ∀ j : Fin (M' + 2),
  (s₀' + (j.val : ℝ) / n') - (t₀' + (i.val : ℝ) / n') ≤ 2 * b')
variable (hℓ' : ∀ i : Fin (N' + 2), ((ℓ₀' - (i.val : ℤ) : ℤ) : ℝ) =
  -n' * (t₀' + (i.val : ℝ) / n'))
variable (hk' : ∀ j : Fin (M' + 2), ((k₀' - (j.val : ℤ) : ℤ) : ℝ) =
  -n' * (s₀' + (j.val : ℝ) / n'))

/-- Disjoint full vertex row blocks give independent continuous physical fields,
by `iIndepFun.indepFun_finset₀` and `brownianTemporalGridRowMap_restrict`. -/
theorem brownianTemporalGrid_independence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ r, AEMeasurable (B r) μ) (hind : iIndepFun B μ)
    (hdis : Disjoint (brownianTemporalGridRows ℓ₀ k₀ M)
      (brownianTemporalGridRows ℓ₀' k₀' M')) :
    AEMeasurable (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
      hℓ hk) μ ∧
    AEMeasurable (brownianTemporalGridContinuousMap B b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale'
      hgap' hupper' hℓ' hk') μ ∧
    IndepFun (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ
      hk)
      (brownianTemporalGridContinuousMap B b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap' hupper'
        hℓ' hk') μ := by
  -- Restrict the original rows to the two finite blocks.
  have hS : AEMeasurable (fun ω (r : brownianTemporalGridRows ℓ₀ k₀ M) => B r ω) μ :=
    AEMeasurable.of_eval fun r => hB r
  have hT : AEMeasurable (fun ω (r : brownianTemporalGridRows ℓ₀' k₀' M') => B r ω) μ :=
    AEMeasurable.of_eval fun r => hB r
  have hF := measurable_brownianTemporalGridRowMap b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ
    hk
  have hG := measurable_brownianTemporalGridRowMap b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap'
    hupper' hℓ' hk'
  have heq : (fun ω => brownianTemporalGridRowMap b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk
    (fun r => B r ω)) =
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk :=
    funext (brownianTemporalGridRowMap_restrict b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk
      B)
  have heq' : (fun ω => brownianTemporalGridRowMap b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap'
    hupper' hℓ' hk' (fun r => B r ω)) =
      brownianTemporalGridContinuousMap B b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap' hupper'
        hℓ' hk' :=
    funext (brownianTemporalGridRowMap_restrict b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap'
      hupper' hℓ' hk' B)
  -- Independent restrictions stay independent under the measurable field maps.
  rw [← heq, ← heq']
  exact ⟨hF.comp_aemeasurable hS, hG.comp_aemeasurable hT,
    (iIndepFun.indepFun_finset₀ _ _ hdis hind hB).comp hF hG⟩

/-- The joint physical-field law is the product of the marginal laws, by
`brownianTemporalGrid_independence` and `IndepFun.map_prod_eq_prod_map_map`. -/
theorem brownianTemporalGrid_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ r, AEMeasurable (B r) μ) (hind : iIndepFun B μ)
    (hdis : Disjoint (brownianTemporalGridRows ℓ₀ k₀ M)
      (brownianTemporalGridRows ℓ₀' k₀' M')) :
    μ.map (fun ω => (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
      hupper hℓ hk ω,
      brownianTemporalGridContinuousMap B b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap' hupper'
        hℓ' hk' ω)) =
    (μ.map (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ
      hk)).prod
      (μ.map (brownianTemporalGridContinuousMap B b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap'
        hupper' hℓ' hk')) := by
  -- Apply the product-law characterization to the original a.e. measurable fields.
  obtain ⟨hF, hG, hFG⟩ := brownianTemporalGrid_independence b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
    hupper hℓ hk
    b' n' t₀' s₀' ℓ₀' k₀' N' M' hb' hn' hscale' hgap' hupper' hℓ' hk' μ B hB hind hdis
  exact hFG.map_prod_eq_prod_map_map hF hG

end PathLaws.DL
