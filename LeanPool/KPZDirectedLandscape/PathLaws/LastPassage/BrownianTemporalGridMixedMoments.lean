/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridSpatialMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridMomentInterpolation

/-! # Brownian temporal grid mixed moments -/

@[expose] public section

namespace PathLaws.DL

/-- The normalized cell cover also covers each closed physical mesh interval,
by `temporalGrid_cell_cover`. -/
theorem temporalGrid_physical_cell_cover (N : ℕ) (base δ : ℝ) (hδ : 0 < δ)
    (t : TemporalGridPhysicalInterval N base δ) :
    ∃ i : Fin (N + 1), base + δ * (i.val : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ base + δ * ((i.val : ℝ) + 1) := by
  -- Normalize the physical interval and use the closed normalized cell cover.
  let u := temporalGridNormalize N base δ hδ t
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_cell_cover N u u.property.1 u.property.2
  refine ⟨i, ?_, ?_⟩
  · change (i.val : ℝ) ≤ ((t : ℝ) - base) / δ at hi0
    rw [le_div_iff₀ hδ] at hi0
    nlinarith only [hi0]
  · change ((t : ℝ) - base) / δ ≤ (i.val : ℝ) + 1 at hi1
    rw [div_le_iff₀ hδ] at hi1
    nlinarith only [hi1]

/-- The physical fraction in a closed mesh cell lies in the unit interval,
using the cell inequalities from `temporalGrid_physical_cell_cover`. -/
theorem temporalGrid_physical_cell_fraction (base δ t : ℝ) (i : ℕ) (hδ : 0 < δ)
    (hlo : base + δ * i ≤ t) (hhi : t ≤ base + δ * ((i : ℝ) + 1)) :
    0 ≤ (t - (base + δ * i)) / δ ∧ (t - (base + δ * i)) / δ ≤ 1 := by
  -- Positive division preserves the two closed endpoint inequalities.
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) hδ.le
  · apply (div_le_iff₀ hδ).2
    nlinarith only [hhi]


open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Local spatial increments of the actual continuous field have the bound of
`brownian_temporal_grid_bilinear_spatial_memLp`. -/
theorem brownian_temporal_grid_field_spatial_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+2), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+2), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (z z' : BrownianGridBox b)
      (t : TemporalGridPhysicalInterval N t₀ (1/n))
      (s : TemporalGridPhysicalInterval M s₀ (1/n))
      (_hdx : |(z.1 : ℝ) - z'.1| ≤ 1) (_hdy : |(z.2 : ℝ) - z'.2| ≤ 1),
      let X := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
        hupper hℓ hk ω ((z,t),s) -
        brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
          ((z',t),s)
      MemLp X (ENNReal.ofReal p) μ ∧ eLpNorm X (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * (Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|)) := by
  obtain ⟨C, hC, hspatial⟩ := brownian_temporal_grid_bilinear_spatial_memLp b hb p hp
  refine ⟨C, hC, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind z z' t s hdx hdy
  have hδ : 0 < 1/n := by positivity
  -- The closed cover selects a cell even at the terminal vertex.
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_physical_cell_cover N t₀ (1/n) hδ t
  obtain ⟨j, hj0, hj1⟩ := temporalGrid_physical_cell_cover M s₀ (1/n) hδ s
  have hi : i.val ≤ N := by omega
  have hj : j.val ≤ M := by omega
  have hu := temporalGrid_physical_cell_fraction t₀ (1/n) t i hδ hi0 hi1
  have hv := temporalGrid_physical_cell_fraction s₀ (1/n) s j hδ hj0 hj1
  -- Apply the accepted estimate on the rectangle with N+2 by M+2 vertices.
  have h := hspatial n z.1 z'.1 z.2 z'.2 t₀ s₀ ℓ₀ k₀ (N+1) (M+1) hn
    (abs_le.mpr z.1.property) (abs_le.mpr z'.1.property)
    (abs_le.mpr z.2.property) (abs_le.mpr z'.2.property) hdx hdy hscale
    ht hs hgap hupper hℓ hk μ B hB hind i j (by omega) (by omega)
    (((t : ℝ) - (t₀ + (1/n)*i.val))/(1/n))
    (((s : ℝ) - (s₀ + (1/n)*j.val))/(1/n)) hu.1 hu.2 hv.1 hv.2
  -- Both field values use those same four guarded readouts and one sample.
  have heq (w : BrownianGridBox b) (ω : Ω) :=
    brownianTemporalGridContinuousMap_eq_readouts B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ
      hk ω w t s i j hi hj hi0 hi1 hj0 hj1
  simp_rw [heq]
  exact h


/-- Temporal increments of the actual continuous field satisfy the bound of
`brownian_temporal_grid_bilinear_lp` in physical time. -/
theorem brownian_temporal_grid_field_temporal_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+2), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+2), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (z : BrownianGridBox b)
      (t t' : TemporalGridPhysicalInterval N t₀ (1/n))
      (s s' : TemporalGridPhysicalInterval M s₀ (1/n)),
      let X := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
        hupper hℓ hk ω ((z,t),s) -
        brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
          ((z,t'),s')
      MemLp X (ENNReal.ofReal p) μ ∧ eLpNorm X (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (3*C*|(t : ℝ)-t'| ^ ((1 : ℝ)/6) + 3*C*|(s : ℝ)-s'| ^ ((1 : ℝ)/6)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨C, hC, htemporal⟩ := brownian_temporal_grid_bilinear_lp b hb p hp
  refine ⟨C, hC, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind z t t' s s'
  have hδ : 0 < 1/n := by positivity
  -- Choose closed cells independently for both endpoints.
  obtain ⟨i, hi0, hi1⟩ := temporalGrid_physical_cell_cover N t₀ (1/n) hδ t
  obtain ⟨j, hj0, hj1⟩ := temporalGrid_physical_cell_cover N t₀ (1/n) hδ t'
  obtain ⟨k, hk0, hk1⟩ := temporalGrid_physical_cell_cover M s₀ (1/n) hδ s
  obtain ⟨l, hl0, hl1⟩ := temporalGrid_physical_cell_cover M s₀ (1/n) hδ s'
  have hi : i.val ≤ N := by omega
  have hj : j.val ≤ N := by omega
  have hk' : k.val ≤ M := by omega
  have hl : l.val ≤ M := by omega
  let u := ((t : ℝ) - (t₀ + (1/n)*i.val))/(1/n)
  let u' := ((t' : ℝ) - (t₀ + (1/n)*j.val))/(1/n)
  let v := ((s : ℝ) - (s₀ + (1/n)*k.val))/(1/n)
  let v' := ((s' : ℝ) - (s₀ + (1/n)*l.val))/(1/n)
  have hu := temporalGrid_physical_cell_fraction t₀ (1/n) t i hδ hi0 hi1
  have hu' := temporalGrid_physical_cell_fraction t₀ (1/n) t' j hδ hj0 hj1
  have hv := temporalGrid_physical_cell_fraction s₀ (1/n) s k hδ hk0 hk1
  have hv' := temporalGrid_physical_cell_fraction s₀ (1/n) s' l hδ hl0 hl1
  -- The rectangle estimate supplies an Lp representative for the same sample.
  obtain ⟨W, hW, hnorm⟩ := htemporal n z.1 z.2 t₀ s₀ ℓ₀ k₀ (N+1) (M+1) hn
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale ht hs hgap hupper hℓ hk
    μ B hB hind i j k l (by omega) (by omega) (by omega) (by omega)
    u v u' v' hu.1 hu.2 hv.1 hv.2 hu'.1 hu'.2 hv'.1 hv'.2
  have hrepr : W =ᵐ[μ] (fun ω =>
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
        ((z,t),s) -
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
        ((z,t'),s')) := by
    filter_upwards [hW] with ω hω
    rw [brownianTemporalGridContinuousMap_eq_readouts B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
      hℓ hk ω z t s i k hi hk' hi0 hi1 hk0 hk1,
      brownianTemporalGridContinuousMap_eq_readouts B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
        hℓ hk ω z t' s' j l hj hl hj0 hj1 hl0 hl1]
    exact hω
  -- Normalize the cell offsets back to physical time differences.
  have hn0 : n ≠ 0 := by linarith
  have htime : (1/n) * |((j.val : ℝ)+u')-((i.val : ℝ)+u)| = |(t : ℝ)-t'| := by
    calc
      _ = |(1/n) * (((j.val : ℝ)+u')-((i.val : ℝ)+u))| := by rw [abs_mul, abs_of_pos hδ]
      _ = |(t' : ℝ) - t| := by
        congr 1
        dsimp [u, u']
        field_simp [hn0]
        ring
      _ = _ := abs_sub_comm _ _
  have htime' : (1/n) * |((l.val : ℝ)+v')-((k.val : ℝ)+v)| = |(s : ℝ)-s'| := by
    calc
      _ = |(1/n) * (((l.val : ℝ)+v')-((k.val : ℝ)+v))| := by rw [abs_mul, abs_of_pos hδ]
      _ = |(s' : ℝ) - s| := by
        congr 1
        dsimp [v, v']
        field_simp [hn0]
        ring
      _ = _ := abs_sub_comm _ _
  rw [htime, htime'] at hnorm
  refine ⟨(Lp.memLp W).ae_eq hrepr, ?_⟩
  rw [← eLpNorm_congr_ae hrepr, ← Lp.eNorm_def]
  rw [← ofReal_norm W]
  exact ENNReal.ofReal_le_ofReal hnorm


/-- Local mixed increments of the actual field combine
`brownian_temporal_grid_field_spatial_memLp` and
`brownian_temporal_grid_field_temporal_memLp` at the same sample. -/
theorem brownian_temporal_grid_field_mixed_local_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ Cs Ct : ℝ, 0 ≤ Cs ∧ 0 ≤ Ct ∧
    ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+2), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+2), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (z z' : BrownianGridBox b)
      (t t' : TemporalGridPhysicalInterval N t₀ (1/n))
      (s s' : TemporalGridPhysicalInterval M s₀ (1/n))
      (_hdx : |(z.1 : ℝ)-z'.1| ≤ 1) (_hdy : |(z.2 : ℝ)-z'.2| ≤ 1),
      let X := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
        hupper hℓ hk ω ((z,t),s) -
        brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
          ((z',t'),s')
      MemLp X (ENNReal.ofReal p) μ ∧ eLpNorm X (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Cs * (Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|)) +
        ENNReal.ofReal (3*Ct*|(t : ℝ)-t'| ^ ((1 : ℝ)/6) + 3*Ct*|(s : ℝ)-s'| ^ ((1 : ℝ)/6)) := by
  obtain ⟨Cs, hCs, hspatial⟩ := brownian_temporal_grid_field_spatial_memLp b hb p hp
  obtain ⟨Ct, hCt, htemporal⟩ := brownian_temporal_grid_field_temporal_memLp b hb p hp
  refine ⟨Cs, Ct, hCs, hCt, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind z z' t t' s s' hdx hdy
  -- Change time first at z, then space at the final time, using the same sample.
  have hT := htemporal n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ B hB hind z t t' s s'
  have hS := hspatial n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ B hB hind z z' t' s' hdx
    hdy
  let T := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
    hℓ hk ω ((z,t),s) -
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
      ((z,t'),s')
  let S := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
    hℓ hk ω ((z,t'),s') -
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
      ((z',t'),s')
  have heq : (fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
    hupper hℓ hk ω ((z,t),s) -
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
        ((z',t'),s')) = T + S := by
    funext ω
    dsimp [T, S, Pi.add_apply]
    ring
  dsimp only
  rw [heq]
  refine ⟨hT.1.add hS.1, ?_⟩
  calc
    eLpNorm (T + S) (ENNReal.ofReal p) μ ≤ eLpNorm T (ENNReal.ofReal p) μ + eLpNorm S
      (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp)
    _ ≤ _ := (add_le_add hT.2 hS.2).trans_eq (add_comm _ _)


/-- A finite chain of increments has the sum of their moment bounds, by
`memLp_finsetSum` and `eLpNorm_sum_le`. -/
theorem memLp_sub_telescope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (F : ℕ → Ω → ℝ) (J : ℕ) (K : ℝ≥0∞)
    (h : ∀ i < J, MemLp (F i - F (i + 1)) q μ ∧ eLpNorm (F i - F (i + 1)) q μ ≤ K) :
    MemLp (F 0 - F J) q μ ∧ eLpNorm (F 0 - F J) q μ ≤ (J : ℝ≥0∞) * K := by
  -- The increments telescope pointwise along the chain.
  have heq : F 0 - F J = ∑ i ∈ Finset.range J, (F i - F (i+1)) := by
    ext ω
    simp only [Pi.sub_apply, Finset.sum_apply]
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ← ih (fun i hi => h i (by omega))]
      ring
  rw [heq]
  -- Apply the finite-sum triangle inequality and the uniform increment bound.
  refine ⟨memLp_finsetSum' _ (fun i hi => (h i (Finset.mem_range.mp hi)).1), ?_⟩
  calc
    eLpNorm (∑ i ∈ Finset.range J, (F i - F (i+1))) q μ ≤
        ∑ i ∈ Finset.range J, eLpNorm (F i - F (i+1)) q μ := eLpNorm_sum_le hq
    _ ≤ ∑ _i ∈ Finset.range J, K := Finset.sum_le_sum (fun i hi => (h i (Finset.mem_range.mp hi)).2)
    _ = (J : ℝ≥0∞) * K := by simp


/-- A segment in the compact spatial box has a fixed finite subdivision whose
coordinate increments are the total coordinate increments divided by the number
of steps. This is the convex-box construction used with `memLp_sub_telescope`. -/
theorem brownianGridBox_subdivision (b : ℝ) (z z' : BrownianGridBox b)
    (J : ℕ) (hJ : 0 < J) :
    ∃ w : ℕ → BrownianGridBox b, w 0 = z ∧ w J = z' ∧
      ∀ i < J, |((w i).1 : ℝ) - (w (i+1)).1| = |(z.1 : ℝ) - z'.1| / J ∧
        |((w i).2 : ℝ) - (w (i+1)).2| = |(z.2 : ℝ) - z'.2| / J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  -- Clip the interpolation index at J so every parameter stays in the unit interval.
  let θ (i : ℕ) : ℝ := ((min i J : ℕ) : ℝ) / J
  have hθ (i : ℕ) : 0 ≤ θ i ∧ θ i ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hJr.le
    · apply (div_le_one hJr).2
      exact_mod_cast min_le_right i J
  let w (i : ℕ) : BrownianGridBox b :=
    -- Convexity of each coordinate interval keeps every interpolated point in the box.
    (⟨(1-θ i)*(z.1 : ℝ) + θ i * z'.1, by
      have h := hθ i
      have hz := z.1.property
      have hz' := z'.1.property
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hz.1),
        mul_nonneg h.1 (sub_nonneg.mpr hz'.1),
        mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hz.2),
        mul_nonneg h.1 (sub_nonneg.mpr hz'.2)]⟩,
     ⟨(1-θ i)*(z.2 : ℝ) + θ i * z'.2, by
      have h := hθ i
      have hz := z.2.property
      have hz' := z'.2.property
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hz.1),
        mul_nonneg h.1 (sub_nonneg.mpr hz'.1),
        mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hz.2),
        mul_nonneg h.1 (sub_nonneg.mpr hz'.2)]⟩)
  refine ⟨w, ?_, ?_, ?_⟩
  -- At parameters zero and one, interpolation recovers the two endpoints.
  · ext <;> simp [w, θ]
  · have hJ0 : (J : ℝ) ≠ 0 := ne_of_gt hJr
    ext <;> simp [w, θ, hJ0]
  · intro i hi
    -- Consecutive clipped parameters differ by 1/J; expand each coordinate increment.
    have hi' : i+1 ≤ J := by omega
    have hθdiff : θ (i+1) - θ i = 1 / J := by
      dsimp [θ]
      rw [min_eq_left (le_of_lt hi), min_eq_left hi']
      push_cast
      ring
    have hstep (x y : ℝ) :
        |((1-θ i)*x + θ i*y) - ((1-θ (i+1))*x + θ (i+1)*y)| = |x-y| / J := by
      have heq : ((1-θ i)*x + θ i*y) - ((1-θ (i+1))*x + θ (i+1)*y) =
          (1/J) * (x-y) := by
        calc
          _ = (θ (i+1) - θ i) * (x-y) := by ring
          _ = _ := by rw [hθdiff]
      rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hJr)]
      ring
    exact ⟨hstep z.1 z'.1, hstep z.2 z'.2⟩


/-- Unrestricted spatial increments of the field follow from the local bound
`brownian_temporal_grid_field_spatial_memLp` by fixed subdivision. -/
theorem brownian_temporal_grid_field_spatial_global_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, 0 < J ∧
    ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+2), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+2), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (z z' : BrownianGridBox b)
      (t : TemporalGridPhysicalInterval N t₀ (1/n))
      (s : TemporalGridPhysicalInterval M s₀ (1/n)),
      let X := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
        hupper hℓ hk ω ((z,t),s) -
        brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
          ((z',t),s)
      MemLp X (ENNReal.ofReal p) μ ∧ eLpNorm X (ENNReal.ofReal p) μ ≤
        (J : ℝ≥0∞) * ENNReal.ofReal (C * (Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|))
          := by
  obtain ⟨C, hC, hlocal⟩ := brownian_temporal_grid_field_spatial_memLp b hb p hp
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 (2*b))
  have hJr : (1 : ℝ) ≤ J := le_trans (le_max_left _ _) hJ.le
  have hJb : 2*b ≤ (J : ℝ) := le_trans (le_max_right _ _) hJ.le
  have hJpos : 0 < J := by exact_mod_cast (lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hJr)
  refine ⟨C, hC, J, hJpos, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind z z' t s
  -- Divide the spatial segment into J steps, uniformly over mesh and sample.
  obtain ⟨w, hw0, hwJ, hw⟩ := brownianGridBox_subdivision b z z' J hJpos
  have hx : |(z.1 : ℝ) - z'.1| ≤ 2*b := by
    apply abs_le.mpr
    obtain ⟨hz0, hz1⟩ := z.1.property
    obtain ⟨hz0', hz1'⟩ := z'.1.property
    constructor <;> linarith
  have hy : |(z.2 : ℝ) - z'.2| ≤ 2*b := by
    apply abs_le.mpr
    obtain ⟨hz0, hz1⟩ := z.2.property
    obtain ⟨hz0', hz1'⟩ := z'.2.property
    constructor <;> linarith
  let F : ℕ → Ω → ℝ := fun i ω =>
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω ((w
      i,t),s)
  have hstep (i : ℕ) (hi : i < J) : MemLp (F i - F (i+1)) (ENNReal.ofReal p) μ ∧
      eLpNorm (F i - F (i+1)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C * (Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|)) := by
    have hdx : |((w i).1 : ℝ) - (w (i+1)).1| ≤ 1 := by
      rw [(hw i hi).1]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one hJr)).2 (le_trans hx hJb)
    have hdy : |((w i).2 : ℝ) - (w (i+1)).2| ≤ 1 := by
      rw [(hw i hi).2]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one hJr)).2 (le_trans hy hJb)
    have h := hlocal n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ B hB hind (w i) (w (i+1))
      t s hdx hdy
    refine ⟨h.1, h.2.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add <;> apply Real.sqrt_le_sqrt
    · rw [(hw i hi).1]
      exact div_le_self (abs_nonneg _) hJr
    · rw [(hw i hi).2]
      exact div_le_self (abs_nonneg _) hJr
  -- Telescope the J local increments in the original sample space.
  have h := memLp_sub_telescope μ (ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp) F
    J _ hstep
  have heq : F 0 - F J = (fun ω =>
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
        ((z,t),s) -
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
        ((z',t),s)) := by
    funext ω
    simp only [F, hw0, hwJ, Pi.sub_apply]
  rw [heq] at h
  exact h

/-- Global mixed increments combine `brownian_temporal_grid_field_spatial_global_memLp`
and `brownian_temporal_grid_field_temporal_memLp` at the same sample. -/
theorem brownian_temporal_grid_field_mixed_global_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ Cs Ct : ℝ, 0 ≤ Cs ∧ 0 ≤ Ct ∧ ∃ J : ℕ, 0 < J ∧
    ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+2), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+2), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n * (t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n * (s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (z z' : BrownianGridBox b)
      (t t' : TemporalGridPhysicalInterval N t₀ (1/n))
      (s s' : TemporalGridPhysicalInterval M s₀ (1/n)),
      let X := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
        hupper hℓ hk ω ((z,t),s) -
        brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
          ((z',t'),s')
      MemLp X (ENNReal.ofReal p) μ ∧ eLpNorm X (ENNReal.ofReal p) μ ≤
        (J : ℝ≥0∞) * ENNReal.ofReal (Cs * (Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|))
          +
        ENNReal.ofReal (3*Ct*|(t : ℝ)-t'| ^ ((1 : ℝ)/6) + 3*Ct*|(s : ℝ)-s'| ^ ((1 : ℝ)/6)) := by
  obtain ⟨Cs, hCs, J, hJ, hspatial⟩ := brownian_temporal_grid_field_spatial_global_memLp b hb p hp
  obtain ⟨Ct, hCt, htemporal⟩ := brownian_temporal_grid_field_temporal_memLp b hb p hp
  refine ⟨Cs, Ct, hCs, hCt, J, hJ, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind z z' t t' s s'
  -- Change time first at z, then space at the final time, using the same sample.
  have hT := htemporal n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ B hB hind z t t' s s'
  have hS := hspatial n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ B hB hind z z' t' s'
  let T := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
    hℓ hk ω ((z,t),s) -
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
      ((z,t'),s')
  let S := fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
    hℓ hk ω ((z,t'),s') -
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
      ((z',t'),s')
  have heq : (fun ω => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
    hupper hℓ hk ω ((z,t),s) -
      brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
        ((z',t'),s')) = T + S := by
    funext ω
    dsimp [T, S, Pi.add_apply]
    ring
  dsimp only
  rw [heq]
  refine ⟨hT.1.add hS.1, ?_⟩
  calc
    eLpNorm (T + S) (ENNReal.ofReal p) μ ≤ eLpNorm T (ENNReal.ofReal p) μ + eLpNorm S
      (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp)
    _ ≤ _ := (add_le_add hT.2 hS.2).trans_eq (add_comm _ _)



/-- A finite `eLpNorm` bound implies the corresponding real power-moment
bound, using `memLp_absolute_moment` from `BrownianPublicGridMoments`. -/
theorem lintegral_abs_rpow_le_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (p K : ℝ) (hp : 0 < p) (hK : 0 ≤ K)
    (hX : MemLp X (ENNReal.ofReal p) μ)
    (hbound : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤ ENNReal.ofReal (K ^ p) := by
  -- The accepted absolute-moment identity gives the integral as the pth power of the norm.
  have hmoment := (memLp_absolute_moment μ X p hp hX).2
  -- Raise the norm inequality to p, then rewrite the real constant's power.
  have h := ENNReal.rpow_le_rpow hbound hp.le
  rw [← hmoment, ENNReal.ofReal_rpow_of_nonneg hK hp.le] at h
  exact h


/-- A bounded square-root displacement is controlled by the one-sixth power
of a dominating distance, by `Real.rpow_le_rpow_of_exponent_ge'`. -/
theorem sqrt_le_bounded_sixth_rpow (x d R : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d)
    (hxR : x ≤ R) :
    Real.sqrt x ≤ (1 + Real.sqrt R) * d ^ ((1 : ℝ)/6) := by
  have hd : 0 ≤ d := hx.trans hxd
  have hr : 0 ≤ d ^ ((1 : ℝ)/6) := Real.rpow_nonneg hd _
  by_cases hd1 : d ≤ 1
  · -- Below unit distance, the square root is bounded by the sixth power.
    have hroot : Real.sqrt x ≤ d ^ ((1 : ℝ)/6) := by
      calc
        Real.sqrt x ≤ Real.sqrt d := Real.sqrt_le_sqrt hxd
        _ = d ^ ((1 : ℝ)/2) := Real.sqrt_eq_rpow d
        _ ≤ d ^ ((1 : ℝ)/6) := Real.rpow_le_rpow_of_exponent_ge' hd hd1 (by norm_num) (by norm_num)
    nlinarith [Real.sqrt_nonneg R]
  · -- Above unit distance, the compact spatial diameter bounds the root.
    have hd1' : 1 ≤ d := le_of_not_ge hd1
    have hpow : 1 ≤ d ^ ((1 : ℝ)/6) := Real.one_le_rpow hd1' (by norm_num)
    have hroot := Real.sqrt_le_sqrt hxR
    nlinarith [Real.sqrt_nonneg R]


/-- A continuous-field pushforward inherits an increment moment from its
sample-space `eLpNorm`, by `lintegral_map'` and
`lintegral_abs_rpow_le_of_eLpNorm`. -/
theorem continuousMap_increment_lintegral_map_le {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] (μ : Measure Ω) (F : Ω → C(X, ℝ))
    (hF : AEMeasurable F μ) (a a' : X) (p K : ℝ) (hp : 0 < p) (hK : 0 ≤ K)
    (hmem : MemLp (fun ω => F ω a - F ω a') (ENNReal.ofReal p) μ)
    (hnorm : eLpNorm (fun ω => F ω a - F ω a') (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K) :
    ∫⁻ f, ENNReal.ofReal (dist (f a) (f a') ^ p) ∂μ.map F ≤ ENNReal.ofReal (K ^ p) := by
  -- Measurable evaluation allows the integral to be pulled back to the sample.
  have hm : Measurable (fun f : C(X, ℝ) => ENNReal.ofReal (dist (f a) (f a') ^ p)) := by
    have hd : Measurable (fun f : C(X, ℝ) => dist (f a) (f a')) :=
      (ContinuousMap.measurable_eval a).dist (ContinuousMap.measurable_eval a')
    exact ((Real.continuous_rpow_const hp.le).measurable.comp hd).ennreal_ofReal
  rw [lintegral_map' hm.aemeasurable hF]
  -- The real distance is the absolute value of the difference.
  simpa only [Real.dist_eq] using lintegral_abs_rpow_le_of_eLpNorm μ
    (fun ω => F ω a - F ω a') p K hp hK hmem hnorm


/-- The separate spatial and temporal increments are absorbed into a single
one-sixth power of a dominating distance, using `sqrt_le_bounded_sixth_rpow`. -/
theorem mixed_increment_sixth_bound (x y u v d R C T J : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxd : x ≤ d) (hyd : y ≤ d) (hud : u ≤ d) (hvd : v ≤ d)
    (hxR : x ≤ R) (hyR : y ≤ R) (hC : 0 ≤ C) (hT : 0 ≤ T) (hJ : 0 ≤ J) :
    J*C*(Real.sqrt x + Real.sqrt y) +
        3*T*(u ^ ((1 : ℝ)/6) + v ^ ((1 : ℝ)/6)) ≤
      (2*J*C*(1 + Real.sqrt R) + 6*T) * d ^ ((1 : ℝ)/6) := by
  -- Each coordinate is controlled by the common sup distance.
  have h1 := sqrt_le_bounded_sixth_rpow x d R hx hxd hxR
  have h2 := sqrt_le_bounded_sixth_rpow y d R hy hyd hyR
  have h3 := Real.rpow_le_rpow hu hud (show (0 : ℝ) ≤ 1/6 by norm_num)
  have h4 := Real.rpow_le_rpow hv hvd (show (0 : ℝ) ≤ 1/6 by norm_num)
  have hs := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hJ hC)
  have ht := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity : 0 ≤ 3*T)
  nlinarith only [hs, ht]


/-- The completed Brownian continuous-field law has the joint increment moment
bound from `brownian_temporal_grid_field_mixed_global_memLp` (DOV §11). -/
theorem brownian_temporal_grid_field_law_mixed_moment (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ) (hn : 1 ≤ n)
      (hscale : 2 * n ^ (-(1 : ℝ)/3) * (2*b+1) ≤ 1/(2*b))
      (_ht : ∀ i : Fin (N+2), |t₀ + (i.val : ℝ)/n| ≤ b)
      (_hs : ∀ j : Fin (M+2), |s₀ + (j.val : ℝ)/n| ≤ b)
      (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
      (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) = -n*(t₀ + (i.val : ℝ)/n))
      (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) = -n*(s₀ + (j.val : ℝ)/n))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ)
      (a a' : (BrownianGridBox b × TemporalGridPhysicalInterval N t₀ (1/n)) ×
        TemporalGridPhysicalInterval M s₀ (1/n)),
      ∫⁻ f, ENNReal.ofReal (dist (f a) (f a') ^ p) ∂(μ.completion.map
        (fun ω : NullMeasurableSpace Ω μ => brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M
          hb hn hscale hgap hupper hℓ hk ω)) ≤
        ENNReal.ofReal (A * dist a a' ^ (p/6)) := by
  obtain ⟨Cs, Ct, hCs, hCt, J, hJ, hmixed⟩ := brownian_temporal_grid_field_mixed_global_memLp b hb p
    hp
  let K : ℝ := 2*J*Cs*(1+Real.sqrt (2*b)) + 6*Ct + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hp0 : 0 < p := by linarith
  refine ⟨K ^ p, Real.rpow_pos_of_pos hK _, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ B hB hind a a'
  rcases a with ⟨⟨z,t⟩,s⟩
  rcases a' with ⟨⟨z',t'⟩,s'⟩
  let d := dist ((z,t),s) ((z',t'),s')
  -- The product metric is the maximum of the four coordinate distances.
  have hd : d = max (max (max |(z.1 : ℝ)-z'.1| |(z.2 : ℝ)-z'.2|) |(t : ℝ)-t'|) |(s : ℝ)-s'| := by
    simp only [d, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have hx : |(z.1 : ℝ) - z'.1| ≤ d := by
    rw [hd]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hy : |(z.2 : ℝ) - z'.2| ≤ d := by
    rw [hd]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have ht' : |(t : ℝ)-t'| ≤ d := by rw [hd]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hs' : |(s : ℝ)-s'| ≤ d := by rw [hd]; exact le_max_right _ _
  have hxb : |(z.1 : ℝ)-z'.1| ≤ 2*b := by
    obtain ⟨h1,h2⟩ := z.1.property; obtain ⟨h3,h4⟩ := z'.1.property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hyb : |(z.2 : ℝ)-z'.2| ≤ 2*b := by
    obtain ⟨h1,h2⟩ := z.2.property; obtain ⟨h3,h4⟩ := z'.2.property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Absorb the fixed subdivision and the temporal terms into d^(1/6).
  have hreal := mixed_increment_sixth_bound |(z.1 : ℝ)-z'.1| |(z.2 : ℝ)-z'.2|
    |(t : ℝ)-t'| |(s : ℝ)-s'| d (2*b) Cs Ct J (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) hx hy ht' hs' hxb hyb hCs hCt (Nat.cast_nonneg _)
  have hd0 : 0 ≤ d := dist_nonneg
  have hdroot : 0 ≤ d ^ ((1 : ℝ)/6) := Real.rpow_nonneg hd0 _
  have hreal' : (J : ℝ)*Cs*(Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|) +
      (3*Ct*|(t : ℝ)-t'| ^ ((1 : ℝ)/6) + 3*Ct*|(s : ℝ)-s'| ^ ((1 : ℝ)/6)) ≤ K * d ^ ((1 : ℝ)/6)
        := by
    dsimp [K]; nlinarith only [hreal, hdroot]
  have hraw := hmixed n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ B hB hind z z' t t' s s'
  have hnorm := hraw.2
  have hsp : 0 ≤ Cs * (Real.sqrt |(z.1 : ℝ)-z'.1| + Real.sqrt |(z.2 : ℝ)-z'.2|) := by positivity
  have htm : 0 ≤ 3*Ct*|(t : ℝ)-t'| ^ ((1 : ℝ)/6) + 3*Ct*|(s : ℝ)-s'| ^ ((1 : ℝ)/6) := by positivity
  rw [← ENNReal.ofReal_natCast J, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add
    (mul_nonneg (Nat.cast_nonneg _) hsp) htm] at hnorm
  have hn' := hnorm.trans (ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using hreal'))
  -- Pull back the law integral, then restore the completed-source pushforward.
  have h := continuousMap_increment_lintegral_map_le μ
    (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk)
    (aemeasurable_brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
      hℓ hk μ hB)
    ((z,t),s) ((z',t'),s') p (K*d ^ ((1 : ℝ)/6)) hp0 (mul_nonneg hK.le hdroot) hraw.1 hn'
  rw [brownianTemporalGrid_map_completion B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk μ hB]
  convert h using 1
  rw [Real.mul_rpow hK.le hdroot, ← Real.rpow_mul hd0]
  congr 2
  dsimp [d]
  ring_nf

end PathLaws.DL
