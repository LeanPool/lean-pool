/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridOverlapTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridSequence

/-! # Brownian temporal grid continuum evaluation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Filter
open scoped Topology

namespace PathLaws.DL

/-- A guarded physical field increment has a sixth-moment tail at its actual
product-metric distance, by `brownian_temporal_grid_field_law_mixed_moment`. -/
theorem brownian_temporal_grid_distance_tail (b : ℝ) (hb : 0 < b) :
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
      (W : ℤ → Ω → C(ℝ, ℝ)) (_hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
      (_hind : iIndepFun W μ)
      (a a' : (BrownianGridBox b × TemporalGridPhysicalInterval N t₀ (1/n)) ×
        TemporalGridPhysicalInterval M s₀ (1/n)) (δ ε : ℝ) (_hd : dist a a' ≤ δ) (_hε : 0 < ε),
      μ.completion {ω | ε < |brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn
        hscale hgap hupper hℓ hk ω a - brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn
        hscale hgap hupper hℓ hk ω a'|} ≤
        ENNReal.ofReal (A*δ) / ENNReal.ofReal (ε ^ 6) := by
  -- Fix the moment constant before the mesh and pair of points are chosen.
  obtain ⟨A, hA, hmoment⟩ := brownian_temporal_grid_field_law_mixed_moment b hb 6 (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ W hW hind a a' δ ε hd hε
  let F := fun ω : NullMeasurableSpace Ω μ =>
    brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
  have hF : Measurable F := measurable_brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn
    hscale hgap hupper hℓ hk μ hW
  have hm := hmoment n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ W hW hind a a'
  -- At exponent six the moment is linear in distance; apply Markov on the completion.
  have hm' : ∫⁻ f, ENNReal.ofReal (dist (f a) (f a') ^ (6 : ℝ)) ∂μ.completion.map F ≤ ENNReal.ofReal
    (A*δ) := by
    apply le_trans hm
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hd hA.le
    norm_num only [show (6 : ℝ) / 6 = 1 by norm_num, Real.rpow_one] at h ⊢
    exact h
  exact continuous_map_sixth_moment_tail μ.completion F hF a a' ε (A*δ) hε hm'


/-- The continuum readout equals the field at the shifted floor vertex plus
its signed center correction, by `brownian_continuum_floor_identity` and
`brownian_floor_mesh_field_eq_readout` (DOV `E:last-pass`). -/
theorem brownian_continuum_eq_shifted_floor_field {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (a b c d B n x y t s : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hB : 0 < B) (hn : 1 ≤ n)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B))
    (hgap : ∀ i : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2), ∀ j : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2),
      1/B ≤ ((⌊n*c⌋ : ℝ)/n + (j.val : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i.val : ℝ)/n))
    (hupper : ∀ i : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2), ∀ j : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2),
      ((⌊n*c⌋ : ℝ)/n + (j.val : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i.val : ℝ)/n) ≤ 2*B)
    (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d)
    (hx : |x + n ^ ((1 : ℝ)/3)/2 * (t - (⌊n*t⌋ : ℝ)/n)| ≤ B)
    (hy : |y + n ^ ((1 : ℝ)/3)/2 * (s - (⌊n*s⌋ : ℝ)/n)| ≤ B)
    (hts : t < s) (hrows : -⌊s*n⌋ ≤ -⌊t*n⌋)
    (horder : t + 2*x*n ^ (-(1 : ℝ)/3) ≤ s + 2*y*n ^ (-(1 : ℝ)/3))
    (ω : Ω) :
    brownianPublicContinuumReadout W n x y t s hn hts hrows horder ω =
      brownianTemporalGridContinuousMap W B n ((⌊n*a⌋ : ℝ)/n) ((⌊n*c⌋ : ℝ)/n)
        (-⌊n*a⌋) (-⌊n*c⌋) _ _ hB hn hscale hgap hupper
        (brownian_floor_interval_mesh a b n hab (by linarith)).2.2
        (brownian_floor_interval_mesh c d n hcd (by linarith)).2.2 ω
        (((⟨_, abs_le.mp hx⟩, ⟨_, abs_le.mp hy⟩),
          ⟨_, brownian_floor_vertex_mem a b n t (by linarith) ht⟩),
          ⟨_, brownian_floor_vertex_mem c d n s (by linarith) hs⟩) +
      n ^ ((2 : ℝ)/3) * (((⌊n*s⌋ : ℝ)/n - (⌊n*t⌋ : ℝ)/n) - (s-t)) := by
  -- Evaluate the actual field at the shifted spatial floor vertex.
  obtain ⟨hg, hu, hv⟩ := brownian_floor_mesh_field_eq_readout W a b c d B n hab hcd hB hn
    hscale hgap hupper _ _ t s hx hy ht hs ω
  -- The literal continuum identity retains the signed difference of centers.
  have hid := brownian_continuum_floor_identity W B n x y t s hB hn hrows horder hg hu hx hy hscale
    ω
  rw [hv]
  exact hid


/-- A guarded floor mesh gives the spatial, row and endpoint guards for the
literal continuum readout, by `brownian_floor_interval_vertex` and
`grid_physical_endpoints_ordered` (DOV §11). -/
theorem brownian_continuum_floor_guards (a b c d R B n x y t s : ℝ)
    (hR : 0 ≤ R) (hB : R + 1 ≤ B) (hn : 1 ≤ n)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B))
    (hgap : ∀ i : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2), ∀ j : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2),
      1/B ≤ ((⌊n*c⌋ : ℝ)/n + (j.val : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i.val : ℝ)/n))
    (hupper : ∀ i : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2), ∀ j : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2),
      ((⌊n*c⌋ : ℝ)/n + (j.val : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i.val : ℝ)/n) ≤ 2*B)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d) :
    |x + n ^ ((1 : ℝ)/3)/2 * (t - (⌊n*t⌋ : ℝ)/n)| ≤ B ∧
    |y + n ^ ((1 : ℝ)/3)/2 * (s - (⌊n*s⌋ : ℝ)/n)| ≤ B ∧
    t < s ∧ -⌊s*n⌋ ≤ -⌊t*n⌋ ∧
    t + 2*x*n ^ (-(1 : ℝ)/3) ≤ s + 2*y*n ^ (-(1 : ℝ)/3) := by
  have hn0 : 0 < n := by linarith
  have hb : 0 < B := by linarith
  -- Supported floor indices provide the gap and upper bounds.
  obtain ⟨hi, hit, _⟩ := brownian_floor_interval_vertex a b n t hn0 ht
  obtain ⟨hj, hjs, _⟩ := brownian_floor_interval_vertex c d n s hn0 hs
  let I : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2) := ⟨(⌊n*t⌋ - ⌊n*a⌋).toNat, by omega⟩
  let J : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2) := ⟨(⌊n*s⌋ - ⌊n*c⌋).toNat, by omega⟩
  have hg := hgap I J
  have hu := hupper I J
  change 1/B ≤ ((⌊n*c⌋ : ℝ)/n + ((⌊n*s⌋ - ⌊n*c⌋).toNat : ℝ)/n) -
    ((⌊n*a⌋ : ℝ)/n + ((⌊n*t⌋ - ⌊n*a⌋).toNat : ℝ)/n) at hg
  change ((⌊n*c⌋ : ℝ)/n + ((⌊n*s⌋ - ⌊n*c⌋).toNat : ℝ)/n) -
    ((⌊n*a⌋ : ℝ)/n + ((⌊n*t⌋ - ⌊n*a⌋).toNat : ℝ)/n) ≤ 2*B at hu
  rw [hit, hjs] at hg hu
  -- The extra unit of radius contains both shifted spatial coordinates.
  have hp : n ^ (-(2 : ℝ)/3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hx' : |x + n ^ ((1 : ℝ)/3)/2 * (t - (⌊n*t⌋ : ℝ)/n)| ≤ B := by
    have h := abs_add_le x (n ^ ((1 : ℝ)/3)/2 * (t - (⌊n*t⌋ : ℝ)/n))
    have hs' := brownian_floor_spatial_shift_bound n t hn0
    linarith
  have hy' : |y + n ^ ((1 : ℝ)/3)/2 * (s - (⌊n*s⌋ : ℝ)/n)| ≤ B := by
    have h := abs_add_le y (n ^ ((1 : ℝ)/3)/2 * (s - (⌊n*s⌋ : ℝ)/n))
    have hs' := brownian_floor_spatial_shift_bound n s hn0
    linarith
  -- The positive floored gap orders the rows and the physical endpoints.
  have hts := brownian_floor_gap_implies_time_order B n t s hb hn hg
  have hrows : -⌊s*n⌋ ≤ -⌊t*n⌋ := by
    have hf : ⌊t*n⌋ ≤ ⌊s*n⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right hts.le hn0.le)
    omega
  have hord := grid_physical_endpoints_ordered B n _ _ _ _ hb hn hg hu hx' hy' hscale
  have horder : t + 2*x*n ^ (-(1 : ℝ)/3) ≤ s + 2*y*n ^ (-(1 : ℝ)/3) := by
    simpa only [brownian_floor_physical_endpoint n x t _ hn0,
      brownian_floor_physical_endpoint n y s _ hn0] using hord
  exact ⟨hx', hy', hts, hrows, horder⟩


section Sequence

variable (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
local notation "K" => brownianPhysicalRectangle R a b c d
local notation "B" => brownianSequenceRadius R a b c d hR hab hbc hcd
local notation "n[" k "]" => brownianSequenceIndex R a b c d hR hab hbc hcd k
local notation "N[" k "]" => brownianSequenceLeftCount R a b c d hR hab hbc hcd k
local notation "M[" k "]" => brownianSequenceRightCount R a b c d hR hab hbc hcd k

/-- The coordinates of `brownianPhysicalRectangle` satisfy its defining bounds. -/
theorem rectangle_coordinates (z : K) :
    |z.val 0| ≤ R ∧ |z.val 1| ≤ R ∧ z.val 2 ∈ Set.Icc a b ∧ z.val 3 ∈ Set.Icc c d := by
  -- Read the four coordinates of the defining order interval.
  have h := z.property
  change (∀ i : Fin 4, ![-R, -R, a, c] i ≤ z.val i) ∧
    (∀ i : Fin 4, z.val i ≤ ![R, R, b, d] i) at h
  have h0 : ![-R, -R, a, c] 0 ≤ z.val 0 ∧ z.val 0 ≤ ![R, R, b, d] 0 := ⟨h.1 0, h.2 0⟩
  have h1 : ![-R, -R, a, c] 1 ≤ z.val 1 ∧ z.val 1 ≤ ![R, R, b, d] 1 := ⟨h.1 1, h.2 1⟩
  have h2 : ![-R, -R, a, c] 2 ≤ z.val 2 ∧ z.val 2 ≤ ![R, R, b, d] 2 := ⟨h.1 2, h.2 2⟩
  have h3 : ![-R, -R, a, c] 3 ≤ z.val 3 ∧ z.val 3 ≤ ![R, R, b, d] 3 := ⟨h.1 3, h.2 3⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  exact ⟨abs_le.mpr h0, abs_le.mpr h1, h2, h3⟩

/-- The selected sequence supplies the continuum guards by `brownian_continuum_floor_guards`. -/
theorem sequence_point_guards (k : ℕ) (z : K) :
    |z.val 0 + n[k] ^ ((1 : ℝ)/3)/2 * (z.val 2 - (⌊n[k]*z.val 2⌋ : ℝ)/n[k])| ≤ B ∧
    |z.val 1 + n[k] ^ ((1 : ℝ)/3)/2 * (z.val 3 - (⌊n[k]*z.val 3⌋ : ℝ)/n[k])| ≤ B ∧
    z.val 2 < z.val 3 ∧ -⌊z.val 3*n[k]⌋ ≤ -⌊z.val 2*n[k]⌋ ∧
    z.val 2 + 2*z.val 0*n[k] ^ (-(1 : ℝ)/3) ≤ z.val 3 + 2*z.val 1*n[k] ^ (-(1 : ℝ)/3) := by
  -- Apply the mesh guards at the four rectangle coordinates.
  have g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hz := rectangle_coordinates R a b c d z
  exact brownian_continuum_floor_guards a b c d R B n[k] _ _ _ _ hR
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).2 g.1 g.2.2.2.2
    (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
    hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

/-- The actual continuum Brownian readout at a rectangle point, with guards
from `brownianSequence_guards` and `brownian_continuum_floor_guards` (DOV §11). -/
noncomputable def brownianSequenceContinuumEvaluation {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (k : ℕ) (z : K) (ω : Ω) : ℝ :=
  let g := sequence_point_guards R a b c d hR hab hbc hcd k z
  brownianPublicContinuumReadout W n[k] (z.val 0) (z.val 1) (z.val 2) (z.val 3)
    (brownianSequence_guards R a b c d hR hab hbc hcd k).1 g.2.2.1 g.2.2.2.1 g.2.2.2.2 ω


/-- The shifted-space floor vertex of the selected mesh, using
`sequence_point_guards` and `brownian_floor_vertex_mem`. -/
noncomputable def brownianSequenceShiftedVertex (k : ℕ) (z : K) :
    (BrownianGridBox B × TemporalGridPhysicalInterval N[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) (1/n[k])) ×
      TemporalGridPhysicalInterval M[k] ((⌊n[k]*c⌋ : ℝ)/n[k]) (1/n[k]) := by
  let g := sequence_point_guards R a b c d hR hab hbc hcd k z
  have hn : 0 < n[k] := by have := (brownianSequence_guards R a b c d hR hab hbc hcd k).1; linarith
  have hz := rectangle_coordinates R a b c d z
  exact (((⟨_, abs_le.mp g.1⟩, ⟨_, abs_le.mp g.2.1⟩),
    ⟨_, brownian_floor_vertex_mem a b n[k] (z.val 2) hn hz.2.2.1⟩),
    ⟨_, brownian_floor_vertex_mem c d n[k] (z.val 3) hn hz.2.2.2⟩)

/-- The actual continuum evaluation is the shifted vertex field plus its
signed center correction, by `brownian_continuum_eq_shifted_floor_field`. -/
theorem brownianSequenceContinuumEvaluation_eq {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (k : ℕ) (z : K) (ω : Ω) :
    brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω =
    (let g := brownianSequence_guards R a b c d hR hab hbc hcd k
     let hn : 0 < n[k] := by linarith [g.1]
     brownianTemporalGridContinuousMap W B n[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) ((⌊n[k]*c⌋ : ℝ)/n[k])
       (-⌊n[k]*a⌋) (-⌊n[k]*c⌋) N[k] M[k]
       (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 g.1 g.2.2.2.2
       (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
       (brownian_floor_interval_mesh a b n[k] hab hn).2.2
       (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 ω
       (brownianSequenceShiftedVertex R a b c d hR hab hbc hcd k z)) +
    n[k] ^ ((2 : ℝ)/3) * (((⌊n[k]*z.val 3⌋ : ℝ)/n[k] - (⌊n[k]*z.val 2⌋ : ℝ)/n[k]) - (z.val 3-z.val
      2)) := by
  -- The chosen point guards instantiate the pathwise identity on the chosen mesh.
  have g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have q := sequence_point_guards R a b c d hR hab hbc hcd k z
  have hz := rectangle_coordinates R a b c d z
  exact brownian_continuum_eq_shifted_floor_field W a b c d B n[k] _ _ _ _ hab hcd
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 g.1 g.2.2.2.2
    (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
    hz.2.2.1 hz.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ω


/-- For the selected mesh, the continuum-to-interpolant discrepancy has the
shifted-vertex sixth-moment tail once the deterministic center is below half
the threshold, by `brownian_temporal_grid_distance_tail` (DOV §11). -/
theorem brownianSequence_continuum_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (z : K) (ε : ℝ), 0 < ε →
      n[k] ^ (-(1 : ℝ)/3) < ε/2 →
      μ.completion {ω | ε < |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω -
        brownianSequenceField R a b c d hR hab hbc hcd W k ω z|} ≤
      ENNReal.ofReal (A * max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) / ENNReal.ofReal ((ε/2)^6) := by
  -- Fix the radius-dependent moment constant before the index and point.
  obtain ⟨A, hA, htail⟩ := brownian_temporal_grid_distance_tail B
    (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1
  refine ⟨A, hA, ?_⟩
  intro k z ε hε hc
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hn : 0 < n[k] := by linarith [g.1]
  let p := brownianSequenceInclusion R a b c d hR hab hbc hcd k z
  let q := brownianSequenceShiftedVertex R a b c d hR hab hbc hcd k z
  let F := fun ω : NullMeasurableSpace Ω μ =>
    brownianTemporalGridContinuousMap W B n[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) ((⌊n[k]*c⌋ : ℝ)/n[k])
       (-⌊n[k]*a⌋) (-⌊n[k]*c⌋) N[k] M[k]
       (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 g.1 g.2.2.2.2
       (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
       (brownian_floor_interval_mesh a b n[k] hab hn).2.2
       (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 ω
  -- The shifted vertex is within the maximum temporal and spatial mesh scales.
  have hd : dist p q ≤ max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2) := by
    obtain ⟨h0, h1, h2, h3⟩ := brownianSequenceInclusion_coordinates R a b c d hR hab hbc hcd k z
    simpa only [p, q, brownianSequenceShiftedVertex, Prod.dist_eq, Subtype.dist_eq, h0, h1, h2,
      h3] using
      brownian_floor_pair_distance n[k] (z.val 0) (z.val 1) (z.val 2) (z.val 3) hn
  have ht := htail n[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) ((⌊n[k]*c⌋ : ℝ)/n[k])
    (-⌊n[k]*a⌋) (-⌊n[k]*c⌋) N[k] M[k] g.1 g.2.2.2.2
    (fun i => abs_le.mpr (g.2.1 i)) (fun j => abs_le.mpr (g.2.2.1 j))
    (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
    (brownian_floor_interval_mesh a b n[k] hab hn).2.2
    (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 μ W hW hind p q
    (max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) (ε/2) hd (by linarith)
  -- The signed center is less than ε/2, so the discrepancy event lies in the increment event.
  have hsubset : {ω | ε < |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω -
      brownianSequenceField R a b c d hR hab hbc hcd W k ω z|} ⊆
      {ω | ε/2 < |F ω p - F ω q|} := by
    intro ω hω
    have heq := brownianSequenceContinuumEvaluation_eq R a b c d hR hab hbc hcd W k z ω
    have hcent := brownian_floor_center_bound n[k] (z.val 2) (z.val 3) hn
    have htri := abs_add_le (F ω q - F ω p)
      (n[k] ^ ((2 : ℝ)/3) * (((⌊n[k]*z.val 3⌋ : ℝ)/n[k] - (⌊n[k]*z.val 2⌋ : ℝ)/n[k]) - (z.val
        3-z.val 2)))
    have hf : brownianSequenceField R a b c d hR hab hbc hcd W k ω z = F ω p := rfl
    change ε < _ at hω
    rw [heq, hf] at hω
    have hid : F ω q + n[k] ^ ((2 : ℝ)/3) * (((⌊n[k]*z.val 3⌋ : ℝ)/n[k] - (⌊n[k]*z.val 2⌋ : ℝ)/n[k])
      - (z.val 3-z.val 2)) - F ω p =
      (F ω q - F ω p) + n[k] ^ ((2 : ℝ)/3) * (((⌊n[k]*z.val 3⌋ : ℝ)/n[k] - (⌊n[k]*z.val 2⌋ :
        ℝ)/n[k]) - (z.val 3-z.val 2)) := by ring
    rw [hid] at hω
    rw [abs_sub_comm] at htri
    change ε/2 < |F ω p - F ω q|
    linarith
  exact (measure_mono hsubset).trans ht


/-- On the completed Brownian sample, the actual continuum evaluation and the
selected floor interpolant agree in probability at each rectangle point, by
`brownianSequence_continuum_tail` (DOV §11). -/
theorem brownianSequence_continuum_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (z : K) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k : ℕ => μ.completion {ω |
      ε < |brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω -
        brownianSequenceField R a b c d hR hab hbc hcd W k ω z|}) atTop (𝓝 0) := by
  obtain ⟨A, hA, htail⟩ := brownianSequence_continuum_tail R a b c d hR hab hbc hcd μ W hW hind
  -- The actual selected indices tend to infinity with k.
  have hindex : Tendsto (fun k : ℕ => n[k]) atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    rw [brownianSequenceIndex_eq]
    exact_mod_cast Nat.le_add_left k _
  have hinv : Tendsto (fun k : ℕ => 1/n[k]) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hindex
  have hpow1 : Tendsto (fun k : ℕ => n[k] ^ (-(1 : ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hindex
  have hpow2 : Tendsto (fun k : ℕ => n[k] ^ (-(2 : ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hindex
  -- The moment bound tends to zero, and its fixed denominator is positive.
  have hmesh : Tendsto (fun k : ℕ => max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) atTop (𝓝 0) := by
    simpa only [zero_div, max_self] using hinv.max (hpow2.div_const 2)
  have hnum : Tendsto (fun k : ℕ => ENNReal.ofReal (A * max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2))) atTop
    (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hmesh.const_mul A)
  have hd : ENNReal.ofReal ((ε/2)^6) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hbound : Tendsto (fun k : ℕ => ENNReal.ofReal (A * max (1/n[k]) (n[k] ^ (-(2 : ℝ)/3)/2)) /
      ENNReal.ofReal ((ε/2)^6)) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div, hd] using ENNReal.Tendsto.div_const hnum (Or.inr hd)
  -- Eventually the center is below ε/2, so the tail bound squeezes the probability.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [hpow1.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith))] with k hk
    exact htail k z ε hε hk


/-- The literal continuum evaluation is measurable on the completed Brownian
sample, by `brownianSequenceContinuumEvaluation_eq` and
`measurable_brownianTemporalGridContinuousMap`. -/
theorem measurable_brownianSequenceContinuumEvaluation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (k : ℕ) (z : K) :
    @Measurable (NullMeasurableSpace Ω μ) ℝ _ _
      (fun ω => brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k z ω) := by
  let g := brownianSequence_guards R a b c d hR hab hbc hcd k
  have hn : 0 < n[k] := by linarith [g.1]
  let F := fun ω : NullMeasurableSpace Ω μ =>
    brownianTemporalGridContinuousMap W B n[k] ((⌊n[k]*a⌋ : ℝ)/n[k]) ((⌊n[k]*c⌋ : ℝ)/n[k])
       (-⌊n[k]*a⌋) (-⌊n[k]*c⌋) N[k] M[k]
       (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1 g.1 g.2.2.2.2
       (fun i j => (g.2.2.2.1 i j).1) (fun i j => (g.2.2.2.1 i j).2)
       (brownian_floor_interval_mesh a b n[k] hab hn).2.2
       (brownian_floor_interval_mesh c d n[k] hcd hn).2.2 ω
  -- Evaluation of the measurable field at the deterministic shifted vertex is measurable.
  have hF : Measurable F := measurable_brownianTemporalGridContinuousMap _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ μ hW
  have heval : Measurable (fun ω => F ω (brownianSequenceShiftedVertex R a b c d hR hab hbc hcd k
    z)) :=
    (ContinuousMap.measurable_eval _).comp hF
  -- The signed center correction is deterministic.
  have heq := brownianSequenceContinuumEvaluation_eq R a b c d hR hab hbc hcd W k z
  have heq' : (fun ω : NullMeasurableSpace Ω μ => brownianSequenceContinuumEvaluation R a b c d hR
    hab hbc hcd W k z ω) =
      (fun ω => F ω (brownianSequenceShiftedVertex R a b c d hR hab hbc hcd k z) +
        n[k] ^ ((2 : ℝ)/3) * (((⌊n[k]*z.val 3⌋ : ℝ)/n[k] - (⌊n[k]*z.val 2⌋ : ℝ)/n[k]) - (z.val
          3-z.val 2))) := by
    funext ω
    exact heq ω
  rw [heq']
  exact heval.add measurable_const

end Sequence
end PathLaws.DL
