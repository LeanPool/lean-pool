/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridCompactCover
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridFieldLaw

/-! # Brownian temporal grid continuum error -/

@[expose] public section

namespace PathLaws.DL

/-- The floor of a point in the compact interval is a supported vertex with
its literal row label, as in `brownian_floor_interval_mesh` and DOV `E:last-pass`. -/
theorem brownian_floor_interval_vertex (a b n t : ℝ) (hn : 0 < n)
    (ht : t ∈ Set.Icc a b) :
    let N := (⌊n * b⌋ - ⌊n * a⌋).toNat
    let i := (⌊n * t⌋ - ⌊n * a⌋).toNat
    i ≤ N ∧
      (⌊n * a⌋ : ℝ) / n + (i : ℝ) / n = (⌊n * t⌋ : ℝ) / n ∧
      -⌊n * a⌋ - (i : ℤ) = -⌊t * n⌋ := by
  dsimp only
  -- Monotonicity puts the floor index between the first and last vertices.
  have hlo : ⌊n * a⌋ ≤ ⌊n * t⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left ht.1 hn.le)
  have hhi : ⌊n * t⌋ ≤ ⌊n * b⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left ht.2 hn.le)
  have hi : (((⌊n * t⌋ - ⌊n * a⌋).toNat : ℕ) : ℤ) =
      ⌊n * t⌋ - ⌊n * a⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  have hN : (((⌊n * b⌋ - ⌊n * a⌋).toNat : ℕ) : ℤ) =
      ⌊n * b⌋ - ⌊n * a⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr (le_trans hlo hhi))
  constructor
  · exact_mod_cast (show ((⌊n * t⌋ - ⌊n * a⌋).toNat : ℤ) ≤
        ((⌊n * b⌋ - ⌊n * a⌋).toNat : ℤ) by rw [hi, hN]; omega)
  constructor
  · -- Casting the index gives the physical floored coordinate.
    have hir : (((⌊n * t⌋ - ⌊n * a⌋).toNat : ℕ) : ℝ) =
        (⌊n * t⌋ : ℝ) - (⌊n * a⌋ : ℝ) := by exact_mod_cast hi
    rw [hir]
    ring
  · -- The same index gives the literal integer row label.
    rw [hi, mul_comm t n]
    omega


/-- At a supported lower cell corner the actual physical field equals its
literal vertex readout, by `brownianTemporalGridContinuousMap_eq_readouts`. -/
theorem brownian_temporal_grid_field_eq_vertex {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (b n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
    (hb : 0 < b) (hn : 1 ≤ n)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
      1 / b ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
    (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
      (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*b)
    (hℓ : ∀ i : Fin (N+2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
      -n * (t₀ + (i.val : ℝ)/n))
    (hk : ∀ j : Fin (M+2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
      -n * (s₀ + (j.val : ℝ)/n))
    (ω : Ω) (z : BrownianGridBox b) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ M)
    (t : TemporalGridPhysicalInterval N t₀ (1/n))
    (s : TemporalGridPhysicalInterval M s₀ (1/n))
    (ht : (t : ℝ) = t₀ + (i : ℝ)/n) (hs : (s : ℝ) = s₀ + (j : ℝ)/n) :
    brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale
      hgap hupper hℓ hk ω ((z,t),s) =
    brownianPublicGridReadout W b n z.1 z.2 (t₀ + (i : ℝ)/n) (s₀ + (j : ℝ)/n)
      (ℓ₀ - (i : ℤ)) (k₀ - (j : ℤ)) hb hn
      (hgap ⟨i, by omega⟩ ⟨j, by omega⟩) (hupper ⟨i, by omega⟩ ⟨j, by omega⟩)
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale
      (hℓ ⟨i, by omega⟩) (hk ⟨j, by omega⟩) ω := by
  -- Both physical fractions are zero at the lower corner.
  have hn0 : 0 < n := by linarith
  have ht0 : t₀ + (1 / n) * i ≤ t := by
    rw [ht]
    simp only [div_eq_mul_inv, one_mul]
    ring_nf
    exact le_rfl
  have hs0 : s₀ + (1 / n) * j ≤ s := by
    rw [hs]
    simp only [div_eq_mul_inv, one_mul]
    ring_nf
    exact le_rfl
  have ht1 : (t : ℝ) ≤ t₀ + (1 / n) * (i + 1) := by
    rw [ht]
    simp only [div_eq_mul_inv, one_mul]
    nlinarith [inv_pos.mpr hn0]
  have hs1 : (s : ℝ) ≤ s₀ + (1 / n) * (j + 1) := by
    rw [hs]
    simp only [div_eq_mul_inv, one_mul]
    nlinarith [inv_pos.mpr hn0]
  rw [brownianTemporalGridContinuousMap_eq_readouts W b n t₀ s₀ ℓ₀ k₀ N M hb hn
    hscale hgap hupper hℓ hk ω z t s i j hi hj ht0 ht1 hs0 hs1]
  simp only [ht, hs, temporalGridBilinear]
  have hti : t₀ + (i : ℝ) / n - (t₀ + (1 / n) * i) = 0 := by ring
  have hsj : s₀ + (j : ℝ) / n - (s₀ + (1 / n) * j) = 0 := by ring
  rw [hti, hsj]
  simp


/-- The floor index lies in the closed physical mesh, including at the ends,
by `brownian_floor_interval_vertex` and `brownian_floor_interval_mesh`. -/
theorem brownian_floor_vertex_mem (a b n t : ℝ) (hn : 0 < n)
    (ht : t ∈ Set.Icc a b) :
    (⌊n * t⌋ : ℝ) / n ∈ TemporalGridPhysicalInterval
      ((⌊n * b⌋ - ⌊n * a⌋).toNat) ((⌊n * a⌋ : ℝ) / n) (1/n) := by
  obtain ⟨hi, heq, _⟩ := brownian_floor_interval_vertex a b n t hn ht
  rw [← heq]
  constructor
  -- The supported vertex index lies between the mesh endpoints, including the boundary vertices.
  · have h : 0 ≤ (((⌊n * t⌋ - ⌊n * a⌋).toNat : ℕ) : ℝ) / n := by positivity
    linarith
  · have hi' : (((⌊n * t⌋ - ⌊n * a⌋).toNat : ℕ) : ℝ) ≤
        ((⌊n * b⌋ - ⌊n * a⌋).toNat : ℕ) := by exact_mod_cast hi
    have h := mul_le_mul_of_nonneg_left hi' (show 0 ≤ 1 / n by positivity)
    simp only [div_eq_mul_inv, one_mul] at *
    nlinarith [inv_pos.mpr hn]

/-- The floor correction is within the compact product sup metric, by
`brownian_floor_time_error` and `brownian_floor_spatial_shift_bound`. -/
theorem brownian_floor_pair_distance (n x y t s : ℝ) (hn : 0 < n) :
    dist (((x, y), t), s)
      (((x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n*t⌋ : ℝ)/n),
        y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n*s⌋ : ℝ)/n)),
        (⌊n*t⌋ : ℝ)/n), (⌊n*s⌋ : ℝ)/n) ≤
      max (1/n) (n ^ (-(2 : ℝ)/3)/2) := by
  -- Each spatial and temporal component is bounded by its mesh scale.
  have ht := brownian_floor_time_error n t hn
  have hs := brownian_floor_time_error n s hn
  have hx := brownian_floor_spatial_shift_bound n t hn
  have hy := brownian_floor_spatial_shift_bound n s hn
  simp only [Prod.dist_eq, Real.dist_eq]
  apply max_le
  · apply max_le
    · apply max_le
      · have : |x - (x + n ^ ((1 : ℝ)/3) / 2 * (t - (⌊n*t⌋ : ℝ)/n))| =
            |n ^ ((1 : ℝ)/3) / 2 * (t - (⌊n*t⌋ : ℝ)/n)| := by
          rw [show x - (x + n ^ ((1 : ℝ)/3) / 2 * (t - (⌊n*t⌋ : ℝ)/n)) =
            -(n ^ ((1 : ℝ)/3) / 2 * (t - (⌊n*t⌋ : ℝ)/n)) by ring, abs_neg]
        rw [this]
        exact le_trans hx (le_max_right _ _)
      · have : |y - (y + n ^ ((1 : ℝ)/3) / 2 * (s - (⌊n*s⌋ : ℝ)/n))| =
            |n ^ ((1 : ℝ)/3) / 2 * (s - (⌊n*s⌋ : ℝ)/n)| := by
          rw [show y - (y + n ^ ((1 : ℝ)/3) / 2 * (s - (⌊n*s⌋ : ℝ)/n)) =
            -(n ^ ((1 : ℝ)/3) / 2 * (s - (⌊n*s⌋ : ℝ)/n)) by ring, abs_neg]
        rw [this]
        exact le_trans hy (le_max_right _ _)
    · rw [abs_of_nonneg ht.1]
      exact le_trans ht.2.le (le_max_left _ _)
  · rw [abs_of_nonneg hs.1]
    exact le_trans hs.2.le (le_max_left _ _)


/-- Equal physical coordinates and row labels give the same vertex readout. -/
theorem brownianPublicGridReadout_congr {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (B n x y t s t' s' : ℝ) (ℓ k ℓ' k' : ℤ)
    (hb : 0 < B) (hn : 1 ≤ n)
    (hg : 1 / B ≤ s - t) (hu : s - t ≤ 2 * B) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B))
    (hl : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
    (hg' : 1 / B ≤ s' - t') (hu' : s' - t' ≤ 2 * B)
    (hl' : (ℓ' : ℝ) = -n * t') (hk' : (k' : ℝ) = -n * s')
    (ht : t = t') (hs : s = s') (he : ℓ = ℓ') (hf : k = k') (ω : Ω) :
    brownianPublicGridReadout W B n x y t s ℓ k hb hn hg hu hx hy hscale hl hk ω =
      brownianPublicGridReadout W B n x y t' s' ℓ' k' hb hn hg' hu' hx hy hscale hl' hk' ω := by
  -- Equality of coordinates and labels transports every guard by proof irrelevance.
  subst t'; subst s'; subst ℓ'; subst k'
  rfl

/-- The literal continuum readout is uniformly approximated by the actual
physical bilinear field on guarded floor meshes. The identity and error
bounds are `brownian_continuum_floor_identity` and DOV `E:last-pass`. -/
theorem brownian_continuum_interpolant_error {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (a b c d R B n L α : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hR : 0 ≤ R) (hB : R + 1 ≤ B)
    (hn : 1 ≤ n) (hL : 0 ≤ L) (hα : 0 < α)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * B + 1) ≤ 1 / (2 * B)) :
    let N := (⌊n*b⌋ - ⌊n*a⌋).toNat
    let M := (⌊n*d⌋ - ⌊n*c⌋).toNat
    let t₀ := (⌊n*a⌋ : ℝ)/n
    let s₀ := (⌊n*c⌋ : ℝ)/n
    ∀ (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1 / B ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2 * B)
      (ω : Ω),
    let hb : 0 < B := by linarith
    let hℓ := (brownian_floor_interval_mesh a b n hab (by linarith)).2.2
    let hk := (brownian_floor_interval_mesh c d n hcd (by linarith)).2.2
    let F := brownianTemporalGridContinuousMap W B n t₀ s₀ (-⌊n*a⌋) (-⌊n*c⌋)
      N M hb hn hscale hgap hupper hℓ hk ω
    (∀ p q, |F p - F q| ≤ L * dist p q ^ α) →
    ∀ (x y t s : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R)
      (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d),
    ∃ (hts : t < s) (hrows : -⌊s*n⌋ ≤ -⌊t*n⌋)
      (horder : t + 2*x*n ^ (-(1 : ℝ)/3) ≤ s + 2*y*n ^ (-(1 : ℝ)/3)),
      |brownianPublicContinuumReadout W n x y t s hn hts hrows horder ω -
        F ((⟨⟨x, abs_le.mp (le_trans hx (by linarith))⟩,
                ⟨y, abs_le.mp (le_trans hy (by linarith))⟩⟩,
             ⟨t, (brownian_floor_interval_mesh a b n hab (by linarith)).1 ht⟩),
             ⟨s, (brownian_floor_interval_mesh c d n hcd (by linarith)).1 hs⟩)| ≤
        n ^ (-(1 : ℝ)/3) + L * (max (1/n) (n ^ (-(2 : ℝ)/3)/2)) ^ α := by
  dsimp only
  intro hgap hupper ω hhold x y t s hx hy ht hs
  have hn0 : 0 < n := by linarith
  have hb : 0 < B := by linarith
  let i := (⌊n*t⌋ - ⌊n*a⌋).toNat
  let j := (⌊n*s⌋ - ⌊n*c⌋).toNat
  obtain ⟨hi, hit, hiℓ⟩ := brownian_floor_interval_vertex a b n t hn0 ht
  obtain ⟨hj, hjs, hjk⟩ := brownian_floor_interval_vertex c d n s hn0 hs
  let I : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2) := ⟨i, by omega⟩
  let J : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2) := ⟨j, by omega⟩
  -- The actual supported vertices supply the floored gap and upper guard.
  have hg := hgap I J
  have hu := hupper I J
  change 1 / B ≤ ((⌊n*c⌋ : ℝ)/n + (j : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i : ℝ)/n) at hg
  change ((⌊n*c⌋ : ℝ)/n + (j : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i : ℝ)/n) ≤ 2 * B at hu
  rw [hit, hjs] at hg hu
  -- The spatial corrections stay in the larger field box.
  have hpow : n ^ (-(2 : ℝ)/3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hxt := brownian_floor_spatial_shift_bound n t hn0
  have hys := brownian_floor_spatial_shift_bound n s hn0
  have hx' : |x + n ^ ((1 : ℝ)/3)/2 * (t - (⌊n*t⌋ : ℝ)/n)| ≤ B := by
    have h := abs_add_le x (n ^ ((1 : ℝ)/3)/2 * (t - (⌊n*t⌋ : ℝ)/n))
    linarith
  have hy' : |y + n ^ ((1 : ℝ)/3)/2 * (s - (⌊n*s⌋ : ℝ)/n)| ≤ B := by
    have h := abs_add_le y (n ^ ((1 : ℝ)/3)/2 * (s - (⌊n*s⌋ : ℝ)/n))
    linarith
  -- The positive floored gap orders the row labels and original times.
  have hts := brownian_floor_gap_implies_time_order B n t s hb hn hg
  have hrows : -⌊s*n⌋ ≤ -⌊t*n⌋ := by
    have hf : ⌊t*n⌋ ≤ ⌊s*n⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right hts.le hn0.le)
    omega
  have hord := grid_physical_endpoints_ordered B n _ _ _ _ hb hn hg hu hx' hy' hscale
  have horder : t + 2*x*n ^ (-(1 : ℝ)/3) ≤ s + 2*y*n ^ (-(1 : ℝ)/3) := by
    simpa only [brownian_floor_physical_endpoint n x t _ hn0,
      brownian_floor_physical_endpoint n y s _ hn0] using hord
  refine ⟨hts, hrows, horder, ?_⟩
  -- Evaluate the physical field at the corrected floored vertex.
  let z : BrownianGridBox B := ⟨⟨_, abs_le.mp hx'⟩, ⟨_, abs_le.mp hy'⟩⟩
  let τ : TemporalGridPhysicalInterval ((⌊n*b⌋ - ⌊n*a⌋).toNat) ((⌊n*a⌋ : ℝ)/n) (1/n) :=
    ⟨_, brownian_floor_vertex_mem a b n t hn0 ht⟩
  let σ : TemporalGridPhysicalInterval ((⌊n*d⌋ - ⌊n*c⌋).toNat) ((⌊n*c⌋ : ℝ)/n) (1/n) :=
    ⟨_, brownian_floor_vertex_mem c d n s hn0 hs⟩
  have hv := brownian_temporal_grid_field_eq_vertex W B n ((⌊n*a⌋ : ℝ)/n) ((⌊n*c⌋ : ℝ)/n)
    (-⌊n*a⌋) (-⌊n*c⌋) _ _ hb hn hscale hgap hupper
    (brownian_floor_interval_mesh a b n hab hn0).2.2
    (brownian_floor_interval_mesh c d n hcd hn0).2.2 ω z i j hi hj τ σ hit.symm hjs.symm
  have hid := brownian_continuum_floor_identity W B n x y t s hb hn hrows horder hg hu hx' hy'
    hscale ω
  -- The product sup metric bounds the separation of the two field arguments.
  have hd := brownian_floor_pair_distance n x y t s hn0
  have hc := brownian_floor_center_bound n t s hn0
  let p : (BrownianGridBox B × TemporalGridPhysicalInterval ((⌊n*b⌋ - ⌊n*a⌋).toNat) ((⌊n*a⌋ : ℝ)/n)
    (1/n)) × TemporalGridPhysicalInterval ((⌊n*d⌋ - ⌊n*c⌋).toNat) ((⌊n*c⌋ : ℝ)/n) (1/n) := (((⟨x,
    abs_le.mp (le_trans hx (by linarith : R ≤ B))⟩,
    ⟨y, abs_le.mp (le_trans hy (by linarith : R ≤ B))⟩),
    ⟨t, (brownian_floor_interval_mesh a b n hab hn0).1 ht⟩),
    ⟨s, (brownian_floor_interval_mesh c d n hcd hn0).1 hs⟩)
  have hh := hhold p ((z, τ), σ)
  have hdsub : dist p ((z, τ), σ) ≤ max (1/n) (n ^ (-(2 : ℝ)/3)/2) := by
    simpa only [p, z, τ, σ, Prod.dist_eq, Subtype.dist_eq] using hd
  have hp : dist p ((z, τ), σ) ^ α ≤ (max (1/n) (n ^ (-(2 : ℝ)/3)/2)) ^ α :=
    Real.rpow_le_rpow (dist_nonneg) hdsub hα.le
  have hhbound := le_trans hh (mul_le_mul_of_nonneg_left hp hL)
  have hgrid := brownianPublicGridReadout_congr W B n _ _ _ _ _ _ _ _ _ _ hb hn
    (hgap I J) (hupper I J) hx' hy' hscale
    ((brownian_floor_interval_mesh a b n hab hn0).2.2 I)
    ((brownian_floor_interval_mesh c d n hcd hn0).2.2 J) hg hu
    (brownian_floor_grid_label n t hn0) (brownian_floor_grid_label n s hn0)
    hit hjs hiℓ hjk ω
  change _ = brownianPublicGridReadout W B n _ _ _ _ _ _ hb hn hg hu hx' hy' hscale
    (brownian_floor_grid_label n t hn0) (brownian_floor_grid_label n s hn0) ω at hgrid
  rw [hgrid] at hv
  rw [← hv] at hid
  rw [hid]
  have htriangle := abs_add_le
    ((brownianTemporalGridContinuousMap W B n ((⌊n*a⌋ : ℝ)/n) ((⌊n*c⌋ : ℝ)/n)
      (-⌊n*a⌋) (-⌊n*c⌋) _ _ hb hn hscale hgap hupper
      (brownian_floor_interval_mesh a b n hab hn0).2.2
      (brownian_floor_interval_mesh c d n hcd hn0).2.2 ω) ((z, τ), σ) -
      (brownianTemporalGridContinuousMap W B n ((⌊n*a⌋ : ℝ)/n) ((⌊n*c⌋ : ℝ)/n)
      (-⌊n*a⌋) (-⌊n*c⌋) _ _ hb hn hscale hgap hupper
      (brownian_floor_interval_mesh a b n hab hn0).2.2
      (brownian_floor_interval_mesh c d n hcd hn0).2.2 ω) p)
    (n ^ ((2 : ℝ)/3) * (((⌊n*s⌋ : ℝ)/n - (⌊n*t⌋ : ℝ)/n) - (s - t)))
  -- The triangle bound combines the Hölder displacement with the centering error.
  rw [abs_sub_comm] at hhbound
  dsimp only [p] at hhbound htriangle
  convert le_trans htriangle (add_le_add hhbound hc) using 1
  · congr 1; ring
  · ring

end PathLaws.DL
