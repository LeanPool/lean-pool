/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuumError
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridMixedMoments

/-! # Brownian temporal grid overlap tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The literal grid readout is independent of its radius certificate, by
`brownianPublicGridReadout` (DOV §11). -/
theorem brownian_public_grid_readout_radius_eq {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (b₁ b₂ n x y t s : ℝ) (ℓ k : ℤ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hn : 1 ≤ n)
    (hg₁ : 1 / b₁ ≤ s - t) (hg₂ : 1 / b₂ ≤ s - t)
    (hu₁ : s - t ≤ 2 * b₁) (hu₂ : s - t ≤ 2 * b₂)
    (hx₁ : |x| ≤ b₁) (hx₂ : |x| ≤ b₂) (hy₁ : |y| ≤ b₁) (hy₂ : |y| ≤ b₂)
    (hscale₁ : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b₁ + 1) ≤ 1 / (2 * b₁))
    (hscale₂ : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b₂ + 1) ≤ 1 / (2 * b₂))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) (ω : Ω) :
    brownianPublicGridReadout W b₁ n x y t s ℓ k hb₁ hn hg₁ hu₁ hx₁ hy₁ hscale₁ hℓ hk ω =
      brownianPublicGridReadout W b₂ n x y t s ℓ k hb₂ hn hg₂ hu₂ hx₂ hy₂ hscale₂ hℓ hk ω := by
  -- Both readouts use the same rows, endpoints and centering.
  simp only [brownianPublicGridReadout]

/-- Keeping the spatial coordinates fixed, the floor vertex is within one
mesh step in the product metric, by `brownian_floor_time_error`. -/
theorem brownian_floor_same_space_distance (n x y t s : ℝ) (hn : 0 < n) :
    dist (((x, y), t), s) (((x, y), (⌊n*t⌋ : ℝ)/n), (⌊n*s⌋ : ℝ)/n) ≤ 1/n := by
  -- The floor errors control the two time coordinates; the spatial distances vanish.
  have ht := brownian_floor_time_error n t hn
  have hs := brownian_floor_time_error n s hn
  simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
  apply max_le
  · apply max_le
    · simp only [max_self]; positivity
    · rw [abs_of_nonneg ht.1]
      exact ht.2.le
  · rw [abs_of_nonneg hs.1]
    exact hs.2.le


/-- Markov's inequality transfers a sixth moment under a continuous-field law
back to its original sample, using `meas_ge_le_lintegral_div`. -/
theorem continuous_map_sixth_moment_tail {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] (μ : Measure Ω) (F : Ω → C(X, ℝ)) (hF : Measurable F)
    (a a' : X) (ε K : ℝ) (hε : 0 < ε)
    (hmoment : ∫⁻ f, ENNReal.ofReal (dist (f a) (f a') ^ (6 : ℝ)) ∂μ.map F ≤
      ENNReal.ofReal K) :
    μ {ω | ε < |F ω a - F ω a'|} ≤ ENNReal.ofReal K / ENNReal.ofReal (ε ^ 6) := by
  let g : C(X, ℝ) → ENNReal := fun f => ENNReal.ofReal (dist (f a) (f a') ^ (6 : ℝ))
  -- Evaluations and the sixth power are measurable on the field space.
  have hg : Measurable g := by
    have hd : Measurable (fun f : C(X, ℝ) => dist (f a) (f a')) :=
      (ContinuousMap.measurable_eval a).dist (ContinuousMap.measurable_eval a')
    exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6)).measurable.comp
      hd).ennreal_ofReal
  have he : ENNReal.ofReal (ε ^ 6) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have htop : ENNReal.ofReal (ε ^ 6) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmarkov := meas_ge_le_lintegral_div (μ := μ.map F) hg.aemeasurable he htop
  have hset : {ω | ε < |F ω a - F ω a'|} ⊆ F ⁻¹' {f | ENNReal.ofReal (ε ^ 6) ≤ g f} := by
    intro ω hω
    change ENNReal.ofReal (ε ^ 6) ≤ ENNReal.ofReal (dist (F ω a) (F ω a') ^ (6 : ℝ))
    apply ENNReal.ofReal_le_ofReal
    change ε ^ 6 ≤ dist (F ω a) (F ω a') ^ ((6 : ℕ) : ℝ)
    rw [Real.rpow_natCast, Real.dist_eq]
    exact pow_le_pow_left₀ hε.le hω.le 6
  -- Pull the measurable threshold event back to the original sample.
  calc
    μ {ω | ε < |F ω a - F ω a'|} ≤ μ (F ⁻¹' {f | ENNReal.ofReal (ε ^ 6) ≤ g f}) := measure_mono hset
    _ = μ.map F {f | ENNReal.ofReal (ε ^ 6) ≤ g f} := by
      rw [Measure.map_apply hF (measurableSet_le measurable_const hg)]
    _ ≤ (∫⁻ f, g f ∂μ.map F) / ENNReal.ofReal (ε ^ 6) := hmarkov
    _ ≤ ENNReal.ofReal K / ENNReal.ofReal (ε ^ 6) := by gcongr


/-- On the completed Brownian sample, a guarded mesh increment over distance at
most `1/n` has a sixth-moment tail, by
`brownian_temporal_grid_field_law_mixed_moment`. -/
theorem brownian_temporal_grid_increment_tail (b : ℝ) (hb : 0 < b) :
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
        TemporalGridPhysicalInterval M s₀ (1/n)) (_hd : dist a a' ≤ 1/n)
      (ε : ℝ) (_hε : 0 < ε),
      μ.completion {ω | ε < |brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn
        hscale hgap hupper hℓ hk ω a - brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn
        hscale hgap hupper hℓ hk ω a'|} ≤
        ENNReal.ofReal (A/n) / ENNReal.ofReal (ε ^ 6) := by
  -- The radius fixes the sixth-moment constant before the mesh is chosen.
  obtain ⟨A, hA, hmoment⟩ := brownian_temporal_grid_field_law_mixed_moment b hb 6 (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk Ω _ μ _ W hW hind a a' hd ε hε
  let F := fun ω : NullMeasurableSpace Ω μ =>
    brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
  have hF : Measurable F := measurable_brownianTemporalGridContinuousMap W b n t₀ s₀ ℓ₀ k₀ N M hb hn
    hscale hgap hupper hℓ hk μ hW
  have hm := hmoment n t₀ s₀ ℓ₀ k₀ N M hn hscale ht hs hgap hupper hℓ hk μ W hW hind a a'
  -- The exponent is one, so the law moment is at most A/n.
  have hm' : ∫⁻ f, ENNReal.ofReal (dist (f a) (f a') ^ (6 : ℝ)) ∂μ.completion.map F ≤ ENNReal.ofReal
    (A/n) := by
    apply le_trans hm
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hd hA.le
    norm_num only [show (6 : ℝ) / 6 = 1 by norm_num, Real.rpow_one] at h ⊢
    simpa only [div_eq_mul_inv, one_mul] using h
  -- Markov's inequality is applied on the completed sample itself.
  exact continuous_map_sixth_moment_tail μ.completion F hF a a' ε (A/n) hε hm'


private theorem grid_readout_congr {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (B n x y t s t' s' : ℝ) (ℓ k ℓ' k' : ℤ)
    (hb : 0 < B) (hn : 1 ≤ n)
    (hg : 1/B ≤ s-t) (hu : s-t ≤ 2*B) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hscale : 2 * n ^ (-(1 : ℝ)/3) * (2*B+1) ≤ 1/(2*B))
    (hl : (ℓ : ℝ) = -n*t) (hk : (k : ℝ) = -n*s)
    (hg' : 1/B ≤ s'-t') (hu' : s'-t' ≤ 2*B)
    (hl' : (ℓ' : ℝ) = -n*t') (hk' : (k' : ℝ) = -n*s')
    (ht : t = t') (hs : s = s') (he : ℓ = ℓ') (hf : k = k') (ω : Ω) :
    brownianPublicGridReadout W B n x y t s ℓ k hb hn hg hu hx hy hscale hl hk ω =
      brownianPublicGridReadout W B n x y t' s' ℓ' k' hb hn hg' hu' hx hy hscale hl' hk' ω := by
  -- Equality of coordinates and labels transports every guard by proof irrelevance.
  subst t'; subst s'; subst ℓ'; subst k'
  rfl


/-- A floor mesh evaluated at the lower time vertex has the literal floor
labels and readout, by `brownian_floor_interval_vertex` and
`brownian_temporal_grid_field_eq_vertex`. -/
theorem brownian_floor_mesh_field_eq_readout {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) (a b c d R n : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hR : 0 < R) (hn : 1 ≤ n)
    (hscale : 2 * n ^ (-(1 : ℝ)/3) * (2*R+1) ≤ 1/(2*R)) :
    let N := (⌊n*b⌋ - ⌊n*a⌋).toNat
    let M := (⌊n*d⌋ - ⌊n*c⌋).toNat
    let t₀ := (⌊n*a⌋ : ℝ)/n
    let s₀ := (⌊n*c⌋ : ℝ)/n
    ∀ (hgap : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        1/R ≤ (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n))
      (hupper : ∀ i : Fin (N+2), ∀ j : Fin (M+2),
        (s₀ + (j.val : ℝ)/n) - (t₀ + (i.val : ℝ)/n) ≤ 2*R)
      (x y t s : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R)
      (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d) (ω : Ω),
      ∃ (hg : 1/R ≤ (⌊n*s⌋ : ℝ)/n - (⌊n*t⌋ : ℝ)/n)
        (hu : (⌊n*s⌋ : ℝ)/n - (⌊n*t⌋ : ℝ)/n ≤ 2*R),
      brownianTemporalGridContinuousMap W R n t₀ s₀ (-⌊n*a⌋) (-⌊n*c⌋) N M hR hn hscale
        hgap hupper (brownian_floor_interval_mesh a b n hab (by linarith)).2.2
        (brownian_floor_interval_mesh c d n hcd (by linarith)).2.2 ω
        (((⟨x, abs_le.mp hx⟩, ⟨y, abs_le.mp hy⟩),
          ⟨(⌊n*t⌋ : ℝ)/n, brownian_floor_vertex_mem a b n t (by linarith) ht⟩),
          ⟨(⌊n*s⌋ : ℝ)/n, brownian_floor_vertex_mem c d n s (by linarith) hs⟩) =
      brownianPublicGridReadout W R n x y ((⌊n*t⌋ : ℝ)/n) ((⌊n*s⌋ : ℝ)/n)
        (-⌊t*n⌋) (-⌊s*n⌋) hR hn hg hu hx hy hscale
        (brownian_floor_grid_label n t (by linarith))
        (brownian_floor_grid_label n s (by linarith)) ω := by
  dsimp only
  intro hgap hupper x y t s hx hy ht hs ω
  have hn0 : 0 < n := by linarith
  let i := (⌊n*t⌋ - ⌊n*a⌋).toNat
  let j := (⌊n*s⌋ - ⌊n*c⌋).toNat
  -- The floor indices include both endpoints and every collapsed mesh.
  obtain ⟨hi, hit, hiℓ⟩ := brownian_floor_interval_vertex a b n t hn0 ht
  obtain ⟨hj, hjs, hjk⟩ := brownian_floor_interval_vertex c d n s hn0 hs
  let I : Fin ((⌊n*b⌋ - ⌊n*a⌋).toNat+2) := ⟨i, by omega⟩
  let J : Fin ((⌊n*d⌋ - ⌊n*c⌋).toNat+2) := ⟨j, by omega⟩
  have hg := hgap I J
  have hu := hupper I J
  change 1/R ≤ ((⌊n*c⌋ : ℝ)/n + (j : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i : ℝ)/n) at hg
  change ((⌊n*c⌋ : ℝ)/n + (j : ℝ)/n) - ((⌊n*a⌋ : ℝ)/n + (i : ℝ)/n) ≤ 2*R at hu
  rw [hit, hjs] at hg hu
  refine ⟨hg, hu, ?_⟩
  -- Evaluation at the supported vertex preserves the actual sample and rows.
  have hv := brownian_temporal_grid_field_eq_vertex W R n ((⌊n*a⌋ : ℝ)/n) ((⌊n*c⌋ : ℝ)/n)
    (-⌊n*a⌋) (-⌊n*c⌋) _ _ hR hn hscale hgap hupper
    (brownian_floor_interval_mesh a b n hab hn0).2.2
    (brownian_floor_interval_mesh c d n hcd hn0).2.2 ω
    (⟨x, abs_le.mp hx⟩, ⟨y, abs_le.mp hy⟩) i j hi hj
    ⟨_, brownian_floor_vertex_mem a b n t hn0 ht⟩
    ⟨_, brownian_floor_vertex_mem c d n s hn0 hs⟩ hit.symm hjs.symm
  -- The coordinates and integer labels agree, and guards are proofs only.
  change (⌊n*a⌋ : ℝ)/n + (i : ℝ)/n = (⌊n*t⌋ : ℝ)/n at hit
  change (⌊n*c⌋ : ℝ)/n + (j : ℝ)/n = (⌊n*s⌋ : ℝ)/n at hjs
  change -⌊n*a⌋ - (i : ℤ) = -⌊t*n⌋ at hiℓ
  change -⌊n*c⌋ - (j : ℤ) = -⌊s*n⌋ at hjk
  have hc := grid_readout_congr W R n x y _ _ _ _ _ _ _ _ hR hn
    (hgap I J) (hupper I J) hx hy hscale
    ((brownian_floor_interval_mesh a b n hab hn0).2.2 I)
    ((brownian_floor_interval_mesh c d n hcd hn0).2.2 J)
    hg hu (brownian_floor_grid_label n t hn0) (brownian_floor_grid_label n s hn0)
    hit hjs hiℓ hjk ω
  exact hv.trans hc


/-- Two guarded floor meshes on the same Brownian sample have a discrepancy
bounded by their two sixth-moment tails (DOV §11), using
`brownian_temporal_grid_increment_tail` and `brownian_floor_mesh_field_eq_readout`. -/
theorem brownian_floor_mesh_overlap_tail (R : Fin 2 → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ A : Fin 2 → ℝ, (∀ i, 0 < A i) ∧
    ∀ (n : ℝ) (hn : 1 ≤ n) (a b c d : Fin 2 → ℝ)
      (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i)
      (hscale : ∀ i, 2 * n ^ (-(1 : ℝ)/3) * (2*R i+1) ≤ 1/(2*R i)),
    let N := fun i => (⌊n*b i⌋ - ⌊n*a i⌋).toNat
    let M := fun i => (⌊n*d i⌋ - ⌊n*c i⌋).toNat
    let t₀ := fun i => (⌊n*a i⌋ : ℝ)/n
    let s₀ := fun i => (⌊n*c i⌋ : ℝ)/n
    ∀ (htbound : ∀ i, ∀ j : Fin (N i+2), |t₀ i + (j.val : ℝ)/n| ≤ R i)
      (hsbound : ∀ i, ∀ j : Fin (M i+2), |s₀ i + (j.val : ℝ)/n| ≤ R i)
      (hgap : ∀ i, ∀ j : Fin (N i+2), ∀ k : Fin (M i+2),
        1/R i ≤ (s₀ i + (k.val : ℝ)/n) - (t₀ i + (j.val : ℝ)/n))
      (hupper : ∀ i, ∀ j : Fin (N i+2), ∀ k : Fin (M i+2),
        (s₀ i + (k.val : ℝ)/n) - (t₀ i + (j.val : ℝ)/n) ≤ 2*R i)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℤ → Ω → C(ℝ, ℝ)) (_hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
      (_hind : iIndepFun W μ)
      (x y t s : ℝ) (hx : ∀ i, |x| ≤ R i) (hy : ∀ i, |y| ≤ R i)
      (ht : ∀ i, t ∈ Set.Icc (a i) (b i)) (hs : ∀ i, s ∈ Set.Icc (c i) (d i))
      (ε : ℝ) (_hε : 0 < ε),
    let p := fun (i : Fin 2) => (show (BrownianGridBox (R i) × TemporalGridPhysicalInterval (N i)
      (t₀ i) (1/n)) × TemporalGridPhysicalInterval (M i) (s₀ i) (1/n) from (((⟨x, abs_le.mp (hx i)⟩,
      ⟨y, abs_le.mp (hy i)⟩),
      ⟨t, (brownian_floor_interval_mesh (a i) (b i) n (hab i) (by linarith)).1 (ht i)⟩),
      ⟨s, (brownian_floor_interval_mesh (c i) (d i) n (hcd i) (by linarith)).1 (hs i)⟩))
    let F := fun i ω => brownianTemporalGridContinuousMap W (R i) n (t₀ i) (s₀ i)
      (-⌊n*a i⌋) (-⌊n*c i⌋) (N i) (M i) (hR i) hn (hscale i) (hgap i) (hupper i)
      (brownian_floor_interval_mesh (a i) (b i) n (hab i) (by linarith)).2.2
      (brownian_floor_interval_mesh (c i) (d i) n (hcd i) (by linarith)).2.2 ω
    μ.completion {ω | ε < |F 0 ω (p 0) - F 1 ω (p 1)|} ≤
      ENNReal.ofReal (A 0/n) / ENNReal.ofReal ((ε/2)^6) +
      ENNReal.ofReal (A 1/n) / ENNReal.ofReal ((ε/2)^6) := by
  classical
  -- Select both radius-dependent constants before introducing n or either mesh.
  choose A hA htail using fun i => brownian_temporal_grid_increment_tail (R i) (hR i)
  refine ⟨A, hA, ?_⟩
  intro n hn a b c d hab hcd hscale
  dsimp only
  intro htbound hsbound hgap hupper Ω _ μ _ W hW hind x y t s hx hy ht hs ε hε
  have hn0 : 0 < n := by linarith
  let N := fun i => (⌊n*b i⌋ - ⌊n*a i⌋).toNat
  let M := fun i => (⌊n*d i⌋ - ⌊n*c i⌋).toNat
  let t₀ := fun i => (⌊n*a i⌋ : ℝ)/n
  let s₀ := fun i => (⌊n*c i⌋ : ℝ)/n
  let p := fun (i : Fin 2) => (show (BrownianGridBox (R i) × TemporalGridPhysicalInterval (N i) (t₀
    i) (1/n)) × TemporalGridPhysicalInterval (M i) (s₀ i) (1/n) from (((⟨x, abs_le.mp (hx i)⟩, ⟨y,
    abs_le.mp (hy i)⟩),
    ⟨t, (brownian_floor_interval_mesh (a i) (b i) n (hab i) hn0).1 (ht i)⟩),
    ⟨s, (brownian_floor_interval_mesh (c i) (d i) n (hcd i) hn0).1 (hs i)⟩))
  let q := fun (i : Fin 2) => (show (BrownianGridBox (R i) × TemporalGridPhysicalInterval (N i) (t₀
    i) (1/n)) × TemporalGridPhysicalInterval (M i) (s₀ i) (1/n) from (((⟨x, abs_le.mp (hx i)⟩, ⟨y,
    abs_le.mp (hy i)⟩),
    ⟨(⌊n*t⌋ : ℝ)/n, brownian_floor_vertex_mem (a i) (b i) n t hn0 (ht i)⟩),
    ⟨(⌊n*s⌋ : ℝ)/n, brownian_floor_vertex_mem (c i) (d i) n s hn0 (hs i)⟩))
  let F := fun i ω => brownianTemporalGridContinuousMap W (R i) n (t₀ i) (s₀ i)
    (-⌊n*a i⌋) (-⌊n*c i⌋) (N i) (M i) (hR i) hn (hscale i) (hgap i) (hupper i)
    (brownian_floor_interval_mesh (a i) (b i) n (hab i) hn0).2.2
    (brownian_floor_interval_mesh (c i) (d i) n (hcd i) hn0).2.2 ω
  -- Both original-to-vertex distances are bounded by the same time step.
  have hd : ∀ i, dist (p i) (q i) ≤ 1/n := by
    intro i
    simpa only [p, q, Prod.dist_eq, Subtype.dist_eq] using brownian_floor_same_space_distance n x y
      t s hn0
  have htail' : ∀ i, μ.completion {ω | ε/2 < |F i ω (p i) - F i ω (q i)|} ≤
      ENNReal.ofReal (A i/n) / ENNReal.ofReal ((ε/2)^6) := by
    intro i
    exact htail i n (t₀ i) (s₀ i) (-⌊n*a i⌋) (-⌊n*c i⌋) (N i) (M i) hn (hscale i)
      (htbound i) (hsbound i) (hgap i) (hupper i)
      (brownian_floor_interval_mesh (a i) (b i) n (hab i) hn0).2.2
      (brownian_floor_interval_mesh (c i) (d i) n (hcd i) hn0).2.2
      μ W hW hind (p i) (q i) (hd i) (ε/2) (by linarith)
  -- At the lower vertex, both fields are the same literal readout of W.
  have heq : ∀ ω : NullMeasurableSpace Ω μ, F 0 ω (q 0) = F 1 ω (q 1) := by
    intro ω
    obtain ⟨hg0, hu0, hv0⟩ := brownian_floor_mesh_field_eq_readout W (a 0) (b 0) (c 0) (d 0) (R 0) n
      (hab 0) (hcd 0) (hR 0) hn (hscale 0) (hgap 0) (hupper 0) x y t s (hx 0) (hy 0) (ht 0) (hs 0) ω
    obtain ⟨hg1, hu1, hv1⟩ := brownian_floor_mesh_field_eq_readout W (a 1) (b 1) (c 1) (d 1) (R 1) n
      (hab 1) (hcd 1) (hR 1) hn (hscale 1) (hgap 1) (hupper 1) x y t s (hx 1) (hy 1) (ht 1) (hs 1) ω
    exact hv0.trans ((brownian_public_grid_readout_radius_eq W (R 0) (R 1) n x y _ _ _ _
      (hR 0) (hR 1) hn hg0 hg1 hu0 hu1 (hx 0) (hx 1) (hy 0) (hy 1) (hscale 0) (hscale 1)
      (brownian_floor_grid_label n t hn0) (brownian_floor_grid_label n s hn0) ω).trans hv1.symm)
  -- The triangle inequality reduces the discrepancy to the union of the two tails.
  have hsubset : {ω | ε < |F 0 ω (p 0) - F 1 ω (p 1)|} ⊆
      {ω | ε/2 < |F 0 ω (p 0) - F 0 ω (q 0)|} ∪
      {ω | ε/2 < |F 1 ω (p 1) - F 1 ω (q 1)|} := by
    intro ω hω
    by_contra h
    have h0 : |F 0 ω (p 0) - F 0 ω (q 0)| ≤ ε/2 := le_of_not_gt (fun h0 => h (Or.inl h0))
    have h1 : |F 1 ω (p 1) - F 1 ω (q 1)| ≤ ε/2 := le_of_not_gt (fun h1 => h (Or.inr h1))
    have htri := abs_add_le (F 0 ω (p 0) - F 0 ω (q 0)) (F 1 ω (q 1) - F 1 ω (p 1))
    rw [abs_sub_comm] at h1
    have he := heq ω
    simp only [Set.mem_ofPred_eq] at hω
    have : F 0 ω (p 0) - F 1 ω (p 1) =
        (F 0 ω (p 0) - F 0 ω (q 0)) + (F 1 ω (q 1) - F 1 ω (p 1)) := by rw [he]; ring
    rw [this] at hω
    linarith
  exact (measure_mono hsubset).trans ((measure_union_le _ _).trans (add_le_add (htail' 0) (htail'
    1)))


/-- The bound in `brownian_floor_mesh_overlap_tail` vanishes as the mesh
parameter tends to infinity, for each fixed positive threshold. -/
theorem brownian_floor_mesh_overlap_tail_bound_tendsto (A₁ A₂ ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℝ => ENNReal.ofReal (A₁/n) / ENNReal.ofReal ((ε/2)^6) +
      ENNReal.ofReal (A₂/n) / ENNReal.ofReal ((ε/2)^6)) Filter.atTop (nhds 0) := by
  -- Each numerator tends to zero and the fixed denominator is positive.
  have hd : ENNReal.ofReal ((ε/2)^6) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have h₁ : Filter.Tendsto (fun n : ℝ => ENNReal.ofReal (A₁/n)) Filter.atTop (nhds 0) := by
    simpa only [id_eq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (Filter.tendsto_id.const_div_atTop A₁)
  have h₂ : Filter.Tendsto (fun n : ℝ => ENNReal.ofReal (A₂/n)) Filter.atTop (nhds 0) := by
    simpa only [id_eq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (Filter.tendsto_id.const_div_atTop A₂)
  simpa only [ENNReal.zero_div, hd, add_zero] using (ENNReal.Tendsto.div_const h₁ (Or.inr hd)).add
    (ENNReal.Tendsto.div_const h₂ (Or.inr hd))

end PathLaws.DL
