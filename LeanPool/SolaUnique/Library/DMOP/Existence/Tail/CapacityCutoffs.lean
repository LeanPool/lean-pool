/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTermLimits
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# Cutoffs at polar carriers

Find compact polar carriers and smooth capacity cutoffs. The scalar
profiles localize the energy tests to ranges of solution values.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- The derivative of the smooth transition function is bounded. -/
theorem DE1_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    rcases not_and_or.1 ht with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [e.deriv_eq]
      simp
    · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [e.deriv_eq]
      simp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun t => by
    have := hC t
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)⟩

/-- Smooth cutoffs of small energy around a compact polar set: if `K ⊆ D` is compact and polar,
`D` bounded and open, then for every `ε > 0` there is a smooth `ψ` with compact support in `D`,
`0 ≤ ψ ≤ 1`, `ψ = 1` on `K` and `∫ |Dψ|^p ≤ ε`. The condenser capacity of `K` in `D` vanishes
(the link between condenser-null and polar sets), so its smooth cost does; compose a competitor
with the smooth transition function. -/
theorem DE1_exists_capCutoff {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (hD : Bornology.IsBounded (D : Set (Fin n → ℝ)))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKD : K ⊆ D) (hKp : IsPolar p K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ (D : Set (Fin n → ℝ)) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p) ≤
        ENNReal.ofReal ε := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ := DE1_deriv_smoothTransition_le
  have hcond : Capacity.condenser D p K = 0 :=
    (Capacity.condenser_eq_zero_iff hn hp D hD hKD).2 hKp
  have hcost : Capacity.smoothCost D p K = 0 := by
    refine le_antisymm (le_trans ?_ hcond.le) bot_le
    unfold Capacity.condenser
    exact le_iInf fun G => le_iInf fun _ => le_iInf fun hKG => le_iInf fun _ =>
      le_iSup_of_le K (le_iSup_of_le hK (le_iSup_of_le hKG le_rfl))
  set ε' : ℝ := ε / (C + 1) ^ p with hε'
  have hε'0 : 0 < ε' := by positivity
  have hlt : Capacity.smoothCost D p K < ENNReal.ofReal ε' := by
    rw [hcost]
    exact ENNReal.ofReal_pos.2 hε'0
  unfold Capacity.smoothCost at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨φ, hφ, hφc, hφs, ⟨G, -, hKG, -, hG1⟩, hφε⟩ := hlt
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  refine ⟨fun x => Real.smoothTransition (φ x), hst.comp hφ,
    hφc.comp_left Real.smoothTransition.zero,
    (tsupport_comp_subset Real.smoothTransition.zero φ).trans hφs,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.one_of_one_le (hG1 x (hKG hx)), ?_⟩
  -- the derivative bound `|D(st ∘ φ)| ≤ (C + 1) |Dφ|`
  have hder : ∀ x, fderiv ℝ (fun x => Real.smoothTransition (φ x)) x =
      deriv Real.smoothTransition (φ x) • fderiv ℝ φ x := fun x =>
    (((hst.differentiable (by simp)) (φ x)).hasDerivAt.comp_hasFDerivAt x
      ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hpt : ∀ x, ENNReal.ofReal (len (fun i => fderiv ℝ (fun x =>
      Real.smoothTransition (φ x)) x (Pi.single i 1)) ^ p) ≤
      ENNReal.ofReal ((C + 1) ^ p) *
        ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (fun i => fderiv ℝ (fun x => Real.smoothTransition (φ x)) x (Pi.single i 1)) =
        deriv Real.smoothTransition (φ x) • (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      funext i
      rw [hder x]
      rfl
    rw [e, DE1_len_smul, Real.mul_rpow (abs_nonneg _) (len_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
      ((hC _).trans (by linarith)) hp0.le) (Real.rpow_nonneg (len_nonneg _) _)
  have hsupp : (Function.support fun x =>
      ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p)) ⊆ (D : Set (Fin n → ℝ))
          := by
    intro x hx
    by_contra hxD
    apply hx
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hxD (hφs (tsupport_fderiv_subset ℝ h))
    have h0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport hx'
    simp only [h0, zero_apply]
    have : len (fun _ : Fin n => (0 : ℝ)) = 0 := by
      have h := DE1_len_smul 0 (fun _ : Fin n => (0 : ℝ))
      rw [abs_zero, zero_mul] at h
      convert h using 2
      funext i
      simp
    rw [this, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
  calc ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ (fun x =>
        Real.smoothTransition (φ x)) x (Pi.single i 1)) ^ p)
      ≤ ∫⁻ x, ENNReal.ofReal ((C + 1) ^ p) *
          ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) := lintegral_mono hpt
    _ = ENNReal.ofReal ((C + 1) ^ p) * ∫⁻ x in (D : Set (Fin n → ℝ)),
          ENNReal.ofReal (len (fun i => fderiv ℝ φ x (Pi.single i 1)) ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_eq_of_support_subset hsupp]
    _ ≤ ENNReal.ofReal ((C + 1) ^ p) * ENNReal.ofReal ε' := mul_le_mul' le_rfl hφε.le
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity), hε', mul_div_cancel₀ _ (by positivity)]

/-- A smooth function with compact support in `Ω` is a bounded `W^{1,p}(Ω)` jet with its classical
gradient, and the value of an element of `W^{1,p}_0(Ω)` with that gradient. -/
theorem DE1_smooth_mem {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) ∧
      MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∃ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p ∧
        z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
        (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
  have hcont : Continuous fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : HasCompactSupport fun x => (fun i => fderiv ℝ φ x (Pi.single i 1) : Fin n → ℝ) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1)) (by
        funext i
        simp)
  have hm : MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) :=
    ⟨(hφ.continuous.memLp_of_hasCompactSupport hc).restrict _,
      (hcont.memLp_of_hasCompactSupport hgc).restrict _, hasWeakGradient_smooth_compactSupport
          hφ hc⟩
  refine ⟨hm, (hφ.continuous.memLp_of_hasCompactSupport (p := ⊤) hc).restrict _, ?_⟩
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev_fact hm
  exact ⟨z, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hc, hs, hzv, hzg⟩),
    hzv, hzg⟩

/-- The translation `t ↦ t + c` is `1`-Lipschitz. -/
theorem DE1_lip_add_const (c : ℝ) : LipschitzWith 1 (fun t : ℝ => t + c) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub, NNReal.coe_one, one_mul]

/-- The reflection `t ↦ c - t` is `1`-Lipschitz. -/
theorem DE1_lip_const_sub (c : ℝ) : LipschitzWith 1 (fun t : ℝ => c - t) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, NNReal.coe_one,
      one_mul]

/-- The far-tail profile `θ_L(t) = max(-1, min(0, t + L))`: `1`-Lipschitz and nondecreasing,
`θ_L = 0` on `[-L, ∞)`, `θ_L = -1` on `(-∞, -L-1]`, `0 ≤ θ_L' ≤ 1`, `θ_L' = 0` on `(-L, ∞)`. -/
theorem DE1_theta (L : ℝ) :
    LipschitzWith 1 (fun t : ℝ => max (-1) (min 0 (t + L))) ∧
    Monotone (fun t : ℝ => max (-1) (min 0 (t + L))) ∧
    (∀ t, -1 ≤ max (-1) (min 0 (t + L)) ∧ max (-1) (min 0 (t + L)) ≤ 0) ∧
    (∀ t, -L ≤ t → max (-1) (min 0 (t + L)) = 0) ∧
    (∀ t, t ≤ -L - 1 → max (-1) (min 0 (t + L)) = -1) ∧
    (∀ t, 0 ≤ deriv (fun t : ℝ => max (-1) (min 0 (t + L))) t ∧
      deriv (fun t : ℝ => max (-1) (min 0 (t + L))) t ≤ 1) ∧
    (∀ t, -L < t → deriv (fun t : ℝ => max (-1) (min 0 (t + L))) t = 0) := by
  have hlip : LipschitzWith 1 (fun t : ℝ => max (-1) (min 0 (t + L))) :=
    ((DE1_lip_add_const L).const_min 0).const_max (-1)
  have hmono : Monotone (fun t : ℝ => max (-1) (min 0 (t + L))) := fun s t hst =>
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  refine ⟨hlip, hmono, fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    fun t ht => ?_, fun t ht => ?_, fun t => ⟨hmono.deriv_nonneg, ?_⟩, fun t ht => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · have h := norm_deriv_le_of_lipschitz (x₀ := t) hlip
    rw [Real.norm_eq_abs, NNReal.coe_one] at h
    exact (le_abs_self _).trans h
  · have e : (fun t : ℝ => max (-1) (min 0 (t + L))) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [min_eq_left (by linarith [Set.mem_Ioi.1 hs]), max_eq_right (by norm_num)]
    rw [e.deriv_eq]
    simp

/-- The cutoff `m_L(t) = max(0, min(1, 1 - L - t))`: continuous, with values in `[0, 1]`, equal to
`1` on `(-∞, -L]`. -/
theorem DE1_mcut (L : ℝ) :
    Continuous (fun t : ℝ => max 0 (min 1 (1 - L - t))) ∧
    (∀ t, 0 ≤ max 0 (min 1 (1 - L - t)) ∧ max 0 (min 1 (1 - L - t)) ≤ 1) ∧
    (∀ t, t ≤ -L → max 0 (min 1 (1 - L - t)) = 1) ∧
    (∀ t, 1 - L ≤ t → max 0 (min 1 (1 - L - t)) = 0) := by
  refine ⟨continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)),
    fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [max_eq_left (min_le_of_right_le (by linarith))]

/-- The middle profile `S(t) = max(0, min(min(1, t + L + 2), M + 1 - t))` for `L ≥ 0 < M`:
`1`-Lipschitz, with values in `[0, 1]`, equal to `1` on `[-L-1, M]`, to `0` off `(-L-2, M+1)`,
and `S' ≤ θ_{L+1}'` (on `(-∞, M)`, `S = 1 + θ_{L+1}`; on `(-L-1, ∞)`, `S` is nonincreasing). -/
theorem DE1_scut {L M : ℝ} (hL : 0 ≤ L) (hM : 0 < M) :
    LipschitzWith 1 (fun t : ℝ => max 0 (min (min 1 (t + L + 2)) (M + 1 - t))) ∧
    (∀ t, 0 ≤ max 0 (min (min 1 (t + L + 2)) (M + 1 - t)) ∧
      max 0 (min (min 1 (t + L + 2)) (M + 1 - t)) ≤ 1) ∧
    (∀ t, -L - 1 ≤ t → t ≤ M → max 0 (min (min 1 (t + L + 2)) (M + 1 - t)) = 1) ∧
    (∀ t, L + M + 2 ≤ t → max 0 (min (min 1 (t + L + 2)) (M + 1 - t)) = 0) ∧
    (∀ t, t ≤ -(L + M + 2) → max 0 (min (min 1 (t + L + 2)) (M + 1 - t)) = 0) ∧
    (∀ t, deriv (fun t : ℝ => max 0 (min (min 1 (t + L + 2)) (M + 1 - t))) t ≤
      deriv (fun t : ℝ => max (-1) (min 0 (t + (L + 1)))) t) := by
  have hlip : LipschitzWith 1 (fun t : ℝ => max 0 (min (min 1 (t + L + 2)) (M + 1 - t))) := by
    have h1 : LipschitzWith 1 (fun t : ℝ => min 1 (t + L + 2)) := by
      have := (DE1_lip_add_const (L + 2)).const_min 1
      simpa only [add_assoc] using this
    have h2 := h1.min (DE1_lip_const_sub (M + 1))
    rw [max_self] at h2
    exact h2.const_max 0
  refine ⟨hlip, fun t => ⟨le_max_left _ _, max_le (by norm_num)
    ((min_le_left _ _).trans (min_le_left _ _))⟩, fun t ht1 ht2 => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => ?_⟩
  · rw [min_eq_left (show (1 : ℝ) ≤ t + L + 2 by linarith),
      min_eq_left (show (1 : ℝ) ≤ M + 1 - t by linarith), max_eq_right (by norm_num)]
  · rw [max_eq_left (min_le_of_right_le (by linarith))]
  · rw [max_eq_left (min_le_of_left_le (min_le_of_right_le (by linarith)))]
  · rcases lt_or_ge t M with htM | htM
    · -- `S = 1 + θ_{L+1}` near `t`
      have e : (fun t : ℝ => max 0 (min (min 1 (t + L + 2)) (M + 1 - t))) =ᶠ[𝓝 t]
          fun s => 1 + max (-1) (min 0 (s + (L + 1))) := by
        filter_upwards [Iio_mem_nhds htM] with s hs
        have hs' : s < M := hs
        rw [min_eq_left (le_trans (min_le_left _ _) (by linarith))]
        rcases le_total (s + (L + 1)) 0 with h | h
        · rw [min_eq_right h]
          rcases le_total (s + (L + 1)) (-1) with h' | h'
          · rw [max_eq_left h', min_eq_right (by linarith), max_eq_left (by linarith)]
            norm_num
          · rw [max_eq_right h', min_eq_right (by linarith), max_eq_right (by linarith)]
            ring
        · rw [min_eq_left h, min_eq_left (by linarith), max_eq_right (by norm_num),
            max_eq_right (by norm_num)]
          norm_num
      rw [e.deriv_eq, deriv_const_add]
    · -- `S` is nonincreasing near `t`
      have e : (fun t : ℝ => max 0 (min (min 1 (t + L + 2)) (M + 1 - t))) =ᶠ[𝓝 t]
          fun s => max 0 (min 1 (M + 1 - s)) := by
        filter_upwards [Ioi_mem_nhds (show -L - 1 < t by linarith)] with s hs
        have hs' : -L - 1 < s := hs
        rw [min_eq_left (show (1 : ℝ) ≤ s + L + 2 by linarith)]
      have hanti : Antitone (fun s : ℝ => max 0 (min 1 (M + 1 - s))) := fun s s' hss =>
        max_le_max le_rfl (min_le_min le_rfl (by linarith))
      rw [e.deriv_eq]
      exact hanti.deriv_nonpos.trans ((DE1_theta (L + 1)).2.2.2.2.2.1 t).1

/-- Compact polar sets carrying almost all of `μp` and an open neighbourhood of small `μm`
measure: intersect the polar carrier of `μp` with the null side for `μm` of a separating set
(mutual singularity), take a compact subset (inner regularity on the Polish carrier) and an open
neighbourhood (outer regularity). -/
theorem DE1_exists_carrier {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hsing : (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ⟂ₘ
      (μm : Measure ↥(Problem.dirichlet.carrier Ω)))
    (hP : ∃ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E ∧
      IsPolar p (Subtype.val '' E) ∧ (μp : Measure ↥(Problem.dirichlet.carrier Ω)) Eᶜ = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Ω : Set (Fin n → ℝ)) ∧ IsPolar p K ∧
      (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal η ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η := by
  have : PolishSpace ↥(Problem.dirichlet.carrier Ω) := Ω.isOpen.polishSpace
  obtain ⟨E, hEm, hEpol, hE0⟩ := hP
  obtain ⟨S, hSm, hS1, hS2⟩ := hsing
  set A := E ∩ Sᶜ with hA
  have hAm : MeasurableSet A := hEm.inter hSm.compl
  have hAc : (μp : Measure ↥(Problem.dirichlet.carrier Ω)) Aᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hE0 hS1)
    rw [hA, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or, Set.mem_compl_iff,
      not_not] at hx
    exact hx
  have hAM : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) A = 0 :=
    measure_mono_null Set.inter_subset_right hS2
  obtain ⟨K', hK'A, hK'c, hlt⟩ := hAm.exists_isCompact_sdiff_lt
    (μ := (μp : Measure ↥(Problem.dirichlet.carrier Ω))) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hη).ne'
  have hpre : Subtype.val ⁻¹' (Subtype.val '' K') = K' :=
    Set.preimage_image_eq K' Subtype.val_injective
  have hK'M : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) K' < ENNReal.ofReal η := by
    rw [measure_mono_null hK'A hAM]
    exact ENNReal.ofReal_pos.2 hη
  obtain ⟨U', hU'K, hU'o, hU'lt⟩ := Set.exists_isOpen_lt_of_lt K' _ hK'M
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1 hU'o
  refine ⟨Subtype.val '' K', hK'c.image continuous_subtypeVal, Subtype.coe_image_subset _ _,
    isPolar_mono (Set.image_mono (hK'A.trans Set.inter_subset_left)) hEpol, ?_,
    U ∩ (Ω : Set (Fin n → ℝ)), hUo.inter Ω.isOpen, ?_, ?_⟩
  · rw [hpre]
    calc (μp : Measure ↥(Problem.dirichlet.carrier Ω)) K'ᶜ
        ≤ (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Aᶜ ∪ (A \ K')) := by
          refine measure_mono fun x hx => ?_
          by_cases hxA : x ∈ A
          · exact Or.inr ⟨hxA, hx⟩
          · exact Or.inl hxA
      _ ≤ (μp : Measure ↥(Problem.dirichlet.carrier Ω)) Aᶜ +
          (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (A \ K') := measure_union_le _ _
      _ ≤ ENNReal.ofReal η := by
          rw [hAc, zero_add]
          exact hlt.le
  · rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U' := hU'K hx
    rw [← hUeq] at hxU
    exact ⟨hxU, x.property⟩
  · refine (measure_mono fun x hx => ?_).trans hU'lt.le
    rw [← hUeq]
    exact hx.1

/-- A smooth cutoff `χ` with compact support in an open `U ⊇ K` (`K` compact), values in `[0, 1]`,
equal to `1` on a neighbourhood `thickening r K` of `K`. -/
theorem DE1_exists_chi {n : ℕ} {K U : Set (Fin n → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.thickening r K, χ x = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hsub' : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ (by linarith) K
  obtain ⟨χ, hχ, hχr, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    Metric.isOpen_thickening Metric.isClosed_cthickening hsub'
  have hts : tsupport χ ⊆ Metric.cthickening δ K := by
    rw [tsupport, hsupp]
    exact Metric.closure_thickening_subset_cthickening δ K
  refine ⟨χ, hχ, ?_, hts.trans hsub, fun x => hχr ⟨x, rfl⟩, δ / 2, by linarith, fun x hx =>
    (h1 x).1 (Metric.thickening_subset_cthickening _ _ hx)⟩
  exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport χ) hts

/-- A sequence of capacity cutoffs: smooth, values in `[0, 1]`, equal to `1` on the compact polar
`K`, supported in `thickening (r/(m+1)) K`, with `∫ |Dψ_m|^p ≤ 1/(m+1)` (`DE1_exists_capCutoff`). -/
theorem DE1_exists_psi {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKp : IsPolar p K) {r : ℝ} (hr : 0 < r)
    (hKΩ : Metric.thickening r K ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ ψ : ℕ → (Fin n → ℝ) → ℝ, ∀ m : ℕ, ContDiff ℝ ∞ (ψ m) ∧ HasCompactSupport (ψ m) ∧
      tsupport (ψ m) ⊆ Metric.thickening (r / ((m : ℝ) + 1)) K ∧
      (∀ x, 0 ≤ ψ m x ∧ ψ m x ≤ 1) ∧ (∀ x ∈ K, ψ m x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ (ψ m) x (Pi.single i 1)) ^ p) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
  have key : ∀ m : ℕ, ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.thickening (r / ((m : ℝ) + 1)) K ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ ψ x (Pi.single i 1)) ^ p) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m => by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrm : 0 < r / ((m : ℝ) + 1) := div_pos hr hm
    have hrm' : r / ((m : ℝ) + 1) ≤ r := div_le_self hr.le (by linarith [m.cast_nonneg (α := ℝ)])
    let D : TopologicalSpace.Opens (Fin n → ℝ) :=
      ⟨Metric.thickening (r / ((m : ℝ) + 1)) K, Metric.isOpen_thickening⟩
    have hDΩ : (D : Set (Fin n → ℝ)) ⊆ Ω := (Metric.thickening_mono hrm' K).trans hKΩ
    exact DE1_exists_capCutoff hn hp D (hΩ.subset hDΩ) hK (Metric.self_subset_thickening hrm K)
      hKp (by positivity)
  choose ψ hψ using key
  exact ⟨ψ, hψ⟩

end PLaplace.DMOP

end
