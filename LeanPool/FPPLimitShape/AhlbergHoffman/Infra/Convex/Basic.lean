/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Norms on the plane and their supporting functionals

Throughout, `μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2))` is a seminorm on the plane, usually with
`hμ : ∀ x, μ x = 0 → x = 0` (so that `μ` is a norm). Its unit ball is `B = {μ ≤ 1}`.

* `IsSupporting μ ρ`: the continuous linear functional `ρ` is at most `1` on `B` and equal to `1`
  at a point of `∂B`.
* `IsTangent μ ρ`: moreover `ρ` is the only such functional at that point.
* `contactArc μ ρ = {x | ‖x‖ = 1 ∧ μ x = ρ x}`: the radial image of the contact face.
* `IsSupportAt μ ρ x`: `ρ ≤ 1` on `B` and `ρ x = μ x`.

We prove that `μ` is comparable to the Euclidean norm, the basic properties of supporting
functionals, and the upper semicontinuity of contact arcs: if `ρn → ρ`, then eventually every
point of the contact arc of `ρn` is close to the contact arc of `ρ`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Convex

/-- `ρ` is a supporting functional of the unit ball of `μ`. -/
def IsSupporting (μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 2), μ p = 1 ∧ ρ p = 1 ∧
    ∀ q : EuclideanSpace ℝ (Fin 2), μ q ≤ 1 → ρ q ≤ 1

/-- `ρ` is the unique supporting functional of the unit ball of `μ` at some boundary point. -/
def IsTangent (μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 2), μ p = 1 ∧ ρ p = 1 ∧
    (∀ q : EuclideanSpace ℝ (Fin 2), μ q ≤ 1 → ρ q ≤ 1) ∧
    ∀ σ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      (σ p = 1 ∧ ∀ q : EuclideanSpace ℝ (Fin 2), μ q ≤ 1 → σ q ≤ 1) → σ = ρ

/-- The contact arc `{x ∈ S¹ : μ x = ρ x}`. -/
def contactArc (μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x‖ = 1 ∧ μ x = ρ x}

/-- `ρ` supports the unit ball of `μ` in the direction `x`: `ρ ≤ 1` on the unit ball and
`ρ x = μ x`. -/
def IsSupportAt (μ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ q : EuclideanSpace ℝ (Fin 2), μ q ≤ 1 → ρ q ≤ 1) ∧ ρ x = μ x

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ σ : ℝ² →L[ℝ] ℝ}

/-! ### Coordinates -/

/-- The first standard basis vector. -/
noncomputable abbrev e0 : ℝ² := EuclideanSpace.single 0 1

/-- The second standard basis vector. -/
noncomputable abbrev e1 : ℝ² := EuclideanSpace.single 1 1

theorem inner_eq (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_sq_eq (x : ℝ²) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

theorem eq_iff (x y : ℝ²) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

theorem abs_apply_le_norm (x : ℝ²) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem decomp (x : ℝ²) : x = x 0 • e0 + x 1 • e1 := by
  rw [eq_iff]
  simp

/-! ### Comparison with the Euclidean norm -/

theorem exists_le_mul_norm (μ : Seminorm ℝ ℝ²) : ∃ C, 0 ≤ C ∧ ∀ x, μ x ≤ C * ‖x‖ := by
  refine ⟨μ e0 + μ e1, add_nonneg (apply_nonneg μ _) (apply_nonneg μ _), fun x ↦ ?_⟩
  calc μ x = μ (x 0 • e0 + x 1 • e1) := by rw [← decomp]
    _ ≤ μ (x 0 • e0) + μ (x 1 • e1) := map_add_le_add μ _ _
    _ = |x 0| * μ e0 + |x 1| * μ e1 := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖x‖ * μ e0 + ‖x‖ * μ e1 :=
        add_le_add (mul_le_mul_of_nonneg_right (abs_apply_le_norm x 0) (apply_nonneg μ _))
          (mul_le_mul_of_nonneg_right (abs_apply_le_norm x 1) (apply_nonneg μ _))
    _ = (μ e0 + μ e1) * ‖x‖ := by ring

theorem lipschitzWith (μ : Seminorm ℝ ℝ²) :
    ∃ C : NNReal, LipschitzWith C μ := by
  obtain ⟨C, hC0, hC⟩ := exists_le_mul_norm μ
  refine ⟨⟨C, hC0⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub μ x y).trans (hC _)

theorem continuous_seminorm (μ : Seminorm ℝ ℝ²) : Continuous μ := by
  obtain ⟨C, hC⟩ := lipschitzWith μ
  exact hC.continuous

theorem exists_pos_mul_norm_le (hμ : ∀ x, μ x = 0 → x = 0) :
    ∃ c, 0 < c ∧ ∀ x, c * ‖x‖ ≤ μ x := by
  have hne : (sphere (0 : ℝ²) 1).Nonempty := ⟨e0, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : ℝ²) 1).exists_isMinOn hne
    (continuous_seminorm μ).continuousOn
  have hx₀1 : ‖x₀‖ = 1 := by simpa using hx₀
  have hpos : 0 < μ x₀ := by
    refine lt_of_le_of_ne (apply_nonneg μ _) fun h ↦ ?_
    have := hμ x₀ h.symm
    rw [this, norm_zero] at hx₀1
    exact zero_ne_one hx₀1
  refine ⟨μ x₀, hpos, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : ℝ²) 1 := by
    simp [norm_smul, hxn.ne']
  have := hmin hmem
  rw [mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn] at this
  rw [mul_comm]
  calc ‖x‖ * μ x₀ ≤ ‖x‖ * (‖x‖⁻¹ * μ x) := mul_le_mul_of_nonneg_left this hxn.le
    _ = μ x := by field_simp

theorem pos_of_ne_zero (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (hx : x ≠ 0) : 0 < μ x :=
  lt_of_le_of_ne (apply_nonneg μ x) fun h ↦ hx (hμ x h.symm)

/-- The unit ball of `μ` is compact. -/
theorem isCompact_unitBall (hμ : ∀ x, μ x = 0 → x = 0) : IsCompact {q : ℝ² | μ q ≤ 1} := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_le hμ
  refine isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_seminorm μ) continuous_const) ?_
  refine (isBounded_closedBall (x := (0 : ℝ²)) (r := c⁻¹)).subset fun q hq ↦ ?_
  rw [mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hc]
  rw [mem_ofPred_eq] at hq
  linarith [hle q, mul_comm c ‖q‖]

/-! ### Supporting functionals -/

theorem le_iff_forall_le (hμ : ∀ x, μ x = 0 → x = 0) :
    (∀ q, μ q ≤ 1 → ρ q ≤ 1) ↔ ∀ q, ρ q ≤ μ q := by
  constructor
  · intro h q
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    have hpos := pos_of_ne_zero hμ hq
    have h1 : μ ((μ q)⁻¹ • q) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have := h _ h1
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one] at this
    exact this
  · intro h q hq
    exact (h q).trans hq

theorem abs_le_of_le (h : ∀ q, ρ q ≤ μ q) (q : ℝ²) : |ρ q| ≤ μ q := by
  rw [abs_le]
  refine ⟨?_, h q⟩
  have := h (-q)
  rw [map_neg, map_neg_eq_map] at this
  linarith

theorem norm_le_of_le (h : ∀ q, ρ q ≤ μ q) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, μ x ≤ C * ‖x‖) :
    ‖ρ‖ ≤ C :=
  ρ.opNorm_le_bound hC0 fun q ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_le_of_le h q).trans (hC q)

theorem IsSupporting.le (hμ : ∀ x, μ x = 0 → x = 0) (hρ : IsSupporting μ ρ) (q : ℝ²) :
    ρ q ≤ μ q := by
  obtain ⟨p, -, -, hle⟩ := hρ
  exact (le_iff_forall_le hμ).1 hle q

theorem IsSupportAt.le (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (hρ : IsSupportAt μ ρ x)
    (q : ℝ²) : ρ q ≤ μ q :=
  (le_iff_forall_le hμ).1 hρ.1 q

theorem isSupportAt_iff (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} :
    IsSupportAt μ ρ x ↔ (∀ q, ρ q ≤ μ q) ∧ ρ x = μ x := by
  rw [IsSupportAt, le_iff_forall_le hμ]

/-- A supporting functional at a nonzero point is a supporting functional. -/
theorem IsSupportAt.isSupporting (hμ : ∀ x, μ x = 0 → x = 0) {x : ℝ²} (hx : x ≠ 0)
    (hρ : IsSupportAt μ ρ x) : IsSupporting μ ρ := by
  have hpos := pos_of_ne_zero hμ hx
  refine ⟨(μ x)⁻¹ • x, ?_, ?_, hρ.1⟩
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, smul_eq_mul, hρ.2, inv_mul_cancel₀ hpos.ne']

/-- A point of the contact arc is a direction of support. -/
theorem isSupportAt_of_mem_contactArc (hρ : IsSupporting μ ρ)
    {u : ℝ²} (hu : u ∈ contactArc μ ρ) : IsSupportAt μ ρ u :=
  ⟨hρ.choose_spec.2.2, hu.2.symm⟩

theorem mem_contactArc_of_isSupportAt {x : ℝ²} (hx : ‖x‖ = 1) (hρ : IsSupportAt μ ρ x) :
    x ∈ contactArc μ ρ :=
  ⟨hx, hρ.2.symm⟩

theorem IsSupporting.ne_zero (hρ : IsSupporting μ ρ) : ρ ≠ 0 := by
  rintro rfl
  obtain ⟨p, -, hp, -⟩ := hρ
  simp at hp

/-- The contact arc of a supporting functional is nonempty. -/
theorem IsSupporting.contactArc_nonempty (hρ : IsSupporting μ ρ) : (contactArc μ ρ).Nonempty := by
  obtain ⟨p, hp1, hρp, -⟩ := hρ
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
  · simp [norm_smul, hn.ne']
  · rw [map_smul_eq_mul, map_smul, smul_eq_mul, hp1, hρp, Real.norm_eq_abs, abs_inv,
      abs_of_pos hn]

theorem isClosed_contactArc (ρ : ℝ² →L[ℝ] ℝ) : IsClosed (contactArc μ ρ) :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq (continuous_seminorm μ) ρ.continuous)

theorem isCompact_contactArc (ρ : ℝ² →L[ℝ] ℝ) : IsCompact (contactArc μ ρ) :=
  (isCompact_sphere (0 : ℝ²) 1).of_isClosed_subset (isClosed_contactArc ρ)
    fun x hx ↦ by simpa using hx.1

/-! ### Upper semicontinuity of contact arcs -/

theorem tendsto_apply_apply {ι : Type*} {l : Filter ι} {f : ι → ℝ² →L[ℝ] ℝ} {g : ι → ℝ²}
    {τ : ℝ² →L[ℝ] ℝ} {v : ℝ²} (hf : Tendsto f l (𝓝 τ)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun i ↦ f i (g i)) l (𝓝 (τ v)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ²) (F := ℝ)).continuous.tendsto (τ, v)).comp
    (hf.prodMk_nhds hg)

/-- **Upper semicontinuity of contact arcs.** If `ρn → ρ`, then eventually every point of the
contact arc of `ρn` is within `ε` of the contact arc of `ρ`. -/
theorem eventually_forall_mem_contactArc_exists_dist_lt {ρn : ℕ → ℝ² →L[ℝ] ℝ}
    (hlim : Tendsto ρn atTop (𝓝 ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), ∃ u ∈ contactArc μ ρ, dist w u < ε := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop h
  have hP' : ∀ k, ∃ w ∈ contactArc μ (ρn (φ k)), ∀ u ∈ contactArc μ ρ, ε ≤ dist w u := by
    intro k
    have := hP k
    push Not at this
    exact this
  choose w hw hwd using hP'
  have hws : ∀ k, w k ∈ sphere (0 : ℝ²) 1 := fun k ↦ by simpa using (hw k).1
  obtain ⟨w', hw's, ψ, hψ, hconv⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq hws
  have hw'mem : w' ∈ contactArc μ ρ := by
    refine ⟨by simpa using hw's, ?_⟩
    have h1 : Tendsto (fun k ↦ μ (w (ψ k))) atTop (𝓝 (μ w')) :=
      ((continuous_seminorm μ).tendsto w').comp hconv
    have h2 : Tendsto (fun k ↦ ρn (φ (ψ k)) (w (ψ k))) atTop (𝓝 (ρ w')) :=
      tendsto_apply_apply (hlim.comp (hφ.comp hψ).tendsto_atTop) hconv
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ ((hw (ψ k)).2).symm)
  have hd : Tendsto (fun k ↦ dist (w (ψ k)) w') atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 hconv)
  have := (tendsto_order.1 hd).2 ε hε
  obtain ⟨k, hk⟩ := this.exists
  exact absurd (hwd (ψ k) w' hw'mem) (not_le.2 hk)

/-- If the contact arc of `ρ` is a single point `u₀` and `ρn → ρ`, then the contact arcs of the
`ρn` converge uniformly to `u₀`. -/
theorem eventually_forall_mem_contactArc_dist_lt_of_eq_singleton {ρn : ℕ → ℝ² →L[ℝ] ℝ}
    (hlim : Tendsto ρn atTop (𝓝 ρ)) {u₀ : ℝ²} (hS : contactArc μ ρ = {u₀}) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), dist w u₀ < ε := by
  filter_upwards [eventually_forall_mem_contactArc_exists_dist_lt hlim hε] with n hn w hw
  obtain ⟨u, hu, hd⟩ := hn w hw
  rw [hS, mem_singleton_iff] at hu
  rwa [hu] at hd

end AhlbergHoffman.Convex
