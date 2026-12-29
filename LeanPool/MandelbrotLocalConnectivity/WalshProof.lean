/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.ContinuousMap.Polynomial
public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf

/-! # Walsh's theorem for a Jordan disk with analytic boundary

`walsh : HC.Walsh`: polynomials are uniformly dense in the functions that are holomorphic in `U =
χ(𝔻)` and continuous on its closure, where `χ` is univalent on a larger disk. The function `F ∘ χ`
is replaced by `F(χ(r ·))`, `r < 1`,
which is given by a Cauchy integral over `χ(|s| = ρ)`, `ρ > 1`; and `1/(w - z)`, `w ∉ closure U`,
is a uniform limit of polynomials in `z`, since the complement of `closure U` is connected
(Runge). -/

@[expose] public section

open Set Filter Topology Metric Polynomial MeasureTheory
open scoped Real

namespace MLC.HC

section
variable {K : Set ℂ} [CompactSpace K]

/-- the inverse of an element near `1` of a closed subalgebra -/
lemma inv_mem_cl {A : Subalgebra ℂ C(K, ℂ)} (hA : IsClosed (A : Set C(K, ℂ)))
    {a b : C(K, ℂ)} (ha : a ∈ A) (h : ‖1 - a‖ < 1) (hab : a * b = 1) : b ∈ A :=
  by
  have h1 := geom_series_mul_neg (1 - a) h
  have h2 : b = ∑' i : ℕ, (1 - a) ^ i :=
    by
    rw [sub_sub_cancel] at h1
    calc
      b = ((∑' i : ℕ, (1 - a) ^ i) * a) * b := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, hab, mul_one]
  rw [h2]
  exact
    hA.mem_of_tendsto (summable_geometric_of_norm_lt_one h).hasSum
      (Eventually.of_forall fun s =>
        A.sum_mem fun i _ => A.pow_mem (A.sub_mem A.one_mem ha) i)

/-- `z ↦ 1/(w - z)` on `K` -/
noncomputable def cinv (w : ℂ) (hw : w ∉ K) : C(K, ℂ) :=
  ⟨fun z => (w - z)⁻¹,
    (continuous_const.sub continuous_subtypeVal).inv₀ fun z h =>
      hw (by rw [sub_eq_zero.1 (show w - (z : ℂ) = 0 from h)]; exact z.property)⟩

/-- `z ↦ w - z` on `K` -/
def clin (w : ℂ) : C(K, ℂ) := ⟨fun z => w - z, continuous_const.sub continuous_subtypeVal⟩

omit [CompactSpace K] in
lemma clin_mul_cinv {w : ℂ} (hw : w ∉ K) : clin w * cinv w hw = 1 := by
  ext z
  exact mul_inv_cancel₀ fun h => hw (by rw [sub_eq_zero.1 (show w - (z : ℂ) =
                                          0 from h)]; exact z.property)

variable (K) in
/-- the closure of the polynomials in `C(K)` -/
noncomputable def PA : Subalgebra ℂ C(K, ℂ) := (polynomialFunctions K).topologicalClosure

lemma PA_closed : IsClosed (PA K : Set C(K, ℂ)) := Subalgebra.isClosed_topologicalClosure _

lemma clin_mem (w : ℂ) : clin w ∈ PA K := by
  refine Subalgebra.le_topologicalClosure _ ?_
  rw [← SetLike.mem_coe, polynomialFunctions_coe]
  exact ⟨C w - X, by ext z; simp [clin]⟩

/-- the set of poles that can be used is open -/
lemma pole_near {w : ℂ} (hw : w ∉ K) (h : cinv w hw ∈ PA K) :
    ∃ δ > 0, ∀ v, dist v w < δ → ∀ hv : v ∉ K, cinv v hv ∈ PA K :=
  by
  refine ⟨(‖cinv w hw‖ + 1)⁻¹, by positivity, fun v hvw hv => ?_⟩
  have h1 : clin v * cinv w hw ∈ PA K := (PA K).mul_mem (clin_mem v) h
  have h2 : 1 - clin v * cinv w hw = (w - v) • cinv w hw := by
    rw [← clin_mul_cinv hw, ← sub_mul]; ext z; simp [clin]
  have h3 : ‖1 - clin v * cinv w hw‖ < 1 :=
    by
    rw [h2, norm_smul, ← dist_eq_norm, dist_comm]
    have h4 : 0 < ‖cinv w hw‖ + 1 := by positivity
    calc
      dist v w * ‖cinv w hw‖ ≤ dist v w * (‖cinv w hw‖ + 1) := by gcongr; linarith
      _ < (‖cinv w hw‖ + 1)⁻¹ * (‖cinv w hw‖ + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ h4.ne'
  have h5 : (clin v * cinv w hw) * (clin w * cinv v hv) = 1 := by
    calc
      _ = (clin w * cinv w hw) * (clin v * cinv v hv) := by ring
      _ = 1 := by rw [clin_mul_cinv, clin_mul_cinv, one_mul]
  have h6 := inv_mem_cl PA_closed h1 h3 h5
  have h7 : cinv v hv = cinv w hw * (clin w * cinv v hv) := by
    rw [← mul_assoc, mul_comm (cinv w hw), clin_mul_cinv, one_mul]
  rw [h7]; exact (PA K).mul_mem h h6

/-- far away poles can be used -/
lemma pole_far : ∃ w, ∃ hw : w ∉ K, cinv w hw ∈ PA K :=
  by
  obtain ⟨r, hr⟩ :=
    (isCompact_iff_compactSpace.2
          (inferInstance : CompactSpace K)).isBounded.subset_closedBall
      (0 : ℂ)
  set w : ℂ := ((|r| + 1 : ℝ) : ℂ) with hw0
  have hn : ‖w‖ = |r| + 1 := by
    rw [hw0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw1 : w ≠ 0 := fun h => by rw [h, norm_zero] at hn; have := abs_nonneg r; linarith
  have hw : w ∉ K := fun h => by
    have := mem_closedBall_zero_iff.1 (hr h); rw [hn] at this; have := le_abs_self r; linarith
  refine ⟨w, hw, ?_⟩
  have h1 : w⁻¹ • clin w ∈ PA K := (PA K).smul_mem (clin_mem w) _
  have h2 : ‖(1 : C(K, ℂ)) - w⁻¹ • clin w‖ < 1 :=
    by
    rw [ContinuousMap.norm_lt_iff _ one_pos]
    intro z
    have h3 : (1 - w⁻¹ • clin w : C(K, ℂ)) z = w⁻¹ * z := by simp [clin]; field_simp; ring
    rw [h3, norm_mul, norm_inv, hn, inv_mul_lt_one₀ (by positivity)]
    have := mem_closedBall_zero_iff.1 (hr z.property); have := le_abs_self r; linarith
  have h4 : (w⁻¹ • clin w) * (w • cinv w hw) = 1 := by
    rw [smul_mul_smul_comm, clin_mul_cinv, inv_mul_cancel₀ hw1, one_smul]
  have h5 := (PA K).smul_mem (inv_mem_cl PA_closed h1 h2 h4) w⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hw1, one_smul] at h5

/-- the poles that cannot be used, together with `K`, form an open set as soon as they contain a
ring around `K` -/
lemma pole_all {N : Set ℂ} (hNo : IsOpen N) (hKN : K ⊆ N) (hN : IsPreconnected (N \ K))
    : ∀ w ∈ N \ K, ∀ hw : w ∉ K, cinv w hw ∈ PA K := by
  have hK : IsClosed K := (isCompact_iff_compactSpace.2 (inferInstance : CompactSpace K)).isClosed
  set S : Set ℂ := {w | ∃ hw : w ∉ K, cinv w hw ∈ PA K}
  set B : Set ℂ := {w | ∃ hw : w ∉ K, cinv w hw ∉ PA K}
  have hS : IsOpen S := isOpen_iff.2 fun w ⟨hw, h⟩ => by
    obtain ⟨δ, h1, h2⟩ := pole_near hw h
    obtain ⟨η, h3, h4⟩ := isOpen_iff.1 hK.isOpen_compl w hw
    exact ⟨min δ η, lt_min h1 h3, fun v hv => ⟨h4 (ball_subset_ball (min_le_right _ _) hv),
        h2 v (hv.trans_le (min_le_left _ _)) _⟩⟩
  have hBS : B = Kᶜ \ S := by
    ext w; exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun ⟨_, h'⟩ => h h'⟩, fun ⟨hw, h⟩ => ⟨hw, fun h' => h ⟨hw,
        h'⟩⟩⟩
  have hB : IsOpen B := isOpen_iff.2 fun w ⟨hw, h⟩ => by
    obtain ⟨η, h3, h4⟩ := isOpen_iff.1 hK.isOpen_compl w hw
    -- a usable pole `v` very near `w` would make `w` usable: `‖cinv v‖ ≤ 2/η`
    refine ⟨min (η / 2) (η / 8), by positivity, fun v hv => ?_⟩
    have hv1 : dist v w < η / 2 := hv.trans_le (min_le_left _ _)
    have hv2 : dist v w < η / 8 := hv.trans_le (min_le_right _ _)
    have hvK : v ∉ K := h4 (hv1.trans (by linarith))
    refine ⟨hvK, fun hc => h ?_⟩
    have h5 : ‖cinv v hvK‖ ≤ 2 / η := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
      have h6 : η ≤ dist (z : ℂ) w := not_lt.1 fun h7 => h4 h7 z.property
      have h7 : η / 2 ≤ ‖v - z‖ := by
        have := dist_triangle_left (z : ℂ) w v; rw [← dist_eq_norm]; linarith
      change ‖(v - z)⁻¹‖ ≤ _
      rw [norm_inv, ← inv_div]; exact inv_anti₀ (by positivity) h7
    have h8 : clin w * cinv v hvK ∈ PA K := (PA K).mul_mem (clin_mem w) hc
    have h9 : 1 - clin w * cinv v hvK = (v - w) • cinv v hvK := by
      rw [← clin_mul_cinv hvK, ← sub_mul]; ext z; simp [clin]
    have h10 : ‖1 - clin w * cinv v hvK‖ < 1 := by
      rw [h9, norm_smul, ← dist_eq_norm]
      calc dist v w * ‖cinv v hvK‖ ≤ η / 8 * (2 / η) := by gcongr
        _ < 1 := by field_simp; norm_num
    have h11 : (clin w * cinv v hvK) * (clin v * cinv w hw) = 1 := by
      calc _ = (clin v * cinv v hvK) * (clin w * cinv w hw) := by ring
        _ = 1 := by rw [clin_mul_cinv, clin_mul_cinv, one_mul]
    have h12 : cinv w hw = cinv v hvK * (clin v * cinv w hw) := by
      rw [← mul_assoc, mul_comm (cinv v hvK), clin_mul_cinv, one_mul]
    rw [h12]; exact (PA K).mul_mem hc (inv_mem_cl PA_closed h8 h10 h11)
  intro w hw hwK
  by_contra hn
  have hdisj : ∀ x, x ∈ S → x ∈ B → False := fun x h1 h2 => (hBS ▸ h2).2 h1
  have hring : N \ K ⊆ B := by
    refine hN.subset_right_of_subset_union hS hB (disjoint_left.2 hdisj) (fun x hx => ?_) ⟨w, hw,
        hwK, hn⟩
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr (hBS ▸ ⟨hx.2, h⟩)
  have hopen : IsOpen (B ∪ K) := by
    have : B ∪ K = B ∪ N := Subset.antisymm (union_subset_union_right _ hKN) (union_subset
        subset_union_left fun x hx => by
      by_cases h : x ∈ K
      · exact Or.inr h
      · exact Or.inl (hring ⟨hx, h⟩))
    rw [this]; exact hB.union hNo
  obtain ⟨v, hv, hv'⟩ := pole_far (K := K)
  have := isPreconnected_univ.subset_left_of_subset_union hS hopen (disjoint_left.2 fun x h1 h2 =>
      h2.elim (hdisj x h1) h1.1)
    (fun x _ => by
      by_cases h : x ∈ K
      · exact Or.inr (Or.inr h)
      · by_cases h' : x ∈ S
        · exact Or.inl h'
        · exact Or.inr (Or.inl (hBS ▸ ⟨h, h'⟩))) ⟨v, mem_univ _, hv, hv'⟩
  exact hdisj w (this (mem_univ _)) ⟨hwK, hn⟩

/-- an integral of elements of the closure of the polynomials lies in it -/
lemma integral_mem_PA {Ψ : ℝ → C(K, ℂ)} (hc : Continuous Ψ) (h : ∀ θ, Ψ θ ∈ PA K)
    (a b : ℝ) : ∫ θ in a..b, Ψ θ ∈ PA K :=
  by
  let V : Submodule ℂ C(K, ℂ) := Subalgebra.toSubmodule (PA K)
  have : CompleteSpace V := (PA_closed (K := K)).completeSpace_coe
  let Ψ' : ℝ → V := fun θ => ⟨Ψ θ, h θ⟩
  have hc' : Continuous Ψ' := hc.subtype_mk _
  have h1 :=
    V.subtypeL.intervalIntegral_comp_comm (hc'.intervalIntegrable (μ := volume) a b)
  have h2 : ∫ θ in a..b, Ψ θ = V.subtypeL (∫ θ in a..b, Ψ' θ) := h1
  rw [h2]; exact (∫ θ in a..b, Ψ' θ).property

end

/-- a ring in the disk of radius `R` is connected -/
lemma ring_conn {R : ℝ} : IsPreconnected (ball (0 : ℂ) R \ closedBall 0 1) :=
  by
  have h1 :
    ball (0 : ℂ) R \ closedBall 0 1 =
      (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo 1 R ×ˢ univ) :=
    by
    ext z
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
      mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨‖z‖, z.arg, ⟨h2, h1⟩, by simp [circleMap]⟩
    · rintro ⟨a, b, ⟨h1, h2⟩, rfl⟩
      rw [norm_circleMap_zero, abs_of_pos (by linarith)]; exact ⟨h2, h1⟩
  rw [h1]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap; fun_prop

/-- the image of a neighborhood under a univalent map is a neighborhood -/
lemma open_img {χ : ℂ → ℂ} {R : ℝ} (hχ : DifferentiableOn ℂ χ (ball 0 R))
    (hi : InjOn χ (ball 0 R)) {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) : χ '' ball 0 R ∈ 𝓝 (χ s) :=
  by
  have h1 : AnalyticAt ℂ χ s := hχ.analyticAt (isOpen_ball.mem_nhds hs)
  have h2 :=
    h1.hasStrictDerivAt.map_nhds_eq (Koebe.deriv_ne_zero_of_injOn isOpen_ball hχ hi hs)
  rw [← h2]; exact image_mem_map (isOpen_ball.mem_nhds hs)

/-- **Walsh's theorem** for disks with analytic boundary -/
theorem walsh : Walsh := by
  rintro U ⟨χ, R, hR, hχ, hi, rfl⟩ F hF ε hε
  have hcb : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hχc : ContinuousOn χ (closedBall 0 1) := hχ.continuousOn.mono hcb
  set K : Set ℂ := χ '' closedBall 0 1 with hKdef
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hχc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hcl : closure (χ '' ball 0 1) = K := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hKc.isClosed) ?_
    rw [hKdef, ← closure_ball (0 : ℂ) one_ne_zero]
    exact ContinuousOn.image_closure (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hNo : IsOpen (χ '' ball 0 R) := isOpen_iff_mem_nhds.2 fun _ ⟨s, hs, e⟩ => e ▸ open_img hχ hi
    hs
  have hNK : χ '' ball 0 R \ K = χ '' (ball 0 R \ closedBall 0 1) := (hi.image_sdiff_subset
    hcb).symm
  have hpole := pole_all hNo (image_mono hcb) (by
    rw [hNK]
    exact ring_conn.image _ (hχ.continuousOn.mono sdiff_subset))
  -- step 1: `F ∘ χ` and `F ∘ χ ∘ (r ·)` are close
  have hFχ : ContinuousOn (F ∘ χ) (closedBall 0 1) := (hF.continuousOn.mono (hcl ▸ subset_rfl)).comp
    hχc (mapsTo_image _ _)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0 : ℂ)
    1).uniformContinuousOn_of_continuous hFχ) (ε / 2) (half_pos hε)
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, max 0 (1 - δ) < r ∧ r < 1 := exists_between (max_lt one_pos (by
    linarith))
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr1
  have hrδ : 1 - r < δ := by linarith [(le_max_right 0 (1 - δ)).trans_lt hr1]
  obtain ⟨ρ', hρ1, hρ2⟩ : ∃ ρ' : ℝ, 1 < ρ' ∧ ρ' < min R r⁻¹ := exists_between (lt_min hR
    ((one_lt_inv₀ hr0).2 hr2))
  obtain ⟨ρ, hρ3, hρ4⟩ := exists_between hρ1
  have hρ'R : ball (0 : ℂ) ρ' ⊆ ball 0 R := ball_subset_ball (hρ2.le.trans (min_le_left _ _))
  have hrball : ∀ s ∈ ball (0 : ℂ) ρ', (r : ℂ) * s ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖s‖ < r * r⁻¹ := by gcongr; exact hs.trans (hρ2.trans_le (min_le_right _ _))
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  set G : ℂ → ℂ := fun s => F (χ (r * s)) * deriv χ s with hG
  have hGd : DifferentiableOn ℂ G (ball 0 ρ') := by
    refine DifferentiableOn.mul ?_ ((hχ.deriv isOpen_ball).mono hρ'R)
    exact (hF.differentiableOn.comp (hχ.mono (ball_subset_ball hR.le)) (mapsTo_image _ _)).comp (by
      fun_prop) hrball
  have hcirc : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) ρ' ∧ circleMap 0 ρ θ ∉ closedBall (0 : ℂ) 1 :=
    fun θ => by
    rw [mem_ball_zero_iff, mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (by linarith)];
      exact ⟨hρ4, not_le.2 hρ3⟩
  have hwN : ∀ θ, χ (circleMap 0 ρ θ) ∈ χ '' ball 0 R \ K := fun θ => by
    rw [hNK]; exact ⟨_, ⟨hρ'R (hcirc θ).1, (hcirc θ).2⟩, rfl⟩
  -- step 2: the Cauchy integral
  set c : ℝ → ℂ := fun θ => (2 * π * Complex.I)⁻¹ * (deriv (circleMap 0 ρ) θ * G (circleMap 0 ρ θ))
    with hc
  have hcc : Continuous c := by
    have h1 : Continuous fun θ => G (circleMap 0 ρ θ) := hGd.continuousOn.comp_continuous
      (continuous_circleMap 0 ρ) fun θ => (hcirc θ).1
    have h2 : Continuous (deriv (circleMap 0 ρ)) := by
      rw [show deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I from funext fun θ =>
        deriv_circleMap 0 ρ θ]
      exact (continuous_circleMap 0 ρ).mul continuous_const
    exact continuous_const.mul (h2.mul h1)
  have hχcirc : Continuous fun θ => χ (circleMap 0 ρ θ) := (hχ.continuousOn.mono
    hρ'R).comp_continuous (continuous_circleMap 0 ρ) fun θ => (hcirc θ).1
  let Ψ : ℝ → C(K, ℂ) := fun θ => c θ • cinv (χ (circleMap 0 ρ θ)) (hwN θ).2
  have hΨ : Continuous Ψ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : ℝ × K => c p.1 * (χ (circleMap 0 ρ p.1) - p.2)⁻¹
    refine (hcc.comp continuous_fst).mul (((hχcirc.comp continuous_fst).sub
      (continuous_subtypeVal.comp continuous_snd)).inv₀ fun p h => ?_)
    exact (hwN p.1).2 (by rw [show χ (circleMap 0 ρ p.1) =
                            p.2 from sub_eq_zero.1 h]; exact p.2.property)
  have hmem : ∫ θ in (0 : ℝ)..2 * π, Ψ θ ∈ PA K := integral_mem_PA hΨ (fun θ => (PA K).smul_mem
    (hpole _ (hwN θ) _) _) _ _
  have hval : ∀ ζ (hζ : ζ ∈ closedBall (0 : ℂ) 1), (∫ θ in (0 : ℝ)..2 * π, Ψ θ) ⟨χ ζ, ζ, hζ, rfl⟩ =
    F (χ (r * ζ)) := fun ζ hζ => by
    have hζ' : ζ ∈ ball (0 : ℂ) ρ := closedBall_subset_ball hρ3 hζ
    have hζ2 : ζ ∈ ball (0 : ℂ) ρ' := ball_subset_ball hρ4.le hζ'
    have hdn : ∀ s ∈ ball (0 : ℂ) ρ', dslope χ ζ s ≠ 0 := fun s hs => by
      by_cases h : s = ζ
      · rw [h, dslope_same]; exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hχ hi (hρ'R hζ2)
      · rw [dslope_of_ne _ h, slope_def_field]
        exact div_ne_zero (sub_ne_zero.2 fun h' => h (hi (hρ'R hs) (hρ'R hζ2) h')) (sub_ne_zero.2 h)
    have hk : DifferentiableOn ℂ (fun s => G s / dslope χ ζ s) (ball 0 ρ') :=
      hGd.div (((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hζ2)).2 (hχ.mono hρ'R))) hdn
    have h1 : DiffContOnCl ℂ (fun s => G s / dslope χ ζ s) (ball 0 ρ) :=
      ⟨hk.mono (ball_subset_ball hρ4.le), hk.continuousOn.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball hρ4))⟩
    have h2 := h1.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hζ'
    have h3 : G ζ / dslope χ ζ ζ = F (χ (r * ζ)) := by
      rw [dslope_same, hG]; exact mul_div_cancel_right₀ _ (Koebe.deriv_ne_zero_of_injOn isOpen_ball
        hχ hi (hρ'R hζ2))
    rw [h3] at h2
    have h4 := (ContinuousMap.evalCLM ℂ (⟨χ ζ, ζ, hζ, rfl⟩ : K)).intervalIntegral_comp_comm
      (hΨ.intervalIntegrable (μ := volume) 0 (2 * π))
    refine h4.symm.trans (Eq.trans ?_ h2)
    rw [circleIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hne : circleMap 0 ρ θ ≠ ζ := fun h => (hcirc θ).2 (h ▸ hζ)
    have hne2 : χ (circleMap 0 ρ θ) - χ ζ ≠ 0 := sub_ne_zero.2 fun h => hne (hi (hρ'R (hcirc θ).1)
      (hρ'R hζ2) h)
    change c θ * (χ (circleMap 0 ρ θ) - χ ζ)⁻¹ = _
    rw [hc]
    simp only [smul_eq_mul]
    rw [dslope_of_ne _ hne, slope_def_field]
    have hne3 : circleMap 0 ρ θ - ζ ≠ 0 := sub_ne_zero.2 hne
    field_simp
  -- step 3: a polynomial
  have h1 : (∫ θ in (0 : ℝ)..2 * π, Ψ θ) ∈ closure (polynomialFunctions K : Set C(K, ℂ)) := hmem
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 h1 (ε / 2) (half_pos hε)
  rw [polynomialFunctions_coe] at hq
  obtain ⟨P, rfl⟩ := hq
  refine ⟨P, fun z hz => ?_⟩
  rw [hcl] at hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  have h2 : dist (F (χ ζ)) (F (χ (r * ζ))) < ε / 2 := by
    have hζ1 := mem_closedBall_zero_iff.1 hζ
    refine hu ζ hζ (r * ζ) (ball_subset_closedBall (hrball ζ (closedBall_subset_ball hρ1 hζ))) ?_
    rw [dist_eq_norm, show ζ - r * ζ = ((1 - r : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc (1 - r) * ‖ζ‖ ≤ (1 - r) * 1 := by gcongr
      _ < δ := by linarith
  have h3 : dist (F (χ (r * ζ))) (P.eval (χ ζ)) < ε / 2 := by
    rw [← hval ζ hζ]
    exact ((ContinuousMap.dist_lt_iff (half_pos hε)).1 hd ⟨χ ζ, ζ, hζ, rfl⟩)
  rw [← dist_eq_norm]
  linarith [dist_triangle (F (χ ζ)) (F (χ (r * ζ))) (P.eval (χ ζ))]

end MLC.HC
