/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.SideIdentities

/-!
# Exact level data from the ramp identities

Identify the action against zero-trace tests, the masses on the two
levels, and the level datum at each fixed height.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-- The exact identity of a Lipschitz `h` constant off `(-k, k)` whose composition with `T_k u`
is the value of some `y ∈ W^{1,p}_0(Ω)`: the level datum action on `y` and the product identity
with factor `1` give `∫ h(T_k U) dα = ∫ h(T_k U) dμd + h(k) μp(Ω) - h(-k) μm(Ω)`. -/
theorem DL1_exact {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h) (hhM : ∀ t : ℝ, k ≤ t → h t = h k)
    (hhm : ∀ t : ℝ, t ≤ -k → h t = h (-k)) (y : SobolevSpace Ω p)
    (hy0 : y ∈ zeroTraceSubspace Ω p)
    (hyv : y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (trunc k hk (u x)))) :
    ∫ᵛ x, h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) ∂<•α =
      (∫ᵛ x, h ((max ((-k : ℝ) : EReal) (min (k : EReal) (U (x : Fin n → ℝ)))).toReal) ∂<•μd) +
        h k * (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ -
        h (-k) * (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
  obtain ⟨v, -, hvv, hvg, -⟩ := hP.1.2.2.2.2 k hk
  obtain ⟨hyb, hyg⟩ := DL1_test_one hΩ hk v hvv hvg hh y hyv
  have hL := fun w hw0 hwb wt hwt hwtw => (hαw w hw0 hwb wt hwt hwtw).1
  obtain ⟨-, hEα⟩ := DL1_action hP.1 α hαd
    (fun w => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    (fun w hw0 hwb wt hwt hwtw => ⟨hL w hw0 hwb wt hwt hwtw,
      (hαw w hw0 hwb wt hwt hwtw).2.2⟩)
    hk hh.continuous (ψ := fun _ => (1 : ℝ)) continuous_const y hy0 hyb
    (hyv.mono fun x hx => by
      rw [hx]
      simp only [mul_one])
  simp only [mul_one] at hEα
  -- the pairing of the flux with `Dy`
  have hpt : (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
      (WithLp.ofLp (y.grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => deriv h (u x) * dot (a x (G x)) (G x) := by
    filter_upwards [hyg] with x hx
    rw [hx]
    by_cases hxk : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hxk),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hxk), DL1_trunc_of_abs_lt hk hxk,
        PLaplace.dot_smul]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hxk),
        deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hxk)]
      simp [dot]
  -- the product identity with the factor `1`
  obtain ⟨-, -, -, hE2⟩ := DL1_prod_apply hP hk hh hhM hhm (ψ := fun _ => (1 : ℝ))
    contDiff_const (C := 1) (fun _ => by simp) (fun _ => by simp)
    ⟨y, hy0, hyv.mono fun x hx => by
      rw [hx]
      simp only [comp_trunc_eq_of_constOutside hk hhM hhm, mul_one]⟩
  have hz : (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x))
      (fun i => fderiv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) x (Pi.single i 1))) = 0 := by
    simp [dot]
  rw [hz, add_zero] at hE2
  simp only [integral_const, smul_eq_mul, mul_one] at hE2
  rw [hEα, integral_congr_ae hpt, hE2]

/-- A truncation is idempotent. -/
theorem DL1_trunc_trunc {k : ℝ} (hk : 0 < k) (t : ℝ) :
    trunc k hk (trunc k hk t) = trunc k hk t := by
  have h := DL1_abs_trunc_le hk t
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold trunc at h1 h2 ⊢
  rw [min_eq_left h2, max_eq_right h1]

/-- The truncation is `1`-Lipschitz. -/
theorem DL1_lipschitz_trunc {k : ℝ} (hk : 0 < k) : LipschitzWith 1 (trunc k hk) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  unfold trunc
  have h1 := abs_max_sub_max_le_abs (min s k) (min t k) (-k)
  have h2 := abs_min_sub_min_le_max s k t k
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
  rw [max_comm (-k), max_comm (-k)]
  exact h1.trans h2

/-- The level masses at one height: `βp(Ω) = μd{U ≥ k} + μp(Ω)` and `βm(Ω) = -μd{U ≤ -k} + μm(Ω)`,
from the exact identities with `h = T_k / k` and `h = (T_k / k)²`. -/
theorem DL1_masses {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
        Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
          (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    (hin : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} =
      μd.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)}) :
    α {x | (k : EReal) ≤ U (x : Fin n → ℝ)} =
        μd {x | (k : EReal) ≤ U (x : Fin n → ℝ)} +
          (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ ∧
      α {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} =
        μd {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} -
          (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
  have hU : Measurable U := hP.1.2.2.1
  have hUX : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => U (x : Fin n → ℝ)) :=
    hU.comp measurable_subtypeVal
  have mS0 : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} :=
    (measurableSet_lt measurable_const hUX).inter (measurableSet_lt hUX measurable_const)
  obtain ⟨v, hv0, hvv, -, -⟩ := hP.1.2.2.2.2 k hk
  -- the general relation for one admissible `h`
  have key : ∀ (h : ℝ → ℝ) (K : NNReal), LipschitzWith K h → (∀ t : ℝ, k ≤ t → h t = h k) →
      (∀ t : ℝ, t ≤ -k → h t = h (-k)) → ∀ y : SobolevSpace Ω p, y ∈ zeroTraceSubspace Ω p →
      y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (trunc k hk (u x))) →
      h k * α {x | (k : EReal) ≤ U (x : Fin n → ℝ)} +
        h (-k) * α {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} =
      h k * μd {x | (k : EReal) ≤ U (x : Fin n → ℝ)} +
        h (-k) * μd {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} +
        h k * (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ -
        h (-k) * (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
    intro h K hh hhM hhm y hy0 hyv
    have hE := DL1_exact hP hk α hαd hαw hh hhM hhm y hy0 hyv
    rw [DL1_vint_split hU α hk hh, DL1_vint_split hU μd hk hh,
      VectorMeasure.integral_indicator mS0, VectorMeasure.integral_indicator mS0, hin] at hE
    linarith
  -- `h = T_k / k`
  have hh1 : LipschitzWith (1 * (Real.toNNReal k⁻¹)) (fun t => trunc k hk t * k⁻¹) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos (inv_pos.2 hk), one_mul,
      Real.coe_toNNReal _ (inv_pos.2 hk).le, mul_comm]
    have := (DL1_lipschitz_trunc hk).dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.2 hk).le
  have hM1 : ∀ t : ℝ, k ≤ t → trunc k hk t * k⁻¹ = trunc k hk k * k⁻¹ := fun t ht => by
    unfold trunc
    rw [min_eq_right ht, min_self]
  have hm1 : ∀ t : ℝ, t ≤ -k → trunc k hk t * k⁻¹ = trunc k hk (-k) * k⁻¹ := fun t ht => by
    unfold trunc
    rw [min_eq_left (by linarith), max_eq_left ht, min_eq_left (by linarith), max_self]
  have hk1 : trunc k hk k * k⁻¹ = 1 := by
    unfold trunc
    rw [min_self, max_eq_right (by linarith), mul_inv_cancel₀ hk.ne']
  have hk1' : trunc k hk (-k) * k⁻¹ = -1 := by
    unfold trunc
    rw [min_eq_left (by linarith), max_self, neg_mul, mul_inv_cancel₀ hk.ne']
  set y₁ : SobolevSpace Ω p := k⁻¹ • v with hy₁
  have hy₁0 : y₁ ∈ zeroTraceSubspace Ω p := Submodule.smul_mem _ _ hv0
  have hy₁v : y₁.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc k hk (trunc k hk (u x)) * k⁻¹) := by
    have e : y₁.value = k⁻¹ • v.value := rfl
    filter_upwards [Lp.coeFn_smul k⁻¹ v.value, hvv] with x h1 h2
    rw [e, h1, Pi.smul_apply, h2, smul_eq_mul, DL1_trunc_trunc hk, mul_comm]
  have E1 := key _ _ hh1 hM1 hm1 y₁ hy₁0 hy₁v
  rw [hk1, hk1'] at E1
  -- `h = (T_k / k)²`
  have hy₁b : MemLp y₁.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hy₁v.mono fun x hx => by
      beta_reduce at hx
      rw [hx, Real.norm_eq_abs, DL1_trunc_trunc hk, abs_mul, abs_of_pos (inv_pos.2 hk)]
      calc |trunc k hk (u x)| * k⁻¹ ≤ k * k⁻¹ :=
            mul_le_mul_of_nonneg_right (DL1_abs_trunc_le hk _) (inv_pos.2 hk).le
        _ = 1 := mul_inv_cancel₀ hk.ne')
  obtain ⟨y₂, hy₂⟩ := mul_memW10_of_bounded ⟨y₁, hy₁0⟩ y₁ hy₁b hy₁b
  have hh2 : ∃ K : NNReal, LipschitzWith K (fun t => (trunc k hk t * k⁻¹) * (trunc k hk t *
      k⁻¹)) := by
    refine ⟨2 * (1 * Real.toNNReal k⁻¹), LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    have hb : ∀ r : ℝ, |trunc k hk r * k⁻¹| ≤ 1 := fun r => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hk)]
      calc |trunc k hk r| * k⁻¹ ≤ k * k⁻¹ :=
            mul_le_mul_of_nonneg_right (DL1_abs_trunc_le hk _) (inv_pos.2 hk).le
        _ = 1 := mul_inv_cancel₀ hk.ne'
    have h1 := hh1.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at h1 ⊢
    have e : trunc k hk s * k⁻¹ * (trunc k hk s * k⁻¹) - trunc k hk t * k⁻¹ * (trunc k hk t * k⁻¹)
        = (trunc k hk s * k⁻¹ - trunc k hk t * k⁻¹) * (trunc k hk s * k⁻¹ + trunc k hk t * k⁻¹)
            := by
      ring
    rw [e, abs_mul]
    have h2 : |trunc k hk s * k⁻¹ + trunc k hk t * k⁻¹| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hb s, hb t])
    push_cast
    calc |trunc k hk s * k⁻¹ - trunc k hk t * k⁻¹| * |trunc k hk s * k⁻¹ + trunc k hk t * k⁻¹|
        ≤ (↑(1 * Real.toNNReal k⁻¹) * |s - t|) * 2 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  obtain ⟨K2, hK2⟩ := hh2
  have hy₂v : y₂.val.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => (trunc k hk (trunc k hk (u x)) * k⁻¹) * (trunc k hk (trunc k hk (u x)) * k⁻¹)) := by
    filter_upwards [hy₂.1, hy₁v] with x h1 h2
    rw [h1, h2]
  have E2 := key _ _ hK2 (fun t ht => by rw [hM1 t ht]) (fun t ht => by rw [hm1 t ht]) y₂.val
      y₂.property
    hy₂v
  rw [hk1, hk1'] at E2
  constructor <;> linarith

/-- The decomposition of a signed measure along the band `{-k < U < k}` and its two sides. -/
private theorem DL1_eq_restrict_band_add {X : Type*} [MeasurableSpace X] (α : SignedMeasure X)
    {U : X → EReal} {k : ℝ} (hk : 0 < k)
    (m0 : MeasurableSet {x | ((-k : ℝ) : EReal) < U x ∧ U x < (k : EReal)})
    (mSup : MeasurableSet {x | (k : EReal) ≤ U x})
    (mSdn : MeasurableSet {x | U x ≤ ((-k : ℝ) : EReal)}) :
    α = α.restrict {x | ((-k : ℝ) : EReal) < U x ∧ U x < (k : EReal)} +
      (α.restrict {x | (k : EReal) ≤ U x} + α.restrict {x | U x ≤ ((-k : ℝ) : EReal)}) := by
  have hc : {x | ((-k : ℝ) : EReal) < U x ∧ U x < (k : EReal)}ᶜ =
      {x | (k : EReal) ≤ U x} ∪ {x | U x ≤ ((-k : ℝ) : EReal)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_and_or, not_lt]
    tauto
  have hdisj : Disjoint {x | (k : EReal) ≤ U x} {x | U x ≤ ((-k : ℝ) : EReal)} :=
    Set.disjoint_left.2 fun x h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      have := EReal.coe_le_coe_iff.1 (h1.trans h2)
      linarith
  rw [← VectorMeasure.restrict_union hdisj mSup mSdn, ← hc,
    VectorMeasure.restrict_add_restrict_compl m0]

section LevelOfSignedMeasure

variable {n : ℕ} {hn : 2 ≤ n}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    {α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hαψ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
        Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable ({x | |u x| < k}.indicator (fun x => dot (a x (G x))
            (fun i => fderiv ℝ ψ x (Pi.single i 1)))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, ψ (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | |u x| < k}.indicator (fun x => dot (a x (G x))
            (fun i => fderiv ℝ ψ x (Pi.single i 1))) x)
    (hαd : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
        IsPolar p (Subtype.val '' E) → α.totalVariation E = 0)
    (hαw : ∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
        MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
          α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
          Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
            (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
            dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x)))
    (mS0 : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)})
    (mSup : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) ≤ U (x : Fin n → ℝ)})
    (mSdn : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)})
    (mEup : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = (k : EReal)})
    (mEdn : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)})

include hν hP hk hcoer hαψ hαd hαw mS0 mSup mSdn mEup mEdn

private theorem DL1_level_of_signed_measure
    (hin : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ)
      ∧ U (x : Fin n → ℝ) < (k : EReal)} = μd.restrict {x : ↥(Problem.dirichlet.carrier Ω) | ((-k
      : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)})
    (hupE : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)} =
      α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)})
    (hdnE : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} =
      α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}) :
    ∃ βp βm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
        IsPolar p (Subtype.val '' E) →
          (βp : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0 ∧
          (βm : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0) ∧
      (βp : Measure ↥(Problem.dirichlet.carrier Ω))
        {x | U (x : Fin n → ℝ) ≠ (k : EReal)} = 0 ∧
      (βm : Measure ↥(Problem.dirichlet.carrier Ω))
        {x | U (x : Fin n → ℝ) ≠ ((-k : ℝ) : EReal)} = 0 ∧
      (∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
        MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
          Integrable ({x | |u x| < k}.indicator
              (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            (μd.restrict {x | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
              U (x : Fin n → ℝ) < (k : EReal)}).Integrable (fun x => wt (x : Fin n → ℝ)) ∧
            Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
              (βp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
            Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
              (βm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
                (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) x =
              (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(μd.restrict {x | ((-k : ℝ) : EReal) <
                  U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)})) +
                (∫ x, wt (x : Fin n → ℝ) ∂(βp : Measure ↥(Problem.dirichlet.carrier Ω))) -
                ∫ x, wt (x : Fin n → ℝ) ∂(βm : Measure ↥(Problem.dirichlet.carrier Ω))) ∧
      (∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
        ∫ x, ψ (x : Fin n → ℝ) ∂(βp : Measure ↥(Problem.dirichlet.carrier Ω)) =
          (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator
            (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd) +
            (∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
            ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ u x}.indicator
              (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
      (∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
        ∫ x, ψ (x : Fin n → ℝ) ∂(βm : Measure ↥(Problem.dirichlet.carrier Ω)) =
          -(∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤
            ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd) +
            (∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) +
            ∫ x in (Ω : Set (Fin n → ℝ)), {x | u x ≤ -k}.indicator
              (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
      (βp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ =
        μd {x | (k : EReal) ≤ U (x : Fin n → ℝ)} +
          (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ ∧
      (βm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ =
        -μd {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} +
          (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
  have hpos : ∀ E, MeasurableSet E → 0 ≤ (α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = (k : EReal)}) E :=
    DL1_nonneg_of_tests hΩ _ fun φ h1 h2 h3 hφ0 => by
      rw [← hupE, ← VectorMeasure.integral_indicator mSup]
      exact (DL1_up_identity hν hcoer hP hk α hαd hαw h1 h2 h3 (hαψ φ h1 h2 h3).2.1).2 hφ0
  have hneg : ∀ E, MeasurableSet E → 0 ≤ (-(α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)})) E :=
    DL1_nonneg_of_tests hΩ _ fun φ h1 h2 h3 hφ0 => by
      rw [VectorMeasure.integral_neg_vectorMeasure, ← hdnE,
        ← VectorMeasure.integral_indicator mSdn]
      exact neg_nonneg.2 ((DL1_down_identity hν hcoer hP hk α hαd hαw h1 h2 h3
        (hαψ φ h1 h2 h3).2.1).2 hφ0)
  have hp0 : (0 : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) ≤[Set.univ]
      α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)} :=
    (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2 fun j hj _ => by
      rw [zero_apply]
      exact hpos j hj
  have hm0 : (0 : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) ≤[Set.univ]
      -(α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
        U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}) :=
    (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2 fun j hj _ => by
      rw [zero_apply]
      exact hneg j hj
  let βp : FiniteMeasure ↥(Problem.dirichlet.carrier Ω) :=
    ⟨SignedMeasure.toMeasureOfZeroLE (α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = (k : EReal)}) Set.univ MeasurableSet.univ hp0, inferInstance⟩
  let βm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω) :=
    ⟨SignedMeasure.toMeasureOfZeroLE (-(α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)})) Set.univ MeasurableSet.univ hm0, inferInstance⟩
  have hβp : (βp : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure =
      α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)} :=
    SignedMeasure.toMeasureOfZeroLE_toSignedMeasure _ hp0
  have hβm : (βm : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure =
      -(α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
        U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}) :=
    SignedMeasure.toMeasureOfZeroLE_toSignedMeasure _ hm0
  -- the decomposition `α = μd ⌊ {-k < U < k} + βp - βm`
  have hdec : α = μd.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} +
      (βp : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
      (βm : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure := by
    conv_lhs => rw [DL1_eq_restrict_band_add (U := fun x => U (x : Fin n → ℝ)) α hk mS0 mSup mSdn]
    rw [hupE, hdnE, hin, hβp, hβm]
    abel
  -- the values of `βp`, `βm` on measurable sets
  have hβpE : ∀ E, MeasurableSet E → (βp : Measure ↥(Problem.dirichlet.carrier Ω)).real E =
      α (E ∩ {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)}) :=
    fun E hE => by
      rw [← Measure.toSignedMeasure_apply_measurable hE, hβp, VectorMeasure.restrict_apply _
          mEup hE]
  have hβmE : ∀ E, MeasurableSet E → (βm : Measure ↥(Problem.dirichlet.carrier Ω)).real E =
      -α (E ∩ {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}) :=
    fun E hE => by
      rw [← Measure.toSignedMeasure_apply_measurable hE, hβm, neg_apply,
        VectorMeasure.restrict_apply _ mEdn hE]
  have hzero : ∀ {μ : Measure ↥(Problem.dirichlet.carrier Ω)} [IsFiniteMeasure μ] {E},
      μ.real E = 0 → μ E = 0 := fun h => (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  obtain ⟨M1, M2⟩ := DL1_masses hP hk α hαd hαw hin
  have hSupE : α {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)} =
      α {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)} := by
    have := congrArg (fun s : SignedMeasure ↥(Problem.dirichlet.carrier Ω) => s Set.univ) hupE
    simpa only [VectorMeasure.restrict_apply_univ] using this
  have hSdnE : α {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} =
      α {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)} := by
    have := congrArg (fun s : SignedMeasure ↥(Problem.dirichlet.carrier Ω) => s Set.univ) hdnE
    simpa only [VectorMeasure.restrict_apply_univ] using this
  refine ⟨βp, βm, fun E hE hpol => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hzero ?_
    rw [hβpE E hE]
    exact DL1_apply_eq_zero α (hE.inter mEup) (hαd _ (hE.inter mEup)
      (isPolar_of_subset hpol (Set.image_mono Set.inter_subset_left)))
  · refine hzero ?_
    rw [hβmE E hE, neg_eq_zero]
    exact DL1_apply_eq_zero α (hE.inter mEdn) (hαd _ (hE.inter mEdn)
      (isPolar_of_subset hpol (Set.image_mono Set.inter_subset_left)))
  · refine hzero ?_
    rw [show {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≠ (k : EReal)} =
      {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)}ᶜ from rfl,
      hβpE _ mEup.compl]
    have : {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)}ᶜ ∩
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)} = ∅ :=
      Set.compl_inter_self _
    rw [this, VectorMeasure.empty]
  · refine hzero ?_
    rw [show {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≠ ((-k : ℝ) : EReal)} =
      {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}ᶜ from rfl,
      hβmE _ mEdn.compl]
    have : {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}ᶜ ∩
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)} = ∅ :=
      Set.compl_inter_self _
    rw [this, VectorMeasure.empty, neg_zero]
  · -- the level identity
    intro w hw0 hwb wt hwt hwtw
    obtain ⟨hI, hD, hE⟩ := hαw w hw0 hwb wt hwt hwtw
    have hpt : (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
        (WithLp.ofLp (w.grad x))) = {x | |u x| < k}.indicator
          (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) :=
      funext fun x => DL1_dot_indicator_left _ (fun x => a x (G x))
        (fun x => WithLp.ofLp (w.grad x)) x
    have hI0 : (μd.restrict {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) <
        U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)}).Integrable
          (fun x => wt (x : Fin n → ℝ)) := by
      rw [← hin]
      exact hI.restrict
    have hIp : (βp : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure.Integrable
        (fun x => wt (x : Fin n → ℝ)) := by
      rw [hβp]
      exact hI.restrict
    have hIm : (βm : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure.Integrable
        (fun x => wt (x : Fin n → ℝ)) := by
      rw [hβm]
      exact hI.restrict.neg_vectorMeasure
    have hIp' : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
        (βp : Measure ↥(Problem.dirichlet.carrier Ω)) := by
      have := hIp
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] at this
      exact this
    have hIm' : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
        (βm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
      have := hIm
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] at this
      exact this
    refine ⟨hpt ▸ hD, hI0, hIp', hIm', ?_⟩
    rw [← hpt, ← hE, hdec, VectorMeasure.integral_sub_vectorMeasure (hI0.add_vectorMeasure hIp) hIm,
      VectorMeasure.integral_add_vectorMeasure hI0 hIp, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure]
  · -- `βp` on smooth tests
    intro ψ h1 h2 h3
    have hid := (DL1_up_identity hν hcoer hP hk α hαd hαw h1 h2 h3 (hαψ ψ h1 h2 h3).2.1).1
    rw [VectorMeasure.integral_indicator mSup, hupE] at hid
    rw [← VectorMeasure.integral_toSignedMeasure, hβp, hid]
  · -- `βm` on smooth tests
    intro ψ h1 h2 h3
    have hid := (DL1_down_identity hν hcoer hP hk α hαd hαw h1 h2 h3 (hαψ ψ h1 h2 h3).2.1).1
    rw [VectorMeasure.integral_indicator mSdn, hdnE] at hid
    rw [← VectorMeasure.integral_toSignedMeasure, hβm, VectorMeasure.integral_neg_vectorMeasure,
      hid]
    ring
  · rw [hβpE _ MeasurableSet.univ, Set.univ_inter, ← hSupE, M1]
  · rw [hβmE _ MeasurableSet.univ, Set.univ_inter, ← hSdnE, M2]
    ring


end LevelOfSignedMeasure

/-- The level measures at one height `k > 0` (route step 4): `βp = α ⌊ {U = k}` and
`βm = -α ⌊ {U = -k}` are finite positive measures charging no polar set, carried by `{U = ±k}`,
with `α = μd ⌊ {-k < U < k} + βp - βm`; hence the level identity, and the formulas of `βp`, `βm`
on smooth tests used for the narrow limits. -/
theorem DL1_level {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k) :
    ∃ βp βm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
        IsPolar p (Subtype.val '' E) →
          (βp : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0 ∧
          (βm : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0) ∧
      (βp : Measure ↥(Problem.dirichlet.carrier Ω))
        {x | U (x : Fin n → ℝ) ≠ (k : EReal)} = 0 ∧
      (βm : Measure ↥(Problem.dirichlet.carrier Ω))
        {x | U (x : Fin n → ℝ) ≠ ((-k : ℝ) : EReal)} = 0 ∧
      (∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
        MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
          Integrable ({x | |u x| < k}.indicator
              (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            (μd.restrict {x | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
              U (x : Fin n → ℝ) < (k : EReal)}).Integrable (fun x => wt (x : Fin n → ℝ)) ∧
            Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
              (βp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
            Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
              (βm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
                (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) x =
              (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(μd.restrict {x | ((-k : ℝ) : EReal) <
                  U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)})) +
                (∫ x, wt (x : Fin n → ℝ) ∂(βp : Measure ↥(Problem.dirichlet.carrier Ω))) -
                ∫ x, wt (x : Fin n → ℝ) ∂(βm : Measure ↥(Problem.dirichlet.carrier Ω))) ∧
      (∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
        ∫ x, ψ (x : Fin n → ℝ) ∂(βp : Measure ↥(Problem.dirichlet.carrier Ω)) =
          (∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)}.indicator
            (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd) +
            (∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
            ∫ x in (Ω : Set (Fin n → ℝ)), {x | k ≤ u x}.indicator
              (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
      (∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
        ∫ x, ψ (x : Fin n → ℝ) ∂(βm : Measure ↥(Problem.dirichlet.carrier Ω)) =
          -(∫ᵛ x, {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤
            ((-k : ℝ) : EReal)}.indicator (fun x => ψ (x : Fin n → ℝ)) x ∂<•μd) +
            (∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) +
            ∫ x in (Ω : Set (Fin n → ℝ)), {x | u x ≤ -k}.indicator
              (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
      (βp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ =
        μd {x | (k : EReal) ≤ U (x : Fin n → ℝ)} +
          (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ ∧
      (βm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ =
        -μd {x | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} +
          (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z :=
    hfield.mono fun x hx z => (hx.2.1 z).1
  obtain ⟨α, hαψ, hαd, hαw⟩ := DL1_alpha ha hν hk₀ hfield hP hk
  have hUX : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => U (x : Fin n → ℝ)) :=
    hP.1.2.2.1.comp measurable_subtypeVal
  have mS0 : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} :=
    (measurableSet_lt measurable_const hUX).inter (measurableSet_lt hUX measurable_const)
  have mSgt : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) < U (x : Fin n → ℝ) ∨ U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} :=
    (measurableSet_lt measurable_const hUX).union (measurableSet_lt hUX measurable_const)
  have mSup : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) ≤ U (x : Fin n → ℝ)} := measurableSet_le measurable_const hUX
  have mSdn : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} := measurableSet_le hUX measurable_const
  have mEup : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = (k : EReal)} := hUX (measurableSet_singleton _)
  have mEdn : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)} := hUX (measurableSet_singleton _)
  have mGt : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) < U (x : Fin n → ℝ)} := measurableSet_lt measurable_const hUX
  have mLt : MeasurableSet {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} := measurableSet_lt hUX measurable_const
  -- the restrictions of `α`
  have hgt : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ) ∨
      U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} = 0 :=
    DL1_ext_of_tests hΩ _ _ fun ψ h1 h2 h3 => by
      rw [VectorMeasure.integral_zero_vectorMeasure, ← VectorMeasure.integral_indicator mSgt]
      exact DL1_outer_vanish hP.1 hk α hαd hαw h1 h2 h3
  have hin : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} =
      μd.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} :=
    DL1_ext_of_tests hΩ _ _ fun ψ h1 h2 h3 => by
      rw [← VectorMeasure.integral_indicator mS0, ← VectorMeasure.integral_indicator mS0]
      exact DL1_inner_restrict hP hk α hαd hαw h1 h2 h3
  have hzGt : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      (k : EReal) < U (x : Fin n → ℝ)} = 0 := by
    have e : {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ)} =
        {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ)} ∩
        {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ) ∨
          U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h, Or.inl h⟩, fun h => h.1⟩
    rw [e, ← VectorMeasure.restrict_restrict α mGt mSgt, hgt, VectorMeasure.restrict_zero]
  have hzLt : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} = 0 := by
    have e : {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} =
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} ∩
        {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ) ∨
          U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h, Or.inr h⟩, fun h => h.1⟩
    rw [e, ← VectorMeasure.restrict_restrict α mLt mSgt, hgt, VectorMeasure.restrict_zero]
  have hupE : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)} =
      α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)} := by
    have e : {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) ≤ U (x : Fin n → ℝ)} =
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)} ∪
        {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ)} := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rw [le_iff_eq_or_lt, eq_comm]
    have hdj : Disjoint {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = (k : EReal)}
        {x : ↥(Problem.dirichlet.carrier Ω) | (k : EReal) < U (x : Fin n → ℝ)} :=
      Set.disjoint_left.2 fun x h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        rw [h1] at h2
        exact lt_irrefl _ h2
    rw [e, VectorMeasure.restrict_union hdj mEup mGt, hzGt, add_zero]
  have hdnE : α.restrict {x : ↥(Problem.dirichlet.carrier Ω) |
      U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} =
      α.restrict {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)} := by
    have e : {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) ≤ ((-k : ℝ) : EReal)} =
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)} ∪
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact le_iff_eq_or_lt
    have hdj : Disjoint {x : ↥(Problem.dirichlet.carrier Ω) |
        U (x : Fin n → ℝ) = ((-k : ℝ) : EReal)}
        {x : ↥(Problem.dirichlet.carrier Ω) | U (x : Fin n → ℝ) < ((-k : ℝ) : EReal)} :=
      Set.disjoint_left.2 fun x h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        rw [h1] at h2
        exact lt_irrefl _ h2
    rw [e, VectorMeasure.restrict_union hdj mEdn mLt, hzLt, add_zero]
  -- signs
  exact DL1_level_of_signed_measure hν hP hk hcoer hαψ hαd hαw mS0 mSup mSdn mEup mEdn
    hin hupE hdnE

end PLaplace.DMOP
