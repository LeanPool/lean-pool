/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.StableCutoffGraphFromWeightedPaths
public import LeanPool.Hilbert16.Proof.Analysis.SmoothWeightedPerronPaths

/-! Unstable cutoff graphs by reversing time and exchanging coordinates.
Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Hilbert16

/-- The unstable half of the cutoff invariant graph theorem.
Source: §2.4, lines 265–267, expanded in G09A2F2 step 5.
Proof: let S exchange the coordinates, T=-S and R'(p,z)=T(R(p,S z)).
These linear isometries preserve all mixed derivative norms, Lipschitz bounds,
zero jets, and the cutoff plateau. Apply smoothWeightedPerronPaths with rates
(lam,mu) and stableCutoffGraphFromWeightedPaths. Transform each trajectory by
z(t)=S(w(-t)). The chain rule gives the original ODE, isometry preserves the
ball and norm bound, and negation sends atBot to atTop. Transform confined
backward curves and local curves the same way to obtain classification and
local invariance. The parameter domain and constants do not change. -/
theorem unstableCutoffGraph
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (V : Set Q) (hV : IsOpen V) (m r : ℝ) (hm : 0 < m) (hr : 0 < r)
    (mu lam : Q → ℝ) (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, m ≤ mu p ∧ m ≤ lam p)
    (N R : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hR : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (V ×ˢ univ))
    (hagree : ∀ p ∈ V, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, R p z = N p z)
    (hjet : ∀ p ∈ V, R p 0 = 0 ∧ fderiv ℝ (R p) 0 = 0)
    (hlip : ∀ p ∈ V, LipschitzWith (Real.toNNReal (m / 16)) (R p))
    (hbounds : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ V, ∀ w,
      ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M) :
    let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
    let J := Ioo (-(r / 4)) (r / 4)
    let B := Metric.ball (0 : ℝ × ℝ) r
    ∃ hu : Q → ℝ → ℝ,
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ hu z.1 z.2) (V ×ˢ J) ∧
      (∀ p ∈ V, hu p 0 = 0 ∧ deriv (hu p) 0 = 0) ∧
      (∀ p ∈ V, ∀ b ∈ J, (hu p b, b) ∈ B) ∧
      (∀ p ∈ V, ∀ b ∈ J, ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ),
        0 < ε ∧ γ 0 = (hu p b, b) ∧
        (∀ t ∈ Iio ε, γ t ∈ B ∧ HasDerivAt γ (Y p (γ t)) t) ∧
        (∀ t, t ≤ 0 → ‖γ t‖ ≤ 2 * |b| * Real.exp ((m / 2) * t)) ∧
        Tendsto γ atBot (𝓝 0)) ∧
      (∀ p ∈ V, ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ Y p) (Iic 0) →
        (∀ t, t ≤ 0 → γ t ∈ B) → (γ 0).2 ∈ J → (γ 0).1 = hu p (γ 0).2) ∧
      (∀ p ∈ V, ∀ b ∈ J, ∀ γ : ℝ → ℝ × ℝ,
        γ 0 = (hu p b, b) → IsIntegralCurveAt γ (fun _ ↦ Y p) 0 →
        ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).2 ∈ J ∧ (γ t).1 = hu p (γ t).2) := by
  let S : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) := LinearIsometryEquiv.prodComm ℝ ℝ ℝ
  let T : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) := S.trans (LinearIsometryEquiv.neg ℝ)
  let P : (Q × (ℝ × ℝ)) ≃ₗᵢ[ℝ] (Q × (ℝ × ℝ)) :=
    ⟨(LinearEquiv.refl ℝ Q).prodCongr S.toLinearEquiv, by
      intro z
      change max ‖z.1‖ ‖S z.2‖ = max ‖z.1‖ ‖z.2‖
      rw [S.norm_map]⟩
  let R' : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ T (R p (S z))
  let N' : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ T (N p (S z))
  have hR' : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R' z.1 z.2) (V ×ˢ univ) :=
    T.contDiff.comp_contDiffOn (hR.comp P.contDiff.contDiffOn (fun z hz ↦ ⟨hz.1, mem_univ _⟩))
  have hagree' : ∀ p ∈ V, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, R' p z = N' p z := by
    intro p hp z hz
    apply congrArg T
    apply hagree p hp
    simpa only [Metric.mem_ball, dist_zero_right, S.norm_map] using hz
  have hjet' : ∀ p ∈ V, R' p 0 = 0 ∧ fderiv ℝ (R' p) 0 = 0 := by
    intro p hp
    constructor
    · simp only [R', map_zero, (hjet p hp).1]
    · change fderiv ℝ (T.toContinuousLinearEquiv ∘ (R p ∘ S.toContinuousLinearEquiv)) 0 = 0
      rw [T.toContinuousLinearEquiv.comp_fderiv, S.toContinuousLinearEquiv.comp_right_fderiv]
      simp only [map_zero, (hjet p hp).2, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero]
  have hlip' : ∀ p ∈ V, LipschitzWith (Real.toNNReal (m / 16)) (R' p) := by
    intro p hp
    apply LipschitzWith.of_dist_le_mul
    intro x z
    change dist (T (R p (S x))) (T (R p (S z))) ≤ _
    rw [T.dist_map, ← S.dist_map x z]
    exact (hlip p hp).dist_le_mul (S x) (S z)
  have hbounds' : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ V, ∀ w,
      ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R' z.1 z.2) (p, w)‖ ≤ M := by
    intro n
    obtain ⟨M, hM, hbound⟩ := hbounds n
    refine ⟨M, hM, ?_⟩
    intro p hp w
    change ‖iteratedFDeriv ℝ n (T ∘ ((fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) ∘ P)) (p, w)‖ ≤ M
    rw [T.norm_iteratedFDeriv_comp_left, P.norm_iteratedFDeriv_comp_right]
    exact hbound p hp (S w)
  obtain ⟨y, hys, hyn, hy0, hyi, hyd, _, hyf⟩ :=
    smoothWeightedPerronPaths V hV m hm lam mu hlam hmu
      (fun p hp ↦ (hrates p hp).symm) R' hR' hjet' hlip' hbounds'
  obtain ⟨hs, hj, hb, ho, hc, hi⟩ := stableCutoffGraphFromWeightedPaths V m r hm hr
    lam mu (fun p hp ↦ (hrates p hp).symm) N' R' hagree'
    (fun p hp ↦ (hjet' p hp).1) hlip'
    y hys hyn hy0 hyi hyd hyf
  let hu : Q → ℝ → ℝ := fun p b ↦ (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).2
  let Y : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
  let Y' : Q → (ℝ × ℝ) → ℝ × ℝ := fun p z ↦ (-lam p * z.1, mu p * z.2) + N' p z
  have hrev : ∀ p z, S.toContinuousLinearMap (-Y' p z) = Y p (S z) := by
    intro p z
    apply Prod.ext <;> simp [S, T, Y, Y', N', LinearIsometryEquiv.prodComm] <;> ring
  have hrev' : ∀ p z, S.toContinuousLinearMap (-Y p z) = Y' p (S z) := by
    intro p z
    apply Prod.ext <;> simp [S, T, Y, Y', N', LinearIsometryEquiv.prodComm] <;> ring
  refine ⟨hu, hs, hj, ?_, ?_, ?_, ?_⟩
  · intro p hp b hbj
    have h := hb p hp b hbj
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_comm] using h
  · intro p hp b hbj
    obtain ⟨ε, z, hε, hz0, hz, hn, htend⟩ := ho p hp b hbj
    refine ⟨ε, fun t ↦ S (z (-t)), hε, ?_, ?_, ?_, ?_⟩
    · simp only [neg_zero, hz0]; rfl
    · intro t ht
      have hzt := hz (-t) (by change -ε < -t; change t < ε at ht; linarith)
      refine ⟨?_, ?_⟩
      · simpa only [Metric.mem_ball, dist_zero_right, S.norm_map] using hzt.1
      · have hd := S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hzt.2.scomp t (hasDerivAt_id t).neg)
        simp only [neg_one_smul] at hd
        change HasDerivAt (fun x ↦ S (z (-x)))
          (S.toContinuousLinearMap (-Y' p (z (-t)))) t at hd
        rw [hrev] at hd
        exact hd
    · intro t ht
      have h := hn (-t) (neg_nonneg.mpr ht)
      simpa only [S.norm_map, mul_neg, neg_mul, neg_neg] using h
    · have h := S.continuous.continuousAt.tendsto.comp (htend.comp tendsto_neg_atBot_atTop)
      simpa only [map_zero, Function.comp_def] using h
  · intro p hp γ hγ hB hJ
    have hγ' : IsIntegralCurveOn (fun t ↦ S (γ (-t))) (fun _ ↦ Y' p) (Ici 0) := by
      intro t ht
      have hneg : MapsTo (fun s : ℝ ↦ -s) (Ici 0) (Iic 0) :=
        fun _ hs ↦ neg_nonpos.mpr hs
      have hd := (hγ (-t) (neg_nonpos.mpr ht)).scomp t
        (hasDerivAt_id t).neg.hasDerivWithinAt hneg
      have hd' := S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd
      simp only [neg_one_smul] at hd'
      change HasDerivWithinAt (fun x ↦ S (γ (-x)))
        (S.toContinuousLinearMap (-Y p (γ (-t)))) (Ici 0) t at hd'
      rw [hrev'] at hd'
      exact hd'
    have h := hc p hp (fun t ↦ S (γ (-t))) hγ'
      (fun t ht ↦ by
        simpa only [Metric.mem_ball, dist_zero_right, S.norm_map] using
          hB (-t) (neg_nonpos.mpr ht))
      (by simpa [S] using hJ)
    simpa [S, hu] using h
  · intro p hp b hbj γ hγ0 hγ
    have hγ' : IsIntegralCurveAt (fun t ↦ S (γ (-t))) (fun _ ↦ Y' p) 0 := by
      have he := hγ.filter_mono (show Filter.map (fun t : ℝ ↦ -t) (𝓝 0) ≤ 𝓝 0 by
        change Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))
        convert (show Continuous (fun t : ℝ ↦ -t) from continuous_neg).tendsto (0 : ℝ) using 1
        simp)
      filter_upwards [he] with t ht
      have hd := S.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (ht.scomp t (hasDerivAt_id t).neg)
      simp only [neg_one_smul] at hd
      change HasDerivAt (fun x ↦ S (γ (-x)))
        (S.toContinuousLinearMap (-Y p (γ (-t)))) t at hd
      rw [hrev'] at hd
      exact hd
    have h := hi p hp b hbj (fun t ↦ S (γ (-t)))
      (by simp only [neg_zero, hγ0]; rfl) hγ'
    have he := h.filter_mono (show Filter.map (fun t : ℝ ↦ -t) (𝓝 0) ≤ 𝓝 0 by
      change Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))
      convert (show Continuous (fun t : ℝ ↦ -t) from continuous_neg).tendsto (0 : ℝ) using 1
      simp)
    filter_upwards [he] with t ht
    change S (γ (- -t)) ∈ Metric.ball 0 r ∧ _ at ht
    simpa [S, hu, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_comm] using ht

end Hilbert16
