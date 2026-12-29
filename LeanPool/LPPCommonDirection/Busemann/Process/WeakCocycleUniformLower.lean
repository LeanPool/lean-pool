/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RecoveryAE
public import LeanPool.LPPCommonDirection.Busemann.Process.LatticeDirectionalDrifts
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
public import LeanPool.LPPCommonDirection.Martin2004.Probability.WeakUniformLower
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.RecoveryAntidiagonal
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.CoordinateLaw
import Mathlib.Tactic

/-!
# A uniform lower cocycle estimate

A recovering cocycle is uniformly bounded below by its random linear drift up to a sublinear
error. A negative-part moment controls short connecting paths in the confinement argument for
Theorem A.4(a) of arXiv:1908.09040v3.
-/

public section

open Filter MeasureTheory LPPDifferentiability Set
open scoped ENNReal Topology

namespace LPP.Busemann

/-- The cocycle is uniformly bounded below by its full-action linear drift
up to an arbitrarily small multiple of the displacement length. The
negative moment controls the cost of moving from each dyadic mesh vertex to
the endpoint. Integrability of the weights follows from recovery. -/
theorem ae_uniform_recovering_cocycle_lower_of_negative_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hneg : LPPStatements.HasNegativePartMomentAbove μ 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω) (weights : Ω → Environment)
    (hWeightsMeas : Measurable weights) (hMarginal : P.map weights = environmentLaw μ)
    (hzero : ∀ s : Ω, T 0 s = s)
    (hadd : ∀ (z w : Lattice) (s : Ω), T (z + w) s = T z (T w s))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P weights B)
    (u : Fin 2 → Ω → ℝ)
    (hu : ∀ i : Fin 2, ∀ᵐ s ∂P, Tendsto
      (fun n : ℕ => B 0 (n • finiteEdgeStep i) s / (n : ℝ)) atTop (𝓝 (u i s)))
    (huInv : ∀ (i : Fin 2) (z : Lattice) (s : Ω), u i (T z s) = u i s) :
    ∀ᵐ s ∂P, ∀ (x : Lattice) (ε : ℝ), 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        u 0 s * (z.1 : ℝ) + u 1 s * (z.2 : ℝ) - ε * ((z.1 + z.2 : ℕ) : ℝ) ≤
          B x (x + ((z.1 : ℤ), (z.2 : ℤ))) s := by
  classical
  let eval : Ω → ℝ := fun s => weights s 0
  have hEval : Measurable eval := (measurable_environment_eval 0).comp hWeightsMeas
  have hWeightInt : Integrable eval P := by
    apply (((hInt 0 (1, 0)).abs).add (hInt 0 (0, 1)).abs).mono'
      hEval.aestronglyMeasurable
    filter_upwards [hRec] with s hs
    have hr := hs 0
    change min (B 0 (1, 0) s) (B 0 (0, 1) s) = eval s at hr
    change ‖eval s‖ ≤ |B 0 (1, 0) s| + |B 0 (0, 1) s|
    rw [Real.norm_eq_abs, ← hr]
    rcases le_total (B 0 (1, 0) s) (B 0 (0, 1) s) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have hEvalLaw : P.map eval = μ := by
    change P.map ((fun ω : Environment => ω 0) ∘ weights) = μ
    rw [← Measure.map_map (measurable_environment_eval 0) hWeightsMeas,
      hMarginal, environmentLaw_map_eval]
  have hμ : Integrable (fun t : ℝ => t) μ := by
    rw [← hEvalLaw]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hEval.aemeasurable).2
      hWeightInt
  have hEnv : MeasurePreserving weights P (environmentLaw μ) := ⟨hWeightsMeas, hMarginal⟩
  have hRays := ae_tendsto_cocycle_rays_of_full_action_axis_drifts
    P T hzero hadd hShift B hB hInt u hu huInv
  obtain ⟨p, hp, hMoment⟩ := hneg
  have hFixed (ε : ℝ) (hε : 0 < ε) : ∀ᵐ s ∂P, ∃ N : ℕ, 1 ≤ N ∧
      ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        u 0 s * (z.1 : ℝ) + u 1 s * (z.2 : ℝ) - ε * ((z.1 + z.2 : ℕ) : ℝ) ≤
          B 0 ((z.1 : ℤ), (z.2 : ℤ)) s := by
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨Q, hQ, hConnector⟩ :=
      ae_eventually_lastPassage_from_dyadic_grid_lower μ hμ p hp hMoment δ hδ
    have hAllConnectors := ae_all_iff.mpr (fun q : {q : ℕ // Q ≤ q} =>
      hEnv.quasiMeasurePreserving.ae (hConnector q.val q.property))
    filter_upwards [hRays, hAllConnectors, hB.2.2, hRec] with s hs hc ha hr
    -- Choose the mesh after sampling the two invariant drift coordinates.
    obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((|u 0 s| + |u 1 s|) / δ)
    let q : ℕ := max Q q₀
    have hQq : Q ≤ q := le_max_left _ _
    have hq : 4 ≤ q := hQ.trans hQq
    have hqpos : 0 < q := by omega
    have hqCost : |u 0 s| + |u 1 s| ≤ δ * (q : ℝ) := by
      have hcost := ((div_lt_iff₀ hδ).mp hq₀).le
      rw [mul_comm] at hcost
      exact hcost.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast le_max_right Q q₀) hδ.le)
    let directions : Finset (ℕ × ℕ) :=
      (Finset.range (2 * q + 1)).product (Finset.range (2 * q + 1))
    have hRayBound : ∀ᶠ n : ℕ in atTop, ∀ d ∈ directions,
        u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ) - δ <
          B 0 (n • ((d.1 : ℤ), (d.2 : ℤ))) s / (n : ℝ) := by
      rw [Filter.eventually_all_finset]
      intro d _
      have hTendsto : Tendsto (fun n : ℕ => B 0 (n • ((d.1 : ℤ), (d.2 : ℤ))) s / (n : ℝ))
          atTop (𝓝 (u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ))) := by
        simpa only [zero_add] using hs 0 d
      exact hTendsto.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))
    obtain ⟨R, hR⟩ := eventually_atTop.mp hRayBound
    obtain ⟨E, hE⟩ := hc ⟨q, hQq⟩
    let K : ℕ := max R E
    refine ⟨q * 2 ^ K, Nat.succ_le_of_lt (Nat.mul_pos hqpos (Nat.pow_pos (by decide))), ?_⟩
    intro z hz
    obtain ⟨k, hk, hzlo, hzhi⟩ :=
      dyadic_quadrant_shell_index_eventually_large q K (z.1 + z.2) hqpos hz
    let h : ℕ := 2 ^ k
    have hh : 0 < h := Nat.pow_pos (by decide)
    have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
    have hRh : R ≤ h :=
      ((le_max_left R E).trans hk).trans (Nat.lt_two_pow_self (n := k)).le
    have hzhi' : z.1 + z.2 < 2 * (q * h) := by
      simpa only [pow_succ, h, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hzhi
    let d : ℕ × ℕ := (z.1 / h, z.2 / h)
    let w : ℕ × ℕ := (h * d.1, h * d.2)
    let wi : Lattice := ((w.1 : ℤ), (w.2 : ℤ))
    let zi : Lattice := ((z.1 : ℤ), (z.2 : ℤ))
    have hGeom := dyadic_quadrant_grid_rounding_properties q h hq hh z hzlo hzhi'
    change w.1 ≤ z.1 ∧ w.2 ≤ z.2 ∧ z.1 - w.1 < h ∧ z.2 - w.2 < h ∧ _ at hGeom
    obtain ⟨hw₁, hw₂, hgap₁, hgap₂, _⟩ := hGeom
    have hi : d.1 < 2 * q := by
      apply (Nat.div_lt_iff_lt_mul hh).mpr
      have hcoord : z.1 < 2 * (q * h) := by omega
      simpa only [Nat.mul_assoc] using hcoord
    have hj : d.2 < 2 * q := by
      apply (Nat.div_lt_iff_lt_mul hh).mpr
      have hcoord : z.2 < 2 * (q * h) := by omega
      simpa only [Nat.mul_assoc] using hcoord
    have hmem : d ∈ directions :=
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hwi : h • ((d.1 : ℤ), (d.2 : ℤ)) = wi := by
      change ((h : ℤ) * (d.1 : ℤ), (h : ℤ) * (d.2 : ℤ)) = wi
      simp only [wi, w, Nat.cast_mul]
    have hOnRay := hR h hRh d hmem
    rw [hwi] at hOnRay
    have hMesh : u 0 s * (w.1 : ℝ) + u 1 s * (w.2 : ℝ) - δ * (h : ℝ) ≤ B 0 wi s := by
      have hh' := ((lt_div_iff₀ hhR).mp hOnRay).le
      simp only [w, Nat.cast_mul]
      nlinarith only [hh']
    -- Rounding changes each coordinate by less than one mesh width.
    have hgapR₁ : (z.1 : ℝ) - (w.1 : ℝ) ≤ (h : ℝ) := by
      rw [← Nat.cast_sub hw₁]
      exact_mod_cast hgap₁.le
    have hgapR₂ : (z.2 : ℝ) - (w.2 : ℝ) ≤ (h : ℝ) := by
      rw [← Nat.cast_sub hw₂]
      exact_mod_cast hgap₂.le
    have hnonneg₁ : 0 ≤ (z.1 : ℝ) - (w.1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hw₁)
    have hnonneg₂ : 0 ≤ (z.2 : ℝ) - (w.2 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hw₂)
    have hterm₁ := (mul_le_mul_of_nonneg_right (le_abs_self (u 0 s)) hnonneg₁).trans
      (mul_le_mul_of_nonneg_left hgapR₁ (abs_nonneg _))
    have hterm₂ := (mul_le_mul_of_nonneg_right (le_abs_self (u 1 s)) hnonneg₂).trans
      (mul_le_mul_of_nonneg_left hgapR₂ (abs_nonneg _))
    have hqLen : (q : ℝ) * (h : ℝ) ≤ ((z.1 + z.2 : ℕ) : ℝ) := by exact_mod_cast hzlo
    have hhLen : (h : ℝ) ≤ ((z.1 + z.2 : ℕ) : ℝ) := by
      have hhq : h ≤ q * h := by nlinarith only [hqpos, hh]
      exact_mod_cast hhq.trans hzlo
    have hRound :
        (u 0 s * (z.1 : ℝ) + u 1 s * (z.2 : ℝ)) -
          (u 0 s * (w.1 : ℝ) + u 1 s * (w.2 : ℝ)) ≤ δ * ((z.1 + z.2 : ℕ) : ℝ) := by
      have hscale := mul_le_mul_of_nonneg_right hqCost hhR.le
      have hδlen := mul_le_mul_of_nonneg_left hqLen hδ.le
      nlinarith only [hterm₁, hterm₂, hscale, hδlen]
    have hJoin : wi + (((z - w).1 : ℤ), ((z - w).2 : ℤ)) = zi := by
      apply Prod.ext
      · change (w.1 : ℤ) + ((z.1 - w.1 : ℕ) : ℤ) = (z.1 : ℤ)
        exact_mod_cast Nat.add_sub_of_le hw₁
      · change (w.2 : ℤ) + ((z.2 - w.2 : ℕ) : ℤ) = (z.2 : ℤ)
        exact_mod_cast Nat.add_sub_of_le hw₂
    have hConnectorLower := hE k ((le_max_right R E).trans hk) z hzlo hzhi'
    change -(δ * ((z.1 + z.2 : ℕ) : ℝ)) ≤ lastPassage (weights s) wi (z - w)
      at hConnectorLower
    have hDom := (LPP.lastPassage_antidiagonal_comparison_and_attainment
      (weights s) (fun x y => B x y s) ha hr wi ((z - w).1 + (z - w).2)).1 (z - w) rfl
    change lastPassage (weights s) wi (z - w) ≤
      B wi (wi + (((z - w).1 : ℤ), ((z - w).2 : ℤ))) s at hDom
    rw [hJoin] at hDom
    have hAdditive := ha 0 wi zi
    change B 0 wi s + B wi zi s = B 0 zi s at hAdditive
    have hδh := mul_le_mul_of_nonneg_left hhLen hδ.le
    have hεlen : 0 ≤ ε * ((z.1 + z.2 : ℕ) : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    change _ ≤ B 0 zi s
    dsimp only [δ] at hRound hMesh hConnectorLower hδh
    nlinarith only [hRound, hMesh, hConnectorLower, hDom, hAdditive, hδh, hεlen]
  have hOrigin : ∀ᵐ s ∂P, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ z : ℕ × ℕ, N ≤ z.1 + z.2 →
        u 0 s * (z.1 : ℝ) + u 1 s * (z.2 : ℝ) - ε * ((z.1 + z.2 : ℕ) : ℝ) ≤
          B 0 ((z.1 : ℤ), (z.2 : ℤ)) s := by
    have hEach (j : ℕ) := hFixed (1 / ((j : ℝ) + 1)) (by positivity)
    filter_upwards [ae_all_iff.mpr hEach] with s hs
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN, hBound⟩ := hs j
    refine ⟨N, hN, fun z hz => ?_⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _)) _).trans
      (hBound z hz)
  apply ae_all_iff.mpr
  intro x
  have hCov : ∀ᵐ s ∂P, ∀ z : ℕ × ℕ,
      B x (x + ((z.1 : ℤ), (z.2 : ℤ))) s = B 0 ((z.1 : ℤ), (z.2 : ℤ)) (T x s) := by
    apply ae_all_iff.mpr
    intro z
    simpa only [zero_add, add_comm ((z.1 : ℤ), (z.2 : ℤ)) x] using
      hB.2.1 0 ((z.1 : ℤ), (z.2 : ℤ)) x
  filter_upwards [(hShift x).quasiMeasurePreserving.ae hOrigin, hCov] with s hs hc
  intro ε hε
  obtain ⟨N, hN, hBound⟩ := hs ε hε
  refine ⟨N, hN, fun z hz => ?_⟩
  simpa only [huInv, ← hc] using hBound z hz

end LPP.Busemann
