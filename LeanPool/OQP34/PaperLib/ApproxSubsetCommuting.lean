/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

/-
Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  PaperLib/Analysis/OperatorAlgebraClassification/QwepTsirelson.lean (Section 1)
Only the declarations used here are kept, with their proofs and docstrings unchanged.
Imports, section headers and this note are new.
-/
module

public import LeanPool.OQP34.PaperLib.QuantumCorrelations

import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# `C_qa ⊆ C_qc`

The closure of the finite-dimensional correlations is contained in the commuting-operator
correlations, by an ultrafilter limit of states and the GNS construction.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter TopologicalSpace

namespace CStarAlgebra

private abbrev Espace (d : ℕ) := EuclideanSpace ℂ (Fin d)
private abbrev EndE (d : ℕ) := Espace d →L[ℂ] Espace d

/-! ### Section 1: $C_{qa} \subseteq C_{qc}$ via Sequential GNS Limit -/

section ApproxSubsetCommuting

private lemma mem_commutingOperatorCorrelations_of_state
    {B X Y A C : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype A] [Fintype C] (ω : B →ₚ[ℂ] ℂ) (hω1 : ω 1 = 1) (e : X → A → B) (f : Y → C → B)
    (he_proj : ∀ x a, IsStarProjection (e x a))
    (he_orth : ∀ x a₁ a₂, a₁ ≠ a₂ → e x a₁ * e x a₂ = 0) (he_sum : ∀ x, ∑ a : A, e x a = 1)
    (hf_proj : ∀ y c, IsStarProjection (f y c))
    (hf_orth : ∀ y c₁ c₂, c₁ ≠ c₂ → f y c₁ * f y c₂ = 0) (hf_sum : ∀ y, ∑ c : C, f y c = 1)
    (hcomm : ∀ x y a c, e x a * f y c = f y c * e x a) :
    (fun x y a c ↦ (ω (e x a * f y c)).re) ∈ CommutingOperatorCorrelations X Y A C := by
  let π := ω.gnsStarAlgHom
  have hpvm {Z D : Type} [Fintype D] (g : Z → D → B) (h1 : ∀ z d, IsStarProjection (g z d))
      (h2 : ∀ z d₁ d₂, d₁ ≠ d₂ → g z d₁ * g z d₂ = 0) (h3 : ∀ z, ∑ d : D, g z d = 1) :
      IsCompletePVMSystem ω.GNS (fun z d ↦ π (g z d)) :=
    ⟨fun z d ↦ ⟨by change π (g z d) * π (g z d) = _; rw [← map_mul, (h1 z d).isIdempotentElem.eq],
       by change star (π (g z d)) = _; rw [← map_star, (h1 z d).isSelfAdjoint.star_eq]⟩,
     fun z d₁ d₂ hne ↦ by rw [← map_mul, h2 z d₁ d₂ hne, map_zero],
     fun z ↦ by rw [← map_sum, h3 z, map_one]⟩
  exact ⟨ω.GNS, inferInstance, inferInstance, inferInstance,
    fun x a ↦ π (e x a), fun y c ↦ π (f y c), ω.gnsVector,
    hpvm e he_proj he_orth he_sum, hpvm f hf_proj hf_orth hf_sum,
    fun x y a c ↦ by rw [← map_mul, ← map_mul, hcomm x y a c],
    ω.norm_gnsVector hω1, by ext x y a c; rw [pvmCorrelationTable_apply, ← map_mul]; simp [π]⟩

/-- For finite alphabets `X, Y, A, B`, every approximate finite-dimensional tensor correlation is a
commuting-operator correlation: $C_{qa}(X, Y, A, B) \subseteq C_{qc}(X, Y, A, B)$. -/
theorem approxTensorCorrelations_subset_commutingOperatorCorrelations
    (X Y A B : Type) [Finite X] [Finite Y] [Fintype A] [Fintype B] :
    ApproxTensorCorrelations X Y A B ⊆ CommutingOperatorCorrelations X Y A B := by
  classical
  intro p hp
  rw [approxTensorCorrelations_def, mem_closure_iff_seq_limit] at hp
  obtain ⟨u, hu_mem, hu_tend⟩ := hp
  choose H hng hips hcs E F ξ hE hF hcomm hξ hu_eq using fun n ↦
    finiteTensorCorrelations_subset_commutingOperatorCorrelations X Y A B (hu_mem n)
  let Hsum : Type := lp (fun n : ℕ ↦ H n) 2
  have hE_norm (x : X) (a : A) (n : ℕ) : ‖E n x a‖ ≤ 1 := ((hE n).1 x a).norm_le _
  have hF_norm (y : Y) (b : B) (n : ℕ) : ‖F n y b‖ ≤ 1 := ((hF n).1 y b).norm_le _
  let Esum : X → A → Hsum →L[ℂ] Hsum :=
    fun x a ↦ lp.mapCLM 2 (fun n ↦ E n x a) zero_le_one (hE_norm x a)
  let Fsum : Y → B → Hsum →L[ℂ] Hsum :=
    fun y b ↦ lp.mapCLM 2 (fun n ↦ F n y b) zero_le_one (hF_norm y b)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h2pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hlim_ex (T : Hsum →L[ℂ] Hsum) :
      ∃ z : ℂ, Tendsto (fun n ↦ ⟪lp.single 2 n (ξ n), T (lp.single 2 n (ξ n))⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 z) := by
    let φ : ℕ → ℂ := fun n ↦ ⟪lp.single 2 n (ξ n), T (lp.single 2 n (ξ n))⟫_ℂ
    have hmem : Metric.closedBall (0 : ℂ) ‖T‖ ∈ 𝒰.map φ := by
      refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun n ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖φ n‖ ≤ ‖lp.single 2 n (ξ n)‖ * (‖T‖ * ‖lp.single 2 n (ξ n)‖) :=
            (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
        _ = ‖T‖ := by simp [lp.norm_single h2pos, hξ n]
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).ultrafilter_le_nhds _
      (le_principal_iff.mpr hmem)
    exact ⟨z, by rwa [Ultrafilter.coe_map] at hz⟩
  choose ωFun hω_lim using hlim_ex
  let ω : (Hsum →L[ℂ] Hsum) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    ⟨⟨ωFun, fun S T ↦ tendsto_nhds_unique (hω_lim (S + T)) (by
      simpa [add_apply, inner_add_right] using (hω_lim S).add (hω_lim T))⟩,
     fun c T ↦ tendsto_nhds_unique (hω_lim (c • T)) (by
      simpa [smul_apply, inner_smul_right] using (hω_lim T).const_mul c)⟩
    fun T hT ↦ by
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
      have hcl : IsClosed {z : ℂ | 0 ≤ z} := by
        rw [show {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | 0 = z.im} by
          ext z; simp [Complex.nonneg_iff]]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_eq continuous_const Complex.continuous_im)
      exact hcl.mem_of_tendsto (hω_lim T) (Eventually.of_forall fun n ↦ hpos.inner_nonneg_right _)
  have hω1 : ω 1 = 1 := tendsto_nhds_unique (hω_lim 1) (by
    rw [show (fun n : ℕ ↦ ⟪lp.single 2 n (ξ n),
        (1 : Hsum →L[ℂ] Hsum) (lp.single 2 n (ξ n))⟫_ℂ) = fun _ ↦ (1 : ℂ) by
      ext n; rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, lp.norm_single h2pos, hξ n]; simp]
    exact tendsto_const_nhds)
  have hlp_sum {ι : Type} (s : Finset ι) (g : ι → Hsum) (n : ℕ) :
      (∑ i ∈ s, g i) n = ∑ i ∈ s, g i n :=
    Finset.induction_on s (by simp) fun a t hat ih ↦ by
      rw [Finset.sum_insert hat, Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih]
  have hmap_pvm {Z C : Type} [Fintype C] (P : (n : ℕ) → Z → C → H n →L[ℂ] H n)
      (hP : ∀ n, IsCompletePVMSystem (H n) (P n)) (hPn : ∀ z c n, ‖P n z c‖ ≤ 1) :
      IsCompletePVMSystem Hsum (fun z c ↦ lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c)) := by
    refine ⟨fun z c ↦ ⟨?_, ?_⟩, fun z c₁ c₂ hne ↦ ?_, fun z ↦ ?_⟩
    · change lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c) * _ = _
      ext v n; change P n z c (P n z c (v n)) = P n z c (v n)
      exact congr($(((hP n).1 z c).isIdempotentElem.eq) (v n))
    · change star (lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c)) = _
      rw [ContinuousLinearMap.star_eq_adjoint,
        lp.adjoint_mapCLM _ zero_le_one _ zero_le_one (fun n ↦ by
          rw [LinearIsometryEquiv.norm_map]; exact hPn z c n)]
      ext v n; simp [← ContinuousLinearMap.star_eq_adjoint, ((hP n).1 z c).isSelfAdjoint.star_eq]
    · ext v n; change P n z c₁ (P n z c₂ (v n)) = 0
      simpa using congr($((hP n).2.1 z c₁ c₂ hne) (v n))
    · ext v n; change (∑ c : C, lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c)) v n = v n
      rw [sum_apply, hlp_sum]; change ∑ c : C, P n z c (v n) = v n
      rw [← sum_apply, (hP n).2.2 z, one_apply_eq_self]
  have hEsum_pvm := hmap_pvm E hE hE_norm
  have hFsum_pvm := hmap_pvm F hF hF_norm
  have hcomm_sum (x : X) (y : Y) (a : A) (b : B) : Esum x a * Fsum y b = Fsum y b * Esum x a := by
    ext v n; change E n x a (F n y b (v n)) = F n y b (E n x a (v n))
    exact congr($(hcomm n x y a b) (v n))
  have hp_eq : p = fun x y a b ↦ (ω (Esum x a * Fsum y b)).re := by
    ext x y a b
    have hre_lim : Tendsto (fun n ↦ (⟪lp.single 2 n (ξ n),
        (Esum x a * Fsum y b) (lp.single 2 n (ξ n))⟫_ℂ).re) (𝒰 : Filter ℕ)
        (𝓝 (ω (Esum x a * Fsum y b)).re) :=
      (Complex.continuous_re.tendsto _).comp (hω_lim (Esum x a * Fsum y b))
    have hpt (n : ℕ) : (⟪lp.single 2 n (ξ n),
        (Esum x a * Fsum y b) (lp.single 2 n (ξ n))⟫_ℂ).re = u n x y a b := by
      rw [hu_eq n, pvmCorrelationTable_apply]; congr 1
      have hsingle : (Esum x a * Fsum y b) (lp.single 2 n (ξ n)) =
          lp.single 2 n ((E n x a * F n y b) (ξ n)) := by
        ext m; by_cases hm : m = n
        · subst hm; change E m x a (F m y b (lp.single 2 m (ξ m) m)) = _
          simp [lp.single_apply, mul_apply_eq_comp]
        · change E m x a (F m y b (lp.single 2 n (ξ n) m)) = _; simp [lp.single_apply, hm]
      rw [hsingle, lp.inner_eq_tsum, tsum_eq_single n]
      · simp [lp.single_apply]
      · intro m hm; simp [lp.single_apply, hm]
    have hu_coord : Tendsto (fun n ↦ u n x y a b) (𝒰 : Filter ℕ) (𝓝 (p x y a b)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        (tendsto_pi_nhds.mp hu_tend x) y) a) b).mono_left (Ultrafilter.of_le atTop)
    simp_rw [hpt] at hre_lim; exact tendsto_nhds_unique hu_coord hre_lim
  rw [hp_eq]
  exact mem_commutingOperatorCorrelations_of_state ω hω1 Esum Fsum
    hEsum_pvm.1 hEsum_pvm.2.1 hEsum_pvm.2.2 hFsum_pvm.1 hFsum_pvm.2.1 hFsum_pvm.2.2 hcomm_sum

end ApproxSubsetCommuting

end CStarAlgebra
