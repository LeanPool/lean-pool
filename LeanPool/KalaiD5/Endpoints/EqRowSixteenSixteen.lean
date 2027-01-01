/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.JointResource
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SixteenGap
public import LeanPool.KalaiD5.Recognition.FullProductsResidual

/-!
# The `(16, 16)` equality remainder is impossible

* `CentralAt.sixteen_sixteen_profile`: at `s(P) = 243` with sixteen vertices and sixteen facets,
  `x(P) = x(P°) = 40` and `q = 0`;
* `CentralAt.false_of_sixteen_sixteen_of_excess_eq_forty`: the balanced shore `x = y = 40` is
  impossible, by summing `CentralAt.joint_resource_sum` over both shores with the flag ledger and
  the stress gap;
* `eqRow_sixteen_sixteen`: the equality row contract `EqRow 16 16`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At `s(P) = 243` with sixteen vertices and sixteen facets,
`x(P) = x(P°) = 40` and `q = 0`. -/
theorem CentralAt.sixteen_sixteen_profile [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hR : Residual P) (h243 : faceCount P = 243) (hn : fv P 1 = 16) (hm : fv P 5 = 16) :
    excess P = 40 ∧ excess (polar P) = 40 ∧ deficit P = 0 := by
  obtain ⟨hq, hxy, hx4, hy4, -⟩ := hc.sublevel_ledger hP hfull h5
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hfQ := hP.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hsQ : faceCount (polar P) ≤ 243 := by rw [faceCount_polar hP hfull hc]; omega
  have hA := hR.primal.not_combEquiv_three_one hP hfull hc h5 h243.le
  have hA' := hR.dual.not_combEquiv_three_one hQ hfQ hcQ h5Q hsQ
  have hpyr := fun G hG R a ↦ hR.primal.noFullPyramid h5 G hG R a
  have hpyr' := fun G hG R a ↦ hR.dual.noFullPyramid h5Q G hG R a
  have e51 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e15 : fv (polar P) 5 = fv P 1 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have h16' : (extremePoints ℝ (polar P)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hx36 := hc.thirty_six_le_excess_of_ncard_eq_sixteen hP hfull h5 h16 hA hpyr
  have hy36 := hcQ.thirty_six_le_excess_of_ncard_eq_sixteen hQ hfQ h5Q h16' hA' hpyr'
  have hxP : excess P ≠ 36 := fun h ↦ by
    have := hc.excess_polar_le_thirty_two_of_excess_eq_thirty_six hP hfull h5 h16 hm hA hpyr h
    omega
  have hxQ : excess (polar P) ≠ 36 := fun h ↦ by
    have := hcQ.excess_polar_le_thirty_two_of_excess_eq_thirty_six hQ hfQ h5Q h16'
      (by omega) hA' hpyr' h
    have a1 : fv (polar (polar P)) 2 = fv (polar P) 4 := by
      exact_mod_cast natCard_rank_polar hQ hP.core_polar (j := 4) (k := 2) (by omega)
    have a2 : fv (polar P) 4 = fv P 2 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 2) (k := 4) (by omega)
    have a3 : fv (polar (polar P)) 1 = fv (polar P) 5 := by
      exact_mod_cast natCard_rank_polar hQ hP.core_polar (j := 5) (k := 1) (by omega)
    simp only [excess] at this hx36
    omega
  omega

/-- No polytope with sixteen
vertices, sixteen facets, `x(P) = x(P°) = 40`, and no full `Δ₃ × Δ₁` and no full pyramid on
either shore. -/
theorem CentralAt.false_of_sixteen_sixteen_of_excess_eq_forty [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hn : fv P 1 = 16) (hm : fv P 5 = 16)
    (hA : ∀ F : Face P, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face P, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hA' : ∀ G : Face (polar P), IsFullFacet G →
      ¬ CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr' : ∀ G : Face (polar P), IsFullFacet G → ∀ (R : Set (Module.Dual ℝ E))
      (a : Module.Dual ℝ E), ¬ IsPyramid (G : Set (Module.Dual ℝ E)) R a)
    (hx : excess P = 40) (hy : excess (polar P) = 40) : False := by
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hfQ := hP.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e51 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e15 : fv (polar P) 5 = fv P 1 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have h16' : (extremePoints ℝ (polar P)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  -- `x(P°°) = x(P)`, read from face numbers by rank duality twice
  have hxx : excess (polar (polar P)) = 40 := by
    have a1 : fv (polar (polar P)) 2 = fv (polar P) 4 := by
      exact_mod_cast natCard_rank_polar hQ hP.core_polar (j := 4) (k := 2) (by omega)
    have a2 : fv (polar P) 4 = fv P 2 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 2) (k := 4) (by omega)
    have a3 : fv (polar (polar P)) 1 = fv (polar P) 5 := by
      exact_mod_cast natCard_rank_polar hQ hP.core_polar (j := 5) (k := 1) (by omega)
    simp only [excess] at hx ⊢
    omega
  have h64 : fv P 2 < 64 := by simp only [excess] at hx; omega
  have h64' : fv (polar P) 2 < 64 := by simp only [excess] at hy; omega
  obtain ⟨hJP, hJP'⟩ := hc.joint_resource_sum hP hfull h5 h16 hm h64 hA hpyr
  obtain ⟨hJQ, -⟩ := hcQ.joint_resource_sum hQ hfQ h5Q h16' (by omega) h64' hA' hpyr'
  obtain ⟨hBP, hBQ, hSP, -⟩ := hc.flag_ledger_of_ncard_eq_sixteen hP hfull h5 h16
  obtain ⟨-, -, hSQ, -⟩ := hcQ.flag_ledger_of_ncard_eq_sixteen hQ hfQ h5Q h16'
  obtain ⟨-, hxy, -, -, -, hk, -, hf, hg⟩ := hc.sublevel_ledger hP hfull h5
  have hGP := hc.finsum_pairLift_toricG2_eq_toricTau_sub hP hfull h5
  have hGQ := hc.finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull h5
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hP hfull h5
  obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hP hfull h5
  -- the summed price: `τ(P) + τ(Q) + 4k ≤ 8`, that is `a + b + 2k ≤ 4`, and `≤ 7` if `G_P > 0`
  have hsum : toricTau P + toricTau (polar P) + 4 * incidenceSurplus P ≤ 8 := by omega
  have hsumP : 0 < toricTau P - incidenceSurplus P →
      toricTau P + toricTau (polar P) + 4 * incidenceSurplus P ≤ 7 := fun h ↦ by
    have := hJP' (by omega)
    omega
  -- the stress gap (the stress gap)
  rcases Nat.lt_or_ge a 1 with ha1 | ha1
  · obtain ⟨h10, -⟩ := hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hP hfull h5 (by omega)
    omega
  rcases Nat.lt_or_ge b 1 with hb1 | hb1
  · obtain ⟨h10, -⟩ := hc.toricTau_eq_ten_of_toricTau_polar_eq_zero hP hfull h5 (by omega)
    omega
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · have h14 := hc.fourteen_le_coupling_sum_of_toricTau_eq_two hP hfull h5 (by omega)
    rw [← polygonDefect_eq_finsum] at h14
    have := hsumP (by omega)
    omega
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have h14 := hc.fourteen_le_coupling_sum_of_toricTau_polar_eq_two hP hfull h5 (by omega)
    rw [← polygonDefect_eq_finsum] at h14
    omega
  · have := hsumP (by omega)
    omega

/-- The equality row contract `(16,16)`. -/
theorem eqRow_sixteen_sixteen : EqRow 16 16 := by
  intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
  obtain ⟨hx, hy, -⟩ := hc.sixteen_sixteen_profile hP hfull h5 hR h243 hn hm
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hfQ := hP.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hsQ : faceCount (polar P) ≤ 243 := by rw [faceCount_polar hP hfull hc]; omega
  exact hc.false_of_sixteen_sixteen_of_excess_eq_forty hP hfull h5 hn hm
    (hR.primal.not_combEquiv_three_one hP hfull hc h5 h243.le)
    (fun G hG R a ↦ hR.primal.noFullPyramid h5 G hG R a)
    (hR.dual.not_combEquiv_three_one hQ hfQ hcQ h5Q hsQ)
    (fun G hG R a ↦ hR.dual.noFullPyramid h5Q G hG R a) hx hy

end KalaiD5
