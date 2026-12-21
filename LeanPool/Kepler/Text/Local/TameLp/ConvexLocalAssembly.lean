/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ConvexLocalAssembly, Root
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Graphs.GoodList.GoodListDefs
public import LeanPool.Kepler.Graphs.StaticPeel.HypermapExt
public import LeanPool.Kepler.Text.Fan.ContraFan
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.GaussBonnet.SplitFanDiag
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Local.LocalFan.OrbitKit
public import LeanPool.Kepler.Text.Local.Scs.MainEstimate
public import LeanPool.Kepler.Text.Local.TameLp.Jgtdebu
public import LeanPool.Kepler.Text.Local.TameLp.ListHypermap
public import LeanPool.Kepler.Text.Local.TameLp.RestrictedDih2k
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs

/-!
# Closed-Fan Wedge Kit, `ConvexLocalFan`, `MQMSMAB_adm1`, and hLP Wrappers

End-to-end local-fan convexity assembly and tame/hLP inequality interfaces
ported from Flyspeck `leaf_cell.hl`, `lp_main_estimate-compiled.hl`, and
`MQMSMAB-compiled.hl`:
* Closed-fan wedge inclusion (`CLOSED_WEDGE_LT_PI`), 2-regularity in the slice
  world, chord-free lemma, and `ConvexLocalFan` assembly.
* `ineq_tauK_tauVEF_std` (`K = 4, 5, 6`) and `MQMSMAB_adm1`.
* Public hLP M2.5 wrappers (`ineq_tau4_diag3_tauVEF`, `ineq_tau5_diags_tauVEF`).
-/

@[expose] public section

/-! ### Section: `ConvexLocalAssembly` -/
section
namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan

variable {V : Set V3} {E : Set (Set V3)}

/-! ## 1. Auxiliary Packing & Cone Closure Lemmas -/

private theorem yk10_packingFinite (hV : Packing V) (hsub : V ⊆ ballAnnulus) : V.Finite := by
  have hVb : V ⊆ Metric.ball 0 3 := fun v hv => by
    have hp := hsub hv
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] at hp
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hp.1, show (2 : ℝ) * h0 < 3 by norm_num [h0]]
  rw [← Set.inter_eq_left.mpr hVb]
  exact hV.finite_inter_ball 3

private theorem yk10_affGt_subset_affGe {s t : Set V3} : affGt s t ⊆ affGe s t :=
  fun _ ⟨g, hfin, hsum, hpos, hone⟩ => ⟨g, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩

private def yk10_coneF {n : ℕ} (v : Fin n → V3) : Set V3 :=
  {z : V3 | ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ z = ∑ j, c j • v j}

private theorem yk10_exists_nonneg_rep_with_zero {n : ℕ} {v : Fin n → V3} {coef : Fin n → ℝ}
    (hrel : ∃ g : Fin n → ℝ, (∑ j, g j • v j = 0) ∧ (∃ j, g j ≠ 0))
    (hcoef : ∀ j, 0 ≤ coef j) :
    ∃ coef' : Fin n → ℝ, (∀ j, 0 ≤ coef' j) ∧ (∃ j, coef' j = 0) ∧
      (∑ j, coef' j • v j = ∑ j, coef j • v j) := by
  obtain ⟨g, hgsum, j, hgj⟩ := hrel
  have ⟨g', hg'sum, j, hg'j⟩ : ∃ g' : Fin n → ℝ, (∑ k, g' k • v k = 0) ∧ (∃ k, 0 < g' k) := by
    by_cases h : ∃ k, 0 < g k
    · obtain ⟨k, hk⟩ := h; exact ⟨g, hgsum, k, hk⟩
    · push Not at h
      refine ⟨-g, ?_, j, neg_pos.mpr (lt_of_le_of_ne (h j) hgj)⟩
      simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hgsum
  let S : Finset (Fin n) := Finset.univ.filter fun k => 0 < g' k
  obtain ⟨j0, hj0S, hj0min⟩ := Finset.exists_min_image S (fun k => coef k / g' k) ⟨j, by simp [S,
    hg'j]⟩
  have hg'j0 : 0 < g' j0 := (Finset.mem_filter.mp hj0S).2
  set lam : ℝ := coef j0 / g' j0
  refine ⟨fun k => coef k - lam * g' k, fun k => ?_,
    ⟨j0, by simp [lam, div_mul_cancel₀ _ hg'j0.ne']⟩, ?_⟩
  · by_cases hk : k ∈ S
    · have hg'k : 0 < g' k := (Finset.mem_filter.mp hk).2
      have := mul_le_mul_of_nonneg_right (hj0min k hk) hg'k.le
      rw [div_mul_cancel₀ _ hg'k.ne'] at this; linarith
    · have hg'k : g' k ≤ 0 := not_lt.mp (by simpa [S] using hk)
      linarith [hcoef k, mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hcoef j0) hg'j0.le) hg'k]
  · simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hg'sum, smul_zero, sub_zero]

private theorem yk10_isClosed_coneF : ∀ {n : ℕ} (v : Fin n → V3), IsClosed (yk10_coneF v)
  | 0, v => by
    have : yk10_coneF v = {0} := by
      ext z; simp only [yk10_coneF, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.univ_eq_empty,
        Finset.sum_empty]
      exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨Fin.elim0, fun j => j.elim0, hz⟩⟩
    rw [this]; exact isClosed_singleton
  | n + 1, v => by
    by_cases hli : LinearIndependent ℝ v
    · let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] V3 :=
        { toFun := fun c => ∑ j, c j • v j
          map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
      have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun c d hcd => funext fun j => by
        have h0 : ∑ k, (c k - d k) • v k = 0 := by
          have h1 : L (c - d) = 0 := by rw [map_sub, hcd, sub_self]
          simpa [L, Pi.sub_apply] using h1
        linarith [Fintype.linearIndependent_iff.mp hli (fun k => c k - d k) h0 j]
      have hO : IsClosed {c : Fin (n + 1) → ℝ | ∀ j, 0 ≤ c j} := by
        rw [show {c : Fin (n + 1) → ℝ | ∀ j, 0 ≤ c j} = ⋂ j, {c | 0 ≤ c j} by ext; simp]
        exact isClosed_iInter fun j => isClosed_Ici.preimage (continuous_apply j)
      have hset : yk10_coneF v = L '' {c : Fin (n + 1) → ℝ | ∀ j, 0 ≤ c j} := by
        ext z; exact ⟨fun ⟨c, hc, hz⟩ => ⟨c, hc, hz.symm⟩, fun ⟨c, hc, hz⟩ => ⟨c, hc, hz.symm⟩⟩
      rw [hset]; exact (L.isClosedEmbedding_of_injective hker).isClosedMap _ hO
    · have hEq : yk10_coneF v = ⋃ k : Fin (n + 1), yk10_coneF (v ∘ k.succAbove) := by
        ext z; simp only [Set.mem_iUnion]; constructor
        · rintro ⟨c, hc, rfl⟩
          obtain ⟨c', hc', ⟨k, hk0⟩, hsum⟩ := yk10_exists_nonneg_rep_with_zero
            (Fintype.not_linearIndependent_iff.mp hli) hc
          refine ⟨k, fun j => c' (k.succAbove j), fun j => hc' _, ?_⟩
          rw [← hsum, Fin.sum_univ_succAbove _ k, hk0, zero_smul, zero_add]; rfl
        · rintro ⟨k, c, hc, rfl⟩
          refine ⟨k.insertNth 0 c, fun j => ?_, ?_⟩
          · by_cases hjk : j = k
            · subst hjk; simp
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk; simpa using hc i
          · rw [Fin.sum_univ_succAbove _ k]; simp [Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove]
      rw [hEq]
      exact isClosed_iUnion_of_finite fun k => yk10_isClosed_coneF (v ∘ k.succAbove)

/-! ## 2. `affGe` 2+2 Closure and Wedge Inclusion (`CLOSED_WEDGE_LT_PI`) -/

private theorem yk10_sum4 {g : V3 → ℝ} {a b c d : V3} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hfin : ({a, b} ∪ {c, d} : Set V3).Finite) :
    ∑ w ∈ hfin.toFinset, g w = g a + g b + g c + g d ∧
      ∑ w ∈ hfin.toFinset, g w • w = g a • a + g b • b + g c • c + g d • d := by
  have h4 : hfin.toFinset = ({a, b, c, d} : Finset V3) := by
    ext; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [h4, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton,
    Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  exact ⟨by ring, by abel⟩

private theorem yk10_mem_affGe22_iff {u0 u1 u2 u3 : V3} (h01 : u0 ≠ u1)
    (h02 : u2 ≠ u0) (h03 : u3 ≠ u0) (h12 : u2 ≠ u1) (h13 : u3 ≠ u1) (h23 : u2 ≠ u3)
    {y : V3} :
    y ∈ affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) ↔
      ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • u0 + t2 • u1 + t3 • u2 + t4 • u3 := by
  have hfin : ({u0, u1} ∪ {u2, u3} : Set V3).Finite := by simp
  constructor
  · rintro ⟨f, hfin', hsum, hpos, hone⟩
    have hs := yk10_sum4 (g := f) h01 h02.symm h03.symm h12.symm h13.symm h23 hfin'
    exact ⟨f u0, f u1, f u2, f u3, hpos u2 (by simp), hpos u3 (by simp),
      by linarith [hone, hs.1], hsum.trans hs.2⟩
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum4, hyeq⟩
    let g : V3 → ℝ := fun z => if z = u0 then t1 else if z = u1 then t2 else if z = u2 then t3 else
      t4
    have hs := yk10_sum4 (g := g) h01 h02.symm h03.symm h12.symm h13.symm h23 hfin
    have hg0 : g u0 = t1 := by simp [g]
    have hg1 : g u1 = t2 := by simp [g, h01.symm]
    have hg2 : g u2 = t3 := by simp [g, h02, h12]
    have hg3 : g u3 = t4 := by simp [g, h03, h13, h23.symm]
    refine ⟨g, hfin, by rw [hs.2, hg0, hg1, hg2, hg3]; exact hyeq, ?_,
      by rw [hs.1, hg0, hg1, hg2, hg3]; exact hsum4⟩
    rintro _ (rfl | rfl); exacts [hg2 ▸ ht3, hg3 ▸ ht4]

/-- `affGe {u0, u1} {u2, u3}` is closed (two translated finitely generated cones). -/
theorem yk10_isClosed_affGe22 {u0 u1 u2 u3 : V3}
    (h01 : u0 ≠ u1) (h02 : u2 ≠ u0) (h03 : u3 ≠ u0) (h12 : u2 ≠ u1)
    (h13 : u3 ≠ u1) (h23 : u2 ≠ u3) :
    IsClosed (affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3)) := by
  have hEq : affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) =
      (fun y : V3 => y - u0) ⁻¹' yk10_coneF ![u1 - u0, u2 - u0, u3 - u0] ∪
      (fun y : V3 => y - u0) ⁻¹' yk10_coneF ![u0 - u1, u2 - u0, u3 - u0] := by
    ext y; simp only [Set.mem_union, Set.mem_preimage, yk10_coneF, Set.mem_ofPred_eq,
      yk10_mem_affGe22_iff h01 h02 h03 h12 h13 h23]
    constructor
    · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum4, hyeq⟩
      have hcombo : y - u0 = t2 • (u1 - u0) + t3 • (u2 - u0) + t4 • (u3 - u0) := by
        rw [hyeq, show t1 = 1 - t2 - t3 - t4 by linarith]; module
      by_cases hsign : 0 ≤ t2
      · exact Or.inl ⟨![t2, t3, t4], fun j => by fin_cases j <;> simp [hsign, ht3, ht4],
          by simpa [Fin.sum_univ_three] using hcombo⟩
      · exact Or.inr ⟨![-t2, t3, t4], fun j => by fin_cases j <;> simp [ht3, ht4]; linarith,
          by
            rw [Fin.sum_univ_three]
            change y - u0 = (-t2) • (u0 - u1) + t3 • (u2 - u0) + t4 • (u3 - u0)
            rw [hcombo]
            module⟩
    · rintro (⟨c, hc, hyeq⟩ | ⟨c, hc, hyeq⟩)
      · refine ⟨1 - c 0 - c 1 - c 2, c 0, c 1, c 2, hc 1, hc 2, by ring, ?_⟩
        rw [Fin.sum_univ_three] at hyeq
        rw [show y = (y - u0) + u0 by abel, hyeq]; simp; module
      · refine ⟨1 + c 0 - c 1 - c 2, -c 0, c 1, c 2, hc 1, hc 2, by ring, ?_⟩
        rw [Fin.sum_univ_three] at hyeq
        rw [show y = (y - u0) + u0 by abel, hyeq]; simp; module
  rw [hEq]
  exact ((yk10_isClosed_coneF _).preimage (continuous_id.sub continuous_const)).union
    ((yk10_isClosed_coneF _).preimage (continuous_id.sub continuous_const))

private theorem yk10_affGe22_subset_wedgeGe {u0 u1 u2 u3 : V3}
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (h23 : u2 ≠ u3) (hπ : azim u0 u1 u2 u3 < Real.pi) :
    affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) ⊆ wedgeGe u0 u1 u2 u3 := by
  classical
  have h01 : u0 ≠ u1 := fun he => h2 (he ▸ collinear3_of_eq rfl)
  have hu2v0 : u2 ≠ u0 := fun he => h2 (collinear3_pair_left he)
  have hu2v1 : u2 ≠ u1 := fun he => h2 (collinear3_pair_right he)
  have hu3v0 : u3 ≠ u0 := fun he => h3 (collinear3_pair_left he)
  have hu3v1 : u3 ≠ u1 := fun he => h3 (collinear3_pair_right he)
  intro y hy
  obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum4, hyeq⟩ :=
    (yk10_mem_affGe22_iff h01 hu2v0 hu3v0 hu2v1 hu3v1 h23).mp hy
  have hcombo : y - u0 = t2 • (u1 - u0) + t3 • (u2 - u0) + t4 • (u3 - u0) := by
    rw [hyeq, show t1 = 1 - t2 - t3 - t4 by linarith]; module
  by_cases hcoly : Collinear3 u0 u1 y
  · refine ⟨azim_nonneg _ _ _ _, ?_⟩
    rw [azim, ite_eq_left_iff.mpr fun h => absurd (Or.inr hcoly) h]
    exact azim_nonneg _ _ _ _
  · by_cases ht3z : t3 = 0
    · by_cases ht4z : t4 = 0
      · exact (hcoly ((collinear3_iff_smul h01.symm).mpr
          ⟨t2, by simpa [ht3z, ht4z] using hcombo⟩)).elim
      · have hymem : y ∈ affGt ({u0, u1} : Set V3) ({u3} : Set V3) :=
          (affGt_pair_iff h01 hu3v0 hu3v1).mpr ⟨t4, lt_of_le_of_ne ht4 (Ne.symm ht4z), t2,
            by rw [hcombo, ht3z]; module⟩
        exact ⟨azim_nonneg _ _ _ _, ((azim_eq_azim_iff h2 h3 hcoly).mpr hymem).symm.le⟩
    · have ht3p : 0 < t3 := lt_of_le_of_ne ht3 (Ne.symm ht3z)
      by_cases ht4z : t4 = 0
      · have hymem : y ∈ affGt ({u0, u1} : Set V3) ({u2} : Set V3) :=
          (affGt_pair_iff h01 hu2v0 hu2v1).mpr ⟨t3, ht3p, t2, by rw [hcombo, ht4z]; module⟩
        have hzero : azim u0 u1 u2 y = 0 := ((azim_eq_azim_iff h2 h2 hcoly).mpr hymem).symm.trans
          (azim_self _ _ _)
        exact ⟨azim_nonneg _ _ _ _, hzero ▸ azim_nonneg _ _ _ _⟩
      · have ht4p : 0 < t4 := lt_of_le_of_ne ht4 (Ne.symm ht4z)
        by_cases hz0 : azim u0 u1 u2 u3 = 0
        · obtain ⟨c, hc, h, hcombo3⟩ := (affGt_pair_iff h01 hu2v0 hu2v1).mp
            ((azim_eq_zero_iff_alt h2 h3).mp hz0)
          have hymem : y ∈ affGt ({u0, u1} : Set V3) ({u2} : Set V3) :=
            (affGt_pair_iff h01 hu2v0 hu2v1).mpr ⟨t3 + t4 * c, by nlinarith, t2 + t4 * h,
              by rw [hcombo, hcombo3]; module⟩
          have hzero : azim u0 u1 u2 y = 0 := ((azim_eq_azim_iff h2 h2 hcoly).mpr hymem).symm.trans
            (azim_self _ _ _)
          exact ⟨azim_nonneg _ _ _ _, hzero ▸ azim_nonneg _ _ _ _⟩
        · have hdisj22 : Disjoint ({u0, u1} : Set V3) ({u2, u3} : Set V3) := by
            rw [Set.disjoint_left]; rintro _ (rfl | rfl) (rfl | rfl)
            exacts [hu2v0 rfl, hu3v0 rfl, hu2v1 rfl, hu3v1 rfl]
          have hyGt : y ∈ Kepler.Geom.wedge u0 u1 u2 u3 := by
            rw [wedge_eq_affGt h2 h3 (lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm hz0)) hπ,
              affGt2_2 hdisj22]
            exact ⟨t1, t2, t3, t4, ht3p, ht4p, hsum4, hyeq⟩
          exact ⟨hyGt.2.1.le, hyGt.2.2.le⟩

private theorem yk10_closure_wedge_subset_wedgeGe (u0 u1 u2 u3 : V3)
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (h23 : u2 ≠ u3) (hπ : azim u0 u1 u2 u3 < Real.pi) :
    closure (Kepler.Geom.wedge u0 u1 u2 u3) ⊆ wedgeGe u0 u1 u2 u3 := by
  have hclosed := yk10_isClosed_affGe22 (fun (he : u0 = u1) => h2 (he ▸ collinear3_of_eq rfl))
    (fun he => h2 (collinear3_pair_left he)) (fun he => h3 (collinear3_pair_left he))
    (fun he => h2 (collinear3_pair_right he)) (fun he => h3 (collinear3_pair_right he)) h23
  have hsub1 : Kepler.Geom.wedge u0 u1 u2 u3 ⊆ affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3) :=
    fun y hy => yk10_affGt_subset_affGe (wedge_eq_affGt h2 h3 (lt_of_le_of_lt (azim_nonneg _ _ _ _)
      hy.2.2) hπ ▸ hy)
  exact (closure_minimal hsub1 hclosed).trans (yk10_affGe22_subset_wedgeGe h2 h3 h23 hπ)

private theorem yk10_one_lt_ee_ePrime {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {b : V3 × V3} (hb : b ∈ dart1OfFan V E) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V E hfan b) {e : V3 × V3} (he : e ∈ f) :
    1 < (ee e.1 (ePrime_p2 E f)).ncard := by
  have hd1 : e ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ he)
  let fm := @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E
    hfan)
  have hco : (⇑fm) = fFanPairExt 0 V E := funext fun z => yk2_apply_faceMap hfan z
  have hsymm_mem' : fm.symm e ∈ yk2_faceOrbit 0 V E hfan b := yk2_faceOrbit_symm_closure hfan (hf ▸
    he)
  have hinv : fm.symm e = Function.invFun (fFanPairExt 0 V E) e := by
    have h0 : fm (Function.invFun (⇑fm) e) = e := Function.invFun_eq ⟨fm.symm e, fm.apply_symm_apply
      e⟩
    exact (hco ▸ (Equiv.eq_symm_apply fm).mpr h0).symm
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, ite_eq_left hd1] at hsymm_mem'
  have hsig_dart : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb hsymm_mem'
  have hN'e : e.2 ∈ ee e.1 (ePrime_p2 E f) := (yk6_in_ePrime f e.1 e.2).mpr ⟨hd1, Or.inl he⟩
  have hN'σ : sigmaFan 0 V E e.1 e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 _).mpr ⟨Set.pair_comm e.1 _ ▸ hsig_dart, Or.inr (hf ▸ hsymm_mem')⟩
  have hsigne : sigmaFan 0 V E e.1 e.2 ≠ e.2 := by
    by_cases hsoe1 : setOfEdge e.1 V E = {e.2}
    · exact absurd (yk6_fs_ncard_gt1 hfan hfs hd1) (by rw [hsoe1]; simp)
    · exact (SIGMA_FAN hsoe1 hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.1
  have hfinN' : (ee e.1 (ePrime_p2 E f)).Finite :=
    (remark_finite_fan1 e.1 V E hfan.2.2.1.1).subset fun z hz =>
      ⟨yk6_ePrime_subset f hz, FAN_EDGE_EL_V hfan (yk6_ePrime_subset f hz)⟩
  have hpair2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3) ⊆ ee e.1 (ePrime_p2 E f) := by
    rintro _ (rfl | rfl); exacts [hN'e, hN'σ]
  have := Set.ncard_le_ncard hpair2 hfinN'
  rw [Set.ncard_pair hsigne.symm] at this; omega

private theorem yk10_vPrime_subset_wedgeInFanGe (V : Set V3) (hlpfan : LpFan V (ESTD V))
    {b : V3 × V3} (hb : b ∈ dart1OfFan V (ESTD V)) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) {x : V3 × V3} (hx : x ∈ f) :
    vPrime_p2 V f ⊆ wedgeInFanGe x (ePrime_p2 (ESTD V) f) := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hx1 : x ∈ dart1OfFan V (ESTD V) := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hx)
  have hbr : 1 < (ee x.1 (ePrime_p2 (ESTD V) f)).ncard := yk10_one_lt_ee_ePrime hfan hfs hb hf hx
  have hncard1 : 1 < (setOfEdge x.1 V (ESTD V)).ncard := yk6_fs_ncard_gt1 hfan hfs hx1
  have hfullE : 1 < (ee x.1 (ESTD V)).ncard := by rwa [wk_ee_eq_setOfEdge hfan x.1]
  have hπ : azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) < Real.pi := by
    have h1 := hfs x (Set.mem_union_right _ hx1)
    have h2 : azimDart V (ESTD V) x = azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
      simp only [Fan.azimDart, Fan.azimFan, gt_iff_lt, edge_ne_of_fan hfan hx1, hncard1, ↓reduceIte]
    rwa [← h2]
  have hσE : ({x.1, sigmaFan 0 V (ESTD V) x.1 x.2} : Set V3) ∈ ESTD V :=
    (properties_of_setOfEdge_fan 0 V (ESTD V) x.1 _ hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V (ESTD V) x.1 x.2 hfan).mp hx1))
  have hσb : sigmaFan 0 V (ESTD V) x.1 x.2 ≠ x.2 := by
    by_cases hsoe1 : setOfEdge x.1 V (ESTD V) = {x.2}
    · exact absurd hncard1 (by rw [hsoe1]; simp)
    · exact (SIGMA_FAN hsoe1 hfan (FAN_in_setOfEdge 0 V (ESTD V) x.1 x.2 hfan hx1).2.2.1).2.1
  have hσeq : azim 0 x.1 x.2 (sigmaFan 0 Set.univ (ePrime_p2 (ESTD V) f) x.1 x.2) =
      azim 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
    have h := yk6_azimInFan_ePrime_eq hfan hfs b hb f hf hx
    unfold azimInFan at h
    simpa [hbr, hfullE, wk_sigmaFan_congr hfan] using h
  intro z hz
  unfold wedgeInFanGe; rw [ite_eq_left_iff.mpr fun h => absurd hbr h]
  rw [show wedgeGe 0 x.1 x.2 (sigmaFan 0 Set.univ (ePrime_p2 (ESTD V) f) x.1 x.2) =
    wedgeGe 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) by unfold wedgeGe; rw [hσeq]]
  obtain ⟨w, hwf⟩ := hz.2
  have hzw : (z, w) ∈ dart1OfFan V (ESTD V) := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hwf)
  have hfs_face : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V (ESTD V) hfan) := by
    have : f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet :=
      hf.symm ▸ wk_face_mem_faceSet (mem_dartsTl hb)
    simpa [Hypermap.faceSet, dartsTl_eq, faceMapTl_eq] using this
  have hpc := POINT_IN_CLOSURE_AFF_GT_1_2 0 z w
    (fun he => hfan.2.2.2.1 (he ▸ hz.1))
    (fun he => hfan.2.2.2.1 (he ▸ (yk2_dart_fst_snd_mem_V hfan hzw).2))
    (edge_ne_of_fan hfan hzw)
  have hA3 := AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl V (ESTD V) f (z, w) hfan
    hconf.1 hconf.2.1 hfs_face hwf
  have hA2 := DARTSET_LEADS_INTO_SUBSET_WDART_FAN hfan hfs_face hx hconf
  have hwd : wDartFan 0 V (ESTD V) (0, x.1, x.2, sigmaFan 0 V (ESTD V) x.1 x.2) =
      Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2) := by
    simp only [wDartFan, hncard1, ↓reduceIte]
  have hz3 : z ∈ closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V (ESTD V) x.1 x.2)) := by
    have := closure_mono (hA3.trans (closure_mono (hwd ▸ hA2))) hpc
    rwa [closure_closure] at this
  exact yk10_closure_wedge_subset_wedgeGe 0 x.1 x.2 _ (fan_not_collinear hfan hx1)
    (fan_not_collinear hfan hσE) hσb.symm hπ hz3

/-! ## 3. 2-Regularity and `ConvexLocalFan` Assembly -/

private noncomputable def yk10sdarts (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    Finset (V3 × V3) :=
  @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan)

private noncomputable def yk10snn (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    Equiv.Perm (V3 × V3) :=
  @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan)

private theorem yk10sdarts_coe (hfan : FAN 0 V E) :
    (↑(yk10sdarts V E hfan) : Set (V3 × V3)) = dart1OfFan V E :=
  Set.Finite.coe_toFinset (finite_dart1_fan hfan)

private theorem yk10snn_apply (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (yk10snn V E hfan) d = nFanPair 0 V E d := by
  have hmem : d ∈ (finite_dart1_fan hfan).toFinset := (Set.Finite.mem_toFinset _).mpr hd
  change @Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan) d = nFanPair 0 V E d
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Fan.res, Finset.mem_coe, hmem,
    ↓reduceIte]

private theorem yk10_azim3 {V : Set V3} {E : Set (Set V3)} (hfan : Fan.FAN 0 V E)
    {v u0 s q : V3} (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
    (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q) (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
    (hsne : s ≠ u0) : False := by
  have hadd := Fan.sum2_azim_fan hfan hu0E hsE hqE hmin1
  have hzero : azim 0 v u0 s ≠ 0 := fun hzz =>
    hsne (Fan.unique_azim0_point_fan hfan hu0E hsE hzz).symm
  have hcomp : azim 0 v s u0 = 2 * Real.pi - azim 0 v u0 s := by
    rw [azim_compl (Fan.fan_not_collinear hfan hu0E) (Fan.fan_not_collinear hfan hsE),
      ite_eq_right_iff.mpr fun h => absurd h hzero]
  linarith [azim_lt_two_pi (v := 0) (w := v) (w1 := u0) (w2 := q)]

private theorem yk10TwoLe {V : Set V3} {E : Set (Set V3)} {b : V3 × V3} {f : Set (V3 × V3)}
    (hfan : FAN 0 V E) (hb : b ∈ dart1OfFan V E)
    (hf : f = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)) b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (hFF : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f)
    (hD : @Dih2k (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard) :
    ∀ v ∈ vPrime_p2 V f, 2 ≤ (ee v (ePrime_p2 E f)).ncard := by
  intro v hv
  let D' : Set (V3 × V3) := ↑(yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  let nn := yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan'
  have hD' : D' = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk10sdarts_coe hfan'
  have hfdart1 : ∀ d ∈ f, d ∈ dart1OfFan V E := fun d hd => by
    rw [← yk10sdarts_coe hfan]
    have hd' : d ∈ orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)) b := hf ▸ hd
    exact @Hypermap.face_subset_darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan) (x := b) ((Set.Finite.mem_toFinset _).mpr hb) d hd'
  have hbF : b ∈ f := hFF ▸ mem_orbitMap_self _ _
  have hb' : b ∈ yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan' :=
    Finset.mem_coe.mp (show b ∈ D' by rw [hD']; exact ⟨b.1, b.2, rfl, hb, hbF⟩)
  have hbelt : D' = f ∪ nn '' f := by have h2 := hD.2.1 b hb'; rw [hFF] at h2; exact h2.symm
  have hFFsub : f ⊆ D' := hbelt ▸ Set.subset_union_left
  have hfinF : f.Finite := (yk10sdarts _ _ hfan').finite_toSet.subset hFFsub
  have hdisj : f ∩ nn '' f = ∅ := by
    have hun := Set.ncard_union_add_ncard_inter f (nn '' f) hfinF (hfinF.image nn)
    have hcardU : (f ∪ nn '' f).ncard = (yk10sdarts _ _ hfan').card := by
      rw [← hbelt, Set.ncard_coe_finset]
    have hcardD : (yk10sdarts (vPrime_p2 V f) (ePrime_p2 E f) hfan').card = 2 * f.ncard := hD.1
    rw [hcardU, hcardD, Set.InjOn.ncard_image (fun _ _ _ _ hc => nn.injective hc)] at hun
    exact (Set.ncard_eq_zero (hfinF.subset Set.inter_subset_left)).mp (by omega)
  have hcardSv : {d : V3 × V3 | d ∈ D' ∧ d.1 = v}.ncard = (ee v (ePrime_p2 E f)).ncard := by
    have hSvimg : {d : V3 × V3 | d ∈ D' ∧ d.1 = v} = (fun w : V3 => (v, w)) '' ee v (ePrime_p2 E f)
      := by
      ext ⟨dv, dw⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hd, rfl⟩; rw [hD'] at hd; exact ⟨dw, hd, rfl, rfl⟩
      · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨hD'.symm ▸ hw, rfl⟩
    rw [hSvimg]
    exact Set.InjOn.ncard_image fun _ _ _ _ hc => by simpa using hc
  have hnz1 : ∀ z ∈ f, (nn z).1 = z.1 := fun z hz => by
    rw [yk10snn_apply hfan' (hD' ▸ hFFsub hz)]; rfl
  let Tv : Set (V3 × V3) := {d | d ∈ f ∧ d.1 = v}
  have hsplit : {d : V3 × V3 | d ∈ D' ∧ d.1 = v} = Tv ∪ nn '' Tv := by
    ext d; simp only [Tv, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]; constructor
    · rintro ⟨hd, hd1⟩
      rcases hbelt ▸ hd with hF | ⟨z, hzF, rfl⟩
      · exact Or.inl ⟨hF, hd1⟩
      · exact Or.inr ⟨z, ⟨hzF, (hnz1 z hzF).symm.trans hd1⟩, rfl⟩
    · rintro (⟨hF, hd1⟩ | ⟨z, ⟨hzF, hz1⟩, rfl⟩)
      · exact ⟨hbelt ▸ Or.inl hF, hd1⟩
      · exact ⟨hbelt ▸ Or.inr ⟨z, hzF, rfl⟩, (hnz1 z hzF).trans hz1⟩
  have hdisjT : Tv ∩ nn '' Tv = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun d ⟨hdT, z, hzT, hzd⟩ =>
    by
    have : d ∈ f ∩ nn '' f := ⟨hdT.1, z, hzT.1, hzd⟩
    rw [hdisj] at this; exact this
  have hTvfin : Tv.Finite := hfinF.subset fun _ h => h.1
  have hunT := Set.ncard_union_add_ncard_inter Tv (nn '' Tv) hTvfin (hTvfin.image nn)
  rw [← hsplit, hcardSv, hdisjT, Set.ncard_empty,
    Set.InjOn.ncard_image (fun _ _ _ _ hc => nn.injective hc)] at hunT
  obtain ⟨w0, hw0f⟩ := hv.2
  have hTvne : Tv.Nonempty := by
    have hvd : (v, w0) ∈ Tv ∪ nn '' Tv :=
      hsplit ▸ ⟨hD'.symm ▸ ⟨v, w0, rfl, hfdart1 _ hw0f, hw0f⟩, rfl⟩
    rcases hvd with hT | ⟨z, hzT, _⟩; exacts [⟨(v, w0), hT⟩, ⟨z, hzT⟩]
  have := (Set.ncard_pos hTvfin).mpr hTvne; omega

private theorem yk10SigmaBnd {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (hD : @Dih2k (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard) :
    ∀ v ∈ vPrime_p2 V f, (ee v (ePrime_p2 E f)).ncard ≤ 2 := by
  intro v _
  have hEEsoe : ee v (ePrime_p2 E f) = Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) :=
    Set.ext fun w => properties_of_setOfEdge_fan 0 _ _ v w hfan'
  have hnnSq : ∀ d : V3 × V3, yk10snn _ _ hfan' (yk10snn _ _ hfan' d) = d := fun d => by
    have h := hD.2.2.2.2.2; rw [pow_succ, pow_one] at h
    exact congrArg (fun p : Equiv.Perm (V3 × V3) => p d) h
  by_cases hEu : ee v (ePrime_p2 E f) = ∅
  · rw [hEu, Set.ncard_empty]; exact zero_le
  · obtain ⟨u0, hu0⟩ := Set.nonempty_iff_ne_empty.mpr hEu
    have hu0soe : u0 ∈ Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := hEEsoe ▸ hu0
    by_cases hcA : ee v (ePrime_p2 E f) ⊆ {u0}
    · exact (Set.ncard_le_ncard hcA (Set.finite_singleton u0)).trans (by simp)
    · have hneU : Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {u0} := fun he =>
        hcA fun q hq => by have hqS : q ∈ Fan.setOfEdge v _ _ := hEEsoe ▸ hq; simpa [he] using hqS
      obtain ⟨hsm, hsne, hsmin⟩ := Fan.SIGMA_FAN hneU hfan' hu0soe
      set s : V3 := Fan.sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u0
      have hstep1 : yk10snn (vPrime_p2 V f) (ePrime_p2 E f) hfan' (v, u0) = (v, s) := by
        rw [yk10snn_apply hfan' hu0]; rfl
      have key := hnnSq (v, u0)
      rw [hstep1, yk10snn_apply hfan' hsm.1] at key
      have hz : Fan.sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v s = u0 := congrArg Prod.snd key
      have hneS : Fan.setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {s} := fun he =>
        hsne (show u0 = s by simpa [he] using hu0soe).symm
      obtain ⟨-, -, hsmin2⟩ := Fan.SIGMA_FAN hneS hfan'
        ((properties_of_setOfEdge_fan 0 _ _ v s hfan').mp hsm.1)
      rw [hz] at hsmin2
      have hsub2 : ee v (ePrime_p2 E f) ⊆ {u0, s} := fun q hq => by
        by_cases hqu : q = u0; · exact hqu ▸ Set.mem_insert u0 {s}
        by_cases hqs : q = s; · exact hqs ▸ Set.mem_insert_of_mem u0 rfl
        exact (yk10_azim3 hfan' hu0 hsm.1 hq (hsmin q (hEEsoe ▸ hq) hqu)
          (hsmin2 q (hEEsoe ▸ hq) hqs) hsne).elim
      exact (Set.ncard_le_ncard hsub2 (by simp)).trans (by rw [Set.ncard_pair hsne.symm])

private theorem yk10_convexLocalFan (V : Set V3) (hlpfan : LpFan V (ESTD V))
    {b : V3 × V3} (hb : b ∈ dart1OfFan V (ESTD V)) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) (hk : 2 < f.ncard) :
    ConvexLocalFan (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfan := hlpfan.1; have hfs := hlpfan.2.1
  have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hfs
  have hV := yk10_packingFinite hlpfan.2.2.2.2 hlpfan.2.2.2.1
  have hfan' := yk2_FAN_vPrime_ePrime hfan b hb f hf
  have hD4 := yk9_Dih2k hfan hconf hV b hb f hf hk hfan'
  refine ⟨⟨hfan', b, Finset.mem_coe.mpr ((yk2_mem_darts_iff hfan' b).mpr (yk9_base_ctx hfan b hb f
    hf hfan').1),
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm,
    ⟨hD4, fun v hv => le_antisymm (yk10SigmaBnd hfan' hD4 v hv)
      (yk10TwoLe hfan hb hf hfan' (yk7_FF_eq_faceOrbit hfan b hb f hf) hD4 v hv)⟩⟩,
    fun y hy => ⟨?_, yk10_vPrime_subset_wedgeInFanGe V hlpfan hb hf hy⟩⟩
  have hy1 := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hy)
  rw [yk6_azimInFan_ePrime_eq hfan hfs b hb f hf hy, wk_azimInFan_eq_azimDart hfan hy1]
  exact (hfs y (Set.mem_union_right _ hy1)).le

private theorem yk10_diag (V : Set V3) (hlpfan : LpFan V (ESTD V))
    {b : V3 × V3} (hb : b ∈ dart1OfFan V (ESTD V)) {f : Set (V3 × V3)}
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b)
    {a c : V3} (ha : a ∈ vPrime_p2 V f) (hc : c ∈ vPrime_p2 V f) (hac : a ≠ c)
    (hne' : {a, c} ∉ ePrime_p2 (ESTD V) f) :
    2 * h0 ≤ dist a c := by
  by_cases hE : {a, c} ∈ ESTD V
  · exfalso
    have hfan := hlpfan.1; have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hlpfan.2.1
    obtain ⟨haV, a', haa'⟩ := ha; obtain ⟨hcV, c', hcc'⟩ := hc
    have hfs_face : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V (ESTD V) hfan) := by
      have : f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet :=
        hf.symm ▸ wk_face_mem_faceSet (mem_dartsTl hb)
      simpa [Hypermap.faceSet, dartsTl_eq, faceMapTl_eq] using this
    obtain ⟨-, h3way⟩ := hconf.2.2.2.2.2 f hfs_face (a, a') haa' (c, c') hcc'
      (fun he => hac (congrArg Prod.fst he))
    rcases h3way with h1 | h1 | h1
    · have ha2 : a = c' := by simpa [f1Fan] using congrArg Prod.fst h1
      exact hne' ((yk6_in_ePrime f a c).mpr ⟨hE, Or.inr (ha2 ▸ hcc')⟩)
    · have hc2 : c = a' := by simpa [f1Fan] using congrArg Prod.fst h1
      exact hne' ((yk6_in_ePrime f a c).mpr ⟨hE, Or.inl (hc2 ▸ haa')⟩)
    · have hdis : Disjoint ({0} : Set V3) ({a, c} : Set V3) := by
        rw [Set.disjoint_left]; rintro _ rfl (rfl | rfl)
        exacts [hfan.2.2.2.1 haV, hfan.2.2.2.1 hcV]
      have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c ∈ affGt ({0} : Set V3) ({a, c} : Set V3) := by
        rw [aff_gt_1_2 hdis]; exact ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          module⟩
      exact (dartset_leads_into_subset_yfan hfan hconf.1 hconf.2.1 hfs_face (h1 hmid)).2
        (AFF_GE_SUBSET_XFAN 0 V (ESTD V) a c hE (yk10_affGt_subset_affGe hmid))
  · exact yk6_local_diag_notE hlpfan f ha hc hac hE

/-! ## 4. Shared Face Context and Public `tauK` / `MQMSMAB_adm1` / hLP Wrappers -/

private theorem yk10_face_ctx (V : Set V3) (hlpfan : LpFan V (ESTD V)) {k : ℕ} (hk2 : 2 < k)
    {d : V3 × V3} (hd1 : d ∈ dart1OfFan V (ESTD V))
    (hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = k) :
    let f := (hypermapOfFanTl V (ESTD V) hlpfan.1).face d
    ConvexLocalFan (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f ∧
    Packing (vPrime_p2 V f) ∧
    vPrime_p2 V f ⊆ ballAnnulus ∧
    (vPrime_p2 V f).ncard = k ∧
    (∀ v w : V3, {v, w} ∈ ePrime_p2 (ESTD V) f → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
    tauVEF_p2 V (ESTD V) f = tauFun (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfan := hlpfan.1; have hconf := p6g_fullySurrounded_conforming V (ESTD V) hfan hlpfan.2.1
  have hV := yk10_packingFinite hlpfan.2.2.2.2 hlpfan.2.2.2.1
  have hfo : (hypermapOfFanTl V (ESTD V) hfan).face d = yk2_faceOrbit 0 V (ESTD V) hfan d := rfl
  exact ⟨yk10_convexLocalFan V hlpfan hd1 hfo (hcard ▸ hk2),
    yk6_packing_vPrime _ hlpfan.2.2.2.2, yk6_vPrime_sub_ballAnnulus _ hlpfan.2.2.2.1,
    (yk8_ncard_vPrime_eq hfan hconf hV d hd1 _ hfo).trans hcard,
    fun v w hw => yk6_local_std hfan hlpfan.2.2.2.2 _ hw,
    yk6_tauVEF_eq_tauFun_ePrime hlpfan d hd1 _ hfo⟩

private theorem yk10_tauK_aux (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6)
    {d : V3 × V3} (hd1 : d ∈ dart1OfFan V (ESTD V))
    (hcard : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = k) :
    dTame k ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hcl, hpk, hba, hnc, hstd, htau⟩ := yk10_face_ctx V hlpfan (by omega) hd1 hcard
  have hkey := hineq _ _ _ hcl hpk hba (hnc ▸ hk4) (hnc ▸ hk6)
    (fun v w hvw hv hw hne => yk10_diag V hlpfan hd1 rfl hv hw hvw hne) hstd
  rwa [hnc, ← htau] at hkey

/-- HOL `ineq_tau4_tauVEF_std` (`lp_main_estimate-compiled.hl:796-817`). -/
theorem ineq_tau4_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0.206 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  rw [← wk_dtame4]
  exact yk10_tauK_aux V hlpfan hineq le_rfl (by omega) (dartsTl_mem hd.1) hd.2

/-- HOL `ineq_tau5_tauVEF_std` (`lp_main_estimate-compiled.hl:889-915`). -/
theorem ineq_tau5_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 5 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0.4819 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  rw [← wk_dtame5]
  exact yk10_tauK_aux V hlpfan hineq (by omega) (by omega) (dartsTl_mem hd.1) hd.2

/-- HOL `ineq_tau6_tauVEF_std` (`lp_main_estimate-compiled.hl:988-1015`). -/
theorem ineq_tau6_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 6 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0.712 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  rw [← wk_dtame6]
  exact yk10_tauK_aux V hlpfan hineq (by omega) le_rfl (dartsTl_mem hd.1) hd.2

/-- HOL `MQMSMAB` `adm_1` (`MQMSMAB-compiled.hl`). -/
theorem MQMSMAB_adm1 (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hmain : lp_main_estimate)
    (h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    Adm1 (hypermapOfFanTl V (ESTD V) hlpfan.1) (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro d hd
  obtain ⟨h3, h6⟩ := h9a d hd
  have hc : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 3 ∨
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 4 ∨
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 5 ∨
      ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard = 6 := by omega
  rcases hc with hn | hn | hn | hn
  · rw [hn]; exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 d ⟨hd, hn⟩
  · rw [hn]; exact ineq_tau4_tauVEF_std V hlpfan hmain.1 d ⟨hd, hn⟩
  · rw [hn]; exact ineq_tau5_tauVEF_std V hlpfan hmain.1 d ⟨hd, hn⟩
  · rw [hn]; exact ineq_tau6_tauVEF_std V hlpfan hmain.1 d ⟨hd, hn⟩

/-- HOL `ineq_tau4_diag3_tauVEF` (`lp_main_estimate-compiled.hl:1234`). -/
theorem ineq_tau4_diag3_tauVEF (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_quad_diag_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1))
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      (3 : ℝ) ≤ dist v w) :
    (0.467 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hcl, hpk, hba, hnc, hstd, htau⟩ := yk10_face_ctx V hlpfan (by omega) (dartsTl_mem hd.1)
    hd.2
  rw [htau]; exact hineq _ _ _ hcl hpk hba hnc hnonedge hstd

/-- HOL `ineq_tau5_diags_tauVEF` (`lp_main_estimate-compiled.hl:1329`). -/
theorem ineq_tau5_diags_tauVEF (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_pent_diag_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 5 (hypermapOfFanTl V (ESTD V) hlpfan.1))
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.616 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hcl, hpk, hba, hnc, hstd, htau⟩ := yk10_face_ctx V hlpfan (by omega) (dartsTl_mem hd.1)
    hd.2
  rw [htau]; exact hineq _ _ _ hcl hpk hba hnc hnonedge hstd

end Kepler.Text.TameLp
end
