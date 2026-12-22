/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpFanYKit, RestrictedCycle, RestrictedDih2k
module

public import LeanPool.Kepler.Text.Local.TameLp.ListHypermap

/-!
# `y_fan` Kit, `sol0` Bounds, and Restricted Face-Orbit Agreement

`y_fan` geometric coordinate kit and face-orbit localization ported from
Flyspeck `MQMSMAB-compiled.hl`, `lp_ineqs_defs.hl`, `lp_ineqs_proofs-compiled.hl`,
`CFYXFTY.hl`, and `LVDUCXU.hl`.
-/

@[expose] public section

/-! ### Section: `LpFanYKit` -/
section
namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan

/-! ## 1. Certified `sol0` Lower Bound and `4π - 20·sol0 < tgt` -/

theorem four_pi_sub_20_sol0_lt_tgt : 4 * Real.pi - 20 * sol0 < tgt := by
  have hhalf : (816497 / 10 ^ 6 : ℝ) ≤ Real.cos (6154772 / 10 ^ 7) :=
    le_trans (by norm_num) (taylor_cos_lo (6154772 / 10 ^ 7) (by norm_num) (by norm_num))
  have hcos : (1 / 3 : ℝ) ≤ Real.cos (12309544 / 10 ^ 7) := by
    have hsq := pow_le_pow_left₀ (by norm_num) hhalf 2
    rw [show (12309544 / 10 ^ 7 : ℝ) = 2 * (6154772 / 10 ^ 7) by norm_num, Real.cos_two_mul]
    nlinarith
  have harccos : (12309544 / 10 ^ 7 : ℝ) ≤ Real.arccos (1 / 3) := by
    rw [← Real.arccos_cos (x := 12309544 / 10 ^ 7) (by norm_num) (by linarith [Real.pi_gt_d4])]
    exact Real.arccos_le_arccos hcos
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  change 4 * Real.pi - 20 * (3 * Real.arccos (1 / 3) - Real.pi) < 1.541
  linarith

/-! ## 2. `y_fan` Definition Layer and Geometric Bounds -/

/-- Radial length of the starting vertex of the dart. -/
noncomputable def y1Fan (d : V3 × V3) : ℝ := ‖d.1‖
/-- Radial length of the ending vertex of the dart. -/
noncomputable def y2Fan (d : V3 × V3) : ℝ := ‖d.2‖
/-- Radial length of the starting vertex of the preceding face dart. -/
noncomputable def y3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E) d).1‖
/-- Length of the next edge in the face cycle. -/
noncomputable def y4Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2
/-- Length of the preceding edge in the face cycle. -/
noncomputable def y5Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (Function.invFun (fFanPairExt 0 V E) d).1 (Function.invFun (fFanPairExt 0 V E) d).2
/-- Length of the edge represented by this dart. -/
noncomputable def y6Fan (d : V3 × V3) : ℝ := dist d.1 d.2
/-- Length between the second vertex and the starting vertex of the preceding face dart. -/
noncomputable def y4pFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist d.2 (Function.invFun (fFanPairExt 0 V E) d).1
/-- Length of the edge two steps back in the face cycle. -/
noncomputable def y8Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  y5Fan V E (Function.invFun (fFanPairExt 0 V E) d)
/-- Length of the successor edge used in the alternate angular inequality. -/
noncomputable def y9Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2

variable {V : Set V3} {E : Set (Set V3)}

open Classical in
theorem yk_invFunFFanPairExt_apply (hfan : FAN 0 V E) (d : V3 × V3) :
    Function.invFun (fFanPairExt 0 V E) d =
      if d ∈ dart1OfFan V E then (sigmaFan 0 V E d.1 d.2, d.1) else d := by
  let g : V3 × V3 → V3 × V3 :=
    fun e => if e ∈ dart1OfFan V E then (sigmaFan 0 V E e.1 e.2, e.1) else e
  have hfg : ∀ e, fFanPairExt 0 V E (g e) = e := fun e => by
    by_cases he : e ∈ dart1OfFan V E
    · have hsoe : e.2 ∈ setOfEdge e.1 V E := (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he).2.2.1
      have hge1 : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E := by
        change {sigmaFan 0 V E e.1 e.2, e.1} ∈ E
        rw [Set.pair_comm]
        exact (properties_of_setOfEdge_fan 0 V E e.1 _ hfan).mpr (sigma_fan_in_setOfEdge hfan hsoe)
      have hinv : inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2 := by
        have h := congrFun (inverse_sigma_fan_comp hfan hsoe).1 e.2
        simpa only [Function.comp_apply, id_eq, extensionSigmaFan, hsoe, not_true_eq_false,
          ite_false] using h
      simp only [g, he, fFanPairExt, hge1, ite_true, fFanPair, hinv]
    · simp only [g, fFanPairExt, he, ite_false]
  have hgf : ∀ e, g (fFanPairExt 0 V E e) = e := fun e => by
    by_cases he : e ∈ dart1OfFan V E
    · have hf1 : (e.2, inverseSigmaFan 0 V E e.2 e.1) ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan he
      have hσ : sigmaFan 0 V E e.2 (inverseSigmaFan 0 V E e.2 e.1) = e.1 :=
        (inverseSigmaFan_eq hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he).2.2.2 rfl).2
      simp only [g, fFanPairExt, he, fFanPair, hf1, ite_true, hσ]
    · simp only [g, fFanPairExt, he, ite_false]
  exact Function.LeftInverse.injective hgf ((Function.invFun_eq ⟨g d, hfg d⟩).trans (hfg d).symm)

theorem yk_fd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPairExt 0 V E d ∈ dart1OfFan V E := by
  simp only [fFanPairExt, hd, ite_true]; exact fFanPair_mem_dart1 hfan hd

theorem yk_ifd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := by
  rw [yk_invFunFFanPairExt_apply hfan d]; simp only [hd, ite_true]
  change {sigmaFan 0 V E d.1 d.2, d.1} ∈ E
  rw [Set.pair_comm]
  exact (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr
    (sigma_fan_in_setOfEdge hfan (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1)

theorem yk_in_dart_inV (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).1, (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.1⟩

theorem yk_norm_v (hsub : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  have hmem := hsub hv
  exact ⟨two_le_norm_of_mem_ballAnnulus hmem, by simpa [ballAnnulus] using hmem.1⟩

theorem yk_dart1_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E :=
  dartOfFan_eq_dart1_of_surrounded hfan fun v hv => by
    have := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (fun d hd _ => hfs d hd); omega

theorem yk_pack_dist (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : 2 ≤ dist d.1 d.2 :=
  Packing.dist_ge_two hpack (yk_in_dart_inV hfan hd).1 (yk_in_dart_inV hfan hd).2
    (edge_ne_of_fan hfan hd)

theorem yk_in_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    dist d.1 d.2 ≤ 2 * h0 ∧ dist d.1 d.2 ≤ 3 := by
  have hle : dist d.1 d.2 ≤ 2 * h0 := (wk_estd_dist_le (hE ▸ hd)).2
  exact ⟨hle, hle.trans (by norm_num [h0])⟩

theorem y1_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y1Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).1

theorem y1_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y1Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).2

theorem y2_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y2Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).1

theorem y2_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y2Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).2

theorem y6_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y6Fan d :=
  yk_pack_dist hfan hpack hd

theorem y3_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y3Fan V E d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).1

theorem y3_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y3Fan V E d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).2

theorem y4_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y4Fan V E d :=
  yk_pack_dist hfan hpack (yk_fd_in hfan hd)

theorem y5_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y5Fan V E d :=
  yk_pack_dist hfan hpack (yk_ifd_in hfan hd)

theorem y4_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_fd_in hfan hd)).2

theorem y5_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).2

theorem y6_hi_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 3 := (yk_in_std hE hd).2

theorem y8_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y8Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan (yk_ifd_in hfan hd))).1

theorem y9_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y9Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

theorem y4_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

theorem y5_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).1

theorem y6_hi_std2 (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 2 * h0 := (yk_in_std hE hd).1

theorem ys_eq (hfan : FAN 0 V E) {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧
      y6Fan (v, w) = dist v w := by
  have hinv : Function.invFun (fFanPairExt 0 V E) (v, w) = (sigmaFan 0 V E v w, v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w)]; simp only [hvw, ite_true]
  simp only [y1Fan, y2Fan, y3Fan, y4pFan, y5Fan, y6Fan, hinv, dist_comm, and_self]

theorem ys_eq_alt (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y1Fan d = ‖d.1‖ ∧ y2Fan d = ‖d.2‖ ∧
      y3Fan V E d = ‖sigmaFan 0 V E d.1 d.2‖ ∧
      y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) ∧
      y5Fan V E d = dist d.1 (sigmaFan 0 V E d.1 d.2) ∧
      y6Fan d = dist d.1 d.2 := by
  obtain ⟨v, w⟩ := d; exact ys_eq hfan hd

theorem y4p_eq_y4 (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    y4pFan V E d = y4Fan V E d := by
  obtain ⟨hdarts, hcard3⟩ := hd
  obtain ⟨v, w⟩ := d
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hdarts
  obtain ⟨-, hfeq, -, -, -, -, -, -⟩ := wk_fan3 hfan hd1 hcard3
  have hp : y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) := (ys_eq hfan hd1).2.2.2.1
  have hq : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    simp only [y4Fan, fFanPairExt, hd1, ite_true, ← faceMapTl_apply (hfan := hfan) hd1, hfeq]
  rw [hp, hq]

private theorem wk_affGt12_subset_closure_affGt13 {x u v w : V3}
    (hdis12 : Disjoint ({x} : Set V3) ({u, w} : Set V3))
    (hdis13 : Disjoint ({x} : Set V3) ({v, u, w} : Set V3)) :
    affGt ({x} : Set V3) ({u, w} : Set V3) ⊆
      closure (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  intro z hz
  rw [aff_gt_1_2 hdis12] at hz
  obtain ⟨t1, t2, t3, ht2, ht3, hsum, hzeq⟩ := hz
  rw [AFF_GT_1_3 x v u w hdis13, Metric.mem_closure_iff]
  intro ε hε
  let p : V3 := (1 / 4 : ℝ) • x + (1 / 4 : ℝ) • v + (1 / 4 : ℝ) • u + (1 / 4 : ℝ) • w
  let t : ℝ := min (1 / 2) (ε / (2 * (‖z - p‖ + 1)))
  have hN : 0 ≤ ‖z - p‖ := norm_nonneg _
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨(1 - t) • z + t • p, ?_, ?_⟩
  · refine ⟨(1 - t) * t1 + t / 4, t / 4, (1 - t) * t2 + t / 4, (1 - t) * t3 + t / 4,
      by nlinarith, by positivity, by nlinarith, by linear_combination (1 - t) * hsum,
      by rw [hzeq]; dsimp only [p]; module⟩
  · rw [dist_eq_norm, show z - ((1 - t) • z + t • p) = t • (z - p) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have htmin : t ≤ ε / (2 * (‖z - p‖ + 1)) := min_le_right _ _
    have hpos : 0 < 2 * (‖z - p‖ + 1) := by linarith
    have heq : ε / (2 * (‖z - p‖ + 1)) * (‖z - p‖ + 1) = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right htmin hN,
      mul_lt_mul_of_pos_left (show ‖z - p‖ < ‖z - p‖ + 1 by linarith) (div_pos hε hpos)]

theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN
    (x : V3) (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hf : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) (he : e ∈ f) :
    affGt ({x} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan x V E f) := by
  set H := hypermapOfFan x V E hfan
  have he_darts : e ∈ (↑H.darts : Set (V3 × V3)) := by
    rw [sUnion_setOfOrbits H.faceMap_permutes]; exact Set.mem_sUnion.mpr ⟨f, hf, he⟩
  have hvw : ({e.1, e.2} : Set V3) ∈ E := by
    have h : e ∈ dart1OfFan V E := (finite_dart1_fan hfan).coe_toFinset ▸ he_darts
    exact h
  have huv : ({sigmaFan x V E e.1 e.2, e.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    exact (properties_of_setOfEdge_fan x V E e.1 _ hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E e.1 e.2 hfan).mp hvw))
  have hnc := fan_not_collinear hfan hvw
  have hncσ := fan_not_collinear hfan huv
  have hxe1 : x ≠ e.1 := fun h => hnc (collinear3_of_eq h.symm)
  have hxe2 : x ≠ e.2 := fun h => hnc (collinear3_pair_left h.symm)
  have hxσ : x ≠ sigmaFan x V E e.1 e.2 := fun h => hncσ (collinear3_of_eq h.symm)
  have hdis12 : Disjoint ({x} : Set V3) ({e.1, e.2} : Set V3) := by simp [hxe1, hxe2]
  have hdis13 : Disjoint ({x} : Set V3) ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3) := by
    simp [hxσ, hxe1, hxe2]
  calc affGt ({x} : Set V3) ({e.1, e.2} : Set V3)
      ⊆ closure (affGt ({x} : Set V3) ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3)) :=
        wk_affGt12_subset_closure_affGt13 hdis12 hdis13
    _ ⊆ closure (dartLeadsInto x V E e.1 e.2) :=
        closure_mono (aff_gt_1_3_subset_dart_leads_into_fan x V E
          (sigmaFan x V E e.1 e.2) e.1 e.2 hfan huv hvw rfl hcard hfan80)
    _ = closure (dartsetLeadsIntoFan x V E f) := by
        rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hf e he]

theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl
    (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN 0 V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 0 V E)
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) (he : e ∈ f) :
    affGt ({0} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan 0 V E f) :=
  AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN 0 V E f e hfan hcard hfan80 hf he

/-! ## 3. Face-Orbit Bookkeeping and Restricted-Fan Agreement (`LVDUCXU.hl`) -/

variable {x : V3}

theorem yk2_darts_coe (hfan : FAN x V E) :
    (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

theorem yk2_mem_darts_iff (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) ↔ d ∈ dart1OfFan V E := by
  rw [← Finset.mem_coe, yk2_darts_coe hfan]

open Classical in
theorem yk2_apply_nodeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

open Classical in
theorem yk2_apply_faceMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

open Classical in
theorem yk2_apply_edgeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then eFanPair V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

theorem yk2_mem_dart1_pair_comm {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (d.2, d.1) ∈ dart1OfFan V E := by
  change {d.2, d.1} ∈ E; rw [Set.pair_comm]; exact hd

theorem yk2_edgeMap_involutive (hfan : FAN x V E) :
    @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan)
      * @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan) = 1 := by
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, yk2_apply_edgeMap hfan]
  by_cases hd : d ∈ dart1OfFan V E
  · simp only [hd, ite_true, eFanPair, yk2_mem_dart1_pair_comm hd]
  · simp only [hd, ite_false]

/-- The face orbit of a dart in the hypermap of the given fan. -/
noncomputable def yk2_faceOrbit (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (b : V3 × V3) : Set (V3 × V3) :=
  orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan)) b

theorem yk2_faceOrbit_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d ∈ yk2_faceOrbit x V E hfan b := by
  obtain ⟨n, hn⟩ := hd
  exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hn]⟩

theorem yk2_faceOrbit_symm_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ yk2_faceOrbit x V E hfan b := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := (hypermapOfFan x V E hfan).faceMap_permutes.exists_pow_eq_inv
  have hjs : (hypermapOfFan x V E hfan).faceMap.symm = (hypermapOfFan x V E hfan).faceMap ^ j := hj
  exact ⟨j + k, by rw [pow_add, Equiv.Perm.mul_apply, hk, hjs]⟩

theorem yk2_faceOrbit_subset_dart1 (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) : yk2_faceOrbit x V E hfan b ⊆ dart1OfFan V E := fun d hd =>
  (yk2_mem_darts_iff hfan d).mp (Finset.mem_coe.mp
    ((hypermapOfFan x V E hfan).face_subset_darts ((yk2_mem_darts_iff hfan b).mpr hb) hd))

theorem yk2_dart_fst_snd_mem_V (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge x V E d.1 d.2 hfan hd).1, (FAN_in_setOfEdge x V E d.1 d.2 hfan hd).2.1⟩

theorem yk2_face_fst_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.1 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) :=
  ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb hd)).1, d.2, hd⟩

theorem yk2_face_snd_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.2 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) := by
  have hd1 := yk2_faceOrbit_subset_dart1 hfan b hb hd
  have hfc : (hypermapOfFan x V E hfan).faceMap d = (d.2, inverseSigmaFan x V E d.2 d.1) := by
    rw [yk2_apply_faceMap hfan d]; simp only [hd1, ite_true]; rfl
  exact ⟨(yk2_dart_fst_snd_mem_V hfan hd1).2, inverseSigmaFan x V E d.2 d.1,
    hfc ▸ yk2_faceOrbit_closure hfan hd⟩

theorem yk2_face_dart_mem_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    ({d.1, d.2} : Set V3) ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b) :=
  ⟨d.1, d.2, rfl, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩

theorem yk2_FAN_vPrime_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    FAN x (vPrime_p2 V f) (ePrime_p2 E f) := by
  subst hf
  have htr : ∀ {e}, e ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b) ∪
      {s | ∃ v ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b), s = {v}} →
      e ∈ E ∪ {s | ∃ v ∈ V, s = {v}} := by
    rintro e (⟨v, w, rfl, hEe, -⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl hEe
    · exact Or.inr ⟨v, hv.1, rfl⟩
  refine ⟨?_, ?_,
    ⟨hfan.2.2.1.1.subset fun _ hv => hv.1,
      Set.nonempty_iff_ne_empty.mp ⟨b.1, yk2_face_fst_mem_vPrime hfan b hb (mem_orbitMap_self _
        _)⟩⟩,
    fun h0 => hfan.2.2.2.1 h0.1, ?_,
    fun e1 he1 e2 he2 => hfan.2.2.2.2.2 e1 (htr he1) e2 (htr he2)⟩
  · rintro _ ⟨_, ⟨v, w, rfl, -, hvwf⟩, rfl | rfl⟩
    · exact yk2_face_fst_mem_vPrime hfan b hb hvwf
    · exact yk2_face_snd_mem_vPrime hfan b hb hvwf
  · rintro _ ⟨v, w, rfl, hEe, -⟩; exact hfan.2.1 {v, w} hEe
  · rintro _ ⟨v, w, rfl, hEe, -⟩; exact hfan.2.2.2.2.1 {v, w} hEe

theorem yk2_setOfEdge_ePrime_eq (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (v : V3) :
    setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      = {u | u ∈ V ∧ ((v, u) ∈ f ∨ (u, v) ∈ f)} := by
  subst hf; ext u; constructor
  · rintro ⟨⟨a, c, heq, -, hac⟩, hvp⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hvp.1, Or.inl hac⟩
    · exact ⟨hvp.1, Or.inr hac⟩
  · rintro ⟨-, hd | hd⟩
    · exact ⟨⟨v, u, rfl, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩,
        yk2_face_snd_mem_vPrime hfan b hb hd⟩
    · exact ⟨⟨u, v, Set.pair_comm v u, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩,
        yk2_face_fst_mem_vPrime hfan b hb hd⟩

theorem yk2_orbit_subset_of_closed {α : Type*}
    {fc' : Equiv.Perm α} {f : Set α} {b : α} (hb : b ∈ f)
    (hclosed : ∀ d ∈ f, fc' d ∈ f) : ∀ n : ℕ, (fc' ^ n) b ∈ f := by
  intro n; induction n with
  | zero => simpa using hb
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih

theorem yk2_dart1_ePrime_eq_union_swap (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      = f ∪ (fun d => (d.2, d.1)) '' f := by
  subst hf; ext ⟨p, q⟩; constructor
  · rintro ⟨a, c, heq, -, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hac
    · exact Or.inr ⟨(q, p), hac, rfl⟩
  · rintro (hd | ⟨⟨a, c⟩, hac, heq⟩)
    · exact ⟨p, q, rfl, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩
    · rcases Prod.mk.injEq .. |>.mp heq with ⟨rfl, rfl⟩
      exact ⟨a, c, Set.pair_comm c a, yk2_faceOrbit_subset_dart1 hfan b hb hac, hac⟩

theorem yk7_finite_surjOf_inj {f : V3 → V3} {S : Set V3} (hfin : S.Finite)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    ∀ b ∈ S, ∃ a ∈ S, f a = b := by
  have heq : f '' S = S := Set.eq_of_subset_of_ncard_le
    (by rintro _ ⟨a, ha, rfl⟩; exact hmaps a ha)
    (by rw [Set.InjOn.ncard_image fun a ha b hb h => hinj a ha b hb h]) hfin
  intro b hb; have hb' : b ∈ f '' S := heq.symm ▸ hb; exact hb'

theorem yk7_invFun_eq_of_apply {f : V3 → V3} {S : Set V3}
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hout : ∀ a ∉ S, f a = a) {x y : V3} (hx : x ∈ S) (hy : y ∈ S)
    (hfx : f x = y) : Function.invFun f y = x := by
  have _ := hmaps
  have hfx' : f (Function.invFun f y) = y := Function.invFun_eq ⟨x, hfx⟩
  have hmem : Function.invFun f y ∈ S := by
    by_contra hcon; rw [hout _ hcon] at hfx'; exact hcon (hfx'.symm ▸ hy)
  exact hinj _ hmem x hx (hfx'.trans hfx.symm)

private theorem yk7_sigma_agree {V' : Set V3} {E' : Set (Set V3)} {w u : V3}
    (hfan : FAN x V E) (hfan' : FAN x V' E')
    (hsub : setOfEdge w V' E' ⊆ setOfEdge w V E)
    (hu : u ∈ setOfEdge w V' E')
    (hσ : sigmaFan x V E w u ∈ setOfEdge w V' E') :
    sigmaFan x V E w u = sigmaFan x V' E' w u := by
  by_cases hSfull : setOfEdge w V E = {u}
  · have hSrst : setOfEdge w V' E' = {u} :=
      Set.Subset.antisymm (hSfull ▸ hsub) (Set.singleton_subset_iff.mpr hu)
    simp only [sigmaFan, hSfull, hSrst, ite_true]
  · obtain ⟨hσS, hσne, hσmin⟩ := SIGMA_FAN hSfull hfan (hsub hu)
    have hSrst : setOfEdge w V' E' ≠ {u} := fun h => hσne (Set.mem_singleton_iff.mp (h ▸ hσ))
    obtain ⟨hσS', hσne', hσmin'⟩ := SIGMA_FAN hSrst hfan' hu
    exact unique_azim_point_fan hfan
      ((properties_of_setOfEdge_fan x V E w u hfan).mpr (hsub hu))
      ((properties_of_setOfEdge_fan x V E w _ hfan).mpr hσS)
      ((properties_of_setOfEdge_fan x V E w _ hfan).mpr (hsub hσS'))
      (le_antisymm (hσmin _ (hsub hσS') hσne') (hσmin' _ hσ hσne))

theorem yk7_FF_eq_faceOrbit (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f)
          (yk2_FAN_vPrime_ePrime hfan b hb f hf))) b = f := by
  set hfan' := yk2_FAN_vPrime_ePrime hfan b hb f hf
  set fc := (hypermapOfFan x V E hfan).faceMap
  set fc' := (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan').faceMap
  have hagree : ∀ d ∈ f, fc' d = fc d := by
    rintro ⟨a, c⟩ hd
    have hd1 : (a, c) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
    have hH : fc (a, c) = (c, inverseSigmaFan x V E c a) := by
      rw [yk2_apply_faceMap hfan]; simp only [hd1, ite_true]; rfl
    have hct : (c, inverseSigmaFan x V E c a) ∈ f :=
      hH ▸ hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd)
    have hct1 : (c, inverseSigmaFan x V E c a) ∈ dart1OfFan V E :=
      yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hct)
    have htSfull : inverseSigmaFan x V E c a ∈ setOfEdge c V E :=
      (properties_of_setOfEdge_fan x V E c _ hfan).mp hct1
    have hsoe_eq := yk2_setOfEdge_ePrime_eq hfan b hb f hf c
    have htSrst : inverseSigmaFan x V E c a ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) :=
      hsoe_eq.symm ▸ ⟨(yk2_dart_fst_snd_mem_V hfan hct1).2, Or.inl hct⟩
    have haSfull : a ∈ setOfEdge c V E :=
      (properties_of_setOfEdge_fan x V E c a hfan).mp (Set.pair_comm a c ▸ hd1)
    have haSrst : a ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) :=
      hsoe_eq.symm ▸ ⟨(yk2_dart_fst_snd_mem_V hfan hd1).1, Or.inr hd⟩
    have hpermF := permutes_sigma_fan hfan htSfull
    obtain ⟨s, -, hsf⟩ := yk7_finite_surjOf_inj (remark_finite_fan1 c V E hfan.2.2.1.1)
      hpermF.1 hpermF.2.1 a haSfull
    have hFt : sigmaFan x V E c (inverseSigmaFan x V E c a) = a := by
      have h : extensionSigmaFan x V E c (inverseSigmaFan x V E c a) = a :=
        Function.invFun_eq ⟨s, hsf⟩
      simpa only [extensionSigmaFan, htSfull, not_true_eq_false, ite_false] using h
    have hsub : setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) ⊆ setOfEdge c V E := by
      intro u hu; rw [hsoe_eq] at hu
      rcases hu.2 with h1 | h1
      · exact (properties_of_setOfEdge_fan x V E c u hfan).mp
          (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ h1))
      · exact (properties_of_setOfEdge_fan x V E c u hfan).mp
          (Set.pair_comm u c ▸ yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ h1))
    have hσagree := yk7_sigma_agree hfan hfan' hsub htSrst (hFt.symm ▸ haSrst)
    have hpermR := permutes_sigma_fan hfan' htSrst
    have ht' : inverseSigmaFan x V E c a = inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a :=
      (yk7_invFun_eq_of_apply hpermR.1 hpermR.2.1 hpermR.2.2 htSrst haSrst (by
        simp only [extensionSigmaFan, htSrst, not_true_eq_false, ite_false, ← hσagree, hFt])).symm
    have hd1' : (a, c) ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
      hf.symm ▸ yk2_face_dart_mem_ePrime hfan b hb (hf ▸ hd)
    have hfinal : fc' (a, c) = (c, inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a) := by
      rw [yk2_apply_faceMap hfan']; simp only [hd1', ite_true]; rfl
    rw [hfinal, hH, ht']
  have hpow : ∀ n, (fc' ^ n) b = (fc ^ n) b := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact hagree _ (hf.symm ▸ pow_apply_mem_orbitMap fc m b)
  ext y; constructor
  · rintro ⟨n, rfl⟩; rw [hpow n]; exact hf.symm ▸ pow_apply_mem_orbitMap fc n b
  · intro hy; obtain ⟨n, rfl⟩ := hf ▸ hy; exact ⟨n, hpow n⟩

end Kepler.Text.TameLp
end

/-! ### Section: `RestrictedCycle` -/
section
/-!
# Restricted Packing, `σ`-Cycle Coverage, and Simple Face Cycles

Local-fan restriction properties and single-cycle face geometry ported from
Flyspeck `lp_main_estimate-compiled.hl` and `LVDUCXU.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan

variable {V : Set V3} {E : Set (Set V3)}

/-! ## 1. Restricted Packing, Local Standard Edges, and `tauFun`–`tauVEF` Bridge -/

private theorem yk6_vPrime_subset (f : Set (V3 × V3)) : vPrime_p2 V f ⊆ V :=
  fun _ hv => hv.1

theorem yk6_packing_vPrime (f : Set (V3 × V3)) (hpack : Packing V) :
    Packing (vPrime_p2 V f) := fun u hu v2 hv2 hlt =>
  hpack u (yk6_vPrime_subset f hu) v2 (yk6_vPrime_subset f hv2) hlt

theorem yk6_vPrime_sub_ballAnnulus (f : Set (V3 × V3)) (hsub : V ⊆ ballAnnulus) :
    vPrime_p2 V f ⊆ ballAnnulus := fun _ hv => hsub (yk6_vPrime_subset f hv)

theorem yk6_in_ePrime (f : Set (V3 × V3)) (v w : V3) :
    {v, w} ∈ ePrime_p2 E f ↔ {v, w} ∈ E ∧ ((v, w) ∈ f ∨ (w, v) ∈ f) := by
  constructor
  · rintro ⟨a, c, heq, hEe, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hEe, Or.inl hac⟩
    · exact ⟨Set.pair_comm v w ▸ hEe, Or.inr hac⟩
  · rintro ⟨hEe, hd | hd⟩
    · exact ⟨v, w, rfl, hEe, hd⟩
    · exact ⟨w, v, (Set.pair_comm w v).symm, Set.pair_comm v w ▸ hEe, hd⟩

theorem yk6_ePrime_subset (f : Set (V3 × V3)) : ePrime_p2 E f ⊆ E := by
  rintro _ ⟨_, _, rfl, hEe, -⟩; exact hEe

theorem yk6_local_std (hfan : FAN 0 V (ESTD V)) (hpack : Packing V)
    (f : Set (V3 × V3)) {v w : V3} (he : {v, w} ∈ ePrime_p2 (ESTD V) f) :
    2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
  obtain ⟨a, c, heq, hEe, -⟩ := he
  have hd1 : (a, c) ∈ dart1OfFan V (ESTD V) := hEe
  have hmemV := yk_in_dart_inV hfan hd1
  have hge : 2 ≤ dist a c := Packing.dist_ge_two hpack hmemV.1 hmemV.2 (edge_ne_of_fan hfan hd1)
  have hle := (wk_estd_dist_le hEe).2
  rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hge, hle⟩
  · exact ⟨dist_comm v w ▸ hge, dist_comm v w ▸ hle⟩

theorem yk6_local_diag_notE (hlpfan : LpFan V E) (f : Set (V3 × V3))
    {a b : V3} (ha : a ∈ vPrime_p2 V f) (hb2 : b ∈ vPrime_p2 V f) (hab : a ≠ b)
    (hE : {a, b} ∉ E) : 2 * h0 ≤ dist a b := by
  rw [show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  exact hlpfan.2.2.1 a b (yk6_vPrime_subset f ha) (yk6_vPrime_subset f hb2) hab hE

theorem yk6_fs_ncard_gt1 (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : 1 < (setOfEdge d.1 V E).ncard := by
  have hπ : azimDart V E d < Real.pi := hfs d (Set.mem_union_right _ hd)
  by_contra hnc
  simp only [azimDart, Fan.azimFan, edge_ne_of_fan hfan hd, hnc, ite_false] at hπ
  linarith [Real.pi_pos]

private theorem yk6_sigmaFan_min_ee {E' : Set (Set V3)} {v u : V3}
    (hfin : (ee v E').Finite) (hu : u ∈ ee v E') (hne : ee v E' ≠ {u}) :
    sigmaFan 0 Set.univ E' v u ∈ ee v E' ∧ sigmaFan 0 Set.univ E' v u ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u (sigmaFan 0 Set.univ E' v u) ≤ azim 0 v u w1 := by
  have hsoe : setOfEdge v Set.univ E' = ee v E' := by
    ext z; simp only [setOfEdge, ee, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  have hne2 : (ee v E' \ {u}).Nonempty := by
    by_contra hempty
    refine hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun z hz => ?_⟩)
    by_contra hzu; exact hempty ⟨z, hz, hzu⟩
  obtain ⟨p, hpmem, hpmin⟩ :=
    Set.exists_min_image (ee v E' \ {u}) (fun z => azim 0 v u z) (hfin.subset Set.sdiff_subset) hne2
  have hwit : ∃ w : V3, w ∈ ee v E' ∧ w ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u w ≤ azim 0 v u w1 :=
    ⟨p, hpmem.1, hpmem.2, fun w1 hw1 hw1u => hpmin w1 ⟨hw1, hw1u⟩⟩
  simp only [sigmaFan, hsoe, hne, ite_false]
  exact Classical.epsilon_spec hwit

theorem yk6_ncard_vPrime_le (hfan : FAN 0 V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) : (vPrime_p2 V f).ncard ≤ f.ncard := by
  have _ := hb
  have hfin : f.Finite := hf ▸ orbitMap_finite (hypermapOfFan 0 V E hfan).faceMap_permutes b
  have hsub : vPrime_p2 V f ⊆ Prod.fst '' f := fun v ⟨_, w, hw⟩ => ⟨(v, w), hw, rfl⟩
  exact (Set.ncard_le_ncard hsub (hfin.image Prod.fst)).trans (Set.ncard_image_le hfin)

theorem yk6_azimInFan_ePrime_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) {e : V3 × V3} (he : e ∈ f) :
    azimInFan e (ePrime_p2 E f) = azimInFan e E := by
  classical
  set H := hypermapOfFan 0 V E hfan
  have he' : e ∈ yk2_faceOrbit 0 V E hfan b := hf ▸ he
  have hd1 : e ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb he'
  have hco : (⇑H.faceMap) = fFanPairExt 0 V E := funext fun z => yk2_apply_faceMap hfan z
  have hsymm_mem' : H.faceMap.symm e ∈ yk2_faceOrbit 0 V E hfan b :=
    yk2_faceOrbit_symm_closure hfan he'
  have hinv : H.faceMap.symm e = Function.invFun (fFanPairExt 0 V E) e := by
    have h0 := Function.invFun_eq (f := ⇑H.faceMap) ⟨H.faceMap.symm e, H.faceMap.apply_symm_apply e⟩
    exact hco ▸ (H.faceMap.eq_symm_apply.mpr h0).symm
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, show (if e ∈ dart1OfFan V E then _ else _) =
    (sigmaFan 0 V E e.1 e.2, e.1) by simp only [hd1, ite_true]] at hsymm_mem'
  have hsymm_mem : (sigmaFan 0 V E e.1 e.2, e.1) ∈ f := hf.symm ▸ hsymm_mem'
  have hsigE : ({sigmaFan 0 V E e.1 e.2, e.1} : Set V3) ∈ E :=
    yk2_faceOrbit_subset_dart1 hfan b hb hsymm_mem'
  have hN'e : e.2 ∈ ee e.1 (ePrime_p2 E f) := (yk6_in_ePrime f e.1 e.2).mpr ⟨hd1, Or.inl he⟩
  have hN'σ : sigmaFan 0 V E e.1 e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 _).mpr ⟨Set.pair_comm _ e.1 ▸ hsigE, Or.inr hsymm_mem⟩
  have hsoe_ne : setOfEdge e.1 V E ≠ {e.2} := fun hc =>
    absurd (yk6_fs_ncard_gt1 hfan hfs hd1) (by rw [hc, Set.ncard_singleton]; omega)
  have hsigne : sigmaFan 0 V E e.1 e.2 ≠ e.2 :=
    (SIGMA_FAN hsoe_ne hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.1
  have hfinN' : (ee e.1 (ePrime_p2 E f)).Finite :=
    (remark_finite_fan1 e.1 V E hfan.2.2.1.1).subset fun z hz =>
      let hz2 := yk6_ePrime_subset f hz; ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
  have hn'E : 1 < (ee e.1 (ePrime_p2 E f)).ncard := by
    have hsub : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3) ⊆ ee e.1 (ePrime_p2 E f) := by
      rintro z (rfl | rfl); exacts [hN'e, hN'σ]
    have := Set.ncard_le_ncard hsub hfinN'
    rw [Set.ncard_pair hsigne.symm] at this; omega
  have hfullE : 1 < (ee e.1 E).ncard :=
    wk_ee_eq_setOfEdge hfan e.1 ▸ yk6_fs_ncard_gt1 hfan hfs hd1
  simp only [azimInFan, hn'E, hfullE, ite_true, wk_sigmaFan_congr hfan]
  obtain ⟨hσ'1, hσ'2, hσ'3⟩ := yk6_sigmaFan_min_ee (E' := ePrime_p2 E f) hfinN' hN'e
    (fun hc => by rw [hc, Set.ncard_singleton] at hn'E; omega)
  have hσ'insoe : sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2 ∈ setOfEdge e.1 V E :=
    let hz2 := yk6_ePrime_subset f hσ'1; ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
  exact le_antisymm (hσ'3 _ hN'σ hsigne)
    ((SIGMA_FAN hsoe_ne hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.2 _ hσ'insoe hσ'2)

theorem yk6_tauVEF_eq_tauFun_ePrime (hlpfan : LpFan V (ESTD V))
    (b : V3 × V3) (hb : b ∈ dart1OfFan V (ESTD V)) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) :
    tauVEF_p2 V (ESTD V) f = tauFun (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfsin : f ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet :=
    hf ▸ ⟨b, mem_dartsTl hb, rfl⟩
  rw [← wk_f_surr_tauFun_eq_tauVEF hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfsin]
  unfold tauFun; congr 1
  exact wk_setSum_congr fun d hd => by rw [yk6_azimInFan_ePrime_eq hlpfan.1 hlpfan.2.1 b hb f hf hd]

/-! ## 2. Simple Face Cycle, `ncard vPrime`, and Restricted Neighborhood Size -/

private theorem yk8_node_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    ((hypermapOfFan x V E hfan).nodeMap : V3 × V3 → V3 × V3)^[n] d =
      (d.1, (sigmaFan x V E d.1)^[n] d.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (d.1, (sigmaFan x V E d.1)^[n] d.2) ∈ dart1OfFan V E :=
      (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr (image_power_map_points hfan hd n)
    rw [Function.iterate_succ_apply', ih, yk2_apply_nodeMap hfan _]
    simp only [hmem, ite_true, nFanPair, Function.iterate_succ_apply']

private theorem yk8_faceMap_val {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {e : V3 × V3} (he : e ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap e = (e.2, inverseSigmaFan x V E e.2 e.1) := by
  rw [yk2_apply_faceMap hfan e]; simp only [he, ite_true]; rfl

theorem yk8_face_fst_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.1 = d₂.1 → d₁ = d₂ := by
  have _ := hV
  set H := hypermapOfFan x V E hfan
  intro d₁ hd₁ d₂ hd₂ heq
  have hd₁' : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hd₂' : d₂ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)
  have hface : H.face d₁ = f := by
    rw [hf]; exact orbitMap_eq_of_mem H.faceMap_permutes (show d₁ ∈ yk2_faceOrbit x V E hfan b from
      hf ▸ hd₁)
  have hw2 : d₂.2 ∈ setOfEdge d₁.1 V E :=
    (properties_of_setOfEdge_fan x V E d₁.1 d₂.2 hfan).mp (heq ▸ hd₂')
  obtain ⟨n, hn⟩ := (orbit_eq_setOfEdge hfan hd₁').symm ▸ hw2
  have hmem : d₂ ∈ H.node d₁ :=
    ⟨n, by rw [Equiv.Perm.coe_pow, yk8_node_iterate hfan hd₁' n, hn]; exact Prod.ext heq rfl⟩
  have hsimp := SRPRNPL hfan hconf d₁ ((yk2_mem_darts_iff hfan d₁).mpr hd₁')
  rw [hface] at hsimp
  have h2 : d₂ ∈ H.node d₁ ∩ f := ⟨hmem, hd₂⟩
  rw [hsimp, Set.mem_singleton_iff] at h2
  exact h2.symm

private theorem yk8_face_snd_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.2 = d₂.2 → d₁ = d₂ := by
  set H := hypermapOfFan x V E hfan
  intro d₁ hd₁ d₂ hd₂ hsnd
  have hd₁1 : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hd₂1 : d₂ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)
  have hfd1 := yk8_faceMap_val hfan hd₁1
  have hfd2 := yk8_faceMap_val hfan hd₂1
  have hfeq := yk8_face_fst_inj hfan hconf hV b hb f hf
    (H.faceMap d₁) (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd₁))
    (H.faceMap d₂) (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd₂))
    (by rw [hfd1, hfd2]; exact hsnd)
  rw [hfd1, hfd2, ← hsnd] at hfeq
  have hinv : inverseSigmaFan x V E d₁.2 d₁.1 = inverseSigmaFan x V E d₁.2 d₂.1 :=
    congrArg Prod.snd hfeq
  have hv1S : d₁.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₁.1 hfan).mp (Set.pair_comm d₁.1 d₁.2 ▸ hd₁1)
  have hv2S : d₂.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₂.1 hfan).mp (hsnd ▸ Set.pair_comm d₂.1 d₂.2 ▸ hd₂1)
  have hperm := permutes_sigma_fan hfan hv1S
  have hfin := remark_finite_fan1 d₁.2 V E hfan.2.2.1.1
  obtain ⟨s1, _, hsf1⟩ := yk7_finite_surjOf_inj hfin hperm.1 hperm.2.1 d₁.1 hv1S
  obtain ⟨s2, _, hsf2⟩ := yk7_finite_surjOf_inj hfin hperm.1 hperm.2.1 d₂.1 hv2S
  have hF1 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₁.1) = d₁.1 :=
    Function.invFun_eq ⟨s1, hsf1⟩
  have hF2 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₂.1) = d₂.1 :=
    Function.invFun_eq ⟨s2, hsf2⟩
  exact Prod.ext (hF1.symm.trans ((congrArg (extensionSigmaFan x V E d₁.2) hinv).trans hF2)) hsnd

theorem yk8_fst_ne_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    ∀ d ∈ f, d.1 ≠ d.2 := by
  set H := hypermapOfFan x V E hfan
  intro d hd hcon
  have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
  have hfix : H.faceMap d = d :=
    yk8_face_fst_inj hfan hconf hV b hb f hf
      (H.faceMap d) (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd)) d hd
      (by rw [yk8_faceMap_val hfan hd1]; exact hcon.symm)
  have hfaceD : orbitMap H.faceMap d = f := by
    rw [hf]; exact orbitMap_eq_of_mem H.faceMap_permutes (show d ∈ yk2_faceOrbit x V E hfan b from
      hf ▸ hd)
  rw [orbitMap_eq_singleton hfix] at hfaceD
  have : f.ncard = 1 := by rw [← hfaceD, Set.ncard_singleton]
  omega

theorem yk8_symm_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) {d : V3 × V3} (hd : d ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d ∈ f
      ∧ ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d).2 = d.1 := by
  set H := hypermapOfFan x V E hfan
  have hs1 : H.faceMap.symm d ∈ f := hf.symm ▸ yk2_faceOrbit_symm_closure hfan (hf ▸ hd)
  have he1 : H.faceMap.symm d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hs1)
  have happ : H.faceMap (H.faceMap.symm d) = d := H.faceMap.apply_symm_apply d
  rw [yk8_faceMap_val hfan he1] at happ
  exact ⟨hs1, congrArg Prod.fst happ⟩

private theorem yk8_face_inter_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    f ∩ (fun d : V3 × V3 => (d.2, d.1)) '' f = ∅ := by
  set H := hypermapOfFan x V E hfan
  by_contra hcon
  obtain ⟨z, hz1, y, hy, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hcon
  have hdiag : y.1 ≠ y.2 := yk8_fst_ne_snd hfan hconf hV b hb f hf hk y hy
  have hsy := yk8_symm_snd hfan b hb f hf hz1
  have hinv : H.faceMap.symm (y.2, y.1) = y :=
    yk8_face_snd_inj hfan hconf hV b hb f hf _ hsy.1 y hy hsy.2
  have hstep : H.faceMap y = (y.2, y.1) := by
    have h0 := congrArg H.faceMap hinv; rw [H.faceMap.apply_symm_apply] at h0; exact h0.symm
  have hfix2 : H.faceMap (y.2, y.1) = y :=
    yk8_face_fst_inj hfan hconf hV b hb f hf
      _ (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hz1)) y hy
      (by rw [yk8_faceMap_val hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hz1))])
  have hpow2 : (H.faceMap ^ 2) y = y := by rw [pow_two, Equiv.Perm.mul_apply, hstep, hfix2]
  have horb : orbitMap H.faceMap y = f := by
    rw [hf]; exact orbitMap_eq_of_mem H.faceMap_permutes (show y ∈ yk2_faceOrbit x V E hfan b from
      hf ▸ hy)
  have h2orb : orbitMap H.faceMap y = {y, (y.2, y.1)} := by
    rw [orbit_cyclic (f := H.faceMap) (x := y) (m := 2) (by decide) hpow2]
    ext w; simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_insert_iff,
      Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨k, hk2, rfl⟩
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [pow_one]; exact hstep)
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, by rw [pow_one]; exact hstep⟩
  have hyd : y ≠ (y.2, y.1) := fun he => hdiag (congrArg Prod.snd he).symm
  have hcard2 : f.ncard = 2 := by rw [← horb, h2orb, Set.ncard_pair hyd]
  omega

theorem yk8_ncard_vPrime_eq {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) :
    (vPrime_p2 V f).ncard = f.ncard := by
  refine le_antisymm (yk6_ncard_vPrime_le hfan b hb f hf) ?_
  have hsub : Prod.fst '' f ⊆ vPrime_p2 V f := by
    rintro v ⟨w, hw, rfl⟩
    exact ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hw))).1,
      w.2, hw⟩
  have hle := Set.ncard_le_ncard hsub (hV.subset (yk6_vPrime_subset f))
  rwa [Set.InjOn.ncard_image (fun c hc e he h =>
    yk8_face_fst_inj hfan hconf hV b hb f hf c hc e he h)] at hle

theorem yk8_four_le_ncard_vPrime {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 4 ≤ f.ncard) :
    4 ≤ (vPrime_p2 V f).ncard := by
  rwa [yk8_ncard_vPrime_eq hfan hconf hV b hb f hf]

private theorem yk8_setOfEdge_ePrime_two {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (v : V3) (hv : v ∈ vPrime_p2 V f) :
    ∃ p s : V3, p ≠ s ∧ p ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ s ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ ∀ u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f), u = p ∨ u = s := by
  set H := hypermapOfFan x V E hfan
  obtain ⟨-, w, hw⟩ := hv
  have hsy := yk8_symm_snd hfan b hb f hf hw
  have hwV : w ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hw))).2
  have hsV : (H.faceMap.symm (v, w)).1 ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (yk2_faceOrbit_symm_closure hfan (hf ▸ hw)))).1
  have hsdart : ((H.faceMap.symm (v, w)).1, v) ∈ f :=
    (Prod.ext rfl hsy.2.symm : ((H.faceMap.symm (v, w)).1, v) = H.faceMap.symm (v, w)) ▸ hsy.1
  have hpne : w ≠ (H.faceMap.symm (v, w)).1 := fun heq => by
    have hmem : (v, w) ∈ f ∩ ((fun d : V3 × V3 => (d.2, d.1)) '' f) :=
      ⟨hw, (w, v), heq ▸ hsdart, rfl⟩
    rw [yk8_face_inter_swap hfan hconf hV b hb f hf hk] at hmem
    exact hmem
  have hch := yk2_setOfEdge_ePrime_eq hfan b hb f hf v
  refine ⟨w, (H.faceMap.symm (v, w)).1, hpne, hch.symm ▸ ⟨hwV, Or.inl hw⟩,
    hch.symm ▸ ⟨hsV, Or.inr hsdart⟩, fun u hu => ?_⟩
  rcases (hch ▸ hu).2 with hd' | hd'
  · exact Or.inl (congrArg Prod.snd (yk8_face_fst_inj hfan hconf hV b hb f hf (v, u) hd' (v, w) hw
    rfl))
  · exact Or.inr (congrArg Prod.fst (yk8_face_snd_inj hfan hconf hV b hb f hf (u, v) hd'
      (H.faceMap.symm (v, w)) hsy.1 hsy.2.symm))

theorem yk8_sigmaPrime_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u ≠ u
      ∧ sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v
          (sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
  obtain ⟨p, s, hps, hpS, hsS, htwo⟩ :=
    yk8_setOfEdge_ePrime_two hfan hconf hV b hb f hf hk v hv
  have hσp : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v p = s := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN (fun hc => hps (Set.mem_singleton_iff.mp (hc ▸ hsS)).symm)
      hfan' hpS
    exact (htwo _ hσS).resolve_left hσne
  have hσs : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v s = p := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN (fun hc => hps.symm (Set.mem_singleton_iff.mp (hc ▸
      hpS)).symm) hfan' hsS
    exact (htwo _ hσS).resolve_right hσne
  rcases htwo u hu with rfl | rfl
  · exact ⟨hσp ▸ hps.symm, by rw [hσp, hσs]⟩
  · exact ⟨hσs ▸ hps, by rw [hσs, hσp]⟩

theorem yk8_swap_image_ncard {f : Set (V3 × V3)} :
    ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard = f.ncard :=
  Set.InjOn.ncard_image
    (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))

theorem yk8_Hdarts_card {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')).card
      = 2 * f.ncard := by
  have hfin : f.Finite := hf ▸ orbitMap_finite (hypermapOfFan x V E hfan).faceMap_permutes b
  have hdisj : Disjoint f ((fun d : V3 × V3 => (d.2, d.1)) '' f) :=
    Set.disjoint_iff_inter_eq_empty.mpr (yk8_face_inter_swap hfan hconf hV b hb f hf hk)
  rw [← Set.ncard_coe_finset, yk2_darts_coe hfan',
    yk2_dart1_ePrime_eq_union_swap hfan b hb f hf,
    Set.ncard_union_eq hdisj hfin (hfin.image _), yk8_swap_image_ncard, two_mul]

end Kepler.Text.TameLp
end

/-! ### Section: `RestrictedDih2k` -/
section
/-!
# Restricted Hypermap `Dih2k` Structure (`DIH_K_HYP_E_PRIME`)

Dihedral hypermap structure on the restricted face-cycle fan `(vPrime, ePrime)`
ported from Flyspeck `LVDUCXU.hl` (`DIH_K_HYP_E_PRIME`):
* Orbit structure, predecessor formulas, and swap commutation on the restricted
  hypermap `H'`.
* `HasOrders` proofs for edge (order 2), node (order 2), and face (order `k`).
* Capstone `yk9_Dih2k : Dih2k (hypermapOfFan 0 vPrime ePrime hfan') f.ncard`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan

variable {V : Set V3} {E : Set (Set V3)} {x : V3}

/-! ## 1. Orbit Structure and `HasOrders` for the Restricted Hypermap `H'` -/

private noncomputable abbrev dEqProd : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b

private noncomputable abbrev rHyp {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Hypermap (V3 × V3) :=
  hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'

private noncomputable abbrev rFace {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Equiv.Perm (V3 × V3) :=
  @Hypermap.faceMap (V3 × V3) dEqProd (rHyp hfan')

private noncomputable abbrev rNode {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Equiv.Perm (V3 × V3) :=
  @Hypermap.nodeMap (V3 × V3) dEqProd (rHyp hfan')

private noncomputable abbrev rEdge {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Equiv.Perm (V3 × V3) :=
  @Hypermap.edgeMap (V3 × V3) dEqProd (rHyp hfan')

private noncomputable abbrev rDarts {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Finset (V3 × V3) :=
  @Hypermap.darts (V3 × V3) dEqProd (rHyp hfan')

private abbrev swapPair (z : V3 × V3) : V3 × V3 := (z.2, z.1)

/--
Flyspeck references: `b`, `b ∈ restricted darts`, `(b.1, b.2) ∈ f`, `b.1 ∈ vPrime`.
Flyspeck references: `b.2 ∈ restricted neighbors`.
-/
theorem yk9_base_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ (b.1, b.2) ∈ f
      ∧ b.1 ∈ vPrime_p2 V f
      ∧ b.2 ∈ setOfEdge b.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbf : (b.1, b.2) ∈ f := hf ▸ mem_orbitMap_self _ _
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    ⟨b.1, b.2, rfl, hb, hbf⟩
  have hbV := yk2_dart_fst_snd_mem_V hfan hb
  exact ⟨hbb, hbf, ⟨hbV.1, ⟨b.2, hbf⟩⟩,
    (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2 hfan').mp hbb⟩

private theorem yk8_mem_faceOrbit_iff (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) (z : V3 × V3) :
    z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b := by
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  exact ⟨(congrArg (z ∈ ·) hfe).mp, (congrArg (z ∈ ·) hfe).mpr⟩

private theorem yk8_invFun_eq_sigmaPrime (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u
      = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u := by
  obtain ⟨_, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' v hv u hu
  have hperm := permutes_sigma_fan hfan' hu
  have hmem := sigma_fan_in_setOfEdge hfan' hu
  have hext : extensionSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v
      (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
    rw [extensionSigmaFan]; simp only [hmem, ↓reduceIte, not_true_eq_false]; exact hσσ
  exact yk7_invFun_eq_of_apply hperm.1 hperm.2.1 hperm.2.2 hmem hu hext

private theorem yk8_HfaceMap_val {f : Set (V3 × V3)} (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    rFace hfan' d = (d.2, inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.2 d.1) := by
  rw [yk2_apply_faceMap hfan' d]; simp only [hd, ↓reduceIte]; rfl

private theorem yk8_HnodeMap_val {f : Set (V3 × V3)} (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' d = (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2) := by
  rw [yk2_apply_nodeMap hfan' d]; simp only [hd, ↓reduceIte]; rfl

private theorem yk8_face_setOfEdge_of_symm (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    ((rFace hfan').symm y).1 ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) ∧
    ((rFace hfan').symm y).2 = y.1 ∧
    ((rFace hfan').symm y) ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hsym := yk8_symm_snd hfan' b hbb f hfe hy
  have hsym_orb := (yk8_mem_faceOrbit_iff hfan b hb f hf hfan' _).mp hsym.1
  have hsym1 := yk2_faceOrbit_subset_dart1 hfan' b hbb hsym_orb
  have h2 : ({((rFace hfan').symm y).1, ((rFace hfan').symm y).2} : Set V3) ∈ ePrime_p2 E f :=
    hsym1
  rw [hsym.2, Set.pair_comm] at h2
  exact ⟨(properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
    ((rFace hfan').symm y).1 hfan').mp h2, hsym.2, hsym1⟩

private theorem yk8_nodePrime_image_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' '' f = swapPair '' f := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hsub1 : ∀ d ∈ f, d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := fun d hd =>
    yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff d).mp hd)
  have hfclosure : ∀ d ∈ f, rFace hfan' d ∈ f := fun d hd =>
    (hiff _).mpr (yk2_faceOrbit_closure hfan' ((hiff d).mp hd))
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun d hd => ?_)
    (Set.image_subset_iff.2 fun y hy => ?_)
  · have hd1 := hsub1 d hd
    have hvN := (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2 hfan').mp hd1
    have hvV : d.1 ∈ vPrime_p2 V f :=
      ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd))).1,
        ⟨d.2, hf ▸ hd⟩⟩
    have hsym := yk8_symm_snd hfan' b hbb f hfe hd
    obtain ⟨hzN, hsy2, hsym1⟩ := yk8_face_setOfEdge_of_symm hfan b hb f hf hfan' hd
    have hfaceEq : rFace hfan' ((rFace hfan').symm d) = d := Equiv.apply_symm_apply _ _
    rw [yk8_HfaceMap_val hfan' hsym1, hsy2] at hfaceEq
    have hvalZ := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' d.1 hvV
      ((rFace hfan').symm d).1 hzN
    have hprod2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 ((rFace hfan').symm d).1 = d.2 :=
      hvalZ ▸ congrArg Prod.snd hfaceEq
    have hswapd2 := (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvV d.2 hvN).2
    have hN1 := sigma_fan_in_setOfEdge hfan' hvN
    have hkey := mono_sigma_fan hfan' hN1 hzN (hswapd2.trans hprod2.symm)
    refine ⟨(rFace hfan').symm d, hsym.1, ?_⟩
    rw [swapPair, hsy2, ← hkey, yk8_HnodeMap_val hfan' hd1]
  · have hy1 := hsub1 y hy
    have hyV : y.2 ∈ vPrime_p2 V f := hf ▸ yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)
    have hyN : y.1 ∈ setOfEdge y.2 (vPrime_p2 V f) (ePrime_p2 E f) :=
      (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1 hfan').mp
        (Set.pair_comm y.2 y.1 ▸ hy1)
    have hinv := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN
    have hσσ := (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN).2
    have hcl := hfclosure y hy
    have h2 : rFace hfan' y = (y.2, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1) := by
      rw [yk8_HfaceMap_val hfan' hy1, hinv]
    refine ⟨rFace hfan' y, hcl, ?_⟩
    rw [yk8_HnodeMap_val hfan' (hsub1 _ hcl), h2, hσσ]

/-! ### 1b. Predecessors, Swap Commutation, and `Dih2k` Preparation -/

private theorem yk8_symm_fst_eq (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    ((rFace hfan').symm y).1 = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hy1 := yk2_faceOrbit_subset_dart1 hfan' b hbb
    ((yk8_mem_faceOrbit_iff hfan b hb f hf hfan' y).mp hy)
  have hyN1 := (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hvY : y.1 ∈ vPrime_p2 V f :=
    ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hy))).1,
      ⟨y.2, hf ▸ hy⟩⟩
  obtain ⟨hzN, hsy2, hsym1⟩ := yk8_face_setOfEdge_of_symm hfan b hb f hf hfan' hy
  have hvalY := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1 hvY
    ((rFace hfan').symm y).1 hzN
  have hfaceEq : rFace hfan' ((rFace hfan').symm y) = y := Equiv.apply_symm_apply _ _
  rw [yk8_HfaceMap_val hfan' hsym1, hsy2, hvalY] at hfaceEq
  have hswap2 := (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.1 hvY y.2 hyN1).2
  have hN1 := sigma_fan_in_setOfEdge hfan' hyN1
  exact mono_sigma_fan hfan' hzN hN1 ((congrArg Prod.snd hfaceEq).trans hswap2.symm)

private theorem yk8_comm_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    rFace hfan' (swapPair y) = swapPair ((rFace hfan').symm y) := by
  have hy1 : y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have h1 := yk2_face_dart_mem_ePrime hfan b hb (hf ▸ hy)
    rwa [← hf] at h1
  have hswapd : swapPair y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_mem_dart1_pair_comm hy1
  have hyN1 := (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hval := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1
    (hf ▸ yk2_face_fst_mem_vPrime hfan b hb (hf ▸ hy)) y.2 hyN1
  have hsfst := yk8_symm_fst_eq hfan hconf hV b hb f hf hk hfan' hy
  have hsy2 := (yk8_face_setOfEdge_of_symm hfan b hb f hf hfan' hy).2.1
  change rFace hfan' (swapPair y) = (((rFace hfan').symm y).2, ((rFace hfan').symm y).1)
  rw [yk8_HfaceMap_val hfan' hswapd, show (swapPair y).2 = y.1 from rfl, hval, hsy2, hsfst]

/-! ## 2. `Dih2k` Capstone Assembly (`DIH_K_HYP_E_PRIME`, `LVDUCXU.hl`:2086) -/

private theorem yk9_dart1_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    d.1 ∈ vPrime_p2 V f ∧ d.2 ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  refine ⟨?_, (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2 hfan').mp hd⟩
  have hd2 : d ∈ f ∪ swapPair '' f := hU ▸ hd
  rcases hd2 with _ | ⟨y, hy, rfl⟩
  · exact (yk2_dart_fst_snd_mem_V hfan' hd).1
  · exact hf ▸ yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)

private theorem yk9_edge_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (rEdge hfan') 2 := by
  obtain ⟨hbb, hbf, -, -⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨fun i h0i hik hcon => ?_, by rw [pow_two]; exact yk2_edgeMap_involutive hfan'⟩
  have hi : i = 1 := by omega
  rw [hi, pow_one] at hcon
  have hap : rEdge hfan' b = (b.2, b.1) := by
    rw [yk2_apply_edgeMap hfan' b]; simp only [hbb, ↓reduceIte]; rfl
  have h1 : b = (b.2, b.1) := by rw [← hap, hcon, Equiv.Perm.one_apply]
  exact (yk8_fst_ne_snd hfan hconf hV b hb f hf hk b hbf) (congrArg Prod.snd h1.symm)

private theorem yk9_node_sq_apply (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' (rNode hfan' d) = d := by
  have hN' := @Hypermap.nodeMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  have hdarts : d ∈ rDarts hfan' := (yk2_mem_darts_iff hfan' d).mpr hd
  have hdn : rNode hfan' d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk2_mem_darts_iff hfan' _).mp (PermutesOn.apply_mem hN' hdarts)
  obtain ⟨hvN, hdN⟩ := yk9_dart1_ctx hfan b hb f hf hfan' hd
  obtain ⟨-, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvN d.2 hdN
  rw [yk8_HnodeMap_val hfan' hdn, yk8_HnodeMap_val hfan' hd]
  change (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
    (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2)) = d
  rw [hσσ]

private theorem yk9_node_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (rNode hfan') 2 := by
  obtain ⟨hbb, -, hb1v, hb2N⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨fun i h0i hik hcon => ?_, Equiv.Perm.ext fun d => ?_⟩
  · have hi : i = 1 := by omega
    rw [hi, pow_one] at hcon
    have h1 : b = (b.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2) := by
      rw [← yk8_HnodeMap_val hfan' hbb, hcon, Equiv.Perm.one_apply]
    exact (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' b.1 hb1v b.2 hb2N).1
      (congrArg Prod.snd h1.symm)
  · change rNode hfan' (rNode hfan' d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · exact yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan' hd
    · rw [yk2_apply_nodeMap hfan' d]; simp only [hd, ↓reduceIte]
      rw [yk2_apply_nodeMap hfan' d]; simp only [hd, ↓reduceIte]

private theorem yk9_iterate_swap_abstract {α : Type*}
    {fc : Equiv.Perm α} {f : Set α} {sw : α → α} {y : α}
    (hy : y ∈ f) (hcl : ∀ z ∈ f, fc z ∈ f)
    (hcomm : ∀ z ∈ f, sw (fc z) = fc.symm (sw z)) (j : ℕ) :
    sw ((fc ^ j) y) = (fc.symm ^ j) (sw y) := by
  have hmem : ∀ m : ℕ, (fc ^ m) y ∈ f := by
    intro m
    induction m with
    | zero => exact hy
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcl _ ih
  induction j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hcomm _ (hmem m), ih, ← Equiv.Perm.mul_apply, ← pow_succ']

private theorem yk9_face_swap_iterate (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) (j : ℕ) :
    swapPair (((rFace hfan') ^ j) y) = ((rFace hfan').symm ^ j) (swapPair y) := by
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hcl : ∀ z ∈ f, rFace hfan' z ∈ f := fun z hz =>
    (hiff _).mpr (yk2_faceOrbit_closure hfan' ((hiff z).mp hz))
  have hcomm : ∀ z ∈ f, swapPair (rFace hfan' z) = (rFace hfan').symm (swapPair z) := by
    intro z hz
    have h1 := yk8_comm_swap hfan hconf hV b hb f hf hk hfan' (hcl z hz)
    apply Equiv.injective (rFace hfan')
    rw [h1, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact yk9_iterate_swap_abstract hy hcl hcomm j

private theorem yk9_orbit_swap_image (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    orbitMap (rFace hfan') (swapPair y) = swapPair '' f := by
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hP := @Hypermap.faceMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  refine Set.Subset.antisymm ?_ ?_
  · have hmem0 : swapPair y ∈ swapPair '' f := ⟨y, hy, rfl⟩
    have hcl' : ∀ d ∈ swapPair '' f, rFace hfan' d ∈ swapPair '' f := by
      rintro d ⟨w, hw, rfl⟩
      have hsym1 := (yk8_symm_snd hfan' b (yk9_base_ctx hfan b hb f hf hfan').1 f hfe hw).1
      exact ⟨(rFace hfan').symm w, hsym1, (yk8_comm_swap hfan hconf hV b hb f hf hk hfan' hw).symm⟩
    rintro z ⟨n, rfl⟩
    exact yk2_orbit_subset_of_closed hmem0 hcl' n
  · have horbY : orbitMap (rFace hfan') y = f :=
      (orbitMap_eq_of_mem hP ((hiff y).mp hy)).trans (yk7_FF_eq_faceOrbit hfan b hb f hf)
    have hsymm := PermutesOn.orbitMap_symm hP (swapPair y)
    rintro w ⟨y', hy', rfl⟩
    obtain ⟨m, hm⟩ : y' ∈ orbitMap (rFace hfan') y := horbY.symm ▸ hy'
    rw [← hm, yk9_face_swap_iterate hfan hconf hV b hb f hf hk hfan' hy m, ← hsymm]
    exact pow_apply_mem_orbitMap (rFace hfan').symm m (swapPair y)

private theorem yk9_face_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (rFace hfan') f.ncard := by
  have horbb : orbitMap (rFace hfan') b = f := yk7_FF_eq_faceOrbit hfan b hb f hf
  have hP := @Hypermap.faceMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  refine ⟨fun i h0i hik hcon => ?_, Equiv.Perm.ext fun d => ?_⟩
  · exact orbitMap_pow_inj hP (x := b) (a := 0) (b := i) h0i
      (by change i < (orbitMap (rFace hfan') b).ncard; rw [horbb]; exact hik) (by rw [hcon]; simp)
  · change ((rFace hfan' ^ f.ncard) d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · have hdU : d ∈ f ∪ swapPair '' f :=
        (yk2_dart1_ePrime_eq_union_swap hfan b hb f hf) ▸ hd
      rcases hdU with hdm | ⟨y, hy, rfl⟩
      · have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP d
        rwa [orbitMap_eq_of_mem hP (horbb.symm ▸ hdm), horbb] at hpow
      · have hnc : (orbitMap (rFace hfan') (swapPair y)).ncard = f.ncard := by
          rw [yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy, yk8_swap_image_ncard]
        have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP (swapPair y)
        rwa [hnc] at hpow
    · have h1 : rFace hfan' d = d := by
        rw [yk2_apply_faceMap hfan' d]; simp only [hd, ↓reduceIte]
      have hrec : ∀ n : ℕ, (rFace hfan' ^ n) d = d := fun n => by
        induction n with
        | zero => rfl
        | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]
      exact hrec _

private theorem yk9_nodePrime_image_swapImage (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' '' (swapPair '' f) = f := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hsq : ∀ d ∈ f, rNode hfan' (rNode hfan' d) = d := fun d hd =>
    yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan'
      (yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff d).mp hd))
  rw [← yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', Set.image_image]
  ext z
  constructor
  · rintro ⟨d, hd, hdz⟩
    have hdz' : rNode hfan' (rNode hfan' d) = z := hdz
    rw [hsq d hd] at hdz'
    exact hdz' ▸ hd
  · intro hz
    exact ⟨z, hz, hsq z hz⟩

private theorem yk9_dih2k_union (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (d : V3 × V3) (hd : d ∈ rDarts hfan') :
    orbitMap (rFace hfan') d ∪ (rNode hfan' '' orbitMap (rFace hfan') d) = (↑(rDarts hfan') : Set
      (V3 × V3)) := by
  have hP := @Hypermap.faceMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  have horbb : orbitMap (rFace hfan') b = f := yk7_FF_eq_faceOrbit hfan b hb f hf
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  have hdarts : (↑(rDarts hfan') : Set (V3 × V3)) = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_darts_coe hfan'
  have hd1 := (yk2_mem_darts_iff hfan' d).mp hd
  by_cases hdm : d ∈ f
  · have horb : orbitMap (rFace hfan') d = f :=
      (orbitMap_eq_of_mem hP (horbb.symm ▸ hdm)).trans horbb
    rw [horb, yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', hdarts, ← hU]
  · rcases (hU ▸ hd1 : d ∈ f ∪ swapPair '' f) with h2 | ⟨y, hy, rfl⟩
    · exact absurd h2 hdm
    · rw [yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy,
        yk9_nodePrime_image_swapImage hfan hconf hV b hb f hf hk hfan',
        Set.union_comm _ f, hdarts, ← hU]

/--
Capstone: checkpoint 3 Dih2k (HOL `DIH_K_HYP_E_PRIME`).
-/
theorem yk9_Dih2k (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard :=
  ⟨yk8_Hdarts_card hfan hconf hV b hb f hf hk hfan',
   fun d hd => yk9_dih2k_union hfan hconf hV b hb f hf hk hfan' d hd,
   yk9_face_hasOrders hfan hconf hV b hb f hf hk hfan',
   yk9_edge_hasOrders hfan hconf hV b hb f hf hk hfan',
   yk9_node_hasOrders hfan hconf hV b hb f hf hk hfan'⟩

end Kepler.Text.TameLp
end
