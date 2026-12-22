/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.PentGeom
public import LeanPool.Kepler.Text.Local.PentHexDirect.Poly6Base

/-!
# Hex Geom

Kepler.Text.Local.PentHexDirect.HexGeom

  Bridges Flyspeck's `ConvexLocalFan V E FF` (at `V.ncard = 6`) into `Poly6 d_min`
  (`Fin 6 → V3`) with exact `tauFun V E FF = tau6 v`!

  Reuses all azimuth/dihedral primitives from `PentGeom.lean` and `Poly6Base.lean`.
  Zero `sorry`, zero `native_decide`, zero `LocalAuto2..38` imports.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open scoped BigOperators
open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Complex


/-! ## 1. Finite Helpers on `Fin 6` & 6-Vertex Fan Primitives -/

private lemma mem_dart1_endpoints6 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {u w : V3} (hd : (u, w) ∈ dart1OfFan V E) : u ∈ V ∧ w ∈ V :=
  ⟨hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hd, by simp⟩), hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hd, by
    simp⟩)⟩

private lemma sigmaFan_of_two6 {V : Set V3} {E : Set (Set V3)} (_hfan : FAN 0 V E)
    {v u w : V3} (hne : u ≠ w) (hee : ee v E = {u, w}) : sigmaFan 0 Set.univ E v u = w := by
  unfold sigmaFan; rw [show setOfEdge v Set.univ E = ee v E by ext z; simp [setOfEdge, ee], hee]
  simp only [show ({u, w} : Set V3) ≠ {u} from fun h => absurd (Set.mem_singleton_iff.mp (h ▸
    Set.mem_insert_of_mem u rfl)) hne.symm, ↓reduceIte]
  have hspec := Classical.epsilon_spec (p := fun z => z ∈ ({u, w} : Set V3) ∧ z ≠ u ∧
      ∀ z1 ∈ ({u, w} : Set V3), z1 ≠ u → azim 0 v u z ≤ azim 0 v u z1)
    ⟨w, by simp, hne.symm, fun z1 hz1 hz1ne => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
      rcases hz1 with rfl | rfl
      · exact (hz1ne rfl).elim
      · rfl⟩
  rcases Set.mem_insert_iff.mp hspec.1 with hzu | hzw
  · exact (hspec.2.1 hzu).elim
  · exact Set.mem_singleton_iff.mp hzw

private lemma dart1_ncard_eq_two_mul_V6 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hdeg : ∀ u ∈ V, (ee u E).ncard = 2) : (dart1OfFan V E).ncard = 2 * V.ncard
      := by
  have hfinV := hfan.2.2.1.1; have hfinD := finite_dart1_fan hfan
  have hbi : hfinD.toFinset = hfinV.toFinset.biUnion (fun u =>
      (hfinV.subset (fun w (hw : w ∈ ee u E) => hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by
        simp⟩))).toFinset.map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun hab => ⟨a, (mem_dart1_endpoints6 hfan hab).1, b, hab, rfl⟩, fun ⟨_, _, _, hw, h⟩ =>
      by cases h; exact hw⟩
  rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinV, hbi,
    Finset.card_biUnion]
  · calc ∑ u ∈ hfinV.toFinset, _ = ∑ _ ∈ hfinV.toFinset, 2 := Finset.sum_congr rfl fun u hu => by
          rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (ee u E) _]; exact hdeg u
            (hfinV.mem_toFinset.mp hu)
      _ = 2 * hfinV.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro u1 _ u2 _ hne; refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [Finset.mem_map] at hp1 hp2; obtain ⟨_, -, rfl⟩ := hp1; obtain ⟨_, -, h2⟩ := hp2;
      exact hne (Prod.mk.inj h2).1.symm

private lemma isCyclic6_adj_or_skip2 (a b c : Fin 6) (h : IsCyclic6 a b c) :
    (b = a + 1) ∨ (c = b + 1) ∨ (a = c + 1) ∨ (b = a + 2 ∧ c = a + 4) := by
  revert h; unfold IsCyclic6; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem hexagon_eq_zero_of_dot_self (x : V3) (hx : dot3 x x = 0) : x = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← dot3_self]; exact hx))

private theorem hexagon_skip_two_det_nonneg {v : Fin 6 → V3}
    (hnorm : ∀ i, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (hdiag2 : ∀ i, 2.52 ≤ dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i, 2.52 ≤ dist (v i) (v (i + 3)))
    (hv_ne0 : ∀ i, v i ≠ 0)
    (hconv_i : ∀ i, azim 0 (v i) (v (i + 1)) (v (i + 5)) ≤ Real.pi ∧
      ∀ j, azim 0 (v i) (v (i + 1)) (v j) ≤ azim 0 (v i) (v (i + 1)) (v (i + 5)))
    (haz12_lt : ∀ i, azim 0 (v i) (v (i + 1)) (v (i + 2)) < Real.pi)
    (hdet_adj : ∀ i j, 0 ≤ det3 (v i) (v (i + 1)) (v j)) (i : Fin 6) :
    0 ≤ det3 (v i) (v (i + 2)) (v (i + 4)) := by
  by_contra hneg; push Not at hneg
  obtain ⟨hc1, hc2, hc4, _⟩ := cross3_pos_step12_6 (by norm_num) hnorm hedge hdiag2 i
  have hnc1 := not_collinear3_of_cross3_pos (hv_ne0 i) hc1; have hnc2 :=
    not_collinear3_of_cross3_pos (hv_ne0 i) hc2; have hnc4 := not_collinear3_of_cross3_pos (hv_ne0
    i) hc4
  have h12_lt := haz12_lt i; have h14_le : azim 0 (v i) (v (i + 1)) (v (i + 4)) ≤ Real.pi :=
    le_trans ((hconv_i i).2 (i + 4)) (hconv_i i).1
  have h14_lt_12 : azim 0 (v i) (v (i + 1)) (v (i + 4)) < azim 0 (v i) (v (i + 1)) (v (i + 2)) :=
    by
    by_contra hge; push Not at hge; have hadd := azim_add_of_le_p (hv_ne0 i) hnc1 hnc2 hnc4 hge
    have h24_le : azim 0 (v i) (v (i + 2)) (v (i + 4)) ≤ Real.pi := by
      linarith only [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 2)), hadd, h14_le]
    exact hneg.not_ge (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc2 hc4 h24_le).1
  have hdet012_pos : 0 < det3 (v i) (v (i + 1)) (v (i + 2)) := by
    obtain ⟨hdnn, heq⟩ := det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2 h12_lt.le
    have hsin := (cos_sin_dihTri (by linarith [(hnorm i).1]) hc1 hc2 hdnn).2; rw [← heq] at hsin
    have hspos := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt (azim_nonneg 0 (v i) (v (i + 1)) (v
      (i + 4))) h14_lt_12) h12_lt
    rw [hsin] at hspos
    have hdiv := (lt_div_iff₀ (mul_pos hc1 hc2)).mp hspos
    nlinarith only [hdiv, (hnorm i).1]
  by_cases hcr3 : 0 < ‖cross3 (v i) (v (i + 3))‖
  · have h12_le_13 := azim_le_of_det3_nonneg (hv_ne0 i) hc1 hc2 hcr3 h12_lt (le_trans ((hconv_i
    i).2 (i + 3)) (hconv_i i).1)
      (by have := hdet_adj (i + 2) i; rwa [f6_21, det3_cyclic, det3_cyclic] at this)
    have hadd := azim_add_of_le_p (hv_ne0 i) hnc1 hnc4 (not_collinear3_of_cross3_pos (hv_ne0 i)
      hcr3) (lt_of_lt_of_le h14_lt_12 h12_le_13).le
    have h14_pos : 0 < azim 0 (v i) (v (i + 1)) (v (i + 4)) := by
      by_contra hle0
      have h14_zero : azim 0 (v i) (v (i + 1)) (v (i + 4)) = 0 := le_antisymm (not_lt.mp hle0)
        (azim_nonneg _ _ _ _)
      obtain ⟨hd14_nn, hd14_eq⟩ := det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc4 h14_le
      have hcos1 : Real.cos (dihTri (v i) (v (i + 1)) (v (i + 4))) = 1 := by rw [← hd14_eq,
        h14_zero, Real.cos_zero]
      rw [(cos_sin_dihTri (by linarith only [(hnorm i).1]) hc1 hc4 hd14_nn).1] at hcos1
      have hdot_eq : dot3 (cross3 (v i) (v (i + 1))) (cross3 (v i) (v (i + 4))) = ‖cross3 (v i) (v
        (i + 1))‖ * ‖cross3 (v i) (v (i + 4))‖ := by
        linarith only [(div_eq_iff (mul_pos hc1 hc4).ne').mp hcos1]
      set r := ‖cross3 (v i) (v (i + 4))‖ / ‖cross3 (v i) (v (i + 1))‖; have hr_pos : 0 < r :=
        div_pos hc4 hc1
      have hpar : cross3 (v i) (v (i + 4)) = r • cross3 (v i) (v (i + 1)) := sub_eq_zero.mp
        (hexagon_eq_zero_of_dot_self _ (by
        rw [dot3_sub_left, dot3_sub_right, dot3_sub_right]; simp only [dot3_smul_left,
          dot3_smul_right, dot3_comm (cross3 (v i) (v (i + 4))) (cross3 (v i) (v (i + 1))),
          hdot_eq]
        rw [dot3_self, dot3_self]; dsimp only [r]; field_simp [hc1.ne']; ring))
      have hcr_zero : cross3 (v i) (v (i + 4) - r • v (i + 1)) = 0 := by
        have hp0 := congrArg (fun x : V3 => x.ofLp 0) hpar
        have hp1 := congrArg (fun x : V3 => x.ofLp 1) hpar
        have hp2 := congrArg (fun x : V3 => x.ofLp 2) hpar
        simp [cross3, PiLp.smul_apply] at hp0 hp1 hp2
        ext m
        fin_cases m <;> simp [cross3, PiLp.sub_apply, PiLp.smul_apply] <;> linarith
      set a := dot3 (v i) (v (i + 4) - r • v (i + 1)) / ‖v i‖ ^ 2; have hni_pos : 0 < ‖v i‖ := by
        linarith only [(hnorm i).1]
      have hv4_eq : v (i + 4) = a • v i + r • v (i + 1) := by
        set w : V3 := v (i + 4) - r • v (i + 1)
        have hlag : ‖v i‖ ^ 2 * ‖w‖ ^ 2 - dot3 (v i) w ^ 2 = 0 := by
          have h1 := dot3_cross3_cross3 (v i) w (v i) w; rw [hcr_zero, dot3_self, norm_zero,
            zero_pow (by norm_num), dot3_self, dot3_self, dot3_comm w (v i)] at h1; linarith only
            [h1]
        have h0 := sub_eq_zero.mp (hexagon_eq_zero_of_dot_self (w - a • v i) (by
          rw [dot3_sub_left, dot3_sub_right w w (a • v i), dot3_sub_right (a • v i) w (a • v i)]
          simp only [dot3_smul_left, dot3_smul_right]; rw [dot3_comm w (v i), dot3_self,
            dot3_self]; dsimp only [a]; field_simp [hni_pos.ne']; nlinarith only [hlag]))
        ext m; have hm := congrArg (fun x : V3 => x.ofLp m) h0; simp only [w, PiLp.sub_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢; linarith only [hm]
      have ha_nn : 0 ≤ a := by
        have hge := hdet_adj (i + 1) (i + 4)
        rw [f6_11, hv4_eq, det3_cyclic, det3_cyclic, det3_add_left, det3_smul_left, det3_smul_left,
          det3_self_left, mul_zero, add_zero] at hge
        nlinarith only [hge, hdet012_pos]
      have hd01 : 0 < dot3 (v i) (v (i + 1)) := by
        have hd := dist_sq_eq_dot3 (v i) (v (i + 1))
        nlinarith only [hd, (hnorm i).1, (hnorm (i + 1)).1, (hedge i).1, (hedge i).2]
      have hd04 : dot3 (v i) (v (i + 4)) ≤ 0.5 * (‖v i‖ * ‖v (i + 4)‖) := by
        have hdist : 2.52 ≤ dist (v i) (v (i + 4)) := by
          rw [dist_comm]
          have hh := hdiag2 (i + 4)
          rwa [f6_42] at hh
        have hd := dist_sq_eq_dot3 (v i) (v (i + 4))
        nlinarith only [hd, hdist, (hnorm i).1,
          (hnorm i).2, (hnorm (i + 4)).1, (hnorm (i + 4)).2, sq_nonneg (‖v i‖ - ‖v (i + 4)‖)]
      have hd14 : dot3 (v (i + 1)) (v (i + 4)) ≤ 0.5 * (‖v (i + 1)‖ * ‖v (i + 4)‖) := by
        have hdist : 2.52 ≤ dist (v (i + 1)) (v (i + 4)) := by
          have hh := hdiag3 (i + 1)
          rwa [f6_13] at hh
        have hd := dist_sq_eq_dot3 (v (i + 1)) (v (i + 4))
        nlinarith only [hd, hdist, (hnorm (i + 1)).1, (hnorm (i + 1)).2, (hnorm (i + 4)).1,
          (hnorm (i + 4)).2, sq_nonneg (‖v (i + 1)‖ - ‖v (i + 4)‖)]
      have hnorm4_le : 2 * ‖v (i + 4)‖ ≤ a * ‖v i‖ + r * ‖v (i + 1)‖ := by
        have hsq : ‖v (i + 4)‖ ^ 2 = a * dot3 (v i) (v (i + 4)) + r * dot3 (v (i + 1)) (v (i + 4))
          := by
          conv_lhs => rw [← dot3_self]; arg 1; rw [hv4_eq]
          rw [dot3_add_left, dot3_smul_left, dot3_smul_left]
        nlinarith only [hsq, (hnorm (i + 4)).1, mul_le_mul_of_nonneg_left hd04 ha_nn,
          mul_le_mul_of_nonneg_left hd14 hr_pos.le]
      have hnorm4_ge : a ^ 2 * ‖v i‖ ^ 2 + r ^ 2 * ‖v (i + 1)‖ ^ 2 ≤ ‖v (i + 4)‖ ^ 2 := by
        have hsq : ‖v (i + 4)‖ ^ 2 = a ^ 2 * ‖v i‖ ^ 2 + 2 * a * r * dot3 (v i) (v (i + 1)) + r ^
          2 * ‖v (i + 1)‖ ^ 2 := by
          rw [← dot3_self, hv4_eq, dot3_add_left, dot3_add_right, dot3_add_right]
          simp only [dot3_smul_left, dot3_smul_right]
          rw [dot3_comm (v (i + 1)) (v i), dot3_self, dot3_self]
          ring
        linarith only [hsq, show 0 ≤ 2 * a * r * dot3 (v i) (v (i + 1)) by positivity]
      have hsq_le : 4 * (a ^ 2 * ‖v i‖ ^ 2 + r ^ 2 * ‖v (i + 1)‖ ^ 2) ≤
          (a * ‖v i‖ + r * ‖v (i + 1)‖) ^ 2 := by
        nlinarith only [norm_nonneg (v (i + 4)), hnorm4_le, hnorm4_ge]
      have hr_sq_pos : 0 < r ^ 2 * ‖v (i + 1)‖ ^ 2 := by
        have := (hnorm (i + 1)).1
        positivity
      nlinarith only [hsq_le, hr_sq_pos, sq_nonneg (a * ‖v i‖ - r * ‖v (i + 1)‖)]
    have h43_le : azim 0 (v i) (v (i + 4)) (v (i + 3)) ≤ Real.pi := by
      linarith only [hadd, (hconv_i i).2 (i + 3), (hconv_i i).1, h14_pos]
    obtain ⟨hd43_nn, hd43_eq⟩ := det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc4 hcr3 h43_le
    have hsin := (cos_sin_dihTri (by linarith only [(hnorm i).1]) hc4 hcr3 hd43_nn).2
    rw [← hd43_eq] at hsin
    have hspos := Real.sin_pos_of_pos_of_lt_pi (x := azim 0 (v i) (v (i + 4)) (v (i + 3)))
      (by linarith only [hadd, h14_lt_12, h12_le_13]) (by linarith only [hadd, (hconv_i i).2 (i +
        3), (hconv_i i).1, h14_pos])
    rw [hsin] at hspos
    have hdet43_pos : 0 < det3 (v i) (v (i + 4)) (v (i + 3)) := by
      have hdiv := (lt_div_iff₀ (mul_pos hc4 hcr3)).mp hspos
      nlinarith only [hdiv, (hnorm i).1]
    have hdet34_nn : 0 ≤ det3 (v i) (v (i + 3)) (v (i + 4)) := by
      have hh := hdet_adj (i + 3) i
      rwa [f6_31, det3_cyclic, det3_cyclic] at hh
    rw [det3_swap] at hdet43_pos; linarith
  · have hups0 : upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) = 0 := by
      have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 3)); rw [le_antisymm (not_lt.mp hcr3)
        (norm_nonneg _)] at h4; linarith
    have hanti : dist (v i) (v (i + 3)) = ‖v i‖ + ‖v (i + 3)‖ := by
      rw [show upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) =
          (‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (‖v i‖ + ‖v (i + 3)‖ - dist (v i) (v (i
            + 3))) *
          (‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (-‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v
            (i + 3))) by unfold upsX; ring] at hups0
      rcases mul_eq_zero.mp hups0 with h123 | h40
      · rcases mul_eq_zero.mp h123 with h12' | h30
        · rcases mul_eq_zero.mp h12' with h10 | h20 <;> linarith [(hnorm i).1, (hnorm (i + 3)).1,
          hdiag3 i]
        · linarith [(hnorm i).1, (hnorm (i + 3)).2, hdiag3 i]
      · linarith [(hnorm i).2, (hnorm (i + 3)).1, hdiag3 i]
    have hdot_anti : dot3 (v i) (v (i + 3)) = -(‖v i‖ * ‖v (i + 3)‖) := by
      have hd := dist_sq_eq_dot3 (v i) (v (i + 3))
      rw [hanti] at hd
      linarith only [hd]
    have hlin0 := hexagon_eq_zero_of_dot_self (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)) (by
      rw [dot3_add_left, dot3_add_right, dot3_add_right]; simp only [dot3_smul_left,
        dot3_smul_right, dot3_comm (v (i + 3)) (v i), hdot_anti]; rw [dot3_self, dot3_self]; ring)
    have hv3_eq : v (i + 3) = -(‖v (i + 3)‖ / ‖v i‖) • v i := by
      have hni : ‖v i‖ ≠ 0 := by linarith [(hnorm i).1]
      ext k; have hk := congrArg (fun x : V3 => x.ofLp k) hlin0; simp only [PiLp.add_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢; field_simp [hni]; linarith
    have hle' : 0 ≤ det3 (v (i + 1)) (v (i + 2)) (v (i + 3)) := by
      have hh := hdet_adj (i + 1) (i + 3)
      rwa [f6_11] at hh
    rw [hv3_eq, det3_smul_right, det3_cyclic, det3_cyclic] at hle'
    exact absurd (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by linarith [(hnorm (i +
      3)).1]) (by linarith [(hnorm i).1]))) hdet012_pos) (not_lt.mpr hle')

/-! ## 2. Exact Extraction Theorem `convexLocalFan_card6_to_Poly6` -/

/-- **MAIN 6-GON EXTRACTION THEOREM**:
Any 6-vertex `ConvexLocalFan V E FF` with `V ⊆ ballAnnulus`, perimeter edges in `[2, 2*h0]`,
and non-edges `≥ 2*h0` yields a cyclic `v : Fin 6 → V3` with `v ∈ Poly6 2.52` AND
`tauFun V E FF = tau6 v`! -/
theorem convexLocalFan_card6_to_Poly6
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 6)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w)
    (hedge_in : ∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) :
    ∃ v : Fin 6 → V3, v ∈ Poly6 2.52 ∧ tauFun V E FF = tau6 v := by
  obtain ⟨⟨hfan, x0, hx0D, hFFeq, hdih, hdeg⟩, hconv⟩ := hclf
  set H := hypermapOfFan 0 V E hfan; set f := H.faceMap
  have hD_coe : (H.darts : Set (V3 × V3)) = dart1OfFan V E := (finite_dart1_fan hfan).coe_toFinset
  have hD_card : H.darts.card = 12 := by rw [← Set.ncard_coe_finset H.darts, hD_coe,
    dart1_ncard_eq_two_mul_V6 hfan hdeg, hcard]
  have hFF_card : FF.ncard = 6 := by have h1 := hdih.1; omega
  have hord : HasOrders f 6 := hFF_card ▸ hdih.2.2.1
  have hFF_sub_D : FF ⊆ (H.darts : Set (V3 × V3)) := fun y hy => by
    rw [hFFeq] at hy; obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using hx0D
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hnot
      exact hnot (by rwa [f.injective (H.faceMap_permutes _ hnot)])
  have hd_in_dart1 : ∀ n : ℕ, (f ^ n) x0 ∈ dart1OfFan V E := fun n => by
    rw [← hD_coe]
    apply hFF_sub_D
    rw [hFFeq]
    exact ⟨n, rfl⟩
  have hf_fst : ∀ n : ℕ, ((f ^ (n + 1)) x0).1 = ((f ^ n) x0).2 := fun n => by
    have hf_eq : f ((f ^ n) x0) = fFanPair 0 V E ((f ^ n) x0) := by
      dsimp [f, H, hypermapOfFan]
      apply apply_extendPerm_of_mem
      rw [Set.Finite.coe_toFinset]
      exact hd_in_dart1 n
    rw [pow_succ', Equiv.Perm.mul_apply, hf_eq]
    rfl
  have hf_mod : ∀ n : ℕ, (f ^ n) x0 = (f ^ (n % 6)) x0 := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, Equiv.Perm.mul_apply, pow_mul, hord.2, one_pow,
      Equiv.Perm.one_apply]
  let d : Fin 6 → V3 × V3 := fun i => (f ^ i.val) x0; let v : Fin 6 → V3 := fun i => (d i).1
  have hd_eq : ∀ i : Fin 6, d i = (v i, v (i + 1)) := fun i => Prod.ext rfl (by
    change (d i).2 = ((f ^ (i + 1).val) x0).1; rw [show (i + 1).val = (i.val + 1) % 6 by fin_cases i
      <;> decide, ← hf_mod (i.val + 1), hf_fst])
  have hd_mem_d1 : ∀ i : Fin 6, (v i, v (i + 1)) ∈ dart1OfFan V E := fun i => hd_eq i ▸ hd_in_dart1
    i.val
  have he_mem : ∀ i : Fin 6, {v i, v (i + 1)} ∈ E := fun i => hd_mem_d1 i
  have hFF_range : FF = Set.range d := by
    ext y; rw [hFFeq]; exact ⟨fun ⟨n, hn⟩ => ⟨⟨n % 6, Nat.mod_lt n (by omega)⟩, hn ▸ (hf_mod
      n).symm⟩, fun ⟨i, hi⟩ => ⟨i.val, hi⟩⟩
  have hV_sub : V ⊆ Set.range v := fun u hu => by
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdeg u hu]; omega)
    have hcov := hdih.2.1 x0 hx0D; rw [← hFFeq] at hcov; have huwD : (u, w) ∈ (H.darts : Set (V3 ×
      V3)) := hD_coe ▸ hw
    rw [← hcov] at huwD; rcases huwD with hmem | ⟨y, hy, hyEq⟩
    · rw [hFF_range] at hmem; obtain ⟨i, hi⟩ := hmem; exact ⟨i, congrArg Prod.fst hi⟩
    · have hn : H.nodeMap y = nFanPair 0 V E y := by
        dsimp [H, hypermapOfFan]
        apply apply_extendPerm_of_mem
        rw [Set.Finite.coe_toFinset]
        exact hD_coe ▸ hFF_sub_D hy
      rw [hn] at hyEq
      rw [hFF_range] at hy
      obtain ⟨i, rfl⟩ := hy
      exact ⟨i, (Prod.mk.inj hyEq).1⟩
  have hrange_sub : Set.range v ⊆ V := by
    rintro _ ⟨i, rfl⟩
    exact (mem_dart1_endpoints6 hfan (hd_mem_d1 i)).1
  have hv_inj : Function.Injective v := fun i j hij => by
    have hset : (Finset.univ.image v : Set V3) = V := by
      rw [Set.Subset.antisymm hV_sub hrange_sub]
      ext x
      simp
    exact Finset.card_image_iff.mp (by rw [← Set.ncard_coe_finset, hset, hcard]; simp)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hee_eq : ∀ i : Fin 6, ee (v i) E = {v (i + 1), v (i + 5)} := fun i => by
    have hsub2 : ({v (i + 1), v (i + 5)} : Set V3) ⊆ ee (v i) E := fun z hz => by
      rcases hz with rfl | rfl
      · exact he_mem i
      · have h := he_mem (i + 5)
        rwa [f6_51, Set.pair_comm] at h
    have hfin : (ee (v i) E).Finite := hfan.2.2.1.1.subset fun w hw =>
      hfan.1 (Set.mem_sUnion.mpr ⟨{v i, w}, hw, by simp⟩)
    have hc1 := Set.ncard_pair (fun h => absurd (hv_inj h) (by fin_cases i <;> decide) : v (i + 1) ≠
      v (i + 5))
    have hc2 := hdeg (v i) (hrange_sub ⟨i, rfl⟩); exact (Set.eq_of_subset_of_ncard_le hsub2 (by
      omega) hfin).symm
  have hnonE : ∀ i k : Fin 6, (k = 2 ∨ k = 3 ∨ k = 4) → {v i, v (i + k)} ∉ E := fun i k hk h => by
    have hmem : v (i + k) ∈ ee (v i) E := h; rw [hee_eq i] at hmem
    rcases hmem with h1 | h5 <;> have heq := hv_inj ‹_› <;> rcases hk with rfl | rfl | rfl <;>
      (revert heq; fin_cases i <;> decide)
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hnorm : ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 := fun i => by
    have hb := hball (hrange_sub ⟨i, rfl⟩); simp only [ballAnnulus, Set.mem_sdiff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hb; exact ⟨hb.2, by
      linarith [hb.1]⟩
  have hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52 := fun i =>
    by
    have h := hedge_in (v i) (v (i + 1)) (he_mem i); exact ⟨h.1, by linarith [h.2]⟩
  have hdiag2 : ∀ i : Fin 6, 2.52 ≤ dist (v i) (v (i + 2)) := fun i => by
    linarith [hdiag_in (v i) (v (i + 2)) (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (hrange_sub ⟨i, rfl⟩) (hrange_sub ⟨i + 2, rfl⟩) (hnonE i 2 (Or.inl rfl))]
  have hdiag3 : ∀ i : Fin 6, 2.52 ≤ dist (v i) (v (i + 3)) := fun i => by
    linarith [hdiag_in (v i) (v (i + 3)) (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (hrange_sub ⟨i, rfl⟩) (hrange_sub ⟨i + 3, rfl⟩) (hnonE i 3 (Or.inr (Or.inl rfl)))]
  have hcr12 := fun i : Fin 6 => cross3_pos_step12_6 (by norm_num) hnorm hedge hdiag2 i
  have hv_ne0 : ∀ i : Fin 6, v i ≠ 0 := fun i => norm_pos_iff.mp (by linarith [(hnorm i).1])
  have hA : ∀ i : Fin 6, azimInFan (d i) E = azim 0 (v i) (v (i + 1)) (v (i + 5)) ∧
      wedgeInFanGe (d i) E = wedgeGe 0 (v i) (v (i + 1)) (v (i + 5)) := fun i => by
    have hsig := sigmaFan_of_two6 hfan (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (hee_eq i)
    rw [hd_eq i]
    have hgt : 1 < (ee (v i) E).ncard := by
      rw [hdeg (v i) (hrange_sub ⟨i, rfl⟩)]
      omega
    exact ⟨by unfold azimInFan; simp [hgt, hsig], by unfold wedgeInFanGe; simp [hgt, hsig]⟩
  have hconv_i : ∀ i : Fin 6, azim 0 (v i) (v (i + 1)) (v (i + 5)) ≤ Real.pi ∧
      ∀ j : Fin 6, azim 0 (v i) (v (i + 1)) (v j) ≤ azim 0 (v i) (v (i + 1)) (v (i + 5)) := fun i =>
        by
    have hc := hconv (d i) (by rw [hFF_range]; exact ⟨i, rfl⟩)
    rw [(hA i).1, (hA i).2] at hc
    exact ⟨hc.1, fun j => (hc.2 (hrange_sub ⟨j, rfl⟩)).2⟩
  have hdet_adj : ∀ i j : Fin 6, 0 ≤ det3 (v i) (v (i + 1)) (v j) := fun i j => by
    by_cases hcrj : 0 < ‖cross3 (v i) (v j)‖
    · exact (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) (hcr12 i).1 hcrj (le_trans ((hconv_i
      i).2 j) (hconv_i i).1)).1
    · have h0 : cross3 (v i) (v j) = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hcrj) (norm_nonneg
      _))
      rw [det3_swap, det3_cyclic, det3_cyclic]; unfold det3; rw [h0]; simp [dot3]
  have h252_sq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.52)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have haz12_lt : ∀ i : Fin 6, azim 0 (v i) (v (i + 1)) (v (i + 2)) < Real.pi := fun i => by
    obtain ⟨hc1, hc2, _⟩ := hcr12 i
    rw [(det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2 (le_trans ((hconv_i i).2 (i + 2))
      (hconv_i i).1)).2]
    exact dihTri_lt_pi_of_adj_diag (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
      (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge i).1 (le_trans (hedge i).2 h252_sq8)
      (by have := (hedge (i + 1)).2; rw [f6_11] at this; exact le_trans this h252_sq8) (hdiag2 i)
        hc1 hc2
  have hdet_skip2 := hexagon_skip_two_det_nonneg hnorm hedge hdiag2 hdiag3 hv_ne0 hconv_i
    haz12_lt hdet_adj
  have hdet : ∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c) := fun a b c hcyc => by
    rcases isCyclic6_adj_or_skip2 a b c hcyc with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact hdet_adj a c
    · rw [det3_cyclic]; exact hdet_adj b a
    · rw [det3_cyclic, det3_cyclic]; exact hdet_adj c b
    · exact hdet_skip2 a
  have hang_eq : ∀ i : Fin 6, poly6Angle v i = azim 0 (v i) (v (i + 1)) (v (i + 5)) := fun i => by
    obtain ⟨hc1, hc2, hc4, hc5⟩ := hcr12 i
    have h12_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2 (le_trans ((hconv_i i).2
      (i + 2)) (hconv_i i).1)).2
    have hle_24 := azim_le_of_det3_nonneg (hv_ne0 i) hc1 hc2 hc4 (haz12_lt i) (le_trans ((hconv_i
      i).2 (i + 4)) (hconv_i i).1) (hdet_skip2 i)
    have hadd1 := azim_add_of_le_p (hv_ne0 i) (not_collinear3_of_cross3_pos (hv_ne0 i) hc1)
      (not_collinear3_of_cross3_pos (hv_ne0 i) hc4) (not_collinear3_of_cross3_pos (hv_ne0 i) hc5)
      ((hconv_i i).2 (i + 4))
    have hadd2 := azim_add_of_le_p (hv_ne0 i) (not_collinear3_of_cross3_pos (hv_ne0 i) hc1)
      (not_collinear3_of_cross3_pos (hv_ne0 i) hc2) (not_collinear3_of_cross3_pos (hv_ne0 i) hc4)
      hle_24
    have h24_le : azim 0 (v i) (v (i + 2)) (v (i + 4)) ≤ Real.pi := by
      linarith only [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 2)), hadd2,
        (hconv_i i).2 (i + 4), (hconv_i i).1]
    have h45_le : azim 0 (v i) (v (i + 4)) (v (i + 5)) ≤ Real.pi := by
      linarith only [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 4)), hadd1, (hconv_i i).1]
    have h24_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc2 hc4 h24_le).2
    have h45_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc4 hc5 h45_le).2
    unfold poly6Angle; linarith
  refine ⟨v, ⟨hnorm, hedge, hdiag2, hdiag3, hdet, fun i => by rw [hang_eq i]; exact (hconv_i i).1⟩,
    ?_⟩
  unfold tauFun tau6 setSum; rw [hFF_card]
  have hfinFF : FF.Finite := hFF_range ▸ Set.finite_range d
  have htoFinset : hfinFF.toFinset = Finset.univ.image d := by
    ext y
    simp [hFF_range]
  have hsumTerm (i : Fin 6) : rhoFun ‖(d i).1‖ * azimInFan (d i) E =
      rhoV ‖v i‖ * poly6Angle v i := by
    change rhoFun ‖v i‖ * azimInFan (d i) E = _
    rw [(hA i).1, hang_eq i, rho_rho_fun, ← rhoV_eq_rho]
  simp only [hfinFF, ↓reduceDIte, htoFinset]
  rw [Finset.sum_image (fun _ _ _ _ h => hv_inj (congrArg Prod.fst h)),
    Finset.sum_congr rfl (fun i _ => hsumTerm i), sol0V_eq_sol0]
  norm_num
  ring

end Kepler.Text.Local.PentHexDirect
