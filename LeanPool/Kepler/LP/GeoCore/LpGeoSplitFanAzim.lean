/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoSplitFanExplicit, LpGeoAddDiagFaces, LpGeoSplitFanAzim
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoSplitFanFaceSplit

/-! ### Section: `LpGeoSplitFanExplicit` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `node_split_fan` (HOL add_triangle:811) -/

/-- HOL `node_split_fan` (`add_triangle-compiled.hl:811`): the node orbit of
the split fan is the old node orbit, with `σ_v w` (resp. `w`) added at the
first coordinate `w` (resp. `σ_v w`). -/
theorem node_split_fan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w)) :
    let w1 := sigmaFan 0 V E v w
    ∀ d ∈ dartOfFan V E,
      (d.1 = w → (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).node d
          = insert (w, w1) ((hypermapOfFanTl V E hfan).node d)) ∧
      (d.1 = w1 → (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).node d
          = insert (w1, w) ((hypermapOfFanTl V E hfan).node d)) ∧
      (d.1 ≠ w → d.1 ≠ w1 →
          (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).node d
            = (hypermapOfFanTl V E hfan).node d) := by
  intro w1 d hdD
  have hd1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdD; exact hdD
  have hvw_dart : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hd1' : d ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd1
  have hnodeE := nodeTl_eq_image hfan hd1
  have hnodeE1 := nodeTl_eq_image (hfan := hfan2) hd1'
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw_dart)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hvw_dart).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw_dart)).2.1
  have hw1V : w1 ∈ V := (FAN_in_setOfEdge 0 V E w1 v hfan hvuE).1
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V E v w hfan hvw_dart).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    rw [hnodeE1, hnodeE, hx, setOfEdge_splitFanEdge_w hw1_ne hw1V,
      Set.image_insert_eq]
  · intro hx
    rw [hnodeE1, hnodeE, hx, setOfEdge_splitFanEdge_w1 hw1_ne hwV,
      Set.image_insert_eq]
  · intro hx hx1
    rw [hnodeE1, hnodeE, setOfEdge_splitFanEdge_eq_of_ne hx hx1]


/-! ## §2 `face_split_fan_face_explicit` (HOL add_triangle:1111) -/

private theorem splitFanFace_spliced_part1 {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w)) :
    let w1 : V3 := sigmaFan 0 V E v w
    ∀ (_hwv_notin : {w, w1} ∉ E),
    ∀ (_hv_ne_w1 : v ≠ w1),
    ∀ (_hw1v_dartE : (w1, v) ∈ dart1OfFan V E),
    ∀ (_hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E),
    ∀ (_hfE_w1v : fFanPair 0 V E (w1, v) = (v, w)),
    ∀ (_hfE_w2 : fFanPair 0 V E (sigmaFan 0 V E w1 v, w1) = (w1, v)),
    ∀ (_hw1w_dartE1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w)),
    ∀ (_hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w)),
    ∀ (_hf : fFanPair 0 V (splitFanEdge V E v w) (v, w) = (w, sigmaFan 0 V E v w) ∧
          fFanPair 0 V (splitFanEdge V E v w) (w, sigmaFan 0 V E v w) =
              (sigmaFan 0 V E v w, v) ∧
            fFanPair 0 V (splitFanEdge V E v w) (sigmaFan 0 V E v w, w) =
                fFanPair 0 V E (v, w) ∧
              fFanPair 0 V (splitFanEdge V E v w)
                    (sigmaFan 0 V E (sigmaFan 0 V E v w) v, sigmaFan 0 V E v w) =
                  (sigmaFan 0 V E v w, w) ∧
                ∀ d ∈ dartOfFan V (splitFanEdge V E v w),
                  d ≠ (v, w) →
                    d ≠ (w, sigmaFan 0 V E v w) →
                      d ≠ (sigmaFan 0 V E v w, w) →
                        d ≠
                            (sigmaFan 0 V E (sigmaFan 0 V E v w) v,
                              sigmaFan 0 V E v w) →
                          fFanPair 0 V (splitFanEdge V E v w) d = fFanPair 0 V E d),
    ∀ (_hfw1v : (hypermapOfFanTl V E hfan).faceMap (w1, v) = (v, w)),
    ∀ (_hfw2 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E w1 v, w1) = (w1, v)),
    let k : ℕ := ((hypermapOfFanTl V E hfan).face (v, w)).ncard
    ∀ (_h3 : 3 < k),
    ∀ (_hk_eq : (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)).ncard = k),
    ∀ (_hp_f : PermutesOn (hypermapOfFanTl V E hfan).faceMap (hypermapOfFanTl V E hfan).darts),
    ∀ (_hfk : ((hypermapOfFanTl V E hfan).faceMap ^ k) (v, w) = (v, w)),
    ∀ (_hlast : ((hypermapOfFanTl V E hfan).faceMap ^ (k - 1)) (v, w) = (w1, v)),
    ∀ (_hprev : ((hypermapOfFanTl V E hfan).faceMap ^ (k - 2)) (v, w) =
          (sigmaFan 0 V E w1 v, w1)),
    ∀ (_hinj_idx : ∀ (i j : ℕ),
          i < k →
            j < k →
              ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w) =
                  ((hypermapOfFanTl V E hfan).faceMap ^ j) (v, w) →
                i = j),
    ∀ (_hg : ∀ i < k - 1,
          i = 0 ∧
              ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w) =
                (w1, w) ∨
            1 ≤ i ∧
              ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w) =
                ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w)),
    ∀ (_hgk : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ (k - 1)) (w1, w) =
          (w1, w)),
    ∀ (_hface2_w1w : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
          insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \ {(v, w), (w1, v)})),
    ∀ (_hw1w_notF : (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w)),
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
        insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \ {(v, w), (w1, v)}) ∧
      ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)).ncard = k - 1 ∧
        (w1, v) ∈ (hypermapOfFanTl V E hfan).face (v, w) ∧
          (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) := by
  intro w1 hwv_notin hv_ne_w1 hw1v_dartE hw2_dartE hfE_w1v hfE_w2 hw1w_dartE1 hw2_dartE1 hf hfw1v
    hfw2 k h3 hk_eq hp_f hfk hlast hprev hinj_idx hg hgk hface2_w1w hw1w_notF
  have hsub : ({(v, w), (w1, v)} : Set (V3 × V3)) ⊆
      (hypermapOfFanTl V E hfan).face (v, w) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [← hlast]
      exact pow_apply_mem_orbitMap _ _ _
  have hcard2 : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)).ncard
      = ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 1 := by
    rw [hface2_w1w]
    have hnot : (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) \
        ({(v, w), (w1, v)} : Set (V3 × V3)) := fun hx => hw1w_notF hx.1
    have hfin : ((hypermapOfFanTl V E hfan).face (v, w) \
        ({(v, w), (w1, v)} : Set (V3 × V3))).Finite :=
      (Kepler.Text.Hypermap.face_finite (hypermapOfFanTl V E hfan) (v, w)).subset
        (fun x hx => hx.1)
    rw [Set.ncard_insert_of_notMem hnot hfin, Set.ncard_sdiff hsub,
      Set.ncard_pair (by intro h; exact hv_ne_w1 (congrArg Prod.fst h))]
    change ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 2 + 1 = k - 1
    rw [show ((hypermapOfFanTl V E hfan).face (v, w)).ncard = k from rfl]
    omega
  exact ⟨hface2_w1w, hcard2, (by rw [← hlast]; exact pow_apply_mem_orbitMap _ _ _), hw1w_notF⟩

private theorem splitFanFace_spliced {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (hd0 : (v, w) ∈ dartOfFan V E) (hd1 : (v, w) ∈ dart1OfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w))
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    ({w, w1} : Set V3) ∉ E → v ≠ w1 →
    (w1, v) ∈ dart1OfFan V E →
    (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E →
    fFanPair 0 V E (w1, v) = (v, w) →
    fFanPair 0 V E (sigmaFan 0 V E w1 v, w1) = (w1, v) →
    (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) →
    (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w) →
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
        insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
          ({(v, w), (w1, v)} : Set (V3 × V3))) ∧
    ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)).ncard =
        ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 1 ∧
    (w1, v) ∈ (hypermapOfFanTl V E hfan).face (v, w) ∧
    (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) := by
  intro w1 hwv_notin hv_ne_w1 hw1v_dartE hw2_dartE hfE_w1v hfE_w2 hw1w_dartE1 hw2_dartE1
  have hf := f_split_fan_face hfan hfs hd0 h3
  dsimp only at hf
  -- (2) the spliced face `face H2 (w1,w)`
  have hfw1v : (hypermapOfFanTl V E hfan).faceMap (w1, v) = (v, w) := by
    rw [faceMapTl_apply hw1v_dartE]
    exact hfE_w1v
  have hfw2 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E w1 v, w1) = (w1, v) := by
    rw [faceMapTl_apply hw2_dartE]
    exact hfE_w2
  set k := ((hypermapOfFanTl V E hfan).face (v, w)).ncard with hkdef
  have hk3 : 3 < k := h3
  have hk_eq : (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)).ncard
      = k := rfl
  have hp_f := (hypermapOfFanTl V E hfan).faceMap_permutes
  have hfk : ((hypermapOfFanTl V E hfan).faceMap ^ k) (v, w) = (v, w) :=
    hp_f.pow_ncard_orbitMap_apply_self (v, w)
  have hlast : ((hypermapOfFanTl V E hfan).faceMap ^ (k - 1)) (v, w) = (w1, v) := by
    have hfk' : (hypermapOfFanTl V E hfan).faceMap
        (((hypermapOfFanTl V E hfan).faceMap ^ (k - 1)) (v, w)) = (v, w) := by
      have h := hfk
      rw [show k = (k - 1) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply] at h
      exact h
    have hsym : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) = (w1, v) :=
      (Equiv.symm_apply_eq _).mpr hfw1v.symm
    rw [← hsym]
    exact (hypermapOfFanTl V E hfan).faceMap.injective
      (by rw [hfk', Equiv.apply_symm_apply])
  have hprev : ((hypermapOfFanTl V E hfan).faceMap ^ (k - 2)) (v, w) =
      (sigmaFan 0 V E w1 v, w1) := by
    have hfk2 : (hypermapOfFanTl V E hfan).faceMap
        (((hypermapOfFanTl V E hfan).faceMap ^ (k - 2)) (v, w)) = (w1, v) := by
      have h := hlast
      rw [show k - 1 = (k - 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply] at h
      exact h
    exact (hypermapOfFanTl V E hfan).faceMap.injective
      (by rw [hfk2, hfw2])
  have hinj_idx : ∀ i j : ℕ, i < k → j < k →
      ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w) =
        ((hypermapOfFanTl V E hfan).faceMap ^ j) (v, w) → i = j := by
    intro i j hi hj heq
    have hpair := (injOrbit_iff_pairwise (hypermapOfFanTl V E hfan).faceMap (v, w)
      (k - 1)).mp (hp_f.injOrbit_of_lt_ncard (m := k - 1) (by rw [hk_eq]; omega))
    exact hpair i j (by omega) (by omega) heq
  -- the key orbit formula for `(w1,w)` under the split face map
  have hg : ∀ i : ℕ, i < k - 1 →
      (i = 0 ∧ ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w)
          = (w1, w)) ∨
      (1 ≤ i ∧ ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w)
          = ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Or.inl ⟨rfl, by simp only [pow_zero, Equiv.Perm.one_apply]⟩
    | succ n ih =>
      intro hn
      have hnlt : n < k - 1 := by omega
      rcases ih hnlt with ⟨hn0, -⟩ | ⟨hn1, hgn⟩
      · subst hn0
        refine Or.inr ⟨by norm_num, ?_⟩
        rw [pow_one, pow_one, faceMapTl_apply (hfan := hfan2) hw1w_dartE1, hf.2.2.1,
          faceMapTl_apply hd1]
      · refine Or.inr ⟨by omega, ?_⟩
        have hnk : n ≤ k - 3 := by omega
        have hmemE : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈ dart1OfFan V E := by
          have h1 := Kepler.Text.Hypermap.dart_invariant_power_face (hypermapOfFanTl V E hfan)
            (mem_dartsTl hd1) n
          have h1' : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈
              (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := h1
          rwa [dartsTl_coe] at h1'
        have hmemE1 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈
            dartOfFan V (splitFanEdge V E v w) := Or.inr (dart1_subset_splitFanEdge v w hmemE)
        have hne0 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (v, w) := by
          intro h
          have := hinj_idx n 0 (by omega) (by omega) h
          omega
        have hne_ww1 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (w, w1) := by
          intro h
          have hd : ({w, w1} : Set V3) ∈ E := by
            have hh := hmemE
            rw [h] at hh
            simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
          exact hwv_notin hd
        have hne_w1w : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (w1, w) := by
          intro h
          have hd : ({w1, w} : Set V3) ∈ E := by
            have hh := hmemE
            rw [h] at hh
            simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
          exact hwv_notin (by rwa [← Set.pair_comm w w1] at hd)
        have hne_w2 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠
            (sigmaFan 0 V E w1 v, w1) := by
          intro h
          have := hinj_idx n (k - 2) (by omega) (by omega) (h.trans hprev.symm)
          omega
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgn,
          faceMapTl_apply (hfan := hfan2) (dart1_subset_splitFanEdge v w hmemE),
          hf.2.2.2.2 _ hmemE1 hne0 hne_ww1 hne_w1w hne_w2, faceMapTl_apply hmemE]
  have hgk : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ (k - 1))
      (w1, w) = (w1, w) := by
    rcases hg (k - 2) (by omega) with ⟨h0, -⟩ | ⟨-, hgi⟩
    · omega
    · rw [show k - 1 = (k - 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply,
        hgi, hprev, faceMapTl_apply (hfan := hfan2) hw2_dartE1, hf.2.2.2.1]
  have hface2_w1w : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
      insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
        ({(v, w), (w1, v)} : Set (V3 × V3))) := by
    have horb2 := orbit_cyclic (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap
      (by omega : k - 1 ≠ 0) hgk
    rw [show (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
      orbitMap (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap (w1, w) from rfl, horb2]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w) ∈
        insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
          ({(v, w), (w1, v)} : Set (V3 × V3)))
      have hilt : i < k - 1 := Finset.mem_range.mp hi
      rcases hg i hilt with ⟨rfl, h0⟩ | ⟨hi1, hgi⟩
      · rw [h0]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · rw [hgi]
        refine Set.mem_insert_iff.mpr (Or.inr ⟨pow_apply_mem_orbitMap _ i _, ?_⟩)
        intro hx
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h
        · have := hinj_idx i 0 (by omega) (by omega) h
          omega
        · have := hinj_idx i (k - 1) (by omega) (by omega) (h.trans hlast.symm)
          omega
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 0) (w1, w) = (w1, w)
        rw [pow_zero, Equiv.Perm.one_apply]
      · obtain ⟨hmemF, hnotmem⟩ := hy
        obtain ⟨i, hi, hiy⟩ := hp_f.exists_lt_ncard_pow_apply hmemF
        rw [hk_eq] at hi
        have hi1 : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · exfalso
            apply hnotmem
            rw [hiy, h0, pow_zero, Equiv.Perm.one_apply]
            exact Set.mem_insert_iff.mpr (Or.inl rfl)
          · exact h0
        have hik1 : i < k - 1 := by
          rcases lt_or_ge i (k - 1) with h | h
          · exact h
          · exfalso
            have hik : i = k - 1 := by omega
            apply hnotmem
            rw [hiy, hik, hlast]
            exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
        refine ⟨i, Finset.mem_range.mpr hik1, ?_⟩
        change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w) = y
        rcases hg i hik1 with ⟨h0, -⟩ | ⟨-, hgi⟩
        · omega
        · rw [hgi, hiy]
  -- (3) cardinality of the spliced face
  have hw1w_notF : (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) := by
    intro hmem
    have hdart : (w1, w) ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.face_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hd1) hmem
      rwa [dartsTl_coe] at h
    have hE : ({w, w1} : Set V3) ∈ E := by
      have hh := hdart
      rw [Set.pair_comm w w1]
      exact hh
    exact hwv_notin hE
  exact splitFanFace_spliced_part1 hfan hfan2 hwv_notin hv_ne_w1 hw1v_dartE hw2_dartE
    hfE_w1v hfE_w2 hw1w_dartE1 hw2_dartE1 hf hfw1v hfw2 h3 hk_eq hp_f hfk hlast hprev hinj_idx hg
    hgk hface2_w1w hw1w_notF

/-- HOL `face_split_fan_face_explicit` (`add_triangle-compiled.hl:1111`):
the two faces created by the split, their cardinalities, and the
membership/inequality clauses. -/
theorem face_split_fan_face_explicit {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {v w : V3}
    (hd : (v, w) ∈ dartOfFan V E) (hfan2 : FAN 0 V (splitFanEdge V E v w))
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w) =
        ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3)) ∧
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
        insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
          ({(v, w), (w1, v)} : Set (V3 × V3))) ∧
    ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w)).ncard = 3 ∧
    ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)).ncard =
        ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 1 ∧
    (v, w) ∈ (hypermapOfFanTl V E hfan).face (v, w) ∧
    (w1, v) ∈ (hypermapOfFanTl V E hfan).face (v, w) ∧
    (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) ∧
    w1 ≠ w ∧ v ≠ w ∧ v ≠ w1 := by
  intro w1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hd1).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1
  have hv_ne_w1 : v ≠ w1 := by
    intro h
    have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
    have hθ : 0 < azim 0 v w w1 := (h80 v w hd1).1
    rw [← h] at hθ
    have hz : azim 0 v w v = 0 := by
      unfold azim
      rw [ite_eq_left]
      right
      exact collinear3_pair_right (v0 := (0 : V3)) (v1 := v) (x := v) rfl
    rw [hz] at hθ
    linarith
  have hwv_notin : ({w, w1} : Set V3) ∉ E := by
    intro hmem
    exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
      rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
  have hw1v_dartE : (w1, v) ∈ dart1OfFan V E := hvuE
  have hw1v_dartE1 : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hw1V : w1 ∈ V := (FAN_in_setOfEdge 0 V E w1 v hfan hvuE).1
  have hf := f_split_fan_face hfan hfs hd0 h3
  dsimp only at hf
  -- `f` of the old fan at the two darts adjacent to the split
  have hinv_vw1 : inverseSigmaFan 0 V E v w1 = w := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan
      (by rw [Set.pair_comm v w1]; exact hvuE)]
    exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
  have hfE_w1v : fFanPair 0 V E (w1, v) = (v, w) := by
    unfold fFanPair
    rw [hinv_vw1]
  have hw1w2E : ({w1, sigmaFan 0 V E w1 v} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
      (sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
  have hinv_w1w2 : inverseSigmaFan 0 V E w1 (sigmaFan 0 V E w1 v) = v := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := w1) (w := sigmaFan 0 V E w1 v) hfan hw1w2E]
    exact (INVERSE1_SIGMA_FAN (v := w1) hfan).2.2 v hvuE
  have hfE_w2 : fFanPair 0 V E (sigmaFan 0 V E w1 v, w1) = (w1, v) := by
    unfold fFanPair
    rw [hinv_w1w2]
  have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
    change ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
    rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
    exact hw1w2E
  have hvw_dartE1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd1
  have hww1_dartE1 : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    change ({w, sigmaFan 0 V E v w} : Set V3) ∈ splitFanEdge V E v w
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hw1w_dartE1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    change ({w1, w} : Set V3) ∈ splitFanEdge V E v w
    rw [Set.pair_comm w1 w]
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hw2_dartE
  -- (1) the triangular face `face H2 (v,w)`
  have hfm2_w1v : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap (w1, v) =
      (v, w) := by
    have hgen := hf.2.2.2.2 (w1, v) (Or.inr hw1v_dartE1)
      (by intro h; exact hvw_ne (congrArg Prod.snd h))
      (by intro h; exact hw1_ne (congrArg Prod.fst h))
      (by intro h; exact hvw_ne (congrArg Prod.snd h))
      (by intro h; exact hv_ne_w1 (congrArg Prod.snd h))
    rw [faceMapTl_apply (hfan := hfan2) hw1v_dartE1, hgen, hfE_w1v]
  have hcyc3 : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 3) (v, w)
      = (v, w) := by
    rw [Equiv.Perm.coe_pow]
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      show (1 : ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_zero, id_eq]
    rw [faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1,
      faceMapTl_apply (hfan := hfan2) hww1_dartE1, hf.2.1, hfm2_w1v]
  have hface2_vw : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w) =
      ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3)) := by
    have horb := orbit_cyclic (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap
      (by norm_num : (3 : ℕ) ≠ 0) hcyc3
    rw [show (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w) =
      orbitMap (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap (v, w) from rfl, horb]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (v, w) ∈
        ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3))
      have hi3 : i < 3 := Finset.mem_range.mp hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [pow_zero, Equiv.Perm.one_apply]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · rw [pow_one, faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1]
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl rfl)))
      · rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply,
          faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1,
          faceMapTl_apply (hfan := hfan2) hww1_dartE1, hf.2.1]
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
          (Or.inr (Set.mem_singleton_iff.mpr rfl))))
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨0, Finset.mem_range.mpr (by norm_num),
          by change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 0) (v, w) = (v, w)
             rw [pow_zero, Equiv.Perm.one_apply]⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨1, Finset.mem_range.mpr (by norm_num),
          by change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 1) (v, w) = (w, w1)
             rw [pow_one, faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1]⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨2, Finset.mem_range.mpr (by norm_num),
        by change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 2) (v, w) = (w1, v)
           rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply,
             faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1,
             faceMapTl_apply (hfan := hfan2) hww1_dartE1, hf.2.1]⟩
  have hcard1 : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w)).ncard = 3 := by
    have hnot : (v, w) ∉ ({(w, w1), (w1, v)} : Set (V3 × V3)) := by
      intro hx
      rcases Set.mem_insert_iff.mp hx with h | h
      · exact hvw_ne (congrArg Prod.fst h)
      · rw [Set.mem_singleton_iff] at h
        exact hvw_ne (congrArg Prod.snd h).symm
    have hneq : (w, w1) ≠ (w1, v) := by
      intro h
      exact hw1_ne (congrArg Prod.fst h).symm
    have hfin : ({(w, w1), (w1, v)} : Set (V3 × V3)).Finite :=
      (Set.finite_singleton (w1, v)).insert (w, w1)
    rw [hface2_vw, show ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3)) =
      insert (v, w) ({(w, w1), (w1, v)} : Set (V3 × V3)) from rfl,
      Set.ncard_insert_of_notMem hnot hfin, Set.ncard_pair hneq]
  obtain ⟨hface2_w1w, hcard2, hw1v_mem, hw1w_notF⟩ :=
    splitFanFace_spliced hfan hfs hd0 hd1 hfan2 h3 hwv_notin hv_ne_w1 hw1v_dartE hw2_dartE
      hfE_w1v hfE_w2 hw1w_dartE1 hw2_dartE1
  exact ⟨hface2_vw, hface2_w1w, hcard1, hcard2,
    Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w),
    hw1v_mem, hw1w_notF, hw1_ne, hvw_ne, hv_ne_w1⟩


end Kepler.Text.LP.GeoCore.SplitFan
end

/-! ### Section: `LpGeoAddDiagFaces` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-- HOL `faces_add_diag` (`lp_ineqs_proofs-compiled.hl:825`). -/
theorem faces_addDiag {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (addDiag V E (v, w))) :
    let w1 := sigmaFan 0 V E v w
    (hypermapOfFanTl V (addDiag V E (v, w)) hfan2).faceSet =
      insert ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (v, w))
        (insert ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (w1, w))
          ((hypermapOfFanTl V E hfan).faceSet \
            {(hypermapOfFanTl V E hfan).face (v, w)})) := by
  intro w1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]; rfl
  simp only [hadd] at hfan2 ⊢
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  -- `dart1` of the split fan: the old darts plus the two inserted ones
  have hDART2 := hsplit.2.1
  rw [splitFanFace_snd] at hDART2
  have hDART1 : dart1OfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
    rw [← p22b_fs_dartOfFan_eq hfan2 hFS2]
    exact hDART2
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · -- ---- card > 3: the explicit face split ----
    set H := hypermapOfFanTl V E hfan with hH
    set H2 := hypermapOfFanTl V (splitFanEdge V E v w) hfan2 with hH2
    have hface := face_split_fan_face_explicit hfan hfs hd0 hfan2 h3
    dsimp only at hface
    obtain ⟨hF2a_eq, hF2b_eq, -, -, hd0_in, hlast_in, hw1w_notF, -, -, -⟩ := hface
    -- memberships of the two new faces
    have hvw1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
      dart1_subset_splitFanEdge v w hd1
    have hw1w1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
      rw [hDART1]; exact Or.inr (by simp)
    have hww11 : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
      rw [hDART1]; exact Or.inr (by simp)
    have hF2a_mem : H2.face (v, w) ∈ H2.faceSet :=
      ⟨(v, w), mem_dartsTl hvw1, rfl⟩
    have hF2b_mem : H2.face (w1, w) ∈ H2.faceSet :=
      ⟨(w1, w), mem_dartsTl hw1w1, rfl⟩
    have hF_mem : H.face (v, w) ∈ H.faceSet :=
      ⟨(v, w), mem_dartsTl hd1, rfl⟩
    -- faces of old darts off the split face are unchanged
    have hoff : ∀ y ∈ dart1OfFan V E, y ∉ H.face (v, w) → H2.face y = H.face y :=
      fun y hy hyF => face_split_fan_face hfan hfs hd0 hfan2 (Or.inr hy) hyF
    ext f
    constructor
    · -- ---- forward: classify the `H2`-face of every `H2`-dart ----
      rintro ⟨y, hy, rfl⟩
      have hy1 : y ∈ dart1OfFan V (splitFanEdge V E v w) := dartsTl_mem hy
      rw [hDART1] at hy1
      rcases hy1 with hyE | hyNew
      · -- an old dart
        by_cases hyF : y ∈ H.face (v, w)
        · -- on the old split face
          by_cases hyd0 : y = (v, w)
          · rw [hyd0]; exact Or.inl rfl
          by_cases hylast : y = (w1, v)
          · -- `(w1,v)` lies on the new triangle `F2a`
            have hyF2a : y ∈ H2.face (v, w) := by
              rw [hF2a_eq, hylast]
              exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr rfl)))
            exact Or.inl (Hypermap.face_eq_of_mem H2 hyF2a).symm
          · -- the rest of `F` lies on `F2b`
            have hyF2b : y ∈ H2.face (w1, w) := by
              rw [hF2b_eq]
              refine Set.mem_insert_iff.mpr (Or.inr ⟨hyF, ?_⟩)
              intro h
              rcases h with h | h
              · exact hyd0 h
              · exact hylast h
            exact Or.inr (Or.inl (Hypermap.face_eq_of_mem H2 hyF2b).symm)
        · -- off the split face: same old face, and it is not `F`
          have hEq := hoff y hyE hyF
          refine Or.inr (Or.inr ⟨⟨y, mem_dartsTl hyE, hEq.symm⟩, ?_⟩)
          intro hcon
          rw [Set.mem_singleton_iff] at hcon
          exact hyF ((hEq.symm.trans hcon) ▸ Hypermap.mem_face_self H y)
      · -- one of the two inserted darts
        rcases hyNew with hw1w | hww1
        · rw [hw1w]; exact Or.inr (Or.inl rfl)
        · rw [hww1]
          have hyF2a : (w, w1) ∈ H2.face (v, w) := by
            rw [hF2a_eq]
            exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl rfl)))
          exact Or.inl (Hypermap.face_eq_of_mem H2 hyF2a).symm
    · -- ---- backward ----
      rintro (hf2a | hf2b | ⟨hf, hfne⟩)
      · rw [hf2a]; exact hF2a_mem
      · rw [hf2b]; exact hF2b_mem
      · obtain ⟨y, hy, hfy⟩ := hf
        have hyE : y ∈ dart1OfFan V E := dartsTl_mem hy
        have hyF : y ∉ H.face (v, w) := by
          intro hcon
          refine hfne ?_
          rw [Set.mem_singleton_iff]
          exact hfy.symm.trans (Hypermap.face_eq_of_mem H hcon).symm
        have hEq := hoff y hyE hyF
        exact ⟨y, mem_dartsTl (dart1_subset_splitFanEdge v w hyE), hEq.trans hfy⟩
  · -- ---- card = 3: the split is the identity ----
    have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit_eq := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have h := congrArg Prod.snd hsplit_eq
      simpa only [splitFanFace_snd] using h
    revert hfan2
    simp only [hE]
    intro hfan2
    obtain ⟨-, -, -, -, -, -, hww1_dart, -⟩ := wk_fan3 hfan hd1 h3eq
    have hw1w_dart : (w1, w) ∈ dart1OfFan V E := by
      change ({w1, w} : Set V3) ∈ E
      rw [Set.pair_comm w1 w]
      exact hww1_dart
    have hF_mem : (hypermapOfFanTl V E hfan2).face (v, w)
        ∈ (hypermapOfFanTl V E hfan2).faceSet :=
      ⟨(v, w), mem_dartsTl hd1, rfl⟩
    have hG_mem : (hypermapOfFanTl V E hfan2).face (w1, w)
        ∈ (hypermapOfFanTl V E hfan2).faceSet :=
      ⟨(w1, w), mem_dartsTl hw1w_dart, rfl⟩
    ext f
    constructor
    · intro hf
      by_cases hfF : f = (hypermapOfFanTl V E hfan2).face (v, w)
      · exact Or.inl hfF
      · exact Or.inr (Or.inr ⟨hf, hfF⟩)
    · rintro (h1 | h2 | ⟨hf, -⟩)
      · rw [h1]; exact hF_mem
      · rw [h2]; exact hG_mem
      · exact hf


end Kepler.Text.LP.GeoCore.SplitFan
end

/-! ### Section: `LpGeoSplitFanAzim` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Set-sum plumbing -/

/-- Congruence for `setSum` on a set. -/
theorem setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  by_cases hs : s.Finite
  · unfold setSum
    rw [dite_eq_left hs, dite_eq_left hs]
    exact Finset.sum_congr rfl (fun x hx =>
      h x ((Set.Finite.mem_toFinset hs).mp hx))
  · unfold setSum
    rw [dite_eq_right hs, dite_eq_right hs]

/-- Singleton `setSum`. -/
theorem setSum_singleton {α : Type*} (f : α → ℝ) (a : α) :
    setSum ({a} : Set α) f = f a := by
  have h0 : setSum (∅ : Set α) f = 0 := by
    unfold setSum
    rw [dite_eq_left Set.finite_empty]
    simp
  have h := setSum_insert (s := (∅ : Set α)) (a := a) (by simp) Set.finite_empty f
  simpa [h0] using h

/-- Re-inserting a member after deleting it recovers the set. -/
theorem insert_sdiff_singleton_of_mem {α : Type*} {s : Set α} {a : α} (ha : a ∈ s) :
    insert a (s \ {a}) = s := by
  ext x
  constructor
  · rintro (rfl | ⟨hx, -⟩)
    · exact ha
    · exact hx
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨hx, by simpa using hxa⟩

/-! ## §1 `SUM_AZIM_DART` (HOL hypermap_and_fan.hl:2028) -/

/-- HOL `SUM_AZIM_DART` (`hypermap_and_fan.hl:2028`): the `azim_dart` sum over
a node orbit of a fully-surrounded fan equals `2 * pi`. Transferred from
`SUM_AZIM_DART_NODE_TL` (which needs `d ∈ dart1OfFan` and `surroundedNode`). -/
theorem SUM_AZIM_DART {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {d : V3 × V3} (hd : d ∈ dartOfFan V E) :
    setSum ((hypermapOfFanTl V E hfan).node d) (fun y => azimDart V E y)
      = 2 * Real.pi := by
  have hd1 : d ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  exact SUM_AZIM_DART_NODE_TL hfan hd1 (fun d' hd' _ => hfs d' hd')

/-- HOL `FACE_LAST_POINT` (`hypermap_and_fan.hl:1302`): for a fan dart
`(v,w)`, the last point `(σ_v w, v)` lies on the face of `(v,w)`. -/
theorem face_last_point {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    (sigmaFan 0 V E v w, v) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
  have hvu : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd)
    have h1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr h
    rwa [Set.pair_comm v (sigmaFan 0 V E v w)] at h1
  have hvu_dart : (sigmaFan 0 V E v w, v) ∈ dart1OfFan V E := hvu
  have hvw1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E := by
    rw [Set.pair_comm v (sigmaFan 0 V E v w)]
    exact hvu
  have hinv : inverseSigmaFan 0 V E v (sigmaFan 0 V E v w) = w := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := sigmaFan 0 V E v w) hfan hvw1]
    exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd
  have hfm : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
    rw [faceMapTl_apply hvu_dart]
    unfold fFanPair
    rw [hinv]
  have hsym : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) =
      (sigmaFan 0 V E v w, v) :=
    (Equiv.symm_apply_eq _).mpr hfm.symm
  have hmem := Kepler.Text.Hypermap.faceMap_symm_mem_face (hypermapOfFanTl V E hfan)
    (Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w))
  rwa [hsym] at hmem

/-! ## §2 `azim_split_fan_face_eq` (HOL add_triangle:1090) -/

/-- HOL `azim_split_fan_face_eq` (`add_triangle-compiled.hl:1090`): the only
darts whose `azim_dart` changes under the split are `f_fan_pair (v,w)` and
`(σ_v w, v)`. -/
theorem azim_split_fan_face_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hne1 : d ≠ (sigmaFan 0 V E v w, v))
    (hne2 : d ≠ fFanPair 0 V E (v, w)) :
    azimDart V (splitFanEdge V E v w) d = azimDart V E d := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hdE
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
      intro hmem
      exact fs_diag_not_in_dart hfan hfs hd h3 (by
        rwa [p22b_fs_dartOfFan_eq hfan hfs])
    have hdE1' : d ∈ dartOfFan V (splitFanEdge V E v w) :=
      Or.inr (dart1_subset_splitFanEdge v w hdE1)
    have hσ : sigmaFan 0 V (splitFanEdge V E v w) d.1 d.2
        = sigmaFan 0 V E d.1 d.2 := by
      have hn := n_split_fan_face hfan hfs hd h3
      dsimp only at hn
      have hneq_a : d ≠ (sigmaFan 0 V E v w, w) := by
        intro h
        have hh := hdE1
        rw [h] at hh
        have hh' : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := by
          simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
        exact hwv_notin (by rwa [Set.pair_comm (sigmaFan 0 V E v w) w] at hh')
      have hneq_d : d ≠ (w, sigmaFan 0 V E v w) := by
        intro h
        apply hwv_notin
        have hh := hdE1
        rw [h] at hh
        simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
      exact congrArg Prod.snd (hn.2.2.2.2 d hdE1' hneq_a hne1 hne2 hneq_d)
    have hne : d.1 ≠ d.2 := edge_ne_of_fan hfan hdE1
    have hposE : 1 < (setOfEdge d.1 V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs d.1
        (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hdE1).1
    have hsub : setOfEdge d.1 V E ⊆ setOfEdge d.1 V (splitFanEdge V E v w) := by
      intro z hz
      exact ⟨Set.mem_insert_of_mem _ hz.1, hz.2⟩
    have hfin1 : (setOfEdge d.1 V (splitFanEdge V E v w)).Finite :=
      remark_finite_fan1 d.1 V (splitFanEdge V E v w) hfan.2.2.1.1
    have hposE1 : 1 < (setOfEdge d.1 V (splitFanEdge V E v w)).ncard :=
      lt_of_lt_of_le hposE (Set.ncard_le_ncard hsub hfin1)
    have hfanEq : ∀ (E' : Set (Set V3)) (h : (setOfEdge d.1 V E').ncard > 1),
        Kepler.Text.Fan.azimFan 0 V E' d.1 d.2 = azim 0 d.1 d.2 (sigmaFan 0 V E' d.1 d.2) := by
      intro E' h
      change (if (setOfEdge d.1 V E').ncard > 1 then
          azim 0 d.1 d.2 (sigmaFan 0 V E' d.1 d.2) else 2 * Real.pi) =
        azim 0 d.1 d.2 (sigmaFan 0 V E' d.1 d.2)
      rw [ite_eq_left h]
    simp only [azimDart, ite_eq_right hne]
    rw [hfanEq (splitFanEdge V E v w) hposE1, hfanEq E hposE, hσ]
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd with h | h
      · exact h
      · omega
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd (splitFanFace_eq_of_three hfan hd1 h3eq)
      simpa [splitFanFace_snd] using this
    rw [hE]


/-! ## §3 `azim_split_fan_face_not_in_face` (HOL add_triangle:1160) -/

/-- HOL `azim_split_fan_face_not_in_face` (`add_triangle-compiled.hl:1160`). -/
theorem azim_split_fan_face_not_in_face {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {v w : V3}
    (hd : (v, w) ∈ dartOfFan V E) {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    azimDart V (splitFanEdge V E v w) d = azimDart V E d := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  refine azim_split_fan_face_eq hfan hfs hd hdE ?_ ?_
  · intro h
    apply hface
    rw [h]
    exact face_last_point hfan hd1
  · intro h
    apply hface
    rw [h, ← faceMapTl_apply hd1]
    exact apply_mem_orbitMap _ _


/-! ## §4 `azim_split_fan_face_add` (HOL add_triangle:1173, compiled :1307) -/

/-- HOL `azim_split_fan_face_add` (`add_triangle-compiled.hl:1307`): the
`azim_dart` split identities for the two darts whose stars change. -/
theorem azim_split_fan_face_add {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    azimDart V E d2 =
        azimDart V (splitFanEdge V E v w) (w, w1) + azimDart V (splitFanEdge V E v w) d2 ∧
    azimDart V E (w1, v) =
        azimDart V (splitFanEdge V E v w) (w1, w) +
          azimDart V (splitFanEdge V E v w) (w1, v) := by
  intro w1 d2
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hd1).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1
  have hwv_notin : ({w, w1} : Set V3) ∉ E := by
    intro hmem
    exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
      rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
  have hd2E : d2 ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
  have hd2E1 : d2 ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd2E
  have hw1vE : (w1, v) ∈ dart1OfFan V E := hvuE
  have hw1vE1 : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hd2D : d2 ∈ dartOfFan V E := Or.inr hd2E
  have hw1vD : (w1, v) ∈ dartOfFan V E := Or.inr hw1vE
  -- (1) first additivity, at `d2 = f_fan_pair (v,w)`
  have hn2 := node_split_fan hfan hfs hd0 hFAN2 d2 hd2D
  have hn2' : (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node d2 =
      insert (w, w1) ((hypermapOfFanTl V E hfan).node d2) := hn2.1 rfl
  have hd2_node : d2 ∈ (hypermapOfFanTl V E hfan).node d2 :=
    Kepler.Text.Hypermap.mem_node_self _ _
  have hww1_notnode : (w, w1) ∉ (hypermapOfFanTl V E hfan).node d2 := by
    intro hmem
    have hdart : (w, w1) ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hd2E) hmem
      rwa [dartsTl_coe] at h
    exact hwv_notin (by simpa only [dart1OfFan, Set.mem_ofPred_eq] using hdart)
  have hfinN : ((hypermapOfFanTl V E hfan).node d2).Finite :=
    Kepler.Text.Hypermap.node_finite (hypermapOfFanTl V E hfan) d2
  have hsumE : setSum ((hypermapOfFanTl V E hfan).node d2)
      (fun y => azimDart V E y) = 2 * Real.pi :=
    SUM_AZIM_DART hfan hfs hd2D
  have hsumE1 : setSum ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node d2)
      (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi :=
    SUM_AZIM_DART hFAN2 hFS2 (Or.inr hd2E1)
  have hsumE1' : azimDart V (splitFanEdge V E v w) (w, w1) +
      setSum ((hypermapOfFanTl V E hfan).node d2)
        (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi := by
    rw [hn2', setSum_insert hww1_notnode hfinN] at hsumE1
    exact hsumE1
  set M := (hypermapOfFanTl V E hfan).node d2 \ {d2} with hMdef
  have hN_decomp : (hypermapOfFanTl V E hfan).node d2 = insert d2 M := by
    rw [hMdef]
    exact (insert_sdiff_singleton_of_mem hd2_node).symm
  have hd2_notM : d2 ∉ M := by
    intro h
    exact h.2 (Set.mem_singleton_iff.mpr rfl)
  have hMfin : M.Finite := hfinN.subset (fun x hx => hx.1)
  have hsumE_decomp : setSum ((hypermapOfFanTl V E hfan).node d2)
      (fun y => azimDart V E y) =
      azimDart V E d2 + setSum M (fun y => azimDart V E y) := by
    rw [hN_decomp]
    exact setSum_insert hd2_notM hMfin _
  have hsumE1_decomp : setSum ((hypermapOfFanTl V E hfan).node d2)
      (fun y => azimDart V (splitFanEdge V E v w) y) =
      azimDart V (splitFanEdge V E v w) d2 +
        setSum M (fun y => azimDart V (splitFanEdge V E v w) y) := by
    rw [hN_decomp]
    exact setSum_insert hd2_notM hMfin _
  have hmid : setSum M (fun y => azimDart V (splitFanEdge V E v w) y)
      = setSum M (fun y => azimDart V E y) := by
    apply setSum_congr
    intro x hx
    have hxN : x ∈ (hypermapOfFanTl V E hfan).node d2 := hx.1
    have hxd2 : x ≠ d2 := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr h)
    have hx_dart : x ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hd2E) hxN
      rwa [dartsTl_coe] at h
    have hxw : x.1 = w := by
      have hh := hxN
      rw [nodeTl_eq_image hfan hd2E] at hh
      obtain ⟨z, -, hz⟩ := hh
      have h1 : x.1 = d2.1 := by rw [← hz]
      exact h1
    have hx_ne_last : x ≠ (w1, v) := by
      intro h
      have hfirst : x.1 = w1 := congrArg Prod.fst h
      exact (Ne.symm hw1_ne) (hxw.symm.trans hfirst)
    exact azim_split_fan_face_eq hfan hfs hd0 (Or.inr hx_dart) hx_ne_last hxd2
  have hmain1 : azimDart V E d2 =
      azimDart V (splitFanEdge V E v w) (w, w1) +
        azimDart V (splitFanEdge V E v w) d2 := by
    have h1 := hsumE1'
    rw [hsumE1_decomp] at h1
    rw [hmid] at h1
    have h2 := hsumE
    rw [hsumE_decomp] at h2
    linarith
  -- (2) second additivity, at `(w1,v)`
  have hnv := node_split_fan hfan hfs hd0 hFAN2 (w1, v) hw1vD
  have hnv' : (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node (w1, v) =
      insert (w1, w) ((hypermapOfFanTl V E hfan).node (w1, v)) := hnv.2.1 rfl
  have hw1v_node : (w1, v) ∈ (hypermapOfFanTl V E hfan).node (w1, v) :=
    Kepler.Text.Hypermap.mem_node_self _ _
  have hw1w_notnode : (w1, w) ∉ (hypermapOfFanTl V E hfan).node (w1, v) := by
    intro hmem
    have hdart : (w1, w) ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hw1vE) hmem
      rwa [dartsTl_coe] at h
    have hh' : ({w1, w} : Set V3) ∈ E := by
      simpa only [dart1OfFan, Set.mem_ofPred_eq] using hdart
    exact hwv_notin (by rwa [Set.pair_comm w1 w] at hh')
  have hfinNv : ((hypermapOfFanTl V E hfan).node (w1, v)).Finite :=
    Kepler.Text.Hypermap.node_finite (hypermapOfFanTl V E hfan) (w1, v)
  have hsumEv : setSum ((hypermapOfFanTl V E hfan).node (w1, v))
      (fun y => azimDart V E y) = 2 * Real.pi :=
    SUM_AZIM_DART hfan hfs hw1vD
  have hsumE1v : setSum ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node (w1, v))
      (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi :=
    SUM_AZIM_DART hFAN2 hFS2 (Or.inr hw1vE1)
  have hsumE1v' : azimDart V (splitFanEdge V E v w) (w1, w) +
      setSum ((hypermapOfFanTl V E hfan).node (w1, v))
        (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi := by
    rw [hnv', setSum_insert hw1w_notnode hfinNv] at hsumE1v
    exact hsumE1v
  set Mv := (hypermapOfFanTl V E hfan).node (w1, v) \ {(w1, v)} with hMvdef
  have hNv_decomp : (hypermapOfFanTl V E hfan).node (w1, v) = insert (w1, v) Mv := by
    rw [hMvdef]
    exact (insert_sdiff_singleton_of_mem hw1v_node).symm
  have hw1v_notMv : (w1, v) ∉ Mv := by
    intro h
    exact h.2 (Set.mem_singleton_iff.mpr rfl)
  have hMvfin : Mv.Finite := hfinNv.subset (fun x hx => hx.1)
  have hsumEv_decomp : setSum ((hypermapOfFanTl V E hfan).node (w1, v))
      (fun y => azimDart V E y) =
      azimDart V E (w1, v) + setSum Mv (fun y => azimDart V E y) := by
    rw [hNv_decomp]
    exact setSum_insert hw1v_notMv hMvfin _
  have hsumE1v_decomp : setSum ((hypermapOfFanTl V E hfan).node (w1, v))
      (fun y => azimDart V (splitFanEdge V E v w) y) =
      azimDart V (splitFanEdge V E v w) (w1, v) +
        setSum Mv (fun y => azimDart V (splitFanEdge V E v w) y) := by
    rw [hNv_decomp]
    exact setSum_insert hw1v_notMv hMvfin _
  have hmidv : setSum Mv (fun y => azimDart V (splitFanEdge V E v w) y)
      = setSum Mv (fun y => azimDart V E y) := by
    apply setSum_congr
    intro x hx
    have hxN : x ∈ (hypermapOfFanTl V E hfan).node (w1, v) := hx.1
    have hxd : x ≠ (w1, v) := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr h)
    have hx_dart : x ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hw1vE) hxN
      rwa [dartsTl_coe] at h
    have hxw1 : x.1 = w1 := by
      have hh := hxN
      rw [nodeTl_eq_image hfan hw1vE] at hh
      obtain ⟨z, -, hz⟩ := hh
      have h1 : x.1 = (w1, v).1 := by rw [← hz]
      exact h1
    have hx_ne_d2 : x ≠ d2 := by
      intro h
      have hfirst : x.1 = w := by rw [h]; rfl
      exact hw1_ne (hxw1.symm.trans hfirst)
    exact azim_split_fan_face_eq hfan hfs hd0 (Or.inr hx_dart) hxd hx_ne_d2
  have hmain2 : azimDart V E (w1, v) =
      azimDart V (splitFanEdge V E v w) (w1, w) +
        azimDart V (splitFanEdge V E v w) (w1, v) := by
    have h1 := hsumE1v'
    rw [hsumE1v_decomp] at h1
    rw [hmidv] at h1
    have h2 := hsumEv
    rw [hsumEv_decomp] at h2
    linarith
  exact ⟨hmain1, hmain2⟩


end Kepler.Text.LP.GeoCore.SplitFan
end
