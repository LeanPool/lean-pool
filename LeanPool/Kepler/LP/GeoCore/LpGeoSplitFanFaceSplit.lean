/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoSplitFan, LpGeoSplitFanNSplit, LpGeoSplitFanFSplit,
-- LpGeoSplitFanFaceSplit
module

public import LeanPool.Kepler.Text.Fan.AzimBridge
public import LeanPool.Kepler.Text.Fan.GaussBonnet.SplitFanDiag
public import LeanPool.Kepler.Text.Local.FullySurroundedSlice
public import LeanPool.Kepler.Text.Local.TameLp.ListHypermap

/-! ### Section: `LpGeoSplitFan` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 Definitions (A/B, HOL `split_fan_face` / `add_diag`) -/

/-- The edge set of the split fan: `{w, σ_v w} INSERT E`. -/
noncomputable def splitFanEdge (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    Set (Set V3) :=
  insert {w, sigmaFan 0 V E v w} E

/-- HOL `split_fan_face` (`add_triangle-compiled.hl:18`):
`split_fan_face (V,E) (v,w) = (V, {w, σ_v w} INSERT E)`. -/
noncomputable def splitFanFace (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    Set V3 × Set (Set V3) :=
  (V, splitFanEdge V E v w)

@[simp] theorem splitFanFace_snd (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    (splitFanFace V E v w).2 = splitFanEdge V E v w := rfl

/-- HOL `add_diag` (`lp_ineqs_proofs-compiled.hl:24`), set-comprehension form:
`if d ∈ dart1 then {d.2, σ_d d.2} INSERT E else E` is the same set as
`E ∪ ({d.2, σ_d d.2} if d ∈ dart1 else ∅)`; the comprehension avoids the
decidability instance on `dart1OfFan` (classical `if`), keeping the axiom
footprint canonical. -/
noncomputable def addDiag (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    Set (Set V3) :=
  {e | e ∈ E ∨ (d ∈ dart1OfFan V E ∧ e = {d.2, sigmaFan 0 V E d.1 d.2})}

/-- `add_diag` on a fan dart: the diagonal is inserted. -/
theorem addDiag_of_mem {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    addDiag V E d = insert {d.2, sigmaFan 0 V E d.1 d.2} E := by
  ext e
  unfold addDiag
  constructor
  · rintro (h | ⟨-, rfl⟩)
    · exact Set.mem_insert_of_mem _ h
    · exact Set.mem_insert _ _
  · intro he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact Or.inr ⟨hd, rfl⟩
    · exact Or.inl he

/-- `add_diag` off the dart set: no change. -/
theorem addDiag_of_not_mem {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hd : d ∉ dart1OfFan V E) : addDiag V E d = E := by
  ext e
  unfold addDiag
  constructor
  · rintro (h | ⟨hmem, -⟩)
    · exact h
    · exact absurd hmem hd
  · exact Or.inl

/-! ## §2 HOL `fully_surrounded_diag_not_in_dart` (C) -/

/-- HOL `fully_surrounded_diag_not_in_dart` (`add_triangle-compiled.hl:661`):
for a fan dart whose face has more than 3 darts, the diagonal
`(w, σ_v w)` is not a dart of the fan.

Lean proof: assume `(w, σ_v w)` is a dart; then `{v,w}`, `{w,σ_v w}`,
`{σ_v w,v}` form a triangle, `PROPERTIES_TRIANGLE_FAN` gives
`σ_{σ_v w} v = w` and `σ_w (σ_v w) = v`, hence the face of `(v,w)` is the
3-cycle `(v,w) → (w,σ_v w) → (σ_v w,v) → (v,w)` (`faceMap` explicit), and
`Hypermap.card_orbit_le` bounds its cardinality by 3. -/
theorem fs_diag_not_in_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    (w, sigmaFan 0 V E v w) ∉ dartOfFan V E := by
  set w1 := sigmaFan 0 V E v w with hw1
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  intro hdiag
  have hdiag1 : (w, w1) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdiag; exact hdiag
  have hdiagE : ({w, w1} : Set V3) ∈ E := hdiag1
  have htri := PROPERTIES_TRIANGLE_FAN (x := (0 : V3)) (v := w1) (u := v) (w := w)
    hfan hvuE hd1 hdiagE rfl hcard1 h80
  have hσw : sigmaFan 0 V E w w1 = v := htri.2
  have hσv : sigmaFan 0 V E w1 v = w := htri.1
  have hw1wE : ({w1, w} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hdiagE
  have hinv_w : inverseSigmaFan 0 V E w v = w1 := by
    have h := (INVERSE1_SIGMA_FAN (v := w) hfan).2.2 w1 hdiagE
    rw [hσw] at h
    rwa [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan hwvE]
  have hinv_w1 : inverseSigmaFan 0 V E w1 w = v := by
    have h := (INVERSE1_SIGMA_FAN (v := w1) hfan).2.2 v hvuE
    rw [hσv] at h
    rwa [← inverse_sigma_fan_eq_inverse1 (v := w1) (w := w) hfan hw1wE]
  have hL1 : (hypermapOfFanTl V E hfan).faceMap (v, w) = (w, w1) := by
    rw [faceMapTl_apply hd1]
    unfold fFanPair
    rw [hinv_w]
  have hL2 : (hypermapOfFanTl V E hfan).faceMap (w, w1) = (w1, v) := by
    rw [faceMapTl_apply hdiag1]
    unfold fFanPair
    rw [hinv_w1]
  have hL3 : (hypermapOfFanTl V E hfan).faceMap (w1, v) = (v, w) := by
    have h1 : ({v, w1} : Set V3) ∈ E := by
      rw [show ({v, w1} : Set V3) = {w1, v} from Set.pair_comm v w1]
      exact hvuE
    have h2 : inverseSigmaFan 0 V E v w1 = w := by
      have h := (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
      rwa [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan h1]
    rw [faceMapTl_apply hvuE]
    unfold fFanPair
    rw [h2]
  have hcyc : ((hypermapOfFanTl V E hfan).faceMap ^ 3) (v, w) = (v, w) := by
    change (hypermapOfFanTl V E hfan).faceMap
        ((hypermapOfFanTl V E hfan).faceMap
          ((hypermapOfFanTl V E hfan).faceMap (v, w))) = (v, w)
    rw [hL1, hL2, hL3]
  have hle := card_orbit_le (hypermapOfFanTl V E hfan).faceMap
    (by norm_num : (3:ℕ) ≠ 0) (x := (v, w)) hcyc
  have hface : (hypermapOfFanTl V E hfan).face (v, w)
      = orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w) := rfl
  rw [hface] at h3
  omega

/-! ## §3 HOL `split_fan_face_eq` (D) -/

/-- HOL `split_fan_face_eq` (`add_triangle-compiled.hl:563`): a triangular
face is unchanged by the split (`σ_v w` is already a neighbor of `w`). -/
theorem splitFanFace_eq_of_three {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    splitFanFace V E v w = (V, E) := by
  obtain ⟨-, -, -, -, -, -, hwd, -⟩ := wk_fan3 hfan hd h3
  have hedge : ({w, sigmaFan 0 V E v w} : Set V3) ∈ E := hwd
  change splitFanFace V E v w = (V, E)
  unfold splitFanFace splitFanEdge
  rw [Set.insert_eq_of_mem hedge]

/-! ## §4 HOL `fully_surrounded_card_face_alt` (F) -/

/-- HOL `fully_surrounded_card_face_alt` (`add_triangle-compiled.hl:641`):
a fan face has either exactly 3 darts or more than 3. -/
theorem fs_face_card_alt {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {d : V3 × V3} (hd : d ∈ dartOfFan V E) :
    ((hypermapOfFanTl V E hfan).face d).ncard = 3 ∨
      3 < ((hypermapOfFanTl V E hfan).face d).ncard := by
  have hd1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hcard3 : ∀ z : V3, z ∈ V → 3 ≤ (setOfEdge z V E).ncard := fun z hz =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hz (fun e he _ => hfs e he)
  have hge := CARD_FACE_GE_3_TL hfan hd1 hcard3
  rcases eq_or_lt_of_le hge with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

/-! ## §5 HOL `fan_split_fan_face` (E) -/

/-- HOL `fan_split_fan_face` (`add_triangle-compiled.hl:746`): splitting a
fan along the diagonal `{w, σ_v w}` keeps a FAN, its dart set is the old
`dart1` plus the two new darts, and it stays fully surrounded. -/
theorem fan_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    FAN 0 V (splitFanFace V E v w).2 ∧
      dartOfFan V (splitFanFace V E v w).2 =
        dart1OfFan V E ∪
          ({(sigmaFan 0 V E v w, w), (w, sigmaFan 0 V E v w)} : Set (V3 × V3)) ∧
      FullySurrounded V (splitFanFace V E v w).2 := by
  set w1 := sigmaFan 0 V E v w with hw1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v w hfan hd1).1
  have hne_soe : setOfEdge v V E ≠ {w} := by
    intro he
    have h1 := hcard1 v hvV
    rw [he, Set.ncard_singleton] at h1
    omega
  have hw1_ne : w1 ≠ w := ((SIGMA_FAN hne_soe hfan
    ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1)
  have hE1 : E ∪ {({w1, w} : Set V3)} = splitFanEdge V E v w := by
    unfold splitFanEdge
    rw [show ({w1, w} : Set V3) = {w, w1} from Set.pair_comm w1 w]
    exact Set.union_comm E _
  rcases fs_face_card_alt hfan hfs hd0 with h3 | h3gt
  · -- ---- triangular face: split is the identity ----
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3
    have hE2 : (splitFanFace V E v w).2 = E := congrArg Prod.snd hsplit
    have hFAN : FAN 0 V (splitFanFace V E v w).2 := by rw [hE2]; exact hfan
    have hdart : dartOfFan V (splitFanFace V E v w).2 =
        dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
      rw [hE2, p22b_fs_dartOfFan_eq hfan hfs]
      have hwd : (w, w1) ∈ dart1OfFan V E := by
        obtain ⟨-, -, -, -, -, -, hwd, -⟩ := wk_fan3 hfan hd1 h3
        exact hwd
      have hw1d : (w1, w) ∈ dart1OfFan V E := by
        change ({w1, w} : Set V3) ∈ E
        rw [Set.pair_comm]
        exact hwd
      have hsub : ({(w1, w), (w, w1)} : Set (V3 × V3)) ⊆ dart1OfFan V E := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hw1d
        · rw [Set.mem_singleton_iff] at hz
          simpa only [hz] using hwd
      apply Set.Subset.antisymm
      · exact Set.subset_union_left
      · intro z hz
        rcases (Set.mem_union _ _ _).mp hz with h | h
        · exact h
        · exact hsub h
    have hFS : FullySurrounded V (splitFanFace V E v w).2 := by rw [hE2]; exact hfs
    exact ⟨hFAN, hdart, hFS⟩
  · -- ---- face with > 3 darts ----
    have hwv_notin : ({w, w1} : Set V3) ∉ E := by
      intro hmem
      apply fs_diag_not_in_dart hfan hfs hd0 h3gt
      rw [p22b_fs_dartOfFan_eq hfan hfs]
      exact hmem
    obtain ⟨hFAN2, hcard2, hdart', h80E2, -⟩ :=
      Kepler.Text.Fan.GaussBonnet.splitFanDiag_suite hfan hcard1 h80 hd1 hwv_notin
    have hEsplit : insert {(v, w).2, sigmaFan 0 V E (v, w).1 (v, w).2} E = splitFanEdge V E v w :=
      rfl
    rw [hEsplit] at hFAN2 hcard2 hdart' h80E2
    change dartOfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) at hdart'
    have hFS2 : FullySurrounded V (splitFanEdge V E v w) := by
      intro d hdmem
      rw [hdart'] at hdmem
      have hd1E2 : d ∈ dart1OfFan V (splitFanEdge V E v w) := by
        rcases (Set.mem_union _ _ _).mp hdmem with h | h
        · change ({d.1, d.2} : Set V3) ∈ splitFanEdge V E v w
          exact Set.mem_insert_of_mem _ h
        · rcases Set.mem_insert_iff.mp h with rfl | h
          · change ({w1, w} : Set V3) ∈ splitFanEdge V E v w
            unfold splitFanEdge
            rw [show ({w1, w} : Set V3) = {w, w1} from Set.pair_comm w1 w]
            exact Set.mem_insert _ _
          · rw [Set.mem_singleton_iff] at h
            subst h
            change ({w, w1} : Set V3) ∈ splitFanEdge V E v w
            unfold splitFanEdge
            exact Set.mem_insert _ _
      have hdV : d.1 ∈ V := (FAN_in_setOfEdge 0 V (splitFanEdge V E v w) d.1 d.2
        hFAN2 hd1E2).1
      have h1lt : 1 < (setOfEdge d.1 V (splitFanEdge V E v w)).ncard := hcard2 d.1 hdV
      rw [p22b_azimDart_dart1 hFAN2 hd1E2 h1lt]
      exact (h80E2 d.1 d.2 hd1E2).2
    exact ⟨by simpa only [splitFanFace_snd] using hFAN2,
      by simpa only [splitFanFace_snd] using hdart',
      by simpa only [splitFanFace_snd] using hFS2⟩


end Kepler.Text.LP.GeoCore.SplitFan
end

/-! ### Section: `LpGeoSplitFanNSplit` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Set-of-edge invariance off the diagonal endpoints -/

/-- Adding the edge `{w, σ_v w}` does not change `setOfEdge x` when
`x ∉ {w, σ_v w}`. -/
private theorem soe_splitFanEdge_eq {V : Set V3} {E : Set (Set V3)} {v w x : V3}
    (hxw : x ≠ w) (hxw1 : x ≠ sigmaFan 0 V E v w) :
    setOfEdge x V (splitFanEdge V E v w) = setOfEdge x V E := by
  ext y
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hy⟩
    · exfalso
      have hxmem : x ∈ ({w, sigmaFan 0 V E v w} : Set V3) := by
        rw [← heq]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      rcases Set.mem_insert_iff.mp hxmem with h | h
      · exact hxw h
      · exact hxw1 h
    · exact ⟨hE, hy⟩
  · rintro ⟨hE, hy⟩
    exact ⟨Or.inr hE, hy⟩

/-! ## §1 `n_split_fan_face` (HOL add_triangle:849) -/

/-- HOL `n_split_fan_face` (`add_triangle-compiled.hl:849`): the `σ`-map of
the split fan on the four special darts, and identity with the old `σ`
elsewhere. -/
theorem n_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    let n := nFanPair 0 V (splitFanEdge V E v w)
    n (w1, w) = nFanPair 0 V E (w1, v) ∧
    n (w1, v) = (w1, w) ∧
    n d2 = (w, w1) ∧
    n (w, w1) = (w, v) ∧
    (∀ d : V3 × V3, d ∈ dartOfFan V (splitFanEdge V E v w) →
      d ≠ (w1, w) → d ≠ (w1, v) → d ≠ d2 → d ≠ (w, w1) →
      n d = nFanPair 0 V E d) := by
  intro w1 d2 n
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hd1).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1
  have hv_ne_w1 : v ≠ w1 := by
    intro h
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
  obtain ⟨hFAN2, -, hDART2, -, hσ1, hσ2, hσ3, hσ4, hσ_w1_rest, hσ_w_rest⟩ :=
    Kepler.Text.Fan.GaussBonnet.splitFanDiag_suite hfan hcard1 h80 hd1 hwv_notin
  have hEsplit : insert {(v, w).2, sigmaFan 0 V E (v, w).1 (v, w).2} E = splitFanEdge V E v w := rfl
  rw [hEsplit] at hFAN2 hDART2 hσ1 hσ2 hσ3 hσ4 hσ_w1_rest hσ_w_rest
  -- p = inverse1SigmaFan w v; d2 = (w, p)
  set p : V3 := inverse1SigmaFan 0 V E w v with hp
  have hd2p : d2 = (w, p) := by
    change fFanPair 0 V E (v, w) = (w, p)
    unfold fFanPair
    rw [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan hwvE]
  have h1 : n (w1, w) = nFanPair 0 V E (w1, v) := by
    change (w1, sigmaFan 0 V (splitFanEdge V E v w) w1 w) =
      (w1, sigmaFan 0 V E w1 v)
    rw [hσ1]
  have h2 : n (w1, v) = (w1, w) := by
    change (w1, sigmaFan 0 V (splitFanEdge V E v w) w1 v) = (w1, w)
    rw [hσ2]
  have h3' : n d2 = (w, w1) := by
    change (w, sigmaFan 0 V (splitFanEdge V E v w) w d2.2) = (w, w1)
    rw [show d2.2 = p from congrArg Prod.snd hd2p]
    rw [hσ4]
  have h4 : n (w, w1) = (w, v) := by
    change (w, sigmaFan 0 V (splitFanEdge V E v w) w w1) = (w, v)
    rw [hσ3]
  refine ⟨h1, h2, h3', h4, ?_⟩
  intro d hdmem hne1 hne2 hne3 hne4
  have hdmem' : d ∈ dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) :=
    hDART2 ▸ hdmem
  have hdE : d ∈ dart1OfFan V E := by
    rcases (Set.mem_union _ _ _).mp hdmem' with h | h
    · exact h
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h' hne1
      · rw [Set.mem_singleton_iff] at h'
        exact absurd h' hne4
  change (d.1, sigmaFan 0 V (splitFanEdge V E v w) d.1 d.2) =
    (d.1, sigmaFan 0 V E d.1 d.2)
  by_cases hxv : d.1 = v
  · have hxw : d.1 ≠ w := by rw [hxv]; exact hvw_ne
    have hxw1 : d.1 ≠ w1 := by rw [hxv]; exact hv_ne_w1
    have hsoe := soe_splitFanEdge_eq (v := v) (w := w) (x := d.1) hxw hxw1
    unfold sigmaFan
    rw [hsoe]
  by_cases hxw : d.1 = w
  · have hd2' : d = (w, d.2) := by
      conv => lhs; rw [show d = (d.1, d.2) from rfl, hxw]
    have hd2E : ({w, d.2} : Set V3) ∈ E := by
      rw [hd2'] at hdE; exact hdE
    by_cases hyw1 : d.2 = w1
    · exact absurd (hd2'.trans (by rw [hyw1])) hne4
    by_cases hyp : d.2 = p
    · have hd_eq : d = d2 := by rw [hd2', hyp, hd2p]
      exact absurd hd_eq hne3
    · rw [show d.1 = w from hxw, hσ_w_rest d.2 hd2E hyp]
  by_cases hxw1 : d.1 = w1
  · have hd2' : d = (w1, d.2) := by
      conv => lhs; rw [show d = (d.1, d.2) from rfl, hxw1]
    have hd2E : ({w1, d.2} : Set V3) ∈ E := by
      rw [hd2'] at hdE; exact hdE
    by_cases hyv : d.2 = v
    · exact absurd (hd2'.trans (by rw [hyv])) hne2
    · rw [show d.1 = w1 from hxw1, hσ_w1_rest d.2 hd2E hyv]
  · have hsoe := soe_splitFanEdge_eq (v := v) (w := w) (x := d.1) hxw hxw1
    unfold sigmaFan
    rw [hsoe]


/-! ## §2 `n_split_fan_face_eq1/eq2` (HOL add_triangle:980/994) -/

/-- HOL `n_split_fan_face_eq1` (`add_triangle-compiled.hl:980`). -/
theorem n_split_fan_face_eq1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdmem : d ∈ dartOfFan V (splitFanEdge V E v w))
    (hx1 : d.1 ≠ sigmaFan 0 V E v w) (hx2 : d.1 ≠ w) :
    nFanPair 0 V (splitFanEdge V E v w) d = nFanPair 0 V E d := by
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hn := n_split_fan_face hfan hfs hd0 h3
    refine hn.2.2.2.2 d hdmem ?_ ?_ ?_ ?_
    · intro h; exact hx1 (by simpa using congrArg Prod.fst h)
    · intro h; exact hx1 (by simpa using congrArg Prod.fst h)
    · intro h; exact hx2 (by simpa [fFanPair] using congrArg Prod.fst h)
    · intro h; exact hx2 (by simpa using congrArg Prod.fst h)
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd hsplit
      simpa [splitFanFace_snd] using this
    rw [hE]

/-- HOL `n_split_fan_face_eq2` (`add_triangle-compiled.hl:994`). -/
theorem n_split_fan_face_eq2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    nFanPair 0 V (splitFanEdge V E v w) d = nFanPair 0 V E d := by
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdE; exact hdE
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hvuE : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr h
    rwa [Set.pair_comm v (sigmaFan 0 V E v w)] at h1
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hn := n_split_fan_face hfan hfs hd0 h3
    have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
      intro hmem
      exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
        rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
    have hDART2 := (fan_split_fan_face hfan hfs hd0).2.1
    have hmemE1 : d ∈ dartOfFan V (splitFanEdge V E v w) := by
      rw [← splitFanFace_snd]
      rw [hDART2]; exact Or.inl hdE1
    by_cases hw1v : d = (sigmaFan 0 V E v w, v)
    · exfalso
      apply hface
      rw [hw1v]
      -- (w1,v) is the last face dart
      have hinv1 : inverseSigmaFan 0 V E v (sigmaFan 0 V E v w) = w := by
        rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := sigmaFan 0 V E v w) hfan
          (by rw [show ({v, sigmaFan 0 V E v w} : Set V3) =
            {sigmaFan 0 V E v w, v} from Set.pair_comm v _]; exact hvuE)]
        exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
      have hfm1 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
        rw [faceMapTl_apply hvuE]
        unfold fFanPair
        rw [hinv1]
      have hsymm : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) =
          (sigmaFan 0 V E v w, v) :=
        (Equiv.symm_apply_eq (hypermapOfFanTl V E hfan).faceMap).mpr hfm1.symm
      have hmem := Kepler.Text.Hypermap.faceMap_symm_mem_face (hypermapOfFanTl V E hfan)
        (Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w))
      rw [hsymm] at hmem
      exact hmem
    by_cases hd2 : d = fFanPair 0 V E (v, w)
    · exfalso
      apply hface
      have hfm : (hypermapOfFanTl V E hfan).faceMap (v, w) = fFanPair 0 V E (v, w) :=
        faceMapTl_apply hd1
      have hmem := apply_mem_orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)
      rw [hfm] at hmem
      rw [← hd2] at hmem
      exact hmem
    refine hn.2.2.2.2 d hmemE1 ?_ hw1v hd2 ?_
    · intro h
      subst h
      exact hwv_notin (by
        have hmem : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := hdE1
        rwa [Set.pair_comm (sigmaFan 0 V E v w) w] at hmem)
    · intro h
      subst h
      exact hwv_notin hdE1
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd hsplit
      simpa [splitFanFace_snd] using this
    rw [hE]


end Kepler.Text.LP.GeoCore.SplitFan
end

/-! ### Section: `LpGeoSplitFanFSplit` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Helpers -/

private theorem nFanPairExt_apply_of_mem {x : V3} {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    nFanPairExt x V E d = nFanPair x V E d := by
  unfold nFanPairExt
  rw [ite_eq_left hd]

private theorem nFanPairExt_apply_of_not_mem {x : V3} {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∉ dart1OfFan V E) :
    nFanPairExt x V E d = d := by
  unfold nFanPairExt
  rw [ite_eq_right hd]

private theorem nFanPairExt_injective {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : Function.Injective (nFanPairExt x V E) := by
  intro a b hab
  by_cases ha : a ∈ dart1OfFan V E
  · by_cases hb : b ∈ dart1OfFan V E
    · rw [nFanPairExt_apply_of_mem ha, nFanPairExt_apply_of_mem hb] at hab
      exact mono_nFanPair hfan ha hb hab
    · rw [nFanPairExt_apply_of_mem ha, nFanPairExt_apply_of_not_mem hb] at hab
      exact absurd (hab ▸ nFanPair_mem_dart1 hfan ha) hb
  · by_cases hb : b ∈ dart1OfFan V E
    · rw [nFanPairExt_apply_of_not_mem ha, nFanPairExt_apply_of_mem hb] at hab
      exact absurd (hab.symm ▸ nFanPair_mem_dart1 hfan hb) ha
    · rw [nFanPairExt_apply_of_not_mem ha, nFanPairExt_apply_of_not_mem hb] at hab
      exact hab

theorem dart1_subset_splitFanEdge {V : Set V3} {E : Set (Set V3)} (v w : V3) :
    dart1OfFan V E ⊆ dart1OfFan V (splitFanEdge V E v w) := by
  intro d hd
  change ({d.1, d.2} : Set V3) ∈ splitFanEdge V E v w
  unfold splitFanEdge
  exact Set.mem_insert_of_mem _ hd

/-- The face map is the inverse of the (extended) node map composed with `e`:
`f = n⁻¹ ∘ e` on the darts of a fan (HOL `f_fan_pair_eq_inv_n_o_e`). -/
private theorem fFanPair_eq_invFun_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPair x V E d = Function.invFun (nFanPairExt x V E) (eFanPair V E d) := by
  have hfd : fFanPair x V E d ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd
  have h1 : nFanPairExt x V E (fFanPair x V E d) = eFanPair V E d := by
    rw [nFanPairExt_apply_of_mem hfd]
    obtain ⟨a, b⟩ := d
    have hdba : (b, a) ∈ dart1OfFan V E := by
      change ({b, a} : Set V3) ∈ E
      rw [Set.pair_comm b a]
      exact hd
    have hb : a ∈ setOfEdge b V E := (FAN_in_setOfEdge x V E b a hfan hdba).2.2.1
    have hcomp : sigmaFan x V E b (inverseSigmaFan x V E b a) = a := by
      have h1' : inverseSigmaFan x V E b a = inverse1SigmaFan x V E b a :=
        (inverse_sigma_fan_eq_inverse1 (v := b) (w := a) hfan hdba).symm
      rw [h1']
      exact (INVERSE1_SIGMA_FAN (v := b) hfan).2.1 a hdba
    change (b, sigmaFan x V E b (inverseSigmaFan x V E b a)) = (b, a)
    rw [hcomp]
  rw [← h1]
  exact (Function.leftInverse_invFun (nFanPairExt_injective hfan) _).symm


/-! ## §1 `inv_n_split_fan_face` (HOL add_triangle:915) -/

/-- HOL `inv_n_split_fan_face` (`add_triangle-compiled.hl:915`): the inverse
of the split-fan node map on the four special darts, and its agreement with
the inverse of the old node map elsewhere. -/
theorem inv_n_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    let n := Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
    n (nFanPair 0 V E (w1, v)) = (w1, w) ∧
    n (w1, w) = (w1, v) ∧
    n (w, w1) = d2 ∧
    n (w, v) = (w, w1) ∧
    (∀ d : V3 × V3, d ≠ nFanPair 0 V E (w1, v) → d ≠ (w1, w) →
      d ≠ (w, w1) → d ≠ (w, v) →
      n d = Function.invFun (nFanPairExt 0 V E) d) := by
  intro w1 d2 n
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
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
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hDART2 : dartOfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := hsplit.2.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hdart1E1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert _ _)
  have hww1_dart : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw1v_dart : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hd2_dart : d2 ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w (fFanPair_mem_dart1 hfan hd1)
  have hinj0 : Function.Injective (nFanPairExt 0 V E) := nFanPairExt_injective hfan
  have hinj1 : Function.Injective (nFanPairExt 0 V (splitFanEdge V E v w)) :=
    nFanPairExt_injective hFAN2
  have hn := n_split_fan_face hfan hfs hd0 h3
  dsimp only at hn
  have hval1 : n (nFanPair 0 V E (w1, v)) = (w1, w) := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) (w1, w)
        = nFanPair 0 V E (w1, v) := by
      rw [nFanPairExt_apply_of_mem hdart1E1]
      exact hn.1
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
      (nFanPair 0 V E (w1, v)) = (w1, w)
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 (w1, w)
  have hval2 : n (w1, w) = (w1, v) := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) (w1, v) = (w1, w) := by
      rw [nFanPairExt_apply_of_mem hw1v_dart]
      exact hn.2.1
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w1, w) =
      (w1, v)
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 (w1, v)
  have hval3 : n (w, w1) = d2 := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) d2 = (w, w1) := by
      rw [nFanPairExt_apply_of_mem hd2_dart]
      exact hn.2.2.1
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, w1) = d2
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 d2
  have hval4 : n (w, v) = (w, w1) := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) (w, w1) = (w, v) := by
      rw [nFanPairExt_apply_of_mem hww1_dart]
      exact hn.2.2.2.1
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, v) =
      (w, w1)
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 (w, w1)
  refine ⟨hval1, hval2, hval3, hval4, ?_⟩
  intro d h1 h2 h3' h4
  change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) d =
    Function.invFun (nFanPairExt 0 V E) d
  by_cases hdE : d ∈ dart1OfFan V E
  · obtain ⟨y, hy_mem, hy_d⟩ := sur_nFanPair hfan hdE
    have hyE1 : y ∈ dart1OfFan V (splitFanEdge V E v w) :=
      dart1_subset_splitFanEdge v w hy_mem
    have hy_ne_a : y ≠ (w1, w) := by
      intro h
      have hmem : ({w1, w} : Set V3) ∈ E := by
        have hh := hy_mem
        rw [h] at hh
        simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
      exact hwv_notin (by rwa [← Set.pair_comm w w1] at hmem)
    have hy_ne_b : y ≠ (w1, v) := by
      intro h
      apply h1
      rw [← hy_d, h]
    have hy_ne_c : y ≠ (w, w1) := by
      intro h
      have hmem : ({w, w1} : Set V3) ∈ E := by
        have hh := hy_mem
        rw [h] at hh
        simpa only [dart1OfFan, Set.mem_ofPred_eq] using hh
      exact hwv_notin hmem
    have hd2p : d2 = (w, inverse1SigmaFan 0 V E w v) := by
      change fFanPair 0 V E (v, w) = (w, inverse1SigmaFan 0 V E w v)
      unfold fFanPair
      rw [inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan hwvE]
    have hy_ne_d2 : y ≠ d2 := by
      intro h
      apply h4
      rw [← hy_d, h, hd2p]
      change (w, sigmaFan 0 V E w (inverse1SigmaFan 0 V E w v)) = (w, v)
      rw [(INVERSE1_SIGMA_FAN (v := w) hfan).2.1 v hwvE]
    have hgen := hn.2.2.2.2 y (by rwa [p22b_fs_dartOfFan_eq hFAN2 hFS2])
      hy_ne_a hy_ne_b hy_ne_d2 hy_ne_c
    have hτ1 : nFanPairExt 0 V (splitFanEdge V E v w) y = d := by
      rw [nFanPairExt_apply_of_mem hyE1, hgen, hy_d]
    have hy_eq : Function.invFun (nFanPairExt 0 V E) d = y := by
      rw [← hy_d, ← nFanPairExt_apply_of_mem hy_mem]
      exact Function.leftInverse_invFun hinj0 y
    calc Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) d
        = Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
            (nFanPairExt 0 V (splitFanEdge V E v w) y) := by rw [hτ1]
      _ = y := Function.leftInverse_invFun hinj1 y
      _ = Function.invFun (nFanPairExt 0 V E) d := hy_eq.symm
  · have hdE1 : d ∉ dart1OfFan V (splitFanEdge V E v w) := by
      intro hmem
      have hmem' : d ∈ dartOfFan V (splitFanEdge V E v w) := Or.inr hmem
      rw [hDART2] at hmem'
      rcases hmem' with h | h
      · exact hdE h
      · rcases Set.mem_insert_iff.mp h with rfl | h'
        · exact h2 rfl
        · rw [Set.mem_singleton_iff] at h'
          exact h3' h'
    have hτ1 : nFanPairExt 0 V (splitFanEdge V E v w) d = d :=
      nFanPairExt_apply_of_not_mem hdE1
    have hτ0 : nFanPairExt 0 V E d = d := nFanPairExt_apply_of_not_mem hdE
    calc Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) d
        = Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
            (nFanPairExt 0 V (splitFanEdge V E v w) d) := by rw [hτ1]
      _ = d := Function.leftInverse_invFun hinj1 d
      _ = Function.invFun (nFanPairExt 0 V E)
            (nFanPairExt 0 V E d) := (Function.leftInverse_invFun hinj0 d).symm
      _ = Function.invFun (nFanPairExt 0 V E) d := by rw [hτ0]


/-! ## §2 `f_split_fan_face` (HOL add_triangle:1015) -/

/-- HOL `f_split_fan_face` (`add_triangle-compiled.hl:1015`): the face map of
the split fan on the four special darts, and identity with the old face map
off the split face. -/
theorem f_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    let f := fFanPair 0 V (splitFanEdge V E v w)
    f (v, w) = (w, w1) ∧
    f (w, w1) = (w1, v) ∧
    f (w1, w) = d2 ∧
    f (sigmaFan 0 V E w1 v, w1) = (w1, w) ∧
    (∀ d ∈ dartOfFan V (splitFanEdge V E v w), d ≠ (v, w) → d ≠ (w, w1) →
      d ≠ (w1, w) → d ≠ (sigmaFan 0 V E w1 v, w1) →
      f d = fFanPair 0 V E d) := by
  intro w1 d2 f
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hDART2 : dartOfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := hsplit.2.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hv1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd1
  have hw1v1 : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hww11 : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw1w1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert _ _)
  have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
    change ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
    rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
    exact (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
      (sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
  have hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hw2_dartE
  have hinv := inv_n_split_fan_face hfan hfs hd0 h3
  dsimp only at hinv
  have hfval1 : f (v, w) = (w, w1) := by
    have h := fFanPair_eq_invFun_node hFAN2 hv1
    change fFanPair 0 V (splitFanEdge V E v w) (v, w) = (w, w1)
    rw [h]
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, v) = (w, w1)
    exact hinv.2.2.2.1
  have hfval2 : f (w, w1) = (w1, v) := by
    have h := fFanPair_eq_invFun_node hFAN2 hww11
    change fFanPair 0 V (splitFanEdge V E v w) (w, w1) = (w1, v)
    rw [h]
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w1, w) = (w1, v)
    exact hinv.2.1
  have hfval3 : f (w1, w) = d2 := by
    have h := fFanPair_eq_invFun_node hFAN2 hw1w1
    change fFanPair 0 V (splitFanEdge V E v w) (w1, w) = d2
    rw [h]
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, w1) = d2
    exact hinv.2.2.1
  have hfval4 : f (sigmaFan 0 V E w1 v, w1) = (w1, w) := by
    have h := fFanPair_eq_invFun_node hFAN2 hw2_dartE1
    change fFanPair 0 V (splitFanEdge V E v w) (sigmaFan 0 V E w1 v, w1) = (w1, w)
    rw [h]
    change Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
      (w1, sigmaFan 0 V E w1 v) = (w1, w)
    exact hinv.1
  refine ⟨hfval1, hfval2, hfval3, hfval4, ?_⟩
  intro d hdmem h1 h2 h3' h4
  have hdE : d ∈ dart1OfFan V E := by
    have hmem := hdmem
    rw [hDART2] at hmem
    rcases hmem with h | h
    · exact h
    · rcases Set.mem_insert_iff.mp h with rfl | h'
      · exact absurd rfl h3'
      · rw [Set.mem_singleton_iff] at h'
        exact absurd h' h2
  have hdE1 : d ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2]
    exact hdmem
  change fFanPair 0 V (splitFanEdge V E v w) d = fFanPair 0 V E d
  rw [fFanPair_eq_invFun_node hFAN2 hdE1, fFanPair_eq_invFun_node hfan hdE]
  have hinvgen := hinv.2.2.2.2 (d.2, d.1)
    (by
      intro h
      apply h4
      have hfst : d.2 = w1 := congrArg Prod.fst h
      have hsnd : d.1 = sigmaFan 0 V E w1 v := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
    (by
      intro h
      apply h2
      have hfst : d.2 = w1 := congrArg Prod.fst h
      have hsnd : d.1 = w := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
    (by
      intro h
      apply h3'
      have hfst : d.2 = w := congrArg Prod.fst h
      have hsnd : d.1 = w1 := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
    (by
      intro h
      apply h1
      have hfst : d.2 = w := congrArg Prod.fst h
      have hsnd : d.1 = v := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
  exact hinvgen


end Kepler.Text.LP.GeoCore.SplitFan
end

/-! ### Section: `LpGeoSplitFanFaceSplit` -/
section
namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 `setOfEdge` on the split fan -/

/-- Adding `{w, σ_v w}` adds exactly `σ_v w` to the neighbor set of `w`
(no freshness assumption needed: `insert` absorbs duplicates). -/
theorem setOfEdge_splitFanEdge_w {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hne : sigmaFan 0 V E v w ≠ w) (hV : sigmaFan 0 V E v w ∈ V) :
    setOfEdge w V (splitFanEdge V E v w)
      = insert (sigmaFan 0 V E v w) (setOfEdge w V E) := by
  ext z
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hz⟩
    · rcases Set.pair_eq_pair_iff.mp heq with ⟨-, hz1⟩ | ⟨h, -⟩
      · exact Or.inl hz1
      · exact absurd h.symm hne
    · exact Or.inr ⟨hE, hz⟩
  · rintro (rfl | ⟨hE, hz⟩)
    · exact ⟨Or.inl rfl, hV⟩
    · exact ⟨Or.inr hE, hz⟩

/-- Adding `{w, σ_v w}` adds exactly `w` to the neighbor set of `σ_v w`. -/
theorem setOfEdge_splitFanEdge_w1 {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hne : sigmaFan 0 V E v w ≠ w) (hV : w ∈ V) :
    setOfEdge (sigmaFan 0 V E v w) V (splitFanEdge V E v w)
      = insert w (setOfEdge (sigmaFan 0 V E v w) V E) := by
  ext z
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hz⟩
    · rcases Set.pair_eq_pair_iff.mp heq with ⟨h, -⟩ | ⟨-, hz1⟩
      · exact absurd h hne
      · exact Or.inl hz1
    · exact Or.inr ⟨hE, hz⟩
  · rintro (hz | ⟨hE, hz⟩)
    · subst z
      exact ⟨Or.inl (Set.pair_comm (sigmaFan 0 V E v w) w), hV⟩
    · exact ⟨Or.inr hE, hz⟩

/-- Adding `{w, σ_v w}` does not change the neighbor set of `x` when
`x ∉ {w, σ_v w}`. -/
theorem setOfEdge_splitFanEdge_eq_of_ne {V : Set V3} {E : Set (Set V3)} {v w x : V3}
    (hxw : x ≠ w) (hxw1 : x ≠ sigmaFan 0 V E v w) :
    setOfEdge x V (splitFanEdge V E v w) = setOfEdge x V E := by
  ext z
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hz⟩
    · rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, -⟩ | ⟨h2, -⟩
      · exact absurd h1 hxw
      · exact absurd h2 hxw1
    · exact ⟨hE, hz⟩
  · rintro ⟨hE, hy⟩
    exact ⟨Or.inr hE, hy⟩

/-- HOL `FACE_LAST_POINT` (`hypermap_and_fan.hl:1302`): for a fan dart
`(v,w)`, the last point `(σ_v w, v)` belongs to the face of `(v,w)`. -/
private theorem face_last_point' {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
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

/-! ## §3 `f_split_fan_face_eq` (HOL add_triangle:1056) -/

/-- HOL `f_split_fan_face_eq` (`add_triangle-compiled.hl:1056`): off the
split face the face map is unchanged. -/
theorem f_split_fan_face_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    fFanPair 0 V (splitFanEdge V E v w) d = fFanPair 0 V E d := by
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdE; exact hdE
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hf := f_split_fan_face hfan hfs hd0 h3
    have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
      intro hmem
      exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
        rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
    have hdE2 : d ∈ dartOfFan V (splitFanEdge V E v w) :=
      Or.inr (dart1_subset_splitFanEdge v w hdE1)
    have hvuE : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
      have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
        ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
      have h1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
        (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr h
      rwa [Set.pair_comm v (sigmaFan 0 V E v w)] at h1
    refine hf.2.2.2.2 d hdE2 ?_ ?_ ?_ ?_
    · intro h
      apply hface
      rw [h]
      exact Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w)
    · intro h
      apply hwv_notin
      rw [h] at hdE1
      simpa only [dart1OfFan, Set.mem_ofPred_eq] using hdE1
    · intro h
      apply hwv_notin
      rw [h] at hdE1
      have hE : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := by
        simpa only [dart1OfFan, Set.mem_ofPred_eq] using hdE1
      rwa [Set.pair_comm (sigmaFan 0 V E v w) w] at hE
    · intro h
      apply hface
      rw [h]
      rw [Kepler.Text.Hypermap.face_eq_of_mem (hypermapOfFanTl V E hfan)
        (face_last_point' hfan hd1)]
      exact face_last_point' hfan hvuE
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd hsplit
      simpa [splitFanFace_snd] using this
    rw [hE]


/-! ## §4 `face_split_fan_face` (HOL add_triangle:1081) -/

/-- HOL `face_split_fan_face` (`add_triangle-compiled.hl:1081`): off the
split face, the face of a dart of the old fan is unchanged. -/
theorem face_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w)) {d : V3 × V3}
    (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face d =
      (hypermapOfFanTl V E hfan).face d := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdE; exact hdE
  -- off the split face the step maps agree
  have hstep : ∀ x ∈ dart1OfFan V E,
      x ∉ (hypermapOfFanTl V E hfan).face (v, w) →
      (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap x =
        (hypermapOfFanTl V E hfan).faceMap x := by
    intro x hx hxface
    rw [faceMapTl_apply (hfan := hfan2) (dart1_subset_splitFanEdge v w hx),
      faceMapTl_apply (hfan := hfan) hx]
    exact f_split_fan_face_eq hfan hfs hd
      (by rwa [p22b_fs_dartOfFan_eq hfan hfs]) hxface
  have key : ∀ n : ℕ,
      (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap^[n] d =
        (hypermapOfFanTl V E hfan).faceMap^[n] d ∧
      (hypermapOfFanTl V E hfan).faceMap^[n] d ∈ dart1OfFan V E ∧
      (hypermapOfFanTl V E hfan).faceMap^[n] d ∉
        (hypermapOfFanTl V E hfan).face (v, w) := by
    intro n
    induction n with
    | zero =>
      exact ⟨rfl, hdE1, hface⟩
    | succ n ih =>
      obtain ⟨heq, hmem, hnot⟩ := ih
      have hstepn := hstep ((hypermapOfFanTl V E hfan).faceMap^[n] d) hmem hnot
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hstepn]
      · rw [Function.iterate_succ_apply', faceMapTl_apply hmem]
        exact fFanPair_mem_dart1 hfan hmem
      · rw [Function.iterate_succ_apply']
        intro hcon
        apply hnot
        have hfmap : (hypermapOfFanTl V E hfan).faceMap
            ((hypermapOfFanTl V E hfan).faceMap^[n] d) ∈
            (hypermapOfFanTl V E hfan).face ((hypermapOfFanTl V E hfan).faceMap^[n] d) :=
          apply_mem_orbitMap _ _
        have h1 : (hypermapOfFanTl V E hfan).face
            ((hypermapOfFanTl V E hfan).faceMap^[n] d) =
            (hypermapOfFanTl V E hfan).face
              ((hypermapOfFanTl V E hfan).faceMap
                ((hypermapOfFanTl V E hfan).faceMap^[n] d)) :=
          Kepler.Text.Hypermap.face_eq_of_mem _ hfmap
        have h2 : (hypermapOfFanTl V E hfan).face
            ((hypermapOfFanTl V E hfan).faceMap
              ((hypermapOfFanTl V E hfan).faceMap^[n] d)) =
            (hypermapOfFanTl V E hfan).face (v, w) :=
          (Kepler.Text.Hypermap.face_eq_of_mem _ hcon).symm
        have hmem2 := Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan)
          ((hypermapOfFanTl V E hfan).faceMap^[n] d)
        rwa [h1, h2] at hmem2
  have hpow : ∀ n : ℕ,
      ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ n) d =
        ((hypermapOfFanTl V E hfan).faceMap ^ n) d := by
    intro n
    simpa only [Equiv.Perm.coe_pow] using (key n).1
  have horb := orbitMap_eq_of_pow_apply_eq
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap
    (hypermapOfFanTl V E hfan).faceMap d hpow
  change orbitMap
      (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap d =
    orbitMap (hypermapOfFanTl V E hfan).faceMap d
  exact horb


end Kepler.Text.LP.GeoCore.SplitFan
end
