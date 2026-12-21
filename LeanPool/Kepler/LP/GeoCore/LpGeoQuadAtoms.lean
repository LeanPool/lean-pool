/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoQuadDict, LpGeoQuadAtoms
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoIneq106

/-! ### Section: `LpGeoQuadDict` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.Quad

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `y7Fan` (HOL `y7_fan`, lp_ineqs_defs.hl:35) -/

/-- HOL `y7_fan` (`lp_ineqs_defs.hl:35`):
`norm (FST ((inverse (f_fan_pair_ext (V,E)) POWER 2) x))`.
Lean rendering: `inverse ↦ Function.invFun`, `POWER 2 ↦` two `invFun`s,
`norm (FST ·) ↦ ‖·.1‖` (same rendering as `y3Fan`). -/
noncomputable def y7Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d)).1‖

/-- HOL semantics identity (definitional, `rfl`): `y7_fan d = y3_fan (inverse f d)`. -/
theorem y7Fan_eq_y3Fan_inv (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    y7Fan V E d = y3Fan V E (Function.invFun (fFanPairExt 0 V E) d) := rfl

/-! ## §2 The four missing upper/lower bounds (HOL lp_ineqs_proofs:1306-1323) -/

/-- HOL `y7_lo` (`lp_ineqs_proofs:1306`): `2 ≤ y7_fan (V,E) d`
(`y7 = y3 ∘ inv f`, `ifd_in` twice + `norm_v`). -/
theorem y7_lo {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 ×
  V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y7Fan V E d := by
  have h1 : Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := yk_ifd_in hfan hd
  have h2 : Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d) ∈ dart1OfFan V E := yk_ifd_in hfan h1
  change (2 : ℝ) ≤ ‖(Function.invFun (fFanPairExt 0 V E)
    (Function.invFun (fFanPairExt 0 V E) d)).1‖
  exact (yk_norm_v hsub (yk_in_dart_inV hfan h2).1).1

/-- HOL `y7_hi` (`lp_ineqs_proofs:1312`): `y7_fan (V,E) d ≤ 2 * h0`. -/
theorem y7_hi {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 ×
  V3}
    (hd : d ∈ dart1OfFan V E) : y7Fan V E d ≤ 2 * h0 := by
  have h1 : Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := yk_ifd_in hfan hd
  have h2 : Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d) ∈ dart1OfFan V E := yk_ifd_in hfan h1
  change ‖(Function.invFun (fFanPairExt 0 V E)
    (Function.invFun (fFanPairExt 0 V E) d)).1‖ ≤ 2 * h0
  exact (yk_norm_v hsub (yk_in_dart_inV hfan h2).1).2

/-- HOL `y8_lo` (`lp_ineqs_proofs:1318`): `2 ≤ y8_fan (V,E) d`
(`y8 = y5 ∘ inv f`, `pack_dist`). -/
theorem y8_lo {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y8Fan V E d := by
  have h2 : Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d) ∈ dart1OfFan V E :=
    yk_ifd_in hfan (yk_ifd_in hfan hd)
  unfold y8Fan y5Fan
  exact yk_pack_dist hfan hpack h2

/-- HOL `y9_lo` (`lp_ineqs_proofs:1321`): `2 ≤ y9_fan (V,E) d`
(`y9 = dist (f d)`, `pack_dist`). -/
theorem y9_lo {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y9Fan V E d := by
  unfold y9Fan
  exact yk_pack_dist hfan hpack (yk_fd_in hfan hd)

/-! ## §3 Four-dart face cycle (HOL `face4_eq`, lp_ineqs_proofs.vhl:658-701) -/

/-- **Four-dart face cycle** (HOL `face4_eq`): on a 4-dart face through `(v,w)`,
with `u = σ_w⁻¹ v` and `w' = σ_u⁻¹ w`, the face is the cycle
`(v,w) → (w,u) → (u,w') → (w',v) → (v,w)`; in particular `w' = σ_v w`,
`u = σ_{w'} v`, and the four `fFanPairExt` steps hold. -/
theorem fan4_cycle {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, w'), (w', v)} ∧
    (w, u) ∈ dart1OfFan V E ∧ (u, w') ∈ dart1OfFan V E ∧ (w', v) ∈ dart1OfFan V E ∧
    sigmaFan 0 V E v w = w' ∧ sigmaFan 0 V E w' v = u ∧
    fFanPairExt 0 V E (v, w) = (w, u) ∧
    fFanPairExt 0 V E (w, u) = (u, w') ∧
    fFanPairExt 0 V E (u, w') = (w', v) ∧
    fFanPairExt 0 V E (w', v) = (v, w) := by
  set H := hypermapOfFanTl V E hfan
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  set v3 : V3 := inverse1SigmaFan 0 V E w' u with hv3_def
  -- edge facts
  have hvwE : {v, w} ∈ E := hd
  have hwvE : {w, v} ∈ E := by rw [Set.pair_comm]; exact hvwE
  have hwuE : {w, u} ∈ E := by
    have h := (INVERSE1_SIGMA_FAN hfan).1 v hwvE
    rwa [← hu_def] at h
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwuE
  have huw'E : {u, w'} ∈ E := by
    have h := (INVERSE1_SIGMA_FAN hfan).1 w huwE
    rwa [← hw'_def] at h
  have hw'uE : {w', u} ∈ E := by rw [Set.pair_comm]; exact huw'E
  have hw'v3E : {w', v3} ∈ E := by
    have h := (INVERSE1_SIGMA_FAN hfan).1 u hw'uE
    rwa [← hv3_def] at h
  -- dart memberships
  have hwu1 : (w, u) ∈ dart1OfFan V E := by change {w, u} ∈ E; exact hwuE
  have huw'1 : (u, w') ∈ dart1OfFan V E := by change {u, w'} ∈ E; exact huw'E
  have hw'v3_1 : (w', v3) ∈ dart1OfFan V E := by change {w', v3} ∈ E; exact hw'v3E
  -- one-step face-map equations
  have hx0 : H.faceMap (v, w) = (w, u) := by
    rw [faceMapTl_apply hd]
    change (w, inverseSigmaFan 0 V E w v) = (w, u)
    rw [hu_def, inverse_sigma_fan_eq_inverse1 hfan hwvE]
  have hx1 : H.faceMap (w, u) = (u, w') := by
    rw [faceMapTl_apply hwu1]
    change (u, inverseSigmaFan 0 V E u w) = (u, w')
    rw [hw'_def, inverse_sigma_fan_eq_inverse1 hfan huwE]
  have hx2 : H.faceMap (u, w') = (w', v3) := by
    rw [faceMapTl_apply huw'1]
    change (w', inverseSigmaFan 0 V E w' u) = (w', v3)
    rw [hv3_def, inverse_sigma_fan_eq_inverse1 hfan hw'uE]
  -- iterates
  have hf2 : (H.faceMap^[2]) (v, w) = (u, w') := by
    simp [Function.iterate_succ_apply', hx0, hx1]
  have hf3 : (H.faceMap^[3]) (v, w) = (w', v3) := by
    simp [Function.iterate_succ_apply', hx0, hx1, hx2]
  -- distinctness of x0 = (v,w), x1 = (w,u), x2 = (u,w'), x3 = (w',v3)
  have hne01 : (v, w) ≠ (w, u) := fun h => edge_ne_of_fan hfan hvwE (congrArg Prod.fst h)
  have hne12 : (w, u) ≠ (u, w') := fun h => edge_ne_of_fan hfan hwuE (congrArg Prod.fst h)
  have hne23 : (u, w') ≠ (w', v3) := fun h => edge_ne_of_fan hfan huw'E (congrArg Prod.fst h)
  have hne02 : (v, w) ≠ (u, w') := by
    intro h
    have hfix : (H.faceMap^[2]) (v, w) = (v, w) := by rw [hf2]; exact h.symm
    have hle : (H.face (v, w)).ncard ≤ 2 := card_orbit_le H.faceMap (by omega) hfix
    omega
  have hne03 : (v, w) ≠ (w', v3) := by
    intro h
    have hfix : (H.faceMap^[3]) (v, w) = (v, w) := by rw [hf3]; exact h.symm
    have hle : (H.face (v, w)).ncard ≤ 3 := card_orbit_le H.faceMap (by omega) hfix
    omega
  have hne13 : (w, u) ≠ (w', v3) := by
    intro h
    apply hne02
    have h' : H.faceMap (v, w) = H.faceMap (u, w') := by rw [hx0, hx2]; exact h
    exact H.faceMap.injective h'
  -- the four points exhaust the face
  have hsub : ({(v, w), (w, u), (u, w'), (w', v3)} : Set (V3 × V3)) ⊆ H.face (v, w) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hx0⟩
    · exact ⟨2, by simpa [Equiv.Perm.coe_pow] using hf2⟩
    · exact ⟨3, by simpa [Equiv.Perm.coe_pow] using hf3⟩
  have hcard4 : ({(v, w), (w, u), (u, w'), (w', v3)} : Set (V3 × V3)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
        Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
  have hface4 : H.face (v, w) = {(v, w), (w, u), (u, w'), (w', v3)} :=
    (Set.eq_of_subset_of_ncard_le hsub (by omega) (H.face_finite _)).symm
  -- the fourth iterate lands back on x0
  set v4 : V3 := inverse1SigmaFan 0 V E v3 w' with hv4_def
  have hx3 : H.faceMap (w', v3) = (v3, v4) := by
    rw [faceMapTl_apply hw'v3_1]
    change (v3, inverseSigmaFan 0 V E v3 w') = (v3, v4)
    rw [hv4_def, inverse_sigma_fan_eq_inverse1 hfan (by rw [Set.pair_comm]; exact hw'v3E)]
  have hx4eq : (v3, v4) = (v, w) := by
    have hx4iter : (H.faceMap^[4]) (v, w) = (v3, v4) := by
      simp [Function.iterate_succ_apply', hx0, hx1, hx2, hx3]
    have hx4pow : (H.faceMap ^ 4) (v, w) = (v3, v4) := by
      simpa [Equiv.Perm.coe_pow] using hx4iter
    have hmem : (v3, v4) ∈ H.face (v, w) := by
      have h0 : (H.faceMap ^ 4) (v, w) ∈ H.face (v, w) := ⟨4, rfl⟩
      rwa [hx4pow] at h0
    rw [hface4] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exfalso
      have h' : H.faceMap (w', v3) = H.faceMap (v, w) := by rw [hx3, hx0]; exact h
      exact hne03 (H.faceMap.injective h').symm
    · exfalso
      have h' : H.faceMap (w', v3) = H.faceMap (w, u) := by rw [hx3, hx1]; exact h
      exact hne13 (H.faceMap.injective h').symm
    · exfalso
      have h' : H.faceMap (w', v3) = H.faceMap (u, w') := by rw [hx3, hx2]; exact h
      exact hne23 (H.faceMap.injective h').symm
  have hv3 : v3 = v := congrArg Prod.fst hx4eq
  have hv4 : v4 = w := congrArg Prod.snd hx4eq
  have hinv1vw' : inverse1SigmaFan 0 V E v w' = w := by
    rw [← hv3]
    exact hv4
  have hvw'E : {v, w'} ∈ E := by
    have h : {w', v3} ∈ E := hw'v3E
    rw [hv3] at h
    rwa [Set.pair_comm] at h
  have hσvw : sigmaFan 0 V E v w = w' := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 w' hvw'E
    rwa [hinv1vw'] at h
  have hσw'v : sigmaFan 0 V E w' v = u := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 u hw'uE
    rw [← hv3_def] at h
    rwa [hv3] at h
  have hw'v1 : (w', v) ∈ dart1OfFan V E := by
    change {w', v} ∈ E
    rw [Set.pair_comm]
    exact hvw'E
  have hx2' : fFanPairExt 0 V E (u, w') = (w', v) := by
    rw [fFanPairExt, ite_eq_left huw'1]
    change (w', inverseSigmaFan 0 V E w' u) = (w', v)
    rw [← inverse_sigma_fan_eq_inverse1 hfan hw'uE, ← hv3_def, hv3]
  have hx3' : fFanPairExt 0 V E (w', v) = (v, w) := by
    rw [fFanPairExt, ite_eq_left hw'v1]
    change (v, inverseSigmaFan 0 V E v w') = (v, w)
    rw [← inverse_sigma_fan_eq_inverse1 hfan hvw'E, hinv1vw']
  have hx0' : fFanPairExt 0 V E (v, w) = (w, u) := by
    rw [fFanPairExt, ite_eq_left hd]
    change (w, inverseSigmaFan 0 V E w v) = (w, u)
    rw [hu_def, inverse_sigma_fan_eq_inverse1 hfan hwvE]
  have hx1' : fFanPairExt 0 V E (w, u) = (u, w') := by
    rw [fFanPairExt, ite_eq_left hwu1]
    change (u, inverseSigmaFan 0 V E u w) = (u, w')
    rw [hw'_def, inverse_sigma_fan_eq_inverse1 hfan huwE]
  rw [hv3] at hface4
  exact ⟨hface4, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0', hx1', hx2', hx3'⟩

/-! ## §4 Inverse-power and y-dictionary (HOL lp_ineqs_proofs:1612-1645) -/

/-- HOL `inverse_f_fan_pair_ext_power2` (`lp_ineqs_proofs:1612`):
`(inv f)² (v,w) = (u, w')` on a 4-dart face. -/
theorem inverse_fFanPairExt_power2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w)) = (u, w') := by
  dsimp only
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, -, -, -, -⟩ := fan4_cycle hfan hd h4
  rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd, hσvw]
  rw [yk_invFunFFanPairExt_apply hfan, ite_eq_left hw'v1, hσw'v]

/-- HOL `y78_eq` (`lp_ineqs_proofs:1622`): `y8 = dist (w',u)` and `y7 = ‖u‖`. -/
theorem y78_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    y8Fan V E (v, w) = dist w' u ∧ y7Fan V E (v, w) = ‖u‖ := by
  dsimp only
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  constructor
  · change dist (Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1
      (Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).2 = dist
      (inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w)
      (inverse1SigmaFan 0 V E w v)
    rw [hinv2]
    exact dist_comm _ _
  · change ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
      = ‖inverse1SigmaFan 0 V E w v‖
    rw [hinv2]

/-- HOL `y9_eq` (`lp_ineqs_proofs:1634`): `y9 = dist (w,u)` on a 4-dart. -/
theorem y9_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let _w' := inverse1SigmaFan 0 V E u w
    y9Fan V E (v, w) = dist w u := by
  dsimp only
  obtain ⟨-, -, -, -, -, -, hx0, -, -, -⟩ := fan4_cycle hfan hd h4
  change dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
    = dist w (inverse1SigmaFan 0 V E w v)
  rw [hx0]

/-! ## §5 The `dart4_yf_eq` / `dart4_y_invf_eq` / `dart4_cross_eq_y4'` dictionary
(HOL lp_ineqs_proofs:1793-1868) -/

/-- HOL `dart4_f_fan_pair_ext_power2` (`lp_ineqs_proofs:1793`):
`f² = (inv f)²` on a 4-dart. -/
theorem dart4_fFanPairExt_power2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let _w' := inverse1SigmaFan 0 V E u w
    fFanPairExt 0 V E (fFanPairExt 0 V E (v, w))
      = Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, -, -, -, -, -, hx0, hx1, -, -⟩ := h4c
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  rw [← hu_def, ← hw'_def] at hinv2
  rw [hx0, hx1, hinv2]

/-- HOL `dart4_yf_eq` (`lp_ineqs_proofs:1818`): the eight `y`-dictionary
equations from `d = (v,w)` to `f d`. -/
theorem dart4_yf_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let _w' := inverse1SigmaFan 0 V E u w
    y1Fan (fFanPairExt 0 V E (v, w)) = y2Fan (v, w) ∧
    y2Fan (fFanPairExt 0 V E (v, w)) = y7Fan V E (v, w) ∧
    y3Fan V E (fFanPairExt 0 V E (v, w)) = y1Fan (v, w) ∧
    y5Fan V E (fFanPairExt 0 V E (v, w)) = y6Fan (v, w) ∧
    y6Fan (fFanPairExt 0 V E (v, w)) = y9Fan V E (v, w) ∧
    y7Fan V E (fFanPairExt 0 V E (v, w)) = y3Fan V E (v, w) ∧
    y8Fan V E (fFanPairExt 0 V E (v, w)) = y5Fan V E (v, w) ∧
    y9Fan V E (fFanPairExt 0 V E (v, w)) = y8Fan V E (v, w) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := h4c
  have huw'E : {u, w'} ∈ E := huw'1
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwu1
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  rw [← hu_def, ← hw'_def] at hinv2
  -- inverse-map computations
  have hinvwu : Function.invFun (fFanPairExt 0 V E) (w, u) = (v, w) := by
    rw [yk_invFunFFanPairExt_apply hfan (w, u), ite_eq_left hwu1]
    have h : sigmaFan 0 V E w u = v := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
      rwa [← hu_def] at h
    rw [h]
  have hinvvw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd, hσvw]
  have hinvuw' : Function.invFun (fFanPairExt 0 V E) (u, w') = (w, u) := by
    rw [yk_invFunFFanPairExt_apply hfan (u, w'), ite_eq_left huw'1]
    have h : sigmaFan 0 V E u w' = w := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 w huwE
      rwa [← hw'_def] at h
    rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- y1 (f d) = y2 d
    change ‖(fFanPairExt 0 V E (v, w)).1‖ = ‖(v, w).2‖
    rw [hx0]
  · -- y2 (f d) = y7 d
    change ‖(fFanPairExt 0 V E (v, w)).2‖
      = ‖(Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
    rw [hx0, hinv2]
  · -- y3 (f d) = y1 d
    change ‖(Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).1‖
      = ‖(v, w).1‖
    rw [hx0, hinvwu]
  · -- y5 (f d) = y6 d
    change dist (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).1
        (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).2
      = dist (v, w).1 (v, w).2
    rw [hx0, hinvwu]
  · -- y6 (f d) = y9 d
    change dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
      = dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
    rfl
  · -- y7 (f d) = y3 d
    change ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E)
          (fFanPairExt 0 V E (v, w)))).1‖
      = ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
    rw [hx0, hinvwu, hinvvw]
  · -- y8 (f d) = y5 d
    change y5Fan V E (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w)))
      = y5Fan V E (v, w)
    rw [hx0, hinvwu]
  · -- y9 (f d) = y8 d
    change dist (fFanPairExt 0 V E (fFanPairExt 0 V E (v, w))).1
        (fFanPairExt 0 V E (fFanPairExt 0 V E (v, w))).2
      = y8Fan V E (v, w)
    rw [hx0, hx1]
    unfold y8Fan y5Fan
    rw [hinv2]

/-- HOL `dart4_y_invf_eq` (`lp_ineqs_proofs:1835`): the eight `y`-dictionary
equations from `d = (v,w)` to `inv f d`. -/
theorem dart4_y_invf_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let _w' := inverse1SigmaFan 0 V E u w
    y1Fan (Function.invFun (fFanPairExt 0 V E) (v, w)) = y3Fan V E (v, w) ∧
    y2Fan (Function.invFun (fFanPairExt 0 V E) (v, w)) = y1Fan (v, w) ∧
    y3Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y7Fan V E (v, w) ∧
    y5Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y8Fan V E (v, w) ∧
    y6Fan (Function.invFun (fFanPairExt 0 V E) (v, w)) = y5Fan V E (v, w) ∧
    y7Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y2Fan (v, w) ∧
    y8Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y9Fan V E (v, w) ∧
    y9Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y6Fan (v, w) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := h4c
  have huw'E : {u, w'} ∈ E := huw'1
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwu1
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  rw [← hu_def, ← hw'_def] at hinv2
  have hinvvw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd, hσvw]
  have hinvw'v : Function.invFun (fFanPairExt 0 V E) (w', v) = (u, w') := by
    rw [yk_invFunFFanPairExt_apply hfan (w', v), ite_eq_left hw'v1, hσw'v]
  have hinvuw' : Function.invFun (fFanPairExt 0 V E) (u, w') = (w, u) := by
    rw [yk_invFunFFanPairExt_apply hfan (u, w'), ite_eq_left huw'1]
    have h : sigmaFan 0 V E u w' = w := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 w huwE
      rwa [← hw'_def] at h
    rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- y1 (inv d) = y3 d
    change ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
      = ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
    rfl
  · -- y2 (inv d) = y1 d
    change ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).2‖ = ‖(v, w).1‖
    rw [hinvvw]
  · -- y3 (inv d) = y7 d
    change ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
      = ‖(Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
    rfl
  · -- y5 (inv d) = y8 d
    change dist (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).2
      = dist (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).2
    rfl
  · -- y6 (inv d) = y5 d
    change dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
        (Function.invFun (fFanPairExt 0 V E) (v, w)).2
      = dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
          (Function.invFun (fFanPairExt 0 V E) (v, w)).2
    rfl
  · -- y7 (inv d) = y2 d
    change ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w)))).1‖ = ‖(v, w).2‖
    rw [hinvvw, hinvw'v, hinvuw']
  · -- y8 (inv d) = y9 d
    change y5Fan V E (Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w)))
      = dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
    rw [hinvvw, hinvw'v]
    unfold y5Fan
    rw [hinvuw', hx0]
  · -- y9 (inv d) = y6 d
    change dist (fFanPairExt 0 V E
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1
        (fFanPairExt 0 V E (Function.invFun (fFanPairExt 0 V E) (v, w))).2
      = dist (v, w).1 (v, w).2
    rw [hinvvw, hx3]

/-- HOL `dart4_cross_eq_y4'` (`lp_ineqs_proofs:1857`):
`y4'_fan (f d) = y4'_fan (inv f d)` on a 4-dart. -/
theorem dart4_cross_eq_y4' {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let _w' := inverse1SigmaFan 0 V E u w
    y4pFan V E (fFanPairExt 0 V E (v, w))
      = y4pFan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := h4c
  have huw'E : {u, w'} ∈ E := huw'1
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwu1
  have hinvwu : Function.invFun (fFanPairExt 0 V E) (w, u) = (v, w) := by
    rw [yk_invFunFFanPairExt_apply hfan (w, u), ite_eq_left hwu1]
    have h : sigmaFan 0 V E w u = v := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
      rwa [← hu_def] at h
    rw [h]
  have hinvvw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), ite_eq_left hd, hσvw]
  have hinvw'v : Function.invFun (fFanPairExt 0 V E) (w', v) = (u, w') := by
    rw [yk_invFunFFanPairExt_apply hfan (w', v), ite_eq_left hw'v1, hσw'v]
  change dist (fFanPairExt 0 V E (v, w)).2
      (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).1
    = dist (Function.invFun (fFanPairExt 0 V E) (v, w)).2
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1
  rw [hx0, hinvwu, hinvvw, hinvw'v]
  exact dist_comm _ _

/-! ## §2b HOL `quad_diags_imp` (`lp_main_estimate.vhl:227`) -/

/-- HOL `quad_diags_imp` (`lp_main_estimate.vhl:227`, via `v_prime4_eq` +
`e_prime` membership + `face4_eq`): on a 4-dart face, two distinct points of
`v_prime` that are not joined by an `e_prime` edge must form one of the two
diagonals `{w, σ_v w}` / `{v, σ_{w'} v}`. -/
theorem quad_diags_imp {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4)
    {a b : V3} (hab : a ≠ b)
    (ha : a ∈ vPrime_p2 V ((hypermapOfFanTl V E hfan).face (v, w)))
    (hb : b ∈ vPrime_p2 V ((hypermapOfFanTl V E hfan).face (v, w)))
    (hne : {a, b} ∉ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w))) :
    ((a, b) = (w, inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w) ∨
      (a, b) = (inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w, w)) ∨
    ((a, b) = (v, inverse1SigmaFan 0 V E w v) ∨
      (a, b) = (inverse1SigmaFan 0 V E w v, v)) := by
  classical
  set u : V3 := inverse1SigmaFan 0 V E w v with hu
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'
  obtain ⟨hFace, hwu1, huw'1, hw'v1, -, -, -, -, -, -⟩ := fan4_cycle hfan hd h4
  rw [← hu, ← hw'] at hFace
  have hvwf : (v, w) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have hwuf : (w, u) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have huw'f : (u, w') ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have hw'vf : (w', v) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have hvwE : {v, w} ∈ E := hd
  have hwuE : {w, u} ∈ E := hwu1
  have huw'E : {u, w'} ∈ E := huw'1
  have hw'vE : {w', v} ∈ E := hw'v1
  have e_vw : {v, w} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨v, w, rfl, hvwE, hvwf⟩
  have e_wv : {w, v} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_vw
  have e_wu : {w, u} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨w, u, rfl, hwuE, hwuf⟩
  have e_uw : {u, w} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_wu
  have e_uw' : {u, w'} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨u, w', rfl, huw'E, huw'f⟩
  have e_w'u : {w', u} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_uw'
  have e_w'v : {w', v} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨w', v, rfl, hw'vE, hw'vf⟩
  have e_vw' : {v, w'} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_w'v
  have haMem : a = v ∨ a = w ∨ a = u ∨ a = w' := by
    have ha' := ha
    rw [hFace] at ha'
    simp only [vPrime_p2, Set.mem_ofPred_eq] at ha'
    obtain ⟨-, y, hy⟩ := ha'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hbMem : b = v ∨ b = w ∨ b = u ∨ b = w' := by
    have hb' := hb
    rw [hFace] at hb'
    simp only [vPrime_p2, Set.mem_ofPred_eq] at hb'
    obtain ⟨-, y, hy⟩ := hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases haMem with rfl | rfl | rfl | rfl <;>
    rcases hbMem with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact Or.inl (Or.inl rfl)
    | exact Or.inl (Or.inr rfl)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact absurd e_vw hne
    | exact absurd e_wv hne
    | exact absurd e_wu hne
    | exact absurd e_uw hne
    | exact absurd e_uw' hne
    | exact absurd e_w'u hne
    | exact absurd e_w'v hne
    | exact absurd e_vw' hne

/-! ## §3 Axiom probes -/


end Kepler.Text.LP.GeoCore.Quad
end

/-! ### Section: `LpGeoQuadAtoms` -/
section
namespace Kepler.Text.LP.GeoCore.Quad

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `dih_y_imp_delta_y_nz` (HOL lp_details.hl:1348) -/

/-- HOL `dih_y_imp_delta_y_nz` (`lp_details.hl:1348`): a proper tetrahedron
(`delta4Y < 0`) with `dihY < π` has `deltaY ≠ 0`. -/
theorem dihY_imp_deltaY_ne {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1)
    (hdih : dihY y1 y2 y3 y4 y5 y6 < Real.pi)
    (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    deltaY y1 y2 y3 y4 y5 y6 ≠ 0 := by
  let _ := hy1
  intro h0
  have hdY : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = deltaY y1 y2 y3 y4 y5 y6 := rfl
  have hD4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = delta4Y y1 y2 y3 y4 y5 y6 := rfl
  have hpi : dihY y1 y2 y3 y4 y5 y6 = Real.pi := by
    unfold dihY dihXf
    rw [hdY, h0, mul_zero, Real.sqrt_zero]
    unfold atn2
    have hx0 : ¬ |(-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
        (y5 * y5) (y6 * y6)))| < 0 := not_lt.mpr (abs_nonneg _)
    rw [ite_eq_right hx0]
    have hpos : 0 < -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
        (y5 * y5) (y6 * y6)) := by rw [hD4]; linarith
    rw [ite_eq_left hpos, zero_div, Real.arctan_zero]
    ring
  linarith

/-! ## §2 Arctan Taylor kit and the eight `atn_sqrt_*` constants
(HOL `lp_details.hl:1367-1430`; D3 in `DEBT-REGISTRY.md`) -/

/-- Order-3 alternating partial of `arctan` (lower bound for `w ≥ 0`). -/
noncomputable def atnP3 (w : ℝ) : ℝ := w - w ^ 3 / 3

/-- Order-5 alternating partial (upper bound for `w ≥ 0`). -/
noncomputable def atnP5 (w : ℝ) : ℝ := w - w ^ 3 / 3 + w ^ 5 / 5

/-- Order-13 alternating partial (upper bound for `w ≥ 0`). -/
noncomputable def atnP13 (w : ℝ) : ℝ :=
  w - w ^ 3 / 3 + w ^ 5 / 5 - w ^ 7 / 7 + w ^ 9 / 9 - w ^ 11 / 11 + w ^ 13 / 13

/-- Order-21 alternating partial (upper bound for `w ≥ 0`). -/
noncomputable def atnP21 (w : ℝ) : ℝ :=
  w - w ^ 3 / 3 + w ^ 5 / 5 - w ^ 7 / 7 + w ^ 9 / 9 - w ^ 11 / 11 + w ^ 13 / 13
    - w ^ 15 / 15 + w ^ 17 / 17 - w ^ 19 / 19 + w ^ 21 / 21

private theorem atnP3_deriv (x : ℝ) :
    deriv (fun y : ℝ => atnP3 y) x = 1 - x ^ 2 := by
  unfold atnP3
  rw [show (fun y : ℝ => y - y ^ 3 / 3)
      = ((fun y : ℝ => y) - (fun y : ℝ => y ^ 3 / 3)) from rfl]
  rw [deriv_sub (by fun_prop) (by fun_prop), deriv_id'', deriv_div_const, deriv_pow_field]
  norm_num

private theorem atnP5_deriv (x : ℝ) :
    deriv (fun y : ℝ => atnP5 y) x = 1 - x ^ 2 + x ^ 4 := by
  unfold atnP5
  rw [show (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5)
      = (((fun y : ℝ => y) - (fun y : ℝ => y ^ 3 / 3)) + (fun y : ℝ => y ^ 5 / 5))
      from rfl]
  rw [deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop), deriv_id'', deriv_div_const, deriv_pow_field,
    deriv_div_const, deriv_pow_field]
  norm_num

private theorem atnP13_deriv (x : ℝ) :
    deriv (fun y : ℝ => atnP13 y) x =
      1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 := by
  unfold atnP13
  rw [show (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9
        - y ^ 11 / 11 + y ^ 13 / 13)
      = (((((((fun y : ℝ => y) - (fun y : ℝ => y ^ 3 / 3))
          + (fun y : ℝ => y ^ 5 / 5)) - (fun y : ℝ => y ^ 7 / 7))
          + (fun y : ℝ => y ^ 9 / 9)) - (fun y : ℝ => y ^ 11 / 11))
          + (fun y : ℝ => y ^ 13 / 13)) from rfl]
  rw [deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_id'', deriv_div_const, deriv_pow_field, deriv_div_const, deriv_pow_field,
    deriv_div_const, deriv_pow_field, deriv_div_const, deriv_pow_field, deriv_div_const,
      deriv_pow_field,
    deriv_div_const, deriv_pow_field]
  norm_num

private theorem atnP21_deriv (x : ℝ) :
    deriv (fun y : ℝ => atnP21 y) x =
      1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - x ^ 14 + x ^ 16
        - x ^ 18 + x ^ 20 := by
  unfold atnP21
  rw [show (fun y : ℝ => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9
        - y ^ 11 / 11 + y ^ 13 / 13 - y ^ 15 / 15 + y ^ 17 / 17 - y ^ 19 / 19
        + y ^ 21 / 21)
      = (((((((((((fun y : ℝ => y) - (fun y : ℝ => y ^ 3 / 3))
          + (fun y : ℝ => y ^ 5 / 5)) - (fun y : ℝ => y ^ 7 / 7))
          + (fun y : ℝ => y ^ 9 / 9)) - (fun y : ℝ => y ^ 11 / 11))
          + (fun y : ℝ => y ^ 13 / 13)) - (fun y : ℝ => y ^ 15 / 15))
          + (fun y : ℝ => y ^ 17 / 17)) - (fun y : ℝ => y ^ 19 / 19))
          + (fun y : ℝ => y ^ 21 / 21)) from rfl]
  rw [deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_add (by fun_prop) (by fun_prop),
    deriv_sub (by fun_prop) (by fun_prop),
    deriv_id'', deriv_div_const, deriv_pow_field, deriv_div_const, deriv_pow_field,
    deriv_div_const, deriv_pow_field, deriv_div_const, deriv_pow_field, deriv_div_const,
      deriv_pow_field,
    deriv_div_const, deriv_pow_field, deriv_div_const, deriv_pow_field, deriv_div_const,
      deriv_pow_field,
    deriv_div_const, deriv_pow_field]
  norm_num

/-- `w - w³/3 ≤ arctan w` for `w ≥ 0`. -/
theorem atan_ge_P3 (w : ℝ) (hw : 0 ≤ w) : atnP3 w ≤ Real.arctan w := by
  have hmono : Monotone (fun x : ℝ => Real.arctan x - atnP3 x) := by
    refine monotone_of_deriv_nonneg
      ((Real.differentiable_arctan.sub ?_)) (fun x => ?_)
    · exact (by unfold atnP3; fun_prop : Differentiable ℝ (fun y : ℝ => atnP3 y))
    · have hd : deriv (fun x : ℝ => Real.arctan x - atnP3 x) x
          = 1 / (1 + x ^ 2) - (1 - x ^ 2) := by
        rw [show (fun y : ℝ => Real.arctan y - atnP3 y)
            = (Real.arctan - fun y : ℝ => atnP3 y) from rfl,
          deriv_sub Real.differentiable_arctan.differentiableAt (by unfold atnP3; fun_prop),
          Real.deriv_arctan, atnP3_deriv]
      rw [hd]
      have hq : 1 / (1 + x ^ 2) - (1 - x ^ 2) = x ^ 4 / (1 + x ^ 2) := by
        field_simp
        ring
      rw [hq]
      positivity
  have h := hmono hw
  have h0 : Real.arctan 0 - atnP3 0 = 0 := by norm_num [atnP3]
  simp only [h0] at h
  linarith

/-- `arctan w ≤ w - w³/3 + w⁵/5` for `w ≥ 0`. -/
theorem atan_le_P5 (w : ℝ) (hw : 0 ≤ w) : Real.arctan w ≤ atnP5 w := by
  have hmono : Monotone (fun x : ℝ => atnP5 x - Real.arctan x) := by
    refine monotone_of_deriv_nonneg
      ((by unfold atnP5; fun_prop : Differentiable ℝ (fun y : ℝ => atnP5 y)).sub
        Real.differentiable_arctan) (fun x => ?_)
    have hd : deriv (fun x : ℝ => atnP5 x - Real.arctan x) x
        = (1 - x ^ 2 + x ^ 4) - 1 / (1 + x ^ 2) := by
      rw [show (fun y : ℝ => atnP5 y - Real.arctan y)
          = ((fun y : ℝ => atnP5 y) - Real.arctan) from rfl,
        deriv_sub (by unfold atnP5; fun_prop) Real.differentiable_arctan.differentiableAt,
        atnP5_deriv, Real.deriv_arctan]
    rw [hd]
    have hq : 1 - x ^ 2 + x ^ 4 - 1 / (1 + x ^ 2) = x ^ 6 / (1 + x ^ 2) := by
      field_simp
      ring
    rw [hq]
    positivity
  have h := hmono hw
  have h0 : atnP5 0 - Real.arctan 0 = 0 := by norm_num [atnP5]
  simp only [h0] at h
  linarith

/-- `arctan w ≤` order-13 alternating partial for `w ≥ 0`. -/
theorem atan_le_P13 (w : ℝ) (hw : 0 ≤ w) : Real.arctan w ≤ atnP13 w := by
  have hmono : Monotone (fun x : ℝ => atnP13 x - Real.arctan x) := by
    refine monotone_of_deriv_nonneg
      ((by unfold atnP13; fun_prop : Differentiable ℝ (fun y : ℝ => atnP13 y)).sub
        Real.differentiable_arctan) (fun x => ?_)
    have hd : deriv (fun x : ℝ => atnP13 x - Real.arctan x) x
        = (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12) - 1 / (1 + x ^ 2) := by
      rw [show (fun y : ℝ => atnP13 y - Real.arctan y)
          = ((fun y : ℝ => atnP13 y) - Real.arctan) from rfl,
        deriv_sub (by unfold atnP13; fun_prop) Real.differentiable_arctan.differentiableAt,
        atnP13_deriv, Real.deriv_arctan]
    rw [hd]
    have hq : 1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - 1 / (1 + x ^ 2)
        = x ^ 14 / (1 + x ^ 2) := by
      field_simp
      ring
    rw [hq]
    positivity
  have h := hmono hw
  have h0 : atnP13 0 - Real.arctan 0 = 0 := by norm_num [atnP13]
  simp only [h0] at h
  linarith

/-- `arctan w ≤` order-21 alternating partial for `w ≥ 0`. -/
theorem atan_le_P21 (w : ℝ) (hw : 0 ≤ w) : Real.arctan w ≤ atnP21 w := by
  have hmono : Monotone (fun x : ℝ => atnP21 x - Real.arctan x) := by
    refine monotone_of_deriv_nonneg
      ((by unfold atnP21; fun_prop : Differentiable ℝ (fun y : ℝ => atnP21 y)).sub
        Real.differentiable_arctan) (fun x => ?_)
    have hd : deriv (fun x : ℝ => atnP21 x - Real.arctan x) x
        = (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - x ^ 14 + x ^ 16
          - x ^ 18 + x ^ 20) - 1 / (1 + x ^ 2) := by
      rw [show (fun y : ℝ => atnP21 y - Real.arctan y)
          = ((fun y : ℝ => atnP21 y) - Real.arctan) from rfl,
        deriv_sub (by unfold atnP21; fun_prop) Real.differentiable_arctan.differentiableAt,
        atnP21_deriv, Real.deriv_arctan]
    rw [hd]
    have hq : 1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - x ^ 14 + x ^ 16
        - x ^ 18 + x ^ 20 - 1 / (1 + x ^ 2) = x ^ 22 / (1 + x ^ 2) := by
      field_simp
      ring
    rw [hq]
    positivity
  have h := hmono hw
  have h0 : atnP21 0 - Real.arctan 0 = 0 := by norm_num [atnP21]
  simp only [h0] at h
  linarith

/-- `π/4 + arctan w = arctan ((1+w)/(1-w))` for `w < 1`
(Machin-style split, via `Real.arctan_add`). -/
theorem atan_ratio_split {w : ℝ} (hw : w < 1) :
    Real.arctan ((1 + w) / (1 - w)) = Real.pi / 4 + Real.arctan w := by
  rw [← Real.arctan_one]
  rw [Real.arctan_add (x := 1) (y := w) (by simpa using hw)]
  norm_num

/-- `π/4 < 0.78539816339744830962` (from `Real.pi_lt_d20`). -/
theorem pi_div_four_lt : Real.pi / 4 < 0.78539816339744830962 := by
  have h := Real.pi_lt_d20
  linarith

private theorem sqrt_3418_lt :
    Real.sqrt 3.418 < (1 + 0.2979460) / (1 - 0.2979460) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt_38_lt :
    Real.sqrt 38.0 < (1 + 0.7208425) / (1 - 0.7208425) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt_405_lt :
    Real.sqrt 4.05 < (1 + 0.3360911) / (1 - 0.3360911) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt_29_lt :
    Real.sqrt 2.9 < (1 + 0.2600646) / (1 - 0.2600646) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt_1914_lt :
    Real.sqrt 1.914 < (1 + 0.1608887) / (1 - 0.1608887) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sqrt_68158_lt :
    Real.sqrt 6.8158 < (1 + 0.4460922) / (1 - 0.4460922) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- HOL `atn_sqrt_3418` (`lp_details.hl:1375`): `atn (√3.418) < 2.15/2`. -/
theorem atn_sqrt_3418 : Real.arctan (Real.sqrt 3.418) < 2.15 / 2 := by
  have h1 := Real.arctan_lt_arctan_iff.mpr sqrt_3418_lt
  rw [atan_ratio_split (by norm_num : (0.2979460 : ℝ) < 1)] at h1
  have hP := atan_le_P5 (0.2979460 : ℝ) (by norm_num)
  norm_num [atnP5] at hP
  have hpi := pi_div_four_lt
  linarith

/-- HOL `atn_sqrt_38` (`lp_details.hl:1383`): `atn (√38.0) < 1.41`. -/
theorem atn_sqrt_38 : Real.arctan (Real.sqrt 38.0) < 1.41 := by
  have h1 := Real.arctan_lt_arctan_iff.mpr sqrt_38_lt
  rw [atan_ratio_split (by norm_num : (0.7208425 : ℝ) < 1)] at h1
  have hP := atan_le_P21 (0.7208425 : ℝ) (by norm_num)
  norm_num [atnP21] at hP
  have hpi := pi_div_four_lt
  linarith

/-- HOL `atn_sqrt_405` (`lp_details.hl:1391`): `atn (√4.05) < 1.11`. -/
theorem atn_sqrt_405 : Real.arctan (Real.sqrt 4.05) < 1.11 := by
  have h1 := Real.arctan_lt_arctan_iff.mpr sqrt_405_lt
  rw [atan_ratio_split (by norm_num : (0.3360911 : ℝ) < 1)] at h1
  have hP := atan_le_P5 (0.3360911 : ℝ) (by norm_num)
  norm_num [atnP5] at hP
  have hpi := pi_div_four_lt
  linarith

/-- HOL `atn_sqrt_29` (`lp_details.hl:~1400`): `atn (√2.9) < 1.04`. -/
theorem atn_sqrt_29 : Real.arctan (Real.sqrt 2.9) < 1.04 := by
  have h1 := Real.arctan_lt_arctan_iff.mpr sqrt_29_lt
  rw [atan_ratio_split (by norm_num : (0.2600646 : ℝ) < 1)] at h1
  have hP := atan_le_P5 (0.2600646 : ℝ) (by norm_num)
  norm_num [atnP5] at hP
  have hpi := pi_div_four_lt
  linarith

/-- HOL `atn_sqrt_1914` (`lp_details.hl:~1409`): `atn (√1.914) < 0.945`. -/
theorem atn_sqrt_1914 : Real.arctan (Real.sqrt 1.914) < 0.945 := by
  have h1 := Real.arctan_lt_arctan_iff.mpr sqrt_1914_lt
  rw [atan_ratio_split (by norm_num : (0.1608887 : ℝ) < 1)] at h1
  have hP := atan_le_P5 (0.1608887 : ℝ) (by norm_num)
  norm_num [atnP5] at hP
  have hpi := pi_div_four_lt
  linarith

/-- HOL `atn_sqrt_68158` (`lp_details.hl:~1418`): `atn (√6.8158) < 1.205`. -/
theorem atn_sqrt_68158 : Real.arctan (Real.sqrt 6.8158) < 1.205 := by
  have h1 := Real.arctan_lt_arctan_iff.mpr sqrt_68158_lt
  rw [atan_ratio_split (by norm_num : (0.4460922 : ℝ) < 1)] at h1
  have hP := atan_le_P13 (0.4460922 : ℝ) (by norm_num)
  norm_num [atnP13] at hP
  have hpi := pi_div_four_lt
  linarith

/-- HOL `atn_sqrt_833` (`lp_details.hl:1423`): `atn (√0.833) < 0.74`
(`b < 1` branch: `π/4 - arctan u`, `u = (1-√b)/(1+√b)`). -/
theorem atn_sqrt_833 : Real.arctan (Real.sqrt 0.833) < 0.74 := by
  have hb0 : (0 : ℝ) ≤ Real.sqrt 0.833 := Real.sqrt_nonneg _
  have hb1 : Real.sqrt 0.833 < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  set u : ℝ := (1 - Real.sqrt 0.833) / (1 + Real.sqrt 0.833) with hu
  have hsplit : Real.arctan (Real.sqrt 0.833) = Real.pi / 4 - Real.arctan u := by
    have hs : (1 + (-u)) / (1 - (-u)) = Real.sqrt 0.833 := by
      rw [hu]
      have hden : Real.sqrt 0.833 + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hw1 : -u < 1 := by
      rw [hu]
      have hden : (0 : ℝ) < 1 + Real.sqrt 0.833 := by positivity
      rw [neg_lt, lt_div_iff₀ hden]
      linarith [hb0]
    rw [← hs, atan_ratio_split hw1, Real.arctan_neg]
    ring
  rw [hsplit]
  have hu_pos : 0 < u := by
    rw [hu]
    have hden : (0 : ℝ) < 1 + Real.sqrt 0.833 := by positivity
    rw [div_pos_iff]
    left
    exact ⟨by linarith, hden⟩
  have hu_hi : u ≤ 0.045654 := by
    rw [hu, div_le_iff₀ (by positivity)]
    have hlo : (0.91268 : ℝ) ≤ Real.sqrt 0.833 :=
      Real.le_sqrt_of_sq_le (by norm_num : (0.91268 : ℝ) ^ 2 ≤ 0.833)
    linarith [hlo]
  have hu_lo : 0.0456486 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    have hhi : Real.sqrt 0.833 ≤ 0.9126883368 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 0.9126883368)]
      norm_num
    linarith
  have hP := atan_ge_P3 u (le_of_lt hu_pos)
  have h3u : u ^ 3 ≤ (0.045654 : ℝ) ^ 3 := by
    have h2 : u * u ≤ 0.045654 * 0.045654 :=
      mul_le_mul hu_hi hu_hi hu_pos.le (by norm_num)
    calc u ^ 3 = u * u * u := by ring
      _ ≤ 0.045654 * 0.045654 * u := mul_le_mul_of_nonneg_right h2 hu_pos.le
      _ ≤ 0.045654 * 0.045654 * 0.045654 :=
        mul_le_mul_of_nonneg_left hu_hi (by norm_num)
      _ = 0.045654 ^ 3 := by ring
  have hnum : (0.0456486 : ℝ) - 0.045654 ^ 3 / 3 ≤ atnP3 u := by
    unfold atnP3
    linarith [h3u, hu_lo]
  have harc : (0.0456 : ℝ) ≤ Real.arctan u := by linarith
  have hpi := pi_div_four_lt
  linarith

/-! ## §3 `lindihpi_lt_y_small` bridge (HOL `lp_details.hl:1296-1347`) -/

/-- `dihY = arctan (√(4·y1²·Δy)/Δ4)` when `Δy ≥ 0`, `Δ4 > 0`
(the `lindihpi_lt_y_small` sign branch). -/
theorem dihY_eq_atan_div {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1)
    (hd : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) (hd4 : 0 < delta4Y y1 y2 y3 y4 y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 =
      Real.arctan (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
        / delta4Y y1 y2 y3 y4 y5 y6) := by
  have hdY : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = deltaY y1 y2 y3 y4 y5 y6 := rfl
  have hD4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = delta4Y y1 y2 y3 y4 y5 y6 := rfl
  unfold dihY dihXf atn2
  rw [hdY, hD4]
  set S := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) with hS
  set C := delta4Y y1 y2 y3 y4 y5 y6 with hC
  have hC0 : 0 < C := hd4
  have hSq : (0 : ℝ) ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by positivity
  by_cases hlt : |(-C)| < S
  · rw [ite_eq_left hlt]
    have hCS : 0 < C / S := by
      have hSpos : 0 < S := by
        have : |(-C)| < S := hlt
        rw [abs_neg, abs_of_pos hC0] at this
        linarith
      exact div_pos hC0 hSpos
    have hinv : (C / S)⁻¹ = S / C := by
      have hSpos : 0 < S := by
        have : |(-C)| < S := hlt
        rw [abs_neg, abs_of_pos hC0] at this
        linarith
      field_simp
    have harc : Real.arctan (S / C) = Real.pi / 2 - Real.arctan (C / S) := by
      rw [← hinv, Real.arctan_inv_of_pos hCS]
    rw [show Real.arctan (-C / S) = -Real.arctan (C / S) by
      rw [show -C / S = -(C / S) by ring, Real.arctan_neg]]
    rw [harc]
    ring
  · rw [ite_eq_right hlt]
    have hneg : ¬ (0 < -C) := by linarith
    rw [ite_eq_right hneg]
    have hyneg : (-C) < 0 := by linarith
    rw [ite_eq_left hyneg]
    have harc : Real.arctan (S / (-C)) = - Real.arctan (S / C) := by
      rw [show S / (-C) = -(S / C) by ring, Real.arctan_neg]
    rw [harc]
    ring

/-- HOL `lindihpi_lt_y_small` (`lp_details.hl:1296`), Lean form:
`4·x1Δy < b·Δ4² ↔ dihY < atan(√b)` for `Δy ≥ 0`, `Δ4 > 0`. -/
theorem dihY_lt_atn_sqrt_iff {b y1 y2 y3 y4 y5 y6 : ℝ} (hb : 0 < b) (hy1 : 0 < y1)
    (hd : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) (hd4 : 0 < delta4Y y1 y2 y3 y4 y5 y6) :
    (4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
        < b * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6 ↔
      dihY y1 y2 y3 y4 y5 y6 < Real.arctan (Real.sqrt b)) := by
  have hx1 : Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
      = y1 * y1 * deltaY y1 y2 y3 y4 y5 y6 := rfl
  have hd4s : Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6
      = delta4Y y1 y2 y3 y4 y5 y6 ^ 2 := rfl
  have hquot := dihY_eq_atan_div hy1 hd hd4
  rw [hx1, hd4s]
  set S := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) with hS
  set C := delta4Y y1 y2 y3 y4 y5 y6 with hC
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hC0 : 0 < C := hd4
  have hSsq : S ^ 2 = 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by
    rw [hS, Real.sq_sqrt]
    positivity
  have hbc : 0 < Real.sqrt b * C :=
    mul_pos (Real.sqrt_pos.mpr hb) hC0
  have hbc2 : (Real.sqrt b * C) ^ 2 = b * C ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
  have hdih : dihY y1 y2 y3 y4 y5 y6 = Real.arctan (S / C) := by
    rw [hquot]
  rw [hdih, Real.arctan_lt_arctan_iff]
  constructor
  · intro h
    -- forward: 4·y1²·Δ < b·C² ⟹ S/C < √b
    have hA : S ^ 2 < (Real.sqrt b * C) ^ 2 := by
      rw [hSsq, hbc2, mul_assoc]
      exact h
    have h1 : S < Real.sqrt b * C := by
      by_contra hle
      push Not at hle
      have : (Real.sqrt b * C) ^ 2 ≤ S ^ 2 := by
        simpa [sq] using mul_self_le_mul_self hbc.le hle
      linarith
    rw [div_lt_iff₀ hC0]
    linarith
  · intro h
    -- backward: S/C < √b ⟹ 4·y1²·Δ < b·C²
    have h1 : S < Real.sqrt b * C := by
      rw [div_lt_iff₀ hC0] at h
      linarith
    have hA : S ^ 2 < (Real.sqrt b * C) ^ 2 := by
      simpa [sq] using mul_self_lt_mul_self hS0 h1
    rw [hSsq, hbc2] at hA
    linarith [hA]

private theorem sq_box_bounds {a b y : ℝ} (ha : 0 ≤ a) (hy : a ≤ y ∧ y ≤ b) :
    a * a ≤ y * y ∧ y * y ≤ b ^ 2 := by
  have hy0 : 0 ≤ y := le_trans ha hy.1
  rw [sq]
  exact ⟨mul_le_mul hy.1 hy.1 ha hy0, mul_le_mul hy.2 hy.2 hy0 (le_trans hy0 hy.2)⟩

private theorem sq_box_bounds_2h0 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 2 * h0) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ ((2 : ℝ) * h0) ^ 2 := by
  have hs := sq_box_bounds (by norm_num) hy
  exact ⟨by linarith, hs.2⟩

/-! ## §4 C2: `quad_3862621143_revised_wlog` (HOL `lp_details.hl:1548-1731`) -/

/-- HOL `quad_3862621143_revised_wlog`: the 9-variable quad-cluster disjunction
(atom port; `quad_nonlinear_v10` = the 17 registered rows of `hlpineq`). -/
theorem quad3862621143RevisedWlog (hlpineq : Kepler.Assembly.LpIneqs) :
    ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
      (3.01 ≤ y0 ∧ y0 ≤ 4 * h0) →
      (2 ≤ y1 ∧ y1 ≤ 2 * h0) → (2 ≤ y2 ∧ y2 ≤ 2 * h0) →
      (2 ≤ y3 ∧ y3 ≤ 2 * h0) → (2 ≤ y5 ∧ y5 ≤ 2 * h0) →
      (2 ≤ y6 ∧ y6 ≤ 2 * h0) → (2 ≤ y7 ∧ y7 ≤ 2 * h0) →
      (2 ≤ y8 ∧ y8 ≤ 2 * h0) → (2 ≤ y9 ∧ y9 ≤ 2 * h0) →
      (taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5 < 0.206 ∨
       taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5
         - 0.453 * (dihY y1 y2 y7 y9 y0 y6 + dihY y1 y3 y7 y8 y0 y5) + 0.777 > 0 ∨
       deltaY y1 y2 y7 y9 y0 y6 < 0 ∨ deltaY y1 y3 y7 y8 y0 y5 < 0 ∨
       dihY y1 y3 y7 y8 y0 y5 < dihY y1 y2 y7 y9 y0 y6) := by
  intro y0 y1 y2 y3 y5 y6 y7 y8 y9 h0b h1b h2b h3b h5b h6b h7b h8b h9b
  set t1 : ℝ := taum y1 y2 y7 y9 y0 y6 with ht1
  set t2 : ℝ := taum y1 y3 y7 y8 y0 y5 with ht2
  set d1 : ℝ := dihY y1 y2 y7 y9 y0 y6 with hd1
  set d2 : ℝ := dihY y1 y3 y7 y8 y0 y5 with hd2
  set e1 : ℝ := deltaY y1 y2 y7 y9 y0 y6 with he1
  set e2 : ℝ := deltaY y1 y3 y7 y8 y0 y5 with he2
  have hy1 : 0 < y1 := by linarith [h1b.1]
  by_cases hA : t1 + t2 < 0.206
  · exact Or.inl hA
  by_cases hS : d1 + d2 ≤ 2.15
  · exact Or.inr (Or.inl (by
      have ht : 0.206 ≤ t1 + t2 := not_lt.mp hA
      linarith))
  push Not at hS
  by_cases hC : e1 < 0
  · exact Or.inr (Or.inr (Or.inl hC))
  by_cases hE : e2 < 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))
  by_cases hO : d2 < d1
  · exact Or.inr (Or.inr (Or.inr (Or.inr hO)))
  push Not at hC hE hO
  -- hA : 0.206 ≤ t1+t2, hS : 2.15 < d1+d2, hC : 0 ≤ e1, hE : 0 ≤ e2, hO : d1 ≤ d2
  -- JNTEFVP (126) for both triples: delta4Y > 0
  have hy1sq : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h1b
  have hy2sq : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h2b
  have hy3sq : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h3b
  have hy5sq : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h5b
  have hy6sq : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h6b
  have hy7sq : (4 : ℝ) ≤ y7 * y7 ∧ y7 * y7 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h7b
  have hy8sq : (4 : ℝ) ≤ y8 * y8 ∧ y8 * y8 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h8b
  have hy9sq : (4 : ℝ) ≤ y9 * y9 ∧ y9 * y9 ≤ ((2 : ℝ) * h0) ^ 2 := sq_box_bounds_2h0 h9b
  have hy0sq : (8 : ℝ) ≤ y0 * y0 ∧ y0 * y0 ≤ ((4 : ℝ) * h0) ^ 2 :=
    let hs := sq_box_bounds (by norm_num) h0b
    ⟨le_trans (by norm_num) hs.1, hs.2⟩
  have h126 := (hlpineq "JNTEFVP 1" (by decide) : Kepler.Assembly.lpIneqStatement_126)
  have hJ1raw := h126 (y1 * y1) (y7 * y7) (y2 * y2) (y9 * y9) (y6 * y6) (y0 * y0)
    hy1sq hy7sq hy2sq hy9sq hy6sq hy0sq
  have hJ2raw := h126 (y1 * y1) (y7 * y7) (y3 * y3) (y8 * y8) (y5 * y5) (y0 * y0)
    hy1sq hy7sq hy3sq hy8sq hy5sq hy0sq
  have hperm1 : deltaX4 (y1 * y1) (y7 * y7) (y2 * y2) (y9 * y9) (y6 * y6) (y0 * y0)
      = deltaX4 (y1 * y1) (y2 * y2) (y7 * y7) (y9 * y9) (y0 * y0) (y6 * y6) := by
    unfold deltaX4; ring
  have hperm2 : deltaX4 (y1 * y1) (y7 * y7) (y3 * y3) (y8 * y8) (y5 * y5) (y0 * y0)
      = deltaX4 (y1 * y1) (y3 * y3) (y7 * y7) (y8 * y8) (y0 * y0) (y5 * y5) := by
    unfold deltaX4; ring
  have hJ1 : 0 < delta4Y y1 y2 y7 y9 y0 y6 := by
    rw [show delta4Y y1 y2 y7 y9 y0 y6
        = deltaX4 (y1 * y1) (y2 * y2) (y7 * y7) (y9 * y9) (y0 * y0) (y6 * y6)
        from rfl, ← hperm1]
    exact hJ1raw
  have hJ2 : 0 < delta4Y y1 y3 y7 y8 y0 y5 := by
    rw [show delta4Y y1 y3 y7 y8 y0 y5
        = deltaX4 (y1 * y1) (y3 * y3) (y7 * y7) (y8 * y8) (y0 * y0) (y5 * y5)
        from rfl, ← hperm2]
    exact hJ2raw
  -- atom applications: T1 = (y1,y2,y7,y9,y0,y6), T2 = (y1,y3,y7,y8,y0,y5)
  by_cases hy039 : 3.9 < y0
  · -- branch 1: y0 > 3.9, atoms 105 (b = 3.418)
    have h105 := (hlpineq "8425800388" (by decide) : Kepler.Assembly.lpIneqStatement_105)
    have hb105_1 : (4 * Kepler.Assembly.x1DeltaY y1 y2 y7 y9 y0 y6
          < 3.418 * Kepler.Assembly.delta4SquaredY y1 y2 y7 y9 y0 y6)
        ∨ deltaY y1 y2 y7 y9 y0 y6 < 0 :=
      h105 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨le_of_lt hy039, h0b.2⟩ h6b
    have hd105_1 : d1 < Real.arctan (Real.sqrt 3.418) := by
      rcases hb105_1 with hlt | hδ
      · have := (dihY_lt_atn_sqrt_iff (b := 3.418) (by norm_num) hy1 hC hJ1).mp hlt
        simpa [← hd1] using this
      · exact absurd hδ (not_lt.mpr hC)
    have hd105_2 : d2 < Real.arctan (Real.sqrt 3.418) := by
      have hb105_2 := h105 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨le_of_lt hy039, h0b.2⟩ h5b
      rcases hb105_2 with hlt | hδ
      · have := (dihY_lt_atn_sqrt_iff (b := 3.418) (by norm_num) hy1 hE hJ2).mp hlt
        simpa [← hd2] using this
      · exact absurd hδ (not_lt.mpr hE)
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_3418]
  push Not at hy039
  -- branch 2..5: y0 ≤ 3.9, atoms 104 (b = 38.0)
  have h104 := (hlpineq "3253650737" (by decide) : Kepler.Assembly.lpIneqStatement_104)
  have hd104_1 : d1 < Real.arctan (Real.sqrt 38.0) := by
    have hlt := h104 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b
    have := (dihY_lt_atn_sqrt_iff (b := 38.0) (by norm_num) hy1 hC hJ1).mp hlt
    simpa [← hd1] using this
  have hd104_2 : d2 < Real.arctan (Real.sqrt 38.0) := by
    have hlt := h104 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b
    have := (dihY_lt_atn_sqrt_iff (b := 38.0) (by norm_num) hy1 hE hJ2).mp hlt
    simpa [← hd2] using this
  by_cases hd111 : 1.11 < d1
  · -- branch 2: atom 103 (b = 4.05, taum > 0.501/2) on both triples
    have h103 := (hlpineq "6723997360" (by decide) : Kepler.Assembly.lpIneqStatement_103)
    have ht103_1 : t1 > 0.501 / 2 := by
      rcases h103 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b with hlt | ht
      · have hlt' : d1 < Real.arctan (Real.sqrt 4.05) := by
          have := (dihY_lt_atn_sqrt_iff (b := 4.05) (by norm_num) hy1 hC hJ1).mp hlt
          simpa [← hd1] using this
        linarith [atn_sqrt_405]
      · simpa [← ht1] using ht
    have ht103_2 : t2 > 0.501 / 2 := by
      rcases h103 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b with hlt | ht
      · have hlt' : d2 < Real.arctan (Real.sqrt 4.05) := by
          have := (dihY_lt_atn_sqrt_iff (b := 4.05) (by norm_num) hy1 hE hJ2).mp hlt
          simpa [← hd2] using this
        linarith [atn_sqrt_405, hd111, hO]
      · simpa [← ht2] using ht
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_38]
  push Not at hd111
  -- hd111 : d1 ≤ 1.11; hS : 2.15 < d1+d2 -> 1.04 < d2
  have hd104a : 1.04 < d2 := by linarith
  -- atom 102 (b = 2.9, taum > 0.21) on T2
  have ht102_2 : t2 > 0.21 := by
    have h102 := (hlpineq "1968758929" (by decide) : Kepler.Assembly.lpIneqStatement_102)
    rcases h102 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b with hlt | ht
    · have hlt' : d2 < Real.arctan (Real.sqrt 2.9) := by
        have := (dihY_lt_atn_sqrt_iff (b := 2.9) (by norm_num) hy1 hE hJ2).mp hlt
        simpa [← hd2] using this
      linarith [atn_sqrt_29]
    · simpa [← ht2] using ht
  by_cases hd945 : 0.945 < d1
  · -- branch 3: atom 101 (b = 1.914, taum > 0.155) on T1
    have ht101_1 : t1 > 0.155 := by
      have h101 := (hlpineq "6404645741" (by decide) : Kepler.Assembly.lpIneqStatement_101)
      rcases h101 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b with hlt | ht
      · have hlt' : d1 < Real.arctan (Real.sqrt 1.914) := by
          have := (dihY_lt_atn_sqrt_iff (b := 1.914) (by norm_num) hy1 hC hJ1).mp hlt
          simpa [← hd1] using this
        linarith [atn_sqrt_1914]
      · simpa [← ht1] using ht
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_38]
  push Not at hd945
  -- hd945 : d1 ≤ 0.945; hS -> 1.205 < d2
  have hd105b : 1.205 < d2 := by linarith
  -- atom 100 (b = 6.8158, taum > 0.316) on T2
  have ht100_2 : t2 > 0.316 := by
    have h100 := (hlpineq "2513405547" (by decide) : Kepler.Assembly.lpIneqStatement_100)
    rcases h100 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b with hlt | ht
    · have hlt' : d2 < Real.arctan (Real.sqrt 6.8158) := by
        have := (dihY_lt_atn_sqrt_iff (b := 6.8158) (by norm_num) hy1 hE hJ2).mp hlt
        simpa [← hd2] using this
      linarith [atn_sqrt_68158]
    · simpa [← ht2] using ht
  by_cases hd074 : 0.74 < d1
  · -- branch 4: atom 099 (b = 0.833, taum > -0.026) on T1
    have ht099_1 : t1 > -0.026 := by
      have h099 := (hlpineq "8293089898" (by decide) : Kepler.Assembly.lpIneqStatement_099)
      rcases h099 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b with hlt | ht
      · have hlt' : d1 < Real.arctan (Real.sqrt 0.833) := by
          have := (dihY_lt_atn_sqrt_iff (b := 0.833) (by norm_num) hy1 hC hJ1).mp hlt
          simpa [← hd1] using this
        linarith [atn_sqrt_833]
      · simpa [← ht1] using ht
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_38]
  push Not at hd074
  -- branch 5: d1 ≤ 0.74 and d2 < atn(√38) < 1.41 -> d1+d2 < 2.15, contradiction
  exfalso
  linarith [atn_sqrt_38]

/-! ## §5 C3: `quad_3862621143_revised` (HOL `lp_details.hl:1732-1768`) -/

/-- HOL `quad_3862621143_revised`: the 9-variable disjunction WITHOUT the
wlog ordering disjunct (drop of (e) by the swap `y2↔y3, y5↔y6, y8↔y9`). -/
theorem quad3862621143Revised (hlpineq : Kepler.Assembly.LpIneqs) :
    ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
      (3.01 ≤ y0 ∧ y0 ≤ 4 * h0) →
      (2 ≤ y1 ∧ y1 ≤ 2 * h0) → (2 ≤ y2 ∧ y2 ≤ 2 * h0) →
      (2 ≤ y3 ∧ y3 ≤ 2 * h0) → (2 ≤ y5 ∧ y5 ≤ 2 * h0) →
      (2 ≤ y6 ∧ y6 ≤ 2 * h0) → (2 ≤ y7 ∧ y7 ≤ 2 * h0) →
      (2 ≤ y8 ∧ y8 ≤ 2 * h0) → (2 ≤ y9 ∧ y9 ≤ 2 * h0) →
      (taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5 < 0.206 ∨
       taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5
         - 0.453 * (dihY y1 y2 y7 y9 y0 y6 + dihY y1 y3 y7 y8 y0 y5) + 0.777 > 0 ∨
       deltaY y1 y2 y7 y9 y0 y6 < 0 ∨ deltaY y1 y3 y7 y8 y0 y5 < 0) := by
  intro y0 y1 y2 y3 y5 y6 y7 y8 y9 h0b h1b h2b h3b h5b h6b h7b h8b h9b
  by_cases hO : dihY y1 y3 y7 y8 y0 y5 < dihY y1 y2 y7 y9 y0 y6
  · -- swap: apply wlog at (y0,y1,y3,y2,y6,y5,y7,y9,y8); its ordering disjunct is `d1 < d2`, false
    have h := quad3862621143RevisedWlog hlpineq y0 y1 y3 y2 y6 y5 y7 y9 y8
      h0b h1b h3b h2b h6b h5b h7b h9b h8b
    rcases h with h | h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; linarith
  · -- original wlog; its ordering disjunct is `d2 < d1`, false
    have h := quad3862621143RevisedWlog hlpineq y0 y1 y2 y3 y5 y6 y7 y8 y9
      h0b h1b h2b h3b h5b h6b h7b h8b h9b
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hO

/-! ## §6 `atn_sqrt_39609` and C1: `quad_4240815464_a` (HOL `lp_details.hl:1367/1431`) -/

/-- `dihY` is invariant under `(2 3)(5 6)` (HOL `Nonlinear_lemma.dih_y_sym`;
local re-proof, same template as `LpGeoBody96Base.dihY_sym23_local`). -/
theorem dihY_sym23_local (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ => by
    simp only [deltaX]; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ => by
    simp only [deltaX4]; ring
  change dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
      = dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

/-- HOL `atn_sqrt_39609` (`lp_details.hl:1367`): `1.621 < π - atan(√396.09)`
(= `π/2 + atan((√b)⁻¹)`; rational sandwich `u = (√b)⁻¹ ∈ [0.0502461, 0.0502462]`
via `√b ∈ [19.902005, 19.90203]`, Taylor lower bound `atan_ge_P3`, `pi_gt_d20`). -/
theorem atn_sqrt_39609 : (1.621 : ℝ) < Real.pi - Real.arctan (Real.sqrt 396.09) := by
  have hb : 0 < Real.sqrt 396.09 := Real.sqrt_pos.mpr (by norm_num)
  have hrew : Real.pi - Real.arctan (Real.sqrt 396.09)
      = Real.pi / 2 + Real.arctan ((Real.sqrt 396.09)⁻¹) := by
    have := Real.arctan_inv_of_pos hb
    linarith
  rw [hrew]
  have hu_lo : (0.0502461 : ℝ) ≤ (Real.sqrt 396.09)⁻¹ := by
    rw [show (Real.sqrt 396.09)⁻¹ = 1 / Real.sqrt 396.09 from (one_div _).symm]
    rw [le_div_iff₀ hb]
    have hle : Real.sqrt 396.09 ≤ 19.90203 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 19.90203)]
      norm_num
    calc (0.0502461 : ℝ) * Real.sqrt 396.09
        ≤ 0.0502461 * 19.90203 := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ ≤ 1 := by norm_num
  have hu_hi : (Real.sqrt 396.09)⁻¹ ≤ 0.0502462 := by
    rw [show (Real.sqrt 396.09)⁻¹ = 1 / Real.sqrt 396.09 from (one_div _).symm]
    rw [div_le_iff₀ hb]
    have hge : (19.902005 : ℝ) ≤ Real.sqrt 396.09 :=
      Real.le_sqrt_of_sq_le (by norm_num : (19.902005 : ℝ) ^ 2 ≤ 396.09)
    calc (1 : ℝ) ≤ 0.0502462 * 19.902005 := by norm_num
      _ ≤ 0.0502462 * Real.sqrt 396.09 := mul_le_mul_of_nonneg_left hge (by norm_num)
  have hu_pos : 0 ≤ (Real.sqrt 396.09)⁻¹ := by positivity
  have hP := atan_ge_P3 ((Real.sqrt 396.09)⁻¹) hu_pos
  have hnum : (0.0502461 : ℝ) - 0.0502462 ^ 3 / 3 ≤ atnP3 ((Real.sqrt 396.09)⁻¹) := by
    unfold atnP3
    have h3 : ((Real.sqrt 396.09)⁻¹) ^ 3 ≤ (0.0502462 : ℝ) ^ 3 := by
      have h2 : (Real.sqrt 396.09)⁻¹ * (Real.sqrt 396.09)⁻¹
          ≤ 0.0502462 * 0.0502462 :=
        mul_le_mul hu_hi hu_hi hu_pos (by norm_num)
      calc ((Real.sqrt 396.09)⁻¹) ^ 3 = (Real.sqrt 396.09)⁻¹ * (Real.sqrt 396.09)⁻¹
            * (Real.sqrt 396.09)⁻¹ := by ring
        _ ≤ 0.0502462 * 0.0502462 * (Real.sqrt 396.09)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 hu_pos
        _ ≤ 0.0502462 * 0.0502462 * 0.0502462 :=
          mul_le_mul_of_nonneg_left hu_hi (by norm_num)
        _ = 0.0502462 ^ 3 := by ring
    linarith [hu_lo, h3]
  have harc : (0.0502038 : ℝ) ≤ Real.arctan ((Real.sqrt 396.09)⁻¹) := by linarith
  have hpi := Real.pi_gt_d20
  linarith

/-- HOL `quad_4240815464_a` (`lp_details.hl:1431`): the `dart_std4` quad-cluster
disjunction (9-variable atom port from the registered rows of `hlpineq`). -/
theorem quad4240815464A (hlpineq : Kepler.Assembly.LpIneqs) :
    ∀ y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ,
      (2 ≤ y1 ∧ y1 ≤ 2 * h0) → (2 ≤ y2 ∧ y2 ≤ 2 * h0) →
      (2 ≤ y3 ∧ y3 ≤ 2 * h0) → (2 * h0 ≤ y4 ∧ y4 ≤ 4.37) →
      (2 ≤ y5 ∧ y5 ≤ 2 * h0) → (2 ≤ y6 ∧ y6 ≤ 2 * h0) →
      (2 ≤ y7 ∧ y7 ≤ 2 * h0) → (2 ≤ y8 ∧ y8 ≤ 2 * h0) →
      (2 ≤ y9 ∧ y9 ≤ 2 * h0) →
      (tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 < 0.206 ∨
       y2 + y3 < y4 ∨
       tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 + 0.7573 * dihY y1 y2 y3 y4 y5 y6
         - 1.433 > 0 ∨
       deltaY y1 y2 y3 y4 y5 y6 < 0) := by
  intro y1 y2 y3 y4 y5 y6 y7 y8 y9 h1b h2b h3b h4b h5b h6b h7b h8b h9b
  set tq : ℝ := tauq y1 y2 y3 y4 y5 y6 y7 y8 y9 with htq
  set t1 : ℝ := taum y1 y2 y3 y4 y5 y6 with ht1
  set t2 : ℝ := taum y7 y2 y3 y4 y8 y9 with ht2
  set dh : ℝ := dihY y1 y2 y3 y4 y5 y6 with hdh_def
  set dl : ℝ := deltaY y1 y2 y3 y4 y5 y6 with hdl
  have htq12 : tq = t1 + t2 := by
    change tauq y1 y2 y3 y4 y5 y6 y7 y8 y9
      = taum y1 y2 y3 y4 y5 y6 + taum y7 y2 y3 y4 y8 y9
    rfl
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  have h4h0 : (4 : ℝ) * h0 = 5.04 := by change (4 : ℝ) * 1.26 = 5.04; norm_num
  have hy1 : 0 < y1 := by linarith [h1b.1]
  by_cases ha : tq < 0.206
  · exact Or.inl ha
  by_cases hb : y2 + y3 < y4
  · exact Or.inr (Or.inl hb)
  by_cases hc : tq + 0.7573 * dh - 1.433 > 0
  · exact Or.inr (Or.inr (Or.inl hc))
  by_cases hd : dl < 0
  · exact Or.inr (Or.inr (Or.inr hd))
  push Not at ha hb hc hd
  by_cases hdh161 : 1.621 ≤ dh
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  push Not at hdh161
  have hkey : delta4Y y1 y2 y3 y4 y5 y6 < 0 →
      ¬(4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
        < 396.09 * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6) := by
    intro h4 hlt
    have hne : deltaY y1 y2 y3 y4 y5 y6 ≠ 0 :=
      dihY_imp_deltaY_ne hy1 (by linarith [hdh161, Real.pi_gt_three]) h4
    have hpos : 0 < deltaY y1 y2 y3 y4 y5 y6 := lt_of_le_of_ne hd (Ne.symm hne)
    have hsq : (Real.sqrt 396.09) ^ 2 = 396.09 := Real.sq_sqrt (by norm_num)
    have hlt' : 4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
        < (Real.sqrt 396.09) ^ 2
          * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6 := by
      rw [hsq]; exact hlt
    have harc : Real.pi - Real.arctan (Real.sqrt 396.09) < dh := by
      have hmi := (mi_lindihpi_gt_y (a := Real.sqrt 396.09) hy1
        (Real.sqrt_pos.mpr (by norm_num)) hpos h4).mpr ?_
      · simpa [← hdh_def] using hmi
      · simpa only [Kepler.Assembly.x1DeltaY, Kepler.Assembly.delta4SquaredY] using hlt'
    linarith [atn_sqrt_39609]
  by_cases hy436 : 3.36 ≤ y4
  · have h000 := (hlpineq "6184614449" (by decide) : Kepler.Assembly.lpIneqStatement_000)
    have hδ4 : delta4Y y1 y2 y3 y4 y5 y6 < 0 :=
      h000 y1 y2 y3 y4 y5 y6 h1b h2b h3b
        ⟨by linarith, by linarith [h4b.2, h4h0]⟩ h5b h6b
    have h115 := (hlpineq "6078657299" (by decide) : Kepler.Assembly.lpIneqStatement_115)
    rcases h115 y1 y2 y3 y4 y5 y6 h1b h2b h3b
      ⟨hy436, by linarith [h4b.2, h4h0]⟩ h5b h6b with hlt | hδ
    · exact absurd hlt (hkey hδ4)
    · exact absurd hδ (not_lt.mpr hd)
  push Not at hy436
  by_cases hy4301 : y4 ≤ 3.01
  · have h4box : (2.52 : ℝ) ≤ y4 ∧ y4 ≤ 3.01 :=
      ⟨by linarith [h4b.1, hh0], hy4301⟩
    by_cases h23 : y2 < y3
    · -- rotated orientation
      have hA : t1 + 0.7573 * dh - 1.433
          > -(0.10 - 0.0011 + 0.115 * (y2 - 2) + 0.135 * (y3 - 2)) := by
        have h108 := (hlpineq "2608321088x" (by decide) :
          Kepler.Assembly.lpIneqStatement_108)
        rcases h108 y1 y3 y2 y4 y6 y5 h1b h3b h2b h4box h6b h5b with h | h | h
        · have ht := (taum_sym2 y1 y3 y2 y4 y6 y5).2
          have hd23 := dihY_sym23_local y1 y2 y3 y4 y5 y6
          rw [ht, ← hd23, ← ht1, ← hdh_def] at h
          linarith
        · have hd23 : dihY y1 y3 y2 y4 y6 y5
              = dihY y1 y2 y3 y4 y5 y6 := (dihY_sym23_local y1 y2 y3 y4 y5 y6).symm
          rw [hd23, ← hdh_def] at h
          linarith
        · linarith
      have hB : t2 > 0.10 - 0.0011 + 0.115 * (y2 - 2) + 0.135 * (y3 - 2) := by
        have h109 := (hlpineq "1611600345x" (by decide) :
          Kepler.Assembly.lpIneqStatement_109)
        rcases h109 y7 y3 y2 y4 y9 y8 h7b h3b h2b h4box h9b h8b with h | h
        · have ht := (taum_sym2 y7 y2 y3 y4 y8 y9).2
          rw [← ht, ← ht2] at h
          exact h
        · linarith
      exact Or.inr (Or.inr (Or.inl (by rw [htq12]; linarith)))
    · push Not at h23
      have hA : t1 + 0.7573 * dh - 1.433
          > -(0.10 - 0.0011 + 0.115 * (y3 - 2) + 0.135 * (y2 - 2)) := by
        have h108 := (hlpineq "2608321088x" (by decide) :
          Kepler.Assembly.lpIneqStatement_108)
        rcases h108 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h | h
        · rw [← ht1, ← hdh_def] at h; linarith
        · rw [← hdh_def] at h; linarith
        · linarith
      have hB : t2 > 0.10 - 0.0011 + 0.115 * (y3 - 2) + 0.135 * (y2 - 2) := by
        have h109 := (hlpineq "1611600345x" (by decide) :
          Kepler.Assembly.lpIneqStatement_109)
        rcases h109 y7 y2 y3 y4 y8 y9 h7b h2b h3b h4box h8b h9b with h | h
        · rw [← ht2] at h; exact h
        · linarith
      exact Or.inr (Or.inr (Or.inl (by rw [htq12]; linarith)))
  · push Not at hy4301
    have h4box : (3.01 : ℝ) ≤ y4 ∧ y4 ≤ 3.36 := ⟨le_of_lt hy4301, le_of_lt hy436⟩
    have hyx : Kepler.Text.yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ 2) 4 4)
        y1 y2 y3 y4 y5 y6
        = Kepler.Text.yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ 2) 4 4)
          y7 y2 y3 y4 y8 y9 := rfl
    by_cases h98 : 98 < Kepler.Text.yOfX
        (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ 2) 4 4) y1 y2 y3 y4 y5 y6
    · have h112 := (hlpineq "5429228381" (by decide) :
        Kepler.Assembly.lpIneqStatement_112)
      have ht2b : t2 > -0.07 := by
        rcases h112 y7 y2 y3 y4 y8 y9 h7b h2b h3b h4box h8b h9b with h | h
        · rw [← ht2] at h; exact h
        · rw [← hyx] at h; linarith
      have h111 := (hlpineq "3508342905" (by decide) :
        Kepler.Assembly.lpIneqStatement_111)
      have ht1b : t1 > 1.433 - 0.7573 * dh + 0.07 := by
        rcases h111 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h
        · rw [← ht1, ← hdh_def] at h; linarith
        · exact absurd h (not_lt.mpr (le_of_lt h98))
      exact Or.inr (Or.inr (Or.inl (by rw [htq12]; linarith)))
    · push Not at h98
      have h114 := (hlpineq "8384429938" (by decide) :
        Kepler.Assembly.lpIneqStatement_114)
      have hδ4 : delta4Y y1 y2 y3 y4 y5 y6 < 0 := by
        rcases h114 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h
        · exact absurd h (not_lt.mpr h98)
        · exact h
      have h113 := (hlpineq "9893763499" (by decide) :
        Kepler.Assembly.lpIneqStatement_113)
      have hlt : 4 * Kepler.Assembly.x1DeltaY y1 y2 y3 y4 y5 y6
          < 396.09 * Kepler.Assembly.delta4SquaredY y1 y2 y3 y4 y5 y6 := by
        rcases h113 y1 y2 y3 y4 y5 y6 h1b h2b h3b h4box h5b h6b with h | h
        · exact h
        · exact absurd h (not_lt.mpr h98)
      exact absurd hlt (hkey hδ4)


end Kepler.Text.LP.GeoCore.Quad
end
