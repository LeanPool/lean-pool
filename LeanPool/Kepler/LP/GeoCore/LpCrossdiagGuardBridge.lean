/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpFanAzimKit, LpFanDeleteKit, LpFanAzimSumDelete, LpCrossdiagFanSupply,
-- LpCrossdiagGuardBridge
module

public import LeanPool.Kepler.LP.GeoCore.LpModelSatXPerimZ
public import LeanPool.Kepler.LP.M25.DeltaY3
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Text.Local.DihedralBridge
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import LeanPool.Kepler.Text.Trig.EulerAtn2Kit

/-! ### Section: `LpFanAzimKit` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.FanAzimKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `ys_fan_eq` (HOL lp_ineqs_proofs2-compiled.hl:150) -/

/--
Flyspeck references: `ys_fan_eq`, `lp_ineqs_proofs2-compiled.hl:150`, `(v,w)`.
Flyspeck references: `v,w ∈ dart1_of_fan`, `ys_eq`.
(`lp_ineqs_proofs:2187`) Same statement, which is transposed only by crossdiag kit.
-/
theorem ysFan_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {v w : V3} (hvw : (v, w) ∈
  dart1OfFan V E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧
      y6Fan (v, w) = dist v w :=
  ys_eq hfan hvw

/--
HOL `ys_fan_eq` projector (dart variable for crossdiag consumption).
-/
theorem ysFan_eq' {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈
  dart1OfFan V E) :
    y1Fan d = ‖d.1‖ ∧ y2Fan d = ‖d.2‖ ∧
      y3Fan V E d = ‖sigmaFan 0 V E d.1 d.2‖ ∧
      y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) ∧
      y5Fan V E d = dist d.1 (sigmaFan 0 V E d.1 d.2) ∧
      y6Fan d = dist d.1 d.2 :=
  ys_eq_alt hfan hd

/-! ## §2 `dih_y` / `dih_v` range pieces -/

/--
`atn2 a b ≤ π` (`atn2` four branches per branch; `Kepler.Text.atn2`
= sphere.hl:48-52).
-/
theorem atn2_le_pi (a b : ℝ) : atn2 a b ≤ Real.pi := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · have h := Real.arctan_lt_pi_div_two (b / a)
    linarith [Real.pi_pos]
  · have h := Real.neg_pi_div_two_lt_arctan (a / b)
    linarith
  · have h := Real.neg_pi_div_two_lt_arctan (a / b)
    linarith [Real.pi_pos]
  · exact le_refl _

/-- `dih_x ≤ 3π/2`(`dih_x = π/2 + atn2`,sphere.hl:153). -/
theorem dihXf_le_three_halves_pi (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 ≤ 3 * Real.pi / 2 := by
  unfold dihXf
  have h := atn2_le_pi (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
    (-(deltaX4 x1 x2 x3 x4 x5 x6))
  linarith

/--
`dih_y ≤ 3π/2 < 2π`(HOL `dih_y` = `dih_x` at squared lengths,sphere.hl:159).
The `CARD ≤ 1` branch, or `2π` branch, covers `azim_fan`.
-/
theorem dihY_le_three_halves_pi (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 ≤ 3 * Real.pi / 2 :=
  dihXf_le_three_halves_pi (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6)

/--
`dih_y ≤ 2π` (the weakness of the previous one, direct feed to `azim_fan` 's 2-ton branch).
-/
theorem dihY_le_two_pi (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 ≤ 2 * Real.pi := by
  have h := dihY_le_three_halves_pi y1 y2 y3 y4 y5 y6
  have hp := Real.pi_pos
  linarith

/--
`dih_v ≤ π` (`dih_v = arcV 0 ...`, `arcV` is `arccos`; flyspeck.ml:2995).
-/
theorem dihV_le_pi (a b c d : V3) : dihV a b c d ≤ Real.pi := by
  unfold dihV arcV
  dsimp only
  exact Real.arccos_le_pi _

/-! ## §3 `dih_y_le_azim_dart` (HOL lp_ineqs_proofs2-compiled.hl:210) -/

/--
HOL `dih_y_le_azim_dart`(`lp_ineqs_proofs2-compiled.hl:210`):
`d ∈ dart1_of_fan` on `dih_y(y1..y6) ≤ azim_dart d`.

Proof route (constructed with HOL, deconverted from `azim_dart_eq_azim_fan`):
1. `ys_fan_eq` converts y1..y6 into `dist 0 ·`/`dist · ·`;
2. `DIHV_EQ_DIH_Y_4PT_B` to `dihV 0 v w w' = dih_y(ys)` (`w' = σ_v w`);
Two `¬Collinear` from the side of `fan6`, `{v,w}`, `{v,w'}`);
3. `azim_fan` Branch:
-`CARD > 1`: `azim = azim 0 v w w'`; `azim < π` while `azim_dihv_same`
Flyspeck references: `azim = dihV`, `π ≤ azim`, `dihV ≤ π ≤ azim`.
- Otherwise, `azim_dart = 2π`, quenched by `dih_y ≤ 3π/2 < 2π`.
-/
theorem dihY_le_azimDart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    dihY (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d) (y5Fan V E d)
        (y6Fan d) ≤ azimDart V E d := by
  obtain ⟨v, w⟩ := d
  have hfan6 : fan6 0 V E := hfan.2.2.2.2.1
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := ys_eq hfan hd
  have hvw : v ≠ w := edge_ne_of_fan hfan hd
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v w hfan).mp hd
  set w' : V3 := sigmaFan 0 V E v w with hw'
  have hw'S : w' ∈ setOfEdge v V E := sigma_fan_in_setOfEdge hfan hwS
  have hwpair : {v, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w' hfan).mpr hw'S
  have hnc1 : ¬ Collinear3 0 v w := by
    simpa [Collinear3] using hfan6 {v, w} hd
  have hnc2 : ¬ Collinear3 0 v w' := by
    simpa [Collinear3] using hfan6 {v, w'} hwpair
  -- `dih_y(ys) = dihV 0 v w w'`
  have hdist0 : ∀ x : V3, dist 0 x = ‖x‖ := fun x => by
    rw [dist_eq_norm, zero_sub, norm_neg]
  have hdihY : dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w))
      (y4pFan V E (v, w)) (y5Fan V E (v, w)) (y6Fan (v, w))
      = dihV 0 v w w' := by
    rw [DIHV_EQ_DIH_Y_4PT_B 0 v w w' hnc1 hnc2, hy1, hy2, hy3, hy4, hy5, hy6]
    simp only [hdist0]
  -- Two branches of `azim_dart`
  have hdart : azimDart V E (v, w) =
      if 1 < (setOfEdge v V E).ncard then azim 0 v w w' else 2 * Real.pi := by
    rw [azimDart, ite_eq_right (show ¬ ((v, w).1 = (v, w).2) from hvw)]
    rfl
  rw [hdart]
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · rw [ite_eq_left hcard]
    by_cases hpi : azim 0 v w w' < Real.pi
    · rw [azim_dihv_same hnc1 hnc2 hpi, hdihY]
    · calc dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w))
            (y4pFan V E (v, w)) (y5Fan V E (v, w)) (y6Fan (v, w))
          = dihV 0 v w w' := hdihY
        _ ≤ Real.pi := dihV_le_pi 0 v w w'
        _ ≤ azim 0 v w w' := (not_lt.mp hpi)
  · rw [ite_eq_right hcard]
    calc dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w))
          (y4pFan V E (v, w)) (y5Fan V E (v, w)) (y6Fan (v, w))
        ≤ 2 * Real.pi := dihY_le_two_pi _ _ _ _ _ _


end Kepler.Text.LP.GeoCore.FanAzimKit
end

/-! ### Section: `LpFanDeleteKit` -/
section
namespace Kepler.Text.LP.GeoCore.FanDeleteKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Unfolding Equations (`rfl`; All Parameters Explicit for Targeted `rw`) -/

theorem azimFan_eq (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    azimFan x V E v w =
      if 1 < (setOfEdge v V E).ncard then azim x v w (sigmaFan x V E v w)
      else 2 * Real.pi := rfl

theorem azimDart_eq (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    azimDart V E d = if d.1 = d.2 then 2 * Real.pi else azimFan 0 V E d.1 d.2 :=
  rfl

/--
Flyspeck references: `azimDart`.
-/
theorem azimDart_eq_of_card {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {d : V3 × V3} (hne :
  d.1 ≠ d.2)
    (hcard : 1 < (setOfEdge d.1 V E).ncard) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  let _ := hfan
  rw [azimDart_eq V E d, ite_eq_right hne]
  rw [azimFan_eq 0 V E d.1 d.2, ite_eq_left hcard]

theorem sigmaFan_eq (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) :
    sigmaFan x V E v u =
      if setOfEdge v V E = {u} then u
      else Classical.epsilon (fun w => w ∈ setOfEdge v V E ∧ w ≠ u ∧
        ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u w ≤ azim x v u w1) :=
  rfl

/-! ## §1 `fan_delete_edge` (HOL :257) -/

/--
HOL `fan_delete_edge`(`lp_ineqs_proofs2-compiled.hl:257`):
The deletion of one side is still the FAN (the six combinations of `FAN`, one by one).
-/
theorem fanDeleteEdge {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) (e : Set V3) : FAN
  x V (E \ {e}) := by
  obtain ⟨hsub, hgraph, hfan1, hfan2, hfan6, hfan7⟩ := hfan
  refine ⟨?_, ?_, hfan1, hfan2, ?_, ?_⟩
  · intro v hv
    obtain ⟨s, hs, hvs⟩ := Set.mem_sUnion.mp hv
    exact hsub (Set.mem_sUnion.mpr ⟨s, hs.1, hvs⟩)
  · intro e' he'
    exact hgraph e' he'.1
  · intro e' he'
    exact hfan6 e' he'.1
  · intro e1 he1 e2 he2
    exact hfan7 e1 (he1.imp_left fun h => h.1) e2 (he2.imp_left fun h => h.1)

/--
`fan_delete_edge` is a paired font (HOL call point `E DELETE {v,w}`).
-/
theorem fanDeleteEdge_pair {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) (v w : V3) :
    FAN x V (E \ {{v, w}}) :=
  fanDeleteEdge hfan {v, w}

/-! ## §2 `set_of_edge` Edge-Deletion Laws (HOL :264/:273/:283) -/

/--
`{v,x} = {v,w}` to `x = w` during `v ≠ w`.
-/
private theorem pair_eq_snd {v x w : V3} (hvw : v ≠ w)
    (h : ({v, x} : Set V3) = {v, w}) : x = w := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · exact absurd h1 hvw

/-- HOL `set_of_edge_delete_eq`(`lp_ineqs_proofs2-compiled.hl:264`). -/
theorem setOfEdge_delete_eq {V : Set V3} {E : Set (Set V3)} {v w : V3} (hvw : v ≠ w) :
    setOfEdge v V (E \ {{v, w}}) = setOfEdge v V E \ {w} := by
  ext x
  constructor
  · intro hx
    rw [setOfEdge] at hx ⊢
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
    exact ⟨⟨hx.1.1, hx.2⟩, fun hxw => hx.1.2 (by rw [hxw])⟩
  · intro hx
    rw [setOfEdge] at hx ⊢
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
    exact ⟨⟨hx.1.1, fun heq => hx.2 (pair_eq_snd hvw heq)⟩, hx.1.2⟩

/--
HOL `set_of_edge_delete_eq2`(`lp_ineqs_proofs2-compiled.hl:273`):
`v,w ∈ dart1` at `set_of_edge v V E = w INSERT (set_of_edge v V (E DELETE {v,w}))`.
-/
theorem setOfEdge_delete_insert {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) {v w :
  V3}
    (hvw : (v, w) ∈ dart1OfFan V E) :
    setOfEdge v V E = insert w (setOfEdge v V (E \ {{v, w}})) := by
  have hne : v ≠ w := edge_ne_of_fan hfan hvw
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hvw
  rw [setOfEdge_delete_eq hne]
  ext z
  constructor
  · intro hz
    by_cases hzw : z = w
    · exact Or.inl hzw
    · exact Or.inr ⟨hz, hzw⟩
  · rintro (rfl | ⟨hz, -⟩)
    · exact hwS
    · exact hz

/-- HOL `card_set_of_edge_delete`(`lp_ineqs_proofs2-compiled.hl:283`). -/
theorem ncard_setOfEdge_delete {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) {v w :
  V3}
    (hvw : (v, w) ∈ dart1OfFan V E) :
    (setOfEdge v V E).ncard = (setOfEdge v V (E \ {{v, w}})).ncard + 1 := by
  have hne : v ≠ w := edge_ne_of_fan hfan hvw
  have hnot : w ∉ setOfEdge v V (E \ {{v, w}}) := by
    intro h
    exact h.1.2 (Set.mem_singleton {v, w})
  have hfinE : (setOfEdge v V E).Finite :=
    remark_finite_fan1 v V E hfan.2.2.1.1
  have hfin : (setOfEdge v V (E \ {{v, w}})).Finite := by
    rw [setOfEdge_delete_eq hne]
    exact hfinE.subset Set.sdiff_subset
  rw [setOfEdge_delete_insert hfan hvw, Set.ncard_insert_of_notMem hnot hfin]

/-! ## §3 `azim_sum_sigma_fan` (HOL :218) + 2-Cycle Exclusion -/

/--
HOL `azim_sum_sigma_fan`(`lp_ineqs_proofs2-compiled.hl:218`):
Flyspeck references: `x ∈ set_of_edge w V E`, `x ≠ v`, `σ_w v`.
Flyspeck references: `x = σ_w v`, `azim w' w' = 0`, `azim_self`.
-/
theorem azim_sum_sigmaFan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) (v w : V3)
    (hvw : (v, w) ∈ dart1OfFan V E) {x : V3}
    (hx : x ∈ setOfEdge w V E) (hxv : x ≠ v) :
    azim 0 w v x
      = azim 0 w v (sigmaFan 0 V E w v) + azim 0 w (sigmaFan 0 V E w v) x := by
  set w' : V3 := sigmaFan 0 V E w v with hw'
  have hwvE : {w, v} ∈ E := by
    have h : ({v, w} : Set V3) ∈ E := hvw
    rwa [Set.pair_comm] at h
  have hwvS : v ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w v hfan).mp hwvE
  have hw'S : w' ∈ setOfEdge w V E := sigma_fan_in_setOfEdge hfan hwvS
  have hww'E : {w, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mpr hw'S
  have hxE : {w, x} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w x hfan).mpr hx
  by_cases hxw' : x = w'
  · subst hxw'
    rw [azim_self 0 w w', add_zero]
  · by_cases hsing : setOfEdge w V E = {v}
    · exfalso
      have hxv' : x = v := by
        have hmem : x ∈ ({v} : Set V3) := hsing ▸ hx
        exact Set.mem_singleton_iff.mp hmem
      exact hxv hxv'
    · have hmin : azim 0 w v w' ≤ azim 0 w v x :=
        (SIGMA_FAN hsing hfan hwvS).2.2 x hx hxv
      exact sum2_azim_fan hfan hwvE hww'E hxE hmin

/--
Strict base figure for third neighbour: `2 < ncard S` exists at the time of `z ∈ S`, `z ≠ x,y`.
-/
private theorem exists_third_neighbor {V : Set V3} {E : Set (Set V3)} (_hfan : FAN 0 V E) {b x y :
  V3}
    (_hx : x ∈ setOfEdge b V E) (_hy : y ∈ setOfEdge b V E) (hxy : x ≠ y)
    (hcard : 2 < (setOfEdge b V E).ncard) :
    ∃ z ∈ setOfEdge b V E, z ≠ x ∧ z ≠ y := by
  by_contra h
  push Not at h
  have hsub : setOfEdge b V E ⊆ ({x, y} : Set V3) := by
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · have hzy : z = y := h z hz hzx
      simp [hzy]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite ({x, y} : Set V3))
  have h2 : ({x, y} : Set V3).ncard ≤ 2 := by
    rw [Set.ncard_pair hxy]
  exact absurd (le_trans hle h2) (Nat.not_le.mpr hcard)

/--
No 2- Loop: `σ_b x = y`, `σ_b y = x` (`x ≠ y`) Neighbourhood base number does not exceed 2.
Proof: 3rd Neighbourhood `z` Two previous `sum2_azim_fan` + complementary angle `azim_compl`
Got to `azim x z = 2π + azim x z`.
-/
theorem sigma_no_two_cycle {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {b x y : V3}
    (hx : x ∈ setOfEdge b V E) (hy : y ∈ setOfEdge b V E) (hxy : x ≠ y)
    (h1 : sigmaFan 0 V E b x = y) (h2 : sigmaFan 0 V E b y = x) :
    (setOfEdge b V E).ncard ≤ 2 := by
  by_contra hle
  push Not at hle
  obtain ⟨z, hzS, hzx, hzy⟩ := exists_third_neighbor hfan hx hy hxy hle
  have hne_x : setOfEdge b V E ≠ {x} := by
    intro h
    have h1c : (setOfEdge b V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt (Nat.lt_trans (by norm_num) hle))
  have hne_y : setOfEdge b V E ≠ {y} := by
    intro h
    have h1c : (setOfEdge b V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt (Nat.lt_trans (by norm_num) hle))
  have hmin1 : azim 0 b x y ≤ azim 0 b x z := by
    rw [← h1]
    exact (SIGMA_FAN hne_x hfan hx).2.2 z hzS hzx
  have hmin2 : azim 0 b y x ≤ azim 0 b y z := by
    rw [← h2]
    exact (SIGMA_FAN hne_y hfan hy).2.2 z hzS hzy
  have hbx : {b, x} ∈ E := (properties_of_setOfEdge_fan 0 V E b x hfan).mpr hx
  have hby : {b, y} ∈ E := (properties_of_setOfEdge_fan 0 V E b y hfan).mpr hy
  have hbz : {b, z} ∈ E := (properties_of_setOfEdge_fan 0 V E b z hfan).mpr hzS
  have hs1 := sum2_azim_fan hfan hbx hby hbz hmin1
  have hs2 := sum2_azim_fan hfan hby hbx hbz hmin2
  have hnc_x : ¬ Collinear3 0 b x := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {b, x} hbx
  have hnc_y : ¬ Collinear3 0 b y := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {b, y} hby
  have hne0 : azim 0 b x y ≠ 0 := by
    intro h0
    exact hxy (unique_azim0_point_fan hfan hbx hby h0)
  have hcomp := azim_compl hnc_x hnc_y
  rw [ite_eq_right hne0] at hcomp
  linarith [Real.pi_pos]

/-! ## §4 `sigma_fan_delete1` (HOL :293) -/

/--
The limited collection of `ncard ≤ 1` with `v` is `{v}`.
-/
theorem eq_singleton_of_ncard_le_one {s : Set V3} {v : V3}
    (hv : v ∈ s) (hfin : s.Finite) (h : s.ncard ≤ 1) : s = {v} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hv, ?_⟩
  intro z hz
  by_contra hzv
  have hsub : ({v, z} : Set V3) ⊆ s := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hv
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hz
  have hle := Set.ncard_le_ncard hsub hfin
  have h2 : ({v, z} : Set V3).ncard = 2 := Set.ncard_pair (Ne.symm hzv)
  rw [h2] at hle
  exact absurd (le_trans hle h) (by norm_num)


end Kepler.Text.LP.GeoCore.FanDeleteKit
end

/-! ### Section: `LpFanAzimSumDelete` -/
section
namespace Kepler.Text.LP.GeoCore.FanDeleteKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/--
Flyspeck references: `azim 0 a b c ≠ 0`, `unique_azim0_point_fan`.
-/
private theorem azim_ne_zero_of_fan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {a b c : V3}
    (hab : {a, b} ∈ E) (hac : {a, c} ∈ E) (hbc : b ≠ c) :
    azim 0 a b c ≠ 0 := by
  intro h0
  exact hbc (unique_azim0_point_fan hfan hab hac h0)

/--
HOL `sigma_fan_delete1`(`lp_ineqs_proofs2-compiled.hl:293`):
Delete the side after the `{w, σ_w v}` while `v,w ∈ dart1`, `CARD (set_of_edge w V E) > 1`
(i) `σ_{E2}(w,v) = σ_E(w, σ_E(w,v))`;
(ii) The remaining neighbourhood, `x ≠ v`, remains unchanged.
-/
theorem sigmaFanDelete1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {v w : V3}
    (hvw : (v, w) ∈ dart1OfFan V E) (hcard : 1 < (setOfEdge w V E).ncard) :
    sigmaFan 0 V (E \ {{w, sigmaFan 0 V E w v}}) w v
        = sigmaFan 0 V E w (sigmaFan 0 V E w v) ∧
      ∀ x ∈ setOfEdge w V (E \ {{w, sigmaFan 0 V E w v}}), x ≠ v →
        sigmaFan 0 V (E \ {{w, sigmaFan 0 V E w v}}) w x
          = sigmaFan 0 V E w x := by
  set w' : V3 := sigmaFan 0 V E w v with hw'
  set E2 : Set (Set V3) := E \ {{w, w'}} with hE2
  have hwvE : {w, v} ∈ E := by
    have h : ({v, w} : Set V3) ∈ E := hvw
    rwa [Set.pair_comm] at h
  have hwvS : v ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w v hfan).mp hwvE
  have hw'S0 : w' ∈ setOfEdge w V E := by
    rw [hw']
    exact sigma_fan_in_setOfEdge hfan hwvS
  have hww'E : {w, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mpr hw'S0
  have hww'Dart : (w, w') ∈ dart1OfFan V E := hww'E
  have hw'S : w' ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mp hww'E
  have hfan2 : FAN 0 V E2 := fanDeleteEdge_pair hfan w w'
  have hS2 : setOfEdge w V E2 = setOfEdge w V E \ {w'} := setOfEdge_delete_eq
    (edge_ne_of_fan hfan hww'E)
  have hneS : setOfEdge w V E ≠ {v} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hneS' : setOfEdge w V E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  obtain ⟨-, hw'ne_v, -⟩ := SIGMA_FAN hneS hfan hwvS
  have hvS2 : v ∈ setOfEdge w V E2 := by
    rw [hS2]
    exact ⟨hwvS, by
      simp only [Set.mem_singleton_iff]
      rw [hw']
      exact Ne.symm hw'ne_v⟩
  have h2card : (setOfEdge w V E).ncard = (setOfEdge w V E2).ncard + 1 :=
    ncard_setOfEdge_delete hfan hww'Dart
  have hfinS2 : (setOfEdge w V E2).Finite := by
    rw [hS2]
    exact (remark_finite_fan1 w V E hfan.2.2.1.1).subset Set.sdiff_subset
  -- S = visible shape for {v, w'} (S2 = {v})
  have hSeven_of : setOfEdge w V E2 = {v} -> setOfEdge w V E = {v, w'} := by
    intro hS2eq
    have hins := setOfEdge_delete_insert hfan hww'Dart
    rw [← hE2] at hins
    rw [hins, hS2eq]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  -- <unk>E(w') = v (double-shot +(v) = w'; S2 = {v}
  have hw''v_of : setOfEdge w V E2 = {v} -> sigmaFan 0 V E w w' = v := by
    intro hS2eq
    have hSeven := hSeven_of hS2eq
    obtain ⟨-, -, hsurj⟩ := sigma_bijOn hfan hwvS
    obtain ⟨a, haS, haeq⟩ := hsurj hwvS
    have ha : a = v ∨ a = w' := by
      rw [hSeven] at haS
      simpa using haS
    rcases ha with h | h
    · rw [h] at haeq
      exact (hw'ne_v haeq).elim
    · rw [h] at haeq
      exact haeq
  refine ⟨?_, ?_⟩
  · set w'' : V3 := sigmaFan 0 V E w w' with hw''
    have hw''S : w'' ∈ setOfEdge w V E := sigma_fan_in_setOfEdge hfan hw'S
    have hw''ne_w' : w'' ≠ w' := (SIGMA_FAN hneS' hfan hw'S).2.1
    have hww''E : {w, w''} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E w w'' hfan).mpr hw''S
    by_cases hS2eq : setOfEdge w V E2 = {v}
    · -- Decay: S2 = {v}, both equal v
      have hL : sigmaFan 0 V E2 w v = v := by
        rw [sigmaFan_eq 0 V E2 w v, ite_eq_left hS2eq]
      have hw''v' : w'' = v := hw''v_of hS2eq
      rw [hL, hw''v']
    · -- Non-degradable: w''is the next border of v in E2
      have hS2ge : 2 ≤ (setOfEdge w V E2).ncard := by
        by_contra h
        have hlt : (setOfEdge w V E2).ncard < 2 := Nat.lt_of_not_le h
        exact hS2eq (eq_singleton_of_ncard_le_one hvS2 hfinS2
          (Nat.lt_succ_iff.mp hlt))
      have hw''v : w'' ≠ v := by
        intro hEq
        have hle2 : (setOfEdge w V E).ncard ≤ 2 :=
          sigma_no_two_cycle hfan hwvS hw'S (Ne.symm hw'ne_v) hw'.symm hEq
        have hb1 : (setOfEdge w V E2).ncard + 1 ≤ 2 := by
          rw [← h2card]
          exact hle2
        have hb : (setOfEdge w V E2).ncard ≤ 1 := Nat.succ_le_succ_iff.mp hb1
        exact absurd hS2ge (Nat.not_le.mpr (Nat.lt_succ_iff.mpr hb))
      have hw''S2 : w'' ∈ setOfEdge w V E2 := by
        rw [hS2]
        exact ⟨hw''S, by
          simp only [Set.mem_singleton_iff]
          exact hw''ne_w'⟩
      refine UNIQUE_SIGMA_FAN hS2eq hfan2 hvS2 hw''S2 hw''v ?_
      intro z hzS2 hzv
      have hzS : z ∈ setOfEdge w V E := (by
        rw [hS2] at hzS2
        exact hzS2.1)
      have hzw' : z ≠ w' := (by
        rw [hS2] at hzS2
        exact hzS2.2)
      have hs_z : azim 0 w v z
          = azim 0 w v w' + azim 0 w w' z :=
        azim_sum_sigmaFan hfan v w hvw hzS hzv
      have hs_w : azim 0 w v w''
          = azim 0 w v w' + azim 0 w w' w'' :=
        azim_sum_sigmaFan hfan v w hvw hw''S hw''v
      have hmin2 : azim 0 w w' w'' ≤ azim 0 w w' z :=
        (SIGMA_FAN hneS' hfan hw'S).2.2 z hzS hzw'
      linarith
  · intro x hxS2 hxv
    have hxS : x ∈ setOfEdge w V E := (by
      rw [hS2] at hxS2
      exact hxS2.1)
    have hneSx : setOfEdge w V E ≠ {x} := by
      intro h
      have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
      exact absurd h1c (Nat.ne_of_gt hcard)
    obtain ⟨hyS, hyne_x, hymin⟩ := SIGMA_FAN hneSx hfan hxS
    have hyne_w' : sigmaFan 0 V E w x ≠ w' := by
      intro hEq
      have hxe : x = v := mono_sigma_fan hfan hxS hwvS (hEq.trans hw'.symm)
      exact hxv hxe
    have hyS2 : sigmaFan 0 V E w x ∈ setOfEdge w V E2 := by
      rw [hS2]
      exact ⟨hyS, by
        simp only [Set.mem_singleton_iff]
        exact hyne_w'⟩
    have hneS2x : setOfEdge w V E2 ≠ {x} := by
      intro h
      have hvmem : v ∈ ({x} : Set V3) := h ▸ hvS2
      exact hxv (Set.mem_singleton_iff.mp hvmem).symm
    refine UNIQUE_SIGMA_FAN hneS2x hfan2 hxS2 hyS2 hyne_x ?_
    intro z hzS2 hzx
    have hzS : z ∈ setOfEdge w V E := (by
      rw [hS2] at hzS2
      exact hzS2.1)
    exact hymin z hzS hzx
/--
Hol `azim_dart_sum_delete` (`lp_ineqs_proofs2-compiled.hl:354`)
Flyspeck references: `w'`, `E2`, `w' = σ_w v`, `E2 = E DELETE {w,w'}`.
`(w,v)`'s `azim_dart` equals the sum of the two branches.
-/
theorem azimDartSumDelete_core {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {v w w' : V3}
    {E2 : Set (Set V3)} (hE2 : E2 = E \ {{w, w'}})
    (hvw : (v, w) ∈ dart1OfFan V E) (hcard : 1 < (setOfEdge w V E).ncard)
    (hw' : w' = sigmaFan 0 V E w v) :
    azimDart V E2 (w, v)
      = azimDart V E (w, v) + azimDart V E (w, w') := by
  set w'' : V3 := sigmaFan 0 V E w w' with hw''
  have hwvE : {w, v} ∈ E := by
    have h : ({v, w} : Set V3) ∈ E := hvw
    rwa [Set.pair_comm] at h
  have hwvS : v ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w v hfan).mp hwvE
  have hw'S0 : w' ∈ setOfEdge w V E := by
    rw [hw']
    exact sigma_fan_in_setOfEdge hfan hwvS
  have hww'E : {w, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mpr hw'S0
  have hww'Dart : (w, w') ∈ dart1OfFan V E := hww'E
  have hwv : w ≠ v := edge_ne_of_fan hfan hwvE
  have hww' : w ≠ w' := edge_ne_of_fan hfan hww'E
  have hw'S : w' ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mp hww'E
  have hw''S : w'' ∈ setOfEdge w V E := sigma_fan_in_setOfEdge hfan hw'S
  have hneS : setOfEdge w V E ≠ {v} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hneS' : setOfEdge w V E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  obtain ⟨-, hw'ne_v, hw'min⟩ := SIGMA_FAN hneS hfan hwvS
  have hw''ne_w' : w'' ≠ w' := (SIGMA_FAN hneS' hfan hw'S).2.1
  have hS2 : setOfEdge w V E2 = setOfEdge w V E \ {w'} := by
    rw [hE2]
    exact setOfEdge_delete_eq hww'
  have hfan2 : FAN 0 V E2 := by
    rw [hE2]
    exact fanDeleteEdge_pair hfan w w'
  have hfinE : (setOfEdge w V E).Finite :=
    remark_finite_fan1 w V E hfan.2.2.1.1
  have hfinS2 : (setOfEdge w V E2).Finite := by
    rw [hS2]
    exact hfinE.subset Set.sdiff_subset
  have hvS2 : v ∈ setOfEdge w V E2 := by
    rw [hS2]
    exact ⟨hwvS, by
      simp only [Set.mem_singleton_iff]
      rw [hw']
      exact Ne.symm hw'ne_v⟩
  -- 3 expansions of azim_dart
  have hA : azimDart V E (w, v) = azim 0 w v w' := by
    have h := azimDart_eq_of_card hfan (d := (w, v)) hwv hcard
    simpa only [← hw'] using h
  have hB : azimDart V E (w, w') = azim 0 w w' w'' := by
    have h := azimDart_eq_of_card hfan (d := (w, w')) hww' hcard
    simpa only [← hw''] using h
  have hnc_wv : ¬ Collinear3 0 w v := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {w, v} hwvE
  have hnc_ww' : ¬ Collinear3 0 w w' := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {w, w'} hww'E
  have hvw' : v ≠ w' := by
    intro hEq
    have h2 : sigmaFan 0 V E w w' = w' := by
      rw [hEq] at hw'
      exact hw'.symm
    exact hw''ne_w' (by rw [hw'']; exact h2)
  have hne0 : azim 0 w v w' ≠ 0 :=
    azim_ne_zero_of_fan hfan hwvE hww'E hvw'
  -- S = {v, w'}/ _E(w') = v degradation tool
  have hSeven_of : setOfEdge w V E2 = {v} -> setOfEdge w V E = {v, w'} := by
    intro hS2eq
    have hins := setOfEdge_delete_insert hfan hww'Dart
    rw [← hE2] at hins
    rw [hins, hS2eq]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hw''v_of : setOfEdge w V E2 = {v} -> sigmaFan 0 V E w w' = v := by
    intro hS2eq
    have hSeven := hSeven_of hS2eq
    obtain ⟨-, -, hsurj⟩ := sigma_bijOn hfan hwvS
    obtain ⟨a, haS, haeq⟩ := hsurj hwvS
    have ha : a = v ∨ a = w' := by
      rw [hSeven] at haS
      simpa using haS
    rcases ha with h | h
    · rw [h] at haeq
      exact (hw'ne_v haeq).elim
    · rw [h] at haeq
      exact haeq
  by_cases hcard2 : 1 < (setOfEdge w V E2).ncard
  · --  Non-degradable branch
    have hL0 : azimDart V E2 (w, v) = azim 0 w v (sigmaFan 0 V E2 w v) := by
      have h := azimDart_eq_of_card hfan2 (d := (w, v)) hwv hcard2
      simpa only using h
    have hσ1 : sigmaFan 0 V E2 w v = w'' := by
      rw [hE2]
      have h := (sigmaFanDelete1 hfan hvw hcard).1
      rw [← hw'] at h
      rw [hw'']
      exact h
    have hneS2v : setOfEdge w V E2 ≠ {v} := by
      intro h
      have h1c : (setOfEdge w V E2).ncard = 1 := by rw [h, Set.ncard_singleton]
      exact absurd h1c (Nat.ne_of_gt hcard2)
    have hw''ne_v : w'' ≠ v := by
      rw [← hσ1]
      exact (SIGMA_FAN hneS2v hfan2 hvS2).2.1
    rw [hL0, hσ1, hA, hB]
    have hww''E : {w, w''} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E w w'' hfan).mpr hw''S
    have hle : azim 0 w v w' ≤ azim 0 w v w'' := by
      have h := hw'min w'' hw''S hw''ne_v
      rwa [← hw'] at h
    exact sum2_azim_fan hfan hwvE hww'E hww''E hle
  · -- Degenerated branch: E2 Neighbourhood = {v}, S = {v, w'}, <unk>E(w') = v, both of which are 2 kilos
    have hcard2le : (setOfEdge w V E2).ncard ≤ 1 := Nat.le_of_not_gt hcard2
    have hS2eq : setOfEdge w V E2 = {v} :=
      eq_singleton_of_ncard_le_one hvS2 hfinS2 hcard2le
    have hw''v : sigmaFan 0 V E w w' = v := hw''v_of hS2eq
    have hL : azimDart V E2 (w, v) = 2 * Real.pi := by
      rw [azimDart_eq V E2 (w, v),
        ite_eq_right (show ¬ ((w, v).1 = (w, v).2) from hwv)]
      rw [azimFan_eq 0 V E2 (w, v).1 (w, v).2, ite_eq_right
        (show ¬ 1 < (setOfEdge (w, v).1 V E2).ncard from hcard2)]
    have hw''vv : w'' = v := by
      rw [hw'']
      exact hw''v
    rw [hL, hA, hB, hw''vv]
    have hcomp := azim_compl hnc_wv hnc_ww'
    rw [ite_eq_right hne0] at hcomp
    linarith

/--
HOL `azim_dart_sum_delete`(`lp_ineqs_proofs2-compiled.hl:354`,
`let w' = sigma_fan …` font.
-/
theorem azimDartSumDelete {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {v w : V3}
    (hvw : (v, w) ∈ dart1OfFan V E) (hcard : 1 < (setOfEdge w V E).ncard) :
    azimDart V (E \ {{w, sigmaFan 0 V E w v}}) (w, v)
      = azimDart V E (w, v) + azimDart V E (w, sigmaFan 0 V E w v) :=
  azimDartSumDelete_core (w' := sigmaFan 0 V E w v)
    (E2 := E \ {{w, sigmaFan 0 V E w v}}) hfan rfl hvw hcard rfl



end Kepler.Text.LP.GeoCore.FanDeleteKit
end

/-! ### Section: `LpCrossdiagFanSupply` -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

attribute [local instance] Classical.propDecidable

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.FanAzimKit
open Kepler.Text.LP.GeoCore.FanDeleteKit

/-! ## §1 Unfolding Equations for `eFanPairExt` / `fFanPairExt` (`rfl`) -/

theorem eFanPairExt_eq' (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    eFanPairExt V E d = if d ∈ dart1OfFan V E then (d.2, d.1) else d := by
  classical
  rfl

theorem fFanPairExt_eq' (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    fFanPairExt x V E d =
      if d ∈ dart1OfFan V E then (d.2, inverseSigmaFan x V E d.2 d.1) else d := by
  classical
  rfl

/-! ## §2 Numeric Core (`dih_y` Inequality of HOL `Ineq 1085358243`) -/

/--
** `crossdiag` numeric core**: HOL `crossdiag_fan`
`Ineq.getexact "1085358243"` numeric variable (`s ≥ 0`), written on
Flyspeck references: `dih_y`, `d = g (dk 3 i)`, `d2 = f (e d)`, `d' = f⁻¹ d`.
`E2 = E DELETE {d.1, d.2}`.

Flyspeck references: `r = min (y4'_fan E2 d2) 3`, `y4' ≤ 3`.
box); this core keeps the original `y4' E2 d2` - by `dih_y_mono_p22`
(`LocalAuto22.lean:5136`, POSSIBLE) and `min ≤ y4'` can be launched from a `r`-shaped certificate
(`delta_y`) The two prerequisites are given on the fan by the same paragraph of `deltaY_pos_apex`.
Numerical certificate body
Not in this case.
-/
def CrossdiagNumCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    dihY (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4pFan ctx.V
          (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
          (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
      - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
      + 0.49688 *
          (y2Fan (fFanPairExt 0 ctx.V ctx.E
              (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
            + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
            + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
            + y6Fan (fFanPairExt 0 ctx.V ctx.E
                (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) - 8)
      - (y4Fan ctx.V ctx.E
          (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
            (ctx.g (dk ctx.gdata 3 i))) - sqrt8)

/-! ## §3 Reduction of `CrossdiagFanCore` to the Numeric Core -/

/--
** `crossdiag` fan core supply**: `CrossdiagNumCore` <unk>`CrossdiagFanCore`
(Consumer repository `GapDict` interface with row probe; all geometric chains proven, zero justice):

1. `d = g (dk 3 i) ∈ dart1`; `FullySurrounded` (`ctx.hlpfan`) to
   `1 < ncard (setOfEdge d.1)`(`yk6_fs_ncard_gt1`,Part02:1493);
2. `d2 = f (e d) = (d.1, v)`, `v = inverseSigmaFan d.1 d.2`, and
   `σ_{d.1}(v) = d.2`(`INVERSE1_SIGMA_FAN`,Fan.lean:841);
3. `azimDartSumDelete` (HOL :354) Merges `azim_dart d + azim_dart d2` into
   `azim_dart (E DELETE {d.1,d.2}) d2`;
4. `dihY_le_azimDart` (HOL :210, S1) on delete fan
   `dih_y(y1 d2, y2 d2, y3 E2 d2, y4' E2 d2, y5 E2 d2, y6 d2) ≤ azim_dart E2 d2`;
5. `ys_fan_eq` (HOL:150) + `sigma_fan_delete1` (HOL:293) alignment
   `y1 d2 = y1 d`!`y3 E2 d2 = y3 E d`!`y5 E2 d2 = y5 E d`;
6. Linear portal with `CrossdiagNumCore`.
-/
theorem crossdiagFanCore_of_numCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hnum : CrossdiagNumCore ctx i) :
    CrossdiagFanCore ctx i := by
  unfold CrossdiagFanCore
  unfold CrossdiagNumCore at hnum
  set d : V3 × V3 := ctx.g (dk ctx.gdata 3 i) with hd
  set d2 : V3 × V3 := fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E d)
    with hd2
  set d' : V3 × V3 := Function.invFun (fFanPairExt 0 ctx.V ctx.E) d with hd'
  obtain ⟨w, w'⟩ := d
  set E2 : Set (Set V3) := ctx.E \ {{w, w'}} with hE2
  -- §A d ∈ dart1!ncard > 1
  have hdL : dk ctx.gdata 3 i ∈ listOfDarts ctx.L := ctx.dk_mem_darts hi
  have hd1 : (w, w') ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd]
    exact ctx.g_mem_dart1 hdL
  have hwvE : {w, w'} ∈ ctx.E := hd1
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hcard : 1 < (setOfEdge w ctx.V ctx.E).ncard :=
    yk6_fs_ncard_gt1 ctx.hfan hfs hd1
  -- §B d2 = (w, v),σ_w v = w'
  have hw'wE : {w', w} ∈ ctx.E := by rwa [Set.pair_comm] at hwvE
  have hw'wDart : (w', w) ∈ dart1OfFan ctx.V ctx.E := hw'wE
  have hd2eq : d2 = (w, inverseSigmaFan 0 ctx.V ctx.E w w') := by
    rw [hd2]
    show fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E (w, w')) = _
    rw [eFanPairExt_eq', ite_eq_left hd1]
    show fFanPairExt 0 ctx.V ctx.E (w', w) = _
    rw [fFanPairExt_eq', ite_eq_left hw'wDart]
  set v : V3 := inverseSigmaFan 0 ctx.V ctx.E w w' with hv
  have hσv : sigmaFan 0 ctx.V ctx.E w v = w' := by
    have h1 := (INVERSE1_SIGMA_FAN (x := 0) (v := w) (E := ctx.E) ctx.hfan).2.1 w' hwvE
    simpa only [inverse_sigma_fan_eq_inverse1 ctx.hfan hwvE] using h1
  have hvE : {w, v} ∈ ctx.E := by
    rw [hv]
    have h1 := (INVERSE1_SIGMA_FAN (x := 0) (v := w) (E := ctx.E) ctx.hfan).1 w' hwvE
    simpa only [inverse_sigma_fan_eq_inverse1 ctx.hfan hwvE] using h1
  have hvS : v ∈ setOfEdge w ctx.V ctx.E :=
    (properties_of_setOfEdge_fan 0 ctx.V ctx.E w v ctx.hfan).mp hvE
  have hw'S : w' ∈ setOfEdge w ctx.V ctx.E :=
    (properties_of_setOfEdge_fan 0 ctx.V ctx.E w w' ctx.hfan).mp hwvE
  have hvwDart : (v, w) ∈ dart1OfFan ctx.V ctx.E := by
    show {v, w} ∈ ctx.E
    rwa [Set.pair_comm]
  have hneS' : setOfEdge w ctx.V ctx.E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w ctx.V ctx.E).ncard = 1 := by
      rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hvw : v ≠ w' := by
    intro hEq
    have hne : sigmaFan 0 ctx.V ctx.E w w' ≠ w' :=
      (SIGMA_FAN hneS' ctx.hfan hw'S).2.1
    exact hne (hEq ▸ hσv)
  -- §C E2 = E DELETE {w, σ_w v},d2 ∈ dart1 E2
  have hE2sig : E2 = ctx.E \ {{w, sigmaFan 0 ctx.V ctx.E w v}} := by
    rw [hE2, ← hσv]
  have hfan2 : FAN 0 ctx.V E2 := by
    rw [hE2sig]
    exact fanDeleteEdge_pair ctx.hfan w (sigmaFan 0 ctx.V ctx.E w v)
  have hd2dart : d2 ∈ dart1OfFan ctx.V E2 := by
    rw [hd2eq, hE2]
    refine ⟨hvE, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro h
    exact hvw (by
      rcases Set.pair_eq_pair_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd h1 (edge_ne_of_fan ctx.hfan hwvE))
  -- §D dih_y zim_dart
  have hdih := dihY_le_azimDart hfan2 hd2dart
  -- §E azim_dart merge
  have hsum : azimDart ctx.V E2 d2
      = azimDart ctx.V ctx.E d2 + azimDart ctx.V ctx.E (w, w') := by
    rw [hd2eq]
    rw [hE2sig]
    exact azimDartSumDelete_core ctx.hfan (by rw [hσv]) hvwDart hcard hσv.symm
  -- §F ys_fan_eq Alignment
  have hysE := ys_eq_alt ctx.hfan hd1
  have hys2 := ys_eq_alt hfan2 hd2dart
  have hσE2 : sigmaFan 0 ctx.V E2 w v = sigmaFan 0 ctx.V ctx.E w w' := by
    rw [hE2sig]
    rw [(sigmaFanDelete1 ctx.hfan (v := v) (w := w) hvwDart hcard).1, hσv]
  have hy1 : y1Fan d2 = y1Fan (w, w') := by
    rw [hys2.1, hd2eq, ← hysE.1]
  have hy3 : y3Fan ctx.V E2 d2 = y3Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.1, hd2eq, hσE2, ← hysE.2.2.1]
  have hy5 : y5Fan ctx.V E2 d2 = y5Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.2.2.1, hd2eq, hσE2, ← hysE.2.2.2.2.1]
  rw [hy1, hy3, hy5] at hdih
  rw [hsum] at hdih
  -- §G linear portal
  linarith


end Kepler.Text.LP.GeoCore.ModelX.GapDict
end

/-! ### Section: `LpCrossdiagGuardBridge` -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt
open Kepler.Text.LP.GeoCore.FanAzimKit
open Kepler.Text.LP.GeoCore.FanDeleteKit

/-! ## §1 Five Guards of HOL `crossdiag_fan` (Fan Form) -/

/--
**HOL `crossdiag_fan` 5 guard** (`lp_ineqs_proofs2.vhl:1093`):
`diag_le` (opposition comparison), `diag_lo` / `diag_hi` (`√8 ≤ y4′ ≤ 3`),
`y5` / `y6` Upper boundary of `≤ 2.52`. `d′ = f⁻¹ d`, `E2 = E DELETE {d.1,d.2}`,
`d2 = f (e d)`.

This 5 article is not in the `LpGeoCtx` interface (S0 § 2) and must be supplied by LP split guard
(M3 semantic).
-/
def CrossdiagGuard (ctx : LpGeoCtx) (i : Nat) : Prop :=
  y4Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 3 i)))
    ≤ y4pFan ctx.V
        (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
        (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) ∧
  sqrt8 ≤ y4Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 3 i))) ∧
  y4Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 3 i))) ≤ 3 ∧
  y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤ 2.52 ∧
  y6Fan (fFanPairExt 0 ctx.V ctx.E
    (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) ≤ 2.52

/-! ## §2 `r`-Form of the Numeric Core (`min (y4', 3)` Instance of `Ineq 1085358243`) -/

/--
**r numeric core**: `r = min (y4pFan E2 d2) 3` also occupies the y4 slots of `dihY`
Linear Item `(y4 − √8)` - This is the six-team font of `lpIneqStatement_055`
(HOL `crossdiag_fan` ON `Ineq.getexact "1085358243"`)
-/
def CrossdiagNumCoreG (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    dihY (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (min (y4pFan ctx.V
          (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
          (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))) 3)
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
      - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
      + 0.49688 *
          (y2Fan (fFanPairExt 0 ctx.V ctx.E
              (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
            + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
            + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
            + y6Fan (fFanPairExt 0 ctx.V ctx.E
                (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) - 8)
      - (min (y4pFan ctx.V
          (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
          (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))) 3 - sqrt8)

/-! ## §3 Positivity `deltaY > 0` on the Box `[2, 2.52]^5 × [√8, 3]` -/

/--
`deltaX` for `x4` (two dents on `x4 ∈ [8,9]`):
`Δ(x4) = (9−x4)·Δ(8) + (x4−8)·Δ(9) + x1·(x4−8)·(9−x4)`.
-/
theorem deltaX_chord_x4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      (9 - x4) * deltaX x1 x2 x3 8 x5 x6
        + (x4 - 8) * deltaX x1 x2 x3 9 x5 x6
        + x1 * (x4 - 8) * (9 - x4) := by
  unfold deltaX
  ring

/--
`deltaX x1 x2 x3 8 x5 x6 > 0`, `xi ∈ [4, 6.3504]` (`y4 = √8` face).
Numeric anchor: The box has the smallest corner point `83.80495872` (`(x1,x2,x3,x5,x6) =
(6.3504,4,4,4,4)`).
-/
theorem deltaX_pos_eight {x1 x2 x3 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 < deltaX x1 x2 x3 8 x5 x6 :=
  Kepler.Text.LP.GeoCore.Ineq106.deltaX_pos_Icc_4_63504_c (by norm_num) h1 h2 h3 h5 h6

/--
** `deltaY > 0` at `[2,2.52]^5 × [√8,3]`** (string equation + both sides;
`y4=3` face reuse for `Kepler.Text.LP.M25.deltaY_pos_of_Icc_3`.
-/
theorem deltaY_pos_sqrt8_3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h4 : sqrt8 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have q1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 6.3504 :=
    ⟨by nlinarith only [h1.1], by nlinarith only [h1.1, h1.2]⟩
  have q2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 6.3504 :=
    ⟨by nlinarith only [h2.1], by nlinarith only [h2.1, h2.2]⟩
  have q3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 6.3504 :=
    ⟨by nlinarith only [h3.1], by nlinarith only [h3.1, h3.2]⟩
  have q5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 6.3504 :=
    ⟨by nlinarith only [h5.1], by nlinarith only [h5.1, h5.2]⟩
  have q6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 6.3504 :=
    ⟨by nlinarith only [h6.1], by nlinarith only [h6.1, h6.2]⟩
  have hs8 : (sqrt8) ^ 2 = 8 := by
    rw [sqrt8]
    exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ sqrt8 := by
    rw [sqrt8]
    exact Real.sqrt_nonneg 8
  have q4lo : 8 ≤ y4 * y4 := by nlinarith only [h4.1, hs8, hs0]
  have q4hi : y4 * y4 ≤ 9 := by nlinarith only [h4.1, h4.2, hs0]
  have hx1nn : (0 : ℝ) ≤ y1 * y1 := mul_self_nonneg y1
  have hchord := deltaX_chord_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
    (y5 * y5) (y6 * y6)
  have h8 : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 8 (y5 * y5) (y6 * y6) :=
    deltaX_pos_eight q1 q2 q3 q5 q6
  have h9 : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6) := by
    have h := Kepler.Text.LP.M25.deltaY_pos_of_Icc_3 h1 h2 h3 h5 h6
    simpa only [deltaY, show (3 : ℝ) * 3 = 9 by norm_num] using h
  have hc8 : 0 ≤ (9 - y4 * y4) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) 8
      (y5 * y5) (y6 * y6) :=
    mul_nonneg (sub_nonneg.mpr q4hi) (le_of_lt h8)
  have hc9 : 0 ≤ (y4 * y4 - 8) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9
      (y5 * y5) (y6 * y6) :=
    mul_nonneg (sub_nonneg.mpr q4lo) (le_of_lt h9)
  have hcx : 0 ≤ (y1 * y1) * (y4 * y4 - 8) * (9 - y4 * y4) :=
    mul_nonneg (mul_nonneg hx1nn (sub_nonneg.mpr q4lo)) (sub_nonneg.mpr q4hi)
  have hpos : 0 < (9 - y4 * y4) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) 8 (y5 * y5) (y6 * y6)
      + (y4 * y4 - 8) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6) := by
    by_cases hlt : y4 * y4 < 9
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) h8) hc9
    · have hgt : 0 < y4 * y4 - 8 := by linarith only [hlt]
      exact add_pos_of_nonneg_of_pos hc8 (mul_pos hgt h9)
  linarith only [hchord, hpos, hcx]

/-! ## §4 HOL `fan_delta_y_pos` (`0 ≤ delta_y` on a Fan) -/

/--
**HOL `fan_delta_y_pos` ** (`lp_ineqs_proofs2.vhl:143`): six of the ones in the dart1
y value `(y1,y2,y3,y4',y5,y6)` meets `0 ≤ delta_y` (`DELTA_Y_POS_4POINTS_B`)
Aligns the slots of `(0, v, w, σ_v w)` + `ys_eq` in a four-member group.
-/
theorem deltaY_fan_nonneg {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    0 ≤ deltaY (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := ys_eq hfan hd
  have h := DELTA_Y_POS_4POINTS_B (0 : V3) v w (sigmaFan 0 V E v w)
  simpa only [dist_zero_left, hy1, hy2, hy3, hy4, hy5, hy6] using h

/-! ## §5 `hlpineq` Supplies the `r`-Form Numeric Core -/

/--
`1085358243` is in the LP registration form (`IdLists.lean:540`).
-/
theorem crossdiag_id_mem : "1085358243" ∈ Kepler.Assembly.idsLpIneqs := by
  decide

/--
`lpIneqStatement_055`'s Decimal Font `(2.0 : ℝ)` and `(2 : ℝ)`'s Bridge.
-/
private theorem two_le_of_lit {x : ℝ} (h : (2 : ℝ) ≤ x) : (2.0 : ℝ) ≤ x := by
  rw [show (2.0 : ℝ) = (2 : ℝ) by norm_num]
  exact h

/--
`lpIneqStatement_055`'s Decimal Font `(3.0 : ℝ)` and `(3 : ℝ)`'s Bridge.
-/
private theorem le_three_lit {x : ℝ} (h : x ≤ (3 : ℝ)) : x ≤ (3.0 : ℝ) := by
  rw [show (3.0 : ℝ) = (3 : ℝ) by norm_num]
  exact h

/--
The registration form takes a line (HOL `add_lp_ineqs_hyp`; identical to `Body96.lpIneq_of_id`).
-/
private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/--
**r numeric confirmation from `LpIneqs`**: insert `1085358243`
(`lpIneqStatement_055`) The example is given to the fan six-value `(y1 d, y2 d2, y3 E d, r, y5 E d,
y6 d2)`,
The box boundary is given by `y*_lo/hi` (`TameLp/Part02`)+guard +`min`.
-/
theorem crossdiagNumCoreG_of_lpIneqs (ctx : LpGeoCtx)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hG : CrossdiagGuard ctx i) :
    CrossdiagNumCoreG ctx i := by
  unfold CrossdiagNumCoreG
  unfold CrossdiagGuard at hG
  obtain ⟨hle, hlo, hhi, hy5u, hy6u⟩ := hG
  set d : V3 × V3 := ctx.g (dk ctx.gdata 3 i) with hd
  set d2 : V3 × V3 := fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E d) with hd2
  set E2 : Set (Set V3) := ctx.E \ {{d.1, d.2}} with hE2
  set r : ℝ := min (y4pFan ctx.V E2 d2) 3 with hr
  have hdL : dk ctx.gdata 3 i ∈ listOfDarts ctx.L := ctx.dk_mem_darts hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hdL
  have hed : eFanPairExt ctx.V ctx.E d ∈ dart1OfFan ctx.V ctx.E := by
    rw [eFanPairExt_eq', ite_eq_left hd1]
    show {d.2, d.1} ∈ ctx.E
    rw [Set.pair_comm]
    exact hd1
  have hd2dart : d2 ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd2]
    exact yk_fd_in ctx.hfan hed
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hy1 : (2 : ℝ) ≤ y1Fan d ∧ y1Fan d ≤ 2.52 :=
    ⟨y1_lo ctx.hfan hsub hd1,
      by linarith [y1_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy2 : (2 : ℝ) ≤ y2Fan d2 ∧ y2Fan d2 ≤ 2.52 :=
    ⟨y2_lo ctx.hfan hsub hd2dart,
      by linarith [y2_hi ctx.hfan hsub hd2dart, h2h0]⟩
  have hy3 : (2 : ℝ) ≤ y3Fan ctx.V ctx.E d ∧ y3Fan ctx.V ctx.E d ≤ 2.52 :=
    ⟨y3_lo ctx.hfan hsub hd1,
      by linarith [y3_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy5lo : (2 : ℝ) ≤ y5Fan ctx.V ctx.E d := y5_lo ctx.hfan hpack hd1
  have hy6lo : (2 : ℝ) ≤ y6Fan d2 := y6_lo ctx.hfan hpack hd2dart
  have h4 : sqrt8 ≤ r ∧ r ≤ 3 := by
    have h83 : sqrt8 ≤ (3 : ℝ) := by
      rw [sqrt8]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨le_min (le_trans hlo hle) h83, min_le_right _ _⟩
  have hst : Kepler.Assembly.lpIneqStatement_055 :=
    lpIneq_of_id hlpineq "1085358243" crossdiag_id_mem
  have h := hst (y1Fan d) (y2Fan d2) (y3Fan ctx.V ctx.E d) r
    (y5Fan ctx.V ctx.E d) (y6Fan d2)
    ⟨two_le_of_lit hy1.1, hy1.2⟩ ⟨two_le_of_lit hy2.1, hy2.2⟩
    ⟨two_le_of_lit hy3.1, hy3.2⟩ ⟨h4.1, le_three_lit h4.2⟩
    ⟨two_le_of_lit hy5lo, hy5u⟩ ⟨two_le_of_lit hy6lo, hy6u⟩
  linarith

/-! ## §6 `r`-Form + Guards Imply `CrossdiagNumCore` (Monotone Lift `r → y4'`) -/

/--
**r + 5 guard <unk> Unconditional `CrossdiagNumCore`**: HOL `dih_y_mono_le4`
_Other Organiser Replay - `dih_y_mono_p22` to raise `dihY(r)` to `dihY(y4′)`
(`r = min(y4',3) ≤ y4'`), `diag_le + diag_hi` for `y4′_lin ≤ r` to make linear items
Flyspeck references: `−(y4_lin−√8)`, `Δ>0`, `r`, `Δ≥0`, `y4′`.
§ 4 fan Introduction (Strategic alignment to `y1 d2 = y1 d`, `y3 E2 d2 = y3 E d`, `y5 E2 d2 = y5 E
d`).
-/
theorem crossdiagNumCore_of_numCoreG (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hG : CrossdiagGuard ctx i) (hnum : CrossdiagNumCoreG ctx i) :
    CrossdiagNumCore ctx i := by
  unfold CrossdiagNumCore
  unfold CrossdiagNumCoreG at hnum
  unfold CrossdiagGuard at hG
  obtain ⟨hle, hlo, hhi, hy5u, hy6u⟩ := hG
  set d : V3 × V3 := ctx.g (dk ctx.gdata 3 i) with hd
  set d2 : V3 × V3 := fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E d) with hd2
  set d' : V3 × V3 := Function.invFun (fFanPairExt 0 ctx.V ctx.E) d with hd'
  set E2 : Set (Set V3) := ctx.E \ {{d.1, d.2}} with hE2
  set r : ℝ := min (y4pFan ctx.V E2 d2) 3 with hr
  obtain ⟨w, w'⟩ := d
  have hdL : dk ctx.gdata 3 i ∈ listOfDarts ctx.L := ctx.dk_mem_darts hi
  have hd1 : (w, w') ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd]
    exact ctx.g_mem_dart1 hdL
  have hwvE : {w, w'} ∈ ctx.E := hd1
  have hw'wE : {w', w} ∈ ctx.E := by rwa [Set.pair_comm] at hwvE
  have hw'wDart : (w', w) ∈ dart1OfFan ctx.V ctx.E := hw'wE
  have hd2eq : d2 = (w, inverseSigmaFan 0 ctx.V ctx.E w w') := by
    rw [hd2]
    show fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E (w, w')) = _
    rw [eFanPairExt_eq', ite_eq_left hd1]
    show fFanPairExt 0 ctx.V ctx.E (w', w) = _
    rw [fFanPairExt_eq', ite_eq_left hw'wDart]
  set v : V3 := inverseSigmaFan 0 ctx.V ctx.E w w' with hv
  have hσv : sigmaFan 0 ctx.V ctx.E w v = w' := by
    have h1 := (INVERSE1_SIGMA_FAN (x := 0) (v := w) (E := ctx.E) ctx.hfan).2.1 w' hwvE
    simpa only [inverse_sigma_fan_eq_inverse1 ctx.hfan hwvE] using h1
  have hvE : {w, v} ∈ ctx.E := by
    rw [hv]
    have h1 := (INVERSE1_SIGMA_FAN (x := 0) (v := w) (E := ctx.E) ctx.hfan).1 w' hwvE
    simpa only [inverse_sigma_fan_eq_inverse1 ctx.hfan hwvE] using h1
  have hvS : v ∈ setOfEdge w ctx.V ctx.E :=
    (properties_of_setOfEdge_fan 0 ctx.V ctx.E w v ctx.hfan).mp hvE
  have hw'S : w' ∈ setOfEdge w ctx.V ctx.E :=
    (properties_of_setOfEdge_fan 0 ctx.V ctx.E w w' ctx.hfan).mp hwvE
  have hvwDart : (v, w) ∈ dart1OfFan ctx.V ctx.E := by
    show {v, w} ∈ ctx.E
    rwa [Set.pair_comm]
  have hcard : 1 < (setOfEdge w ctx.V ctx.E).ncard :=
    yk6_fs_ncard_gt1 ctx.hfan ctx.hlpfan.2.1 hd1
  have hneS' : setOfEdge w ctx.V ctx.E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w ctx.V ctx.E).ncard = 1 := by
      rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hvw : v ≠ w' := by
    intro hEq
    have hne : sigmaFan 0 ctx.V ctx.E w w' ≠ w' :=
      (SIGMA_FAN hneS' ctx.hfan hw'S).2.1
    exact hne (hEq ▸ hσv)
  have hE2sig : E2 = ctx.E \ {{w, sigmaFan 0 ctx.V ctx.E w v}} := by
    rw [hE2, ← hσv]
  have hfan2 : FAN 0 ctx.V E2 := by
    rw [hE2sig]
    exact fanDeleteEdge_pair ctx.hfan w (sigmaFan 0 ctx.V ctx.E w v)
  have hd2dart : d2 ∈ dart1OfFan ctx.V E2 := by
    rw [hd2eq, hE2]
    refine ⟨hvE, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro h
    exact hvw (by
      rcases Set.pair_eq_pair_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd h1 (edge_ne_of_fan ctx.hfan hwvE))
  have hysE := ys_eq_alt ctx.hfan hd1
  have hys2 := ys_eq_alt hfan2 hd2dart
  have hσE2 : sigmaFan 0 ctx.V E2 w v = sigmaFan 0 ctx.V ctx.E w w' := by
    rw [hE2sig]
    rw [(sigmaFanDelete1 ctx.hfan (v := v) (w := w) hvwDart hcard).1, hσv]
  have hy1E : y1Fan d2 = y1Fan (w, w') := by
    rw [hys2.1, hd2eq, ← hysE.1]
  have hy3E : y3Fan ctx.V E2 d2 = y3Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.1, hd2eq, hσE2, ← hysE.2.2.1]
  have hy5E : y5Fan ctx.V E2 d2 = y5Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.2.2.1, hd2eq, hσE2, ← hysE.2.2.2.2.1]
  have hd' : 0 ≤ deltaY (y1Fan (w, w')) (y2Fan d2) (y3Fan ctx.V ctx.E (w, w'))
      (y4pFan ctx.V E2 d2) (y5Fan ctx.V ctx.E (w, w')) (y6Fan d2) := by
    have hpos := deltaY_fan_nonneg hfan2 hd2dart
    rw [hy1E, hy3E, hy5E] at hpos
    exact hpos
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hd2Edart : d2 ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd2eq]
    exact hvE
  have hy1 : (2 : ℝ) ≤ y1Fan (w, w') ∧ y1Fan (w, w') ≤ 2.52 :=
    ⟨y1_lo ctx.hfan hsub hd1,
      by linarith [y1_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy2 : (2 : ℝ) ≤ y2Fan d2 ∧ y2Fan d2 ≤ 2.52 :=
    ⟨y2_lo ctx.hfan hsub hd2Edart,
      by linarith [y2_hi ctx.hfan hsub hd2Edart, h2h0]⟩
  have hy3 : (2 : ℝ) ≤ y3Fan ctx.V ctx.E (w, w')
      ∧ y3Fan ctx.V ctx.E (w, w') ≤ 2.52 :=
    ⟨y3_lo ctx.hfan hsub hd1,
      by linarith [y3_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy5 : (2 : ℝ) ≤ y5Fan ctx.V ctx.E (w, w')
      ∧ y5Fan ctx.V ctx.E (w, w') ≤ 2.52 :=
    ⟨y5_lo ctx.hfan hpack hd1, hy5u⟩
  have hy6 : (2 : ℝ) ≤ y6Fan d2 ∧ y6Fan d2 ≤ 2.52 :=
    ⟨y6_lo ctx.hfan hpack hd2Edart, hy6u⟩
  have h83 : sqrt8 ≤ (3 : ℝ) := by
    rw [sqrt8]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h8r : sqrt8 ≤ r := le_min (le_trans hlo hle) h83
  have hr3 : r ≤ 3 := min_le_right _ _
  have hrpos : 0 < r :=
    lt_of_lt_of_le (by rw [sqrt8]; exact Real.sqrt_pos.mpr (by norm_num)) h8r
  have hd : 0 < deltaY (y1Fan (w, w')) (y2Fan d2) (y3Fan ctx.V ctx.E (w, w'))
      r (y5Fan ctx.V ctx.E (w, w')) (y6Fan d2) :=
    deltaY_pos_sqrt8_3 hy1 hy2 hy3 ⟨h8r, hr3⟩ hy5 hy6
  have hle_r : r ≤ y4pFan ctx.V E2 d2 := min_le_left _ _
  have hmono := dih_y_mono_p22 (y1Fan (w, w')) (y2Fan d2)
    (y3Fan ctx.V ctx.E (w, w')) r (y5Fan ctx.V ctx.E (w, w')) (y6Fan d2)
    (y4pFan ctx.V E2 d2) hle_r (by linarith) hrpos hd hd'
  have hy4lin : y4Fan ctx.V ctx.E d' ≤ r := le_min hle hhi
  linarith

/-! ## §7 Consumer Interface -/

/--
**fan core `1085358243` entry from `hlpineq` + 5 guard**: `LpIneqs`
+`CrossdiagGuard` <unk>`CrossdiagFanCore` (Internal Pass § 5/ § 6 + has landed)
`crossdiagFanCore_of_numCore`).
-/
theorem crossdiagFanCore_of_lpIneqs_guard (ctx : LpGeoCtx)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag) (hG : CrossdiagGuard ctx i) :
    CrossdiagFanCore ctx i :=
  crossdiagFanCore_of_numCore ctx hi
    (crossdiagNumCore_of_numCoreG ctx hi hG
      (crossdiagNumCoreG_of_lpIneqs ctx hlpineq hi hG))

/--
**row from `hlpineq` + 5 guard**: final consumerable interface (consumption of `GapDict`
`mSatRX_crossdiag_of_fanCore`).
-/
theorem mSatRX_crossdiag_of_lpIneqs_guard (ctx : LpGeoCtx)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag) (hG : CrossdiagGuard ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) :=
  mSatRX_crossdiag_of_fanCore ctx hi
    (crossdiagFanCore_of_lpIneqs_guard ctx hlpineq hi hG)

end Kepler.Text.LP.GeoCore.ModelX.GapDict
end
