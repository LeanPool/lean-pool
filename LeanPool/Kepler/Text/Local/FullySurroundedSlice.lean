/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: InverseFaceLocalization, FullySurroundedSlice
module

public import LeanPool.Kepler.Text.Fan.AzimBridge
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.GaussBonnet.SplitFanDiag
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Local.LocalFan.OrbitKit
public import LeanPool.Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs

/-!
# Inverse Face Localization (`LVDUCXU.hl`)

Port of Flyspeck `local/LVDUCXU.hl` (module `Lvducxu`).
-/

@[expose] public section

/-! ### Section: `InverseFaceLocalization` -/
section
namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Definitions (`IsHypOn_p10`, `BIJ_p10`) -/

/-- Compatibility of a hypermap with the darts and permutations of a geometric fan. -/
def IsHypOn_p10 (x : V3) (V : Set V3) (E : Set (Set V3)) (HS : Hypermap (V3 × V3)) :
    Prop :=
  (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E

/-- Injectivity on the source set and existence of a source preimage at each target point. -/
def BIJ_p10 {α β : Type*} (f : α → β) (s : Set α) (t : Set β) : Prop :=
  Set.InjOn f s ∧ ∀ y ∈ t, ∃ x ∈ s, f x = y

/-! ## Private helper kit -/

private theorem lvd_mem_darts {x : V3} {E : Set (Set V3)} {V : Set V3}
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E V) : d ∈ HS.darts :=
  Finset.mem_coe.mp (hHS.1.symm ▸ hd)

private theorem lvd_hypCarrier {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3), IsHypOn_p10 x V E H := by
  obtain ⟨H, hH⟩ := ELMS_OF_HYPERMAP_HYP hfan
  exact ⟨H, (congrArg Prod.fst hH).symm, (congrArg (fun p => p.2.1) hH).symm,
    (congrArg (fun p => p.2.2.1) hH).symm, (congrArg (fun p => p.2.2.2) hH).symm⟩

private theorem lvd_fan_vPrime_ePrime {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {FF : Set (V3 × V3)} {HS : Hypermap (V3 × V3)}
    (hHS : IsHypOn_p10 x V E HS) {v : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) :
    FAN x (vPrime_p3 V FF) (ePrime_p3 E FF) :=
  IMP_FAN_V_PRIME_E_PRIME hfan
    ⟨HS, hHS.1, hHS.2.1, hHS.2.2.1, hHS.2.2.2, v, lvd_mem_darts hHS hv, hFF⟩

private theorem lvd_edgeMap_sq {x : V3} {V : Set V3} {E : Set (Set V3)}
    {H : Hypermap (V3 × V3)} (hH : IsHypOn_p10 x V E H) :
    (H.edgeMap * H.edgeMap : Equiv.Perm (V3 × V3)) = 1 := by
  refine Equiv.ext fun d => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hH.2.1]
  by_cases hd : d ∈ dartsOfHyp_p3 E V
  · have hsw : (d.2, d.1) ∈ dartsOfHyp_p3 E V := by
      have h1 := (EE_OF_HYP_PERMUTES_DARTS x V E).1 d hd
      simpa [eeOfHyp_p3, hd] using h1
    simp [eeOfHyp_p3, hd, hsw]
  · simp [eeOfHyp_p3, hd]

private theorem lvd_faceMap_symm_eq {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {H : Hypermap (V3 × V3)} (hH : IsHypOn_p10 x V E H)
    {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    (H.faceMap.symm : V3 × V3 → V3 × V3) y =
      (azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2, y.1) := by
  have hnn : (H.nodeMap : V3 × V3 → V3 × V3) y = (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) := by
    rw [hH.2.2.1]; simp [nnOfHyp_p3, hy]
  have hnd : (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) ∈ dartsOfHyp_p3 E V := by
    rw [← hnn, hH.2.2.1]; exact (IN_DARTS_IFF_NN_OF_HYP_TOO hfan y).mp hy
  have hinv : (H.faceMap.symm : V3 × V3 → V3 × V3) y =
      (H.edgeMap : V3 × V3 → V3 × V3) ((H.nodeMap : V3 × V3 → V3 × V3) y) := by
    change (H.faceMap⁻¹ : Equiv.Perm _) y = _
    rw [← H.edgeMap_mul_nodeMap, Equiv.Perm.mul_apply]
  rw [hinv, hnn, hH.2.1]
  simp [eeOfHyp_p3, hnd]

private theorem lvd_sigma_agree {x : V3} {V V' : Set V3} {E E' : Set (Set V3)} {w u : V3}
    (hfan : FAN x V E) (hfan' : FAN x V' E')
    (hsub : ∀ p : V3, p ∈ setOfEdge w V' E' → p ∈ setOfEdge w V E)
    (hu' : u ∈ setOfEdge w V' E') (hu : u ∈ setOfEdge w V E)
    (hσ : sigmaFan x V E w u ∈ setOfEdge w V' E') :
    sigmaFan x V E w u = sigmaFan x V' E' w u := by
  by_cases hSfull : setOfEdge w V E = {u}
  · have hSrst : setOfEdge w V' E' = {u} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hu', fun a ha => Set.mem_singleton_iff.mp (hSfull ▸ hsub
        a ha)⟩
    simp [sigmaFan, hSfull, hSrst]
  · obtain ⟨hσS, hσne, hσmin⟩ := SIGMA_FAN hSfull hfan hu
    by_cases hSrst : setOfEdge w V' E' = {u}
    · exact absurd (Set.mem_singleton_iff.mp (hSrst ▸ hσ)) hσne
    · obtain ⟨hσS', hσne', hσmin'⟩ := SIGMA_FAN hSrst hfan' hu'
      exact unique_azim_point_fan hfan
        ((properties_of_setOfEdge_fan x V E w u hfan).mpr hu)
        ((properties_of_setOfEdge_fan x V E w _ hfan).mpr hσS)
        ((properties_of_setOfEdge_fan x V E w _ hfan).mpr (hsub _ hσS'))
        (le_antisymm (hσmin _ (hsub _ hσS') hσne') (hσmin' _ hσ hσne))

/-! ## Set-composition, darts, and `azim_cycle` cyclicity -/

theorem W_EQ_ITS_ORBIT_IMP_EQ_ITS_IMAGE {α : Type*} {f : α → α} {W : Set α}
    (h : ∀ x ∈ W, W = orbitF_p3 f x) : W = f '' W := by
  ext y
  refine ⟨fun hy => ?_, fun ⟨x, hx, hxy⟩ => ?_⟩
  · obtain ⟨x, hx, hyx⟩ := CYCLIC_MAP_IMP_CIRCLE_ITSELF h hy
    exact ⟨x, hx, hyx.symm⟩
  · rw [← hxy, h x hx]; exact IN_ORBIT_MAP_IMP_F_Y (X_IN_ITS_ORBIT f x)

theorem FINITE_AND_LOOP_IMP_BIJ_S_IM_S {α : Type*} {f : α → α} {S : Set α}
    (hfin : S.Finite) (h : ∀ x ∈ S, S = orbitF_p3 f x) :
    BIJ_p10 f S (f '' S) := by
  classical
  refine ⟨?_, fun _ ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
  have heq : hfin.toFinset.image f = hfin.toFinset := Finset.coe_injective (by
    rw [Finset.coe_image, Set.Finite.coe_toFinset, ← W_EQ_ITS_ORBIT_IMP_EQ_ITS_IMAGE h])
  have hc := Finset.card_image_iff.mp (congrArg Finset.card heq)
  exact fun a ha b hb hab => hc (by simpa using ha) (by simpa using hb) hab

theorem FIN_LOOP_IMP_BIJ_ITSELF {α : Type*} {f : α → α} {S : Set α}
    (hfin : S.Finite) (h : ∀ x ∈ S, S = orbitF_p3 f x) : BIJ_p10 f S S :=
  ⟨(FINITE_AND_LOOP_IMP_BIJ_S_IM_S hfin h).1, fun _ hy =>
    let ⟨x, hx, hxy⟩ := CYCLIC_MAP_IMP_CIRCLE_ITSELF h hy; ⟨x, hx, hxy.symm⟩⟩

theorem FX_IN_S_IMP_F_POWER_TOO {α : Type*} {f : α → α} {S : Set α}
    (h : ∀ x ∈ S, f x ∈ S) {x : α} (hx : x ∈ S) :
    ∀ n : ℕ, f^[n] x ∈ S := fun n => by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih

theorem FX_IN_S_IMP_ORBIT_SUBSET {α : Type*} {f : α → α} {S : Set α}
    (h : ∀ x ∈ S, f x ∈ S) {x : α} (hx : x ∈ S) : orbitF_p3 f x ⊆ S :=
  fun _ ⟨n, hn⟩ => hn ▸ FX_IN_S_IMP_F_POWER_TOO h hx n

theorem IDE_ON_S_IMP_SAME_IMAGE {α β : Type*} {f g : α → β} {S : Set α}
    (h : ∀ x ∈ S, f x = g x) : f '' S = g '' S :=
  Set.image_congr h

theorem IN_FF_IMP_FST_SND_IN_V {E : Set (Set V3)} {V : Set V3} (hsub : ⋃₀ E ⊆ V)
    {FF : Set (V3 × V3)} (hFF : FF ⊆ dartsOfHyp_p3 E V) {x : V3 × V3} (hx : x ∈ FF) :
    x.1 ∈ V ∧ x.2 ∈ V :=
  IN_DARTS_HYP_IMP_FST_SND_IN_V hsub (hFF hx)

theorem IN_EE_IFF_IN_E {α : Type*} {E : Set (Set α)} (v x : α) :
    x ∈ EE_p3 v E ↔ {v, x} ∈ E := Iff.rfl

theorem IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME {E : Set (Set V3)} {V : Set V3}
    {FF : Set (V3 × V3)} {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hxFF : x ∈ FF) :
    x ∈ dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) := by
  rcases hx with h | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨x.1, x.2, rfl, h, hxFF⟩
  · refine Or.inr ⟨h1, ⟨h2, x.1, by rwa [show (x.1, x.1) = x from Prod.ext rfl h1]⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨_, _, hab, hE, _⟩ => ?_⟩
    exact Set.notMem_empty w (h3 ▸ show {x.1, w} ∈ E from hab.symm ▸ hE)

theorem IN_DARTS_IMP_NN_OF_HYP_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (y : V3 × V3) (hy : y ∈ dartsOfHyp_p3 E V) :
    nnOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V :=
  (IN_DARTS_IFF_NN_OF_HYP_TOO hfan y).mp hy

theorem PROPERTIES_OF_IVS_AZIM_CYCLE2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v w : V3} (hw : w ∈ EE_p3 v E) :
    ivsAzimCycle_p3 (EE_p3 v E) x v w ∈ EE_p3 v E ∧
      azimCycle_p3 (EE_p3 v E) x v (ivsAzimCycle_p3 (EE_p3 v E) x v w) = w := by
  have hE : EE_p3 v E = setOfEdge v V E := FAN_IMP_EE_EQ_SET_OF_EDGE hfan v
  obtain ⟨h1, h2⟩ := IVS_AZIM_PROPERTIES hfan (hE ▸ hw)
  have h1' : ivsAzimCycle_p3 (EE_p3 v E) x v w ∈ setOfEdge v V E := by rwa [hE]
  exact ⟨hE.symm ▸ h1', (AZIM_CYCLE_EQ_SIGMA_FAN hfan h1').trans (by simpa [hE] using h2)⟩

theorem CYCLIC_SET_IMP_SELF_LOPP2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (he : {v, u} ∈ E) (a : V3) (ha : a ∈ EE_p3 v E) :
    EE_p3 v E = orbitF_p3 (azimCycle_p3 (EE_p3 v E) x v) a :=
  (CYCLIC_SET_IMP_STABLE_SET2 hfan he a ha).trans <|
    Set.ext fun _ => ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

theorem CYCLIC_SET_IMP_SELF_LOPP3 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) (a : V3) (ha : a ∈ EE_p3 v E) :
    EE_p3 v E = orbitF_p3 (azimCycle_p3 (EE_p3 v E) x v) a :=
  CYCLIC_SET_IMP_SELF_LOPP2 hfan ha a ha

theorem BIJ_AZIM_CYCLE_EE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) :
    BIJ_p10 (azimCycle_p3 (EE_p3 v E) x v) (EE_p3 v E) (EE_p3 v E) :=
  FIN_LOOP_IMP_BIJ_ITSELF (FAN_IMP_FINITE_EE hfan v) (CYCLIC_SET_IMP_SELF_LOPP3 hfan v)

/-! ## Generic hypermap-permutation lemmas -/

theorem ED_MA_O_NO_MA_EQ_INV_FA {α : Type*} [DecidableEq α] (H : Hypermap α) :
    (H.edgeMap * H.nodeMap : Equiv.Perm α) = H.faceMap⁻¹ :=
  H.edgeMap_mul_nodeMap

theorem FACE_NODE_EDGE_ORBIT_INVERSE {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    H.face x = orbitMap (H.faceMap.symm) x ∧
      H.node x = orbitMap (H.nodeMap.symm) x ∧
      H.edge x = orbitMap (H.edgeMap.symm) x :=
  ⟨(H.faceMap_permutes.orbitMap_symm x).symm,
    (H.nodeMap_permutes.orbitMap_symm x).symm,
    (H.edgeMap_permutes.orbitMap_symm x).symm⟩

theorem FIRST_AAUHTVE2 {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∃ HS : Hypermap (V3 × V3),
      (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      PermutesOn HS.edgeMap HS.darts ∧ PermutesOn HS.nodeMap HS.darts ∧
        PermutesOn HS.faceMap HS.darts ∧
        (HS.edgeMap * HS.nodeMap * HS.faceMap : Equiv.Perm (V3 × V3)) = 1 ∧
        (HS.edgeMap * HS.edgeMap : Equiv.Perm (V3 × V3)) = 1 := by
  obtain ⟨HS, hd, he, hn, hf, hee⟩ := FIRST_AAUHTVE hfan
  exact ⟨HS, hd, he, hn, hf, HS.edgeMap_permutes, HS.nodeMap_permutes, HS.faceMap_permutes,
    HS.comp_eq_one, Equiv.ext fun d => by simpa [Equiv.Perm.mul_apply] using congrFun hee d⟩

theorem NOT_IN_DART_IMP_IDE {α : Type*} [DecidableEq α] (H : Hypermap α) {x : α}
    (hx : x ∉ H.darts) :
    H.edgeMap x = x ∧ H.nodeMap x = x ∧ H.faceMap x = x :=
  ⟨H.edgeMap_permutes x hx, H.nodeMap_permutes x hx, H.faceMap_permutes x hx⟩

theorem HYP_MAPS_INJ {α : Type*} [DecidableEq α] (H : Hypermap α) :
    (∀ x y : α, H.edgeMap x = H.edgeMap y ↔ x = y) ∧
      (∀ x y : α, H.nodeMap x = H.nodeMap y ↔ x = y) ∧
      (∀ x y : α, H.faceMap x = H.faceMap y ↔ x = y) :=
  ⟨fun _ _ => H.edgeMap.injective.eq_iff, fun _ _ => H.nodeMap.injective.eq_iff,
    fun _ _ => H.faceMap.injective.eq_iff⟩

theorem ITER12 {α : Type*} (f : α → α) (x : α) :
    f^[1] x = f x ∧ f^[2] x = f (f x) := by simp

theorem EDGE_MAP_RESO_INVERSE {α : Type*} [DecidableEq α] (H : Hypermap α) :
    ((H.edgeMap * H.edgeMap : Equiv.Perm α) = 1 ↔ H.edgeMap.symm = H.edgeMap) ∧
      ((H.nodeMap * H.nodeMap : Equiv.Perm α) = 1 ↔ H.nodeMap.symm = H.nodeMap) := by
  have key : ∀ p : Equiv.Perm α, p * p = 1 ↔ p.symm = p := fun p =>
    ⟨fun h => (eq_inv_of_mul_eq_one_left h).symm, fun h => by
      have hi := inv_mul_cancel p; rwa [show p⁻¹ = p from h] at hi⟩
  exact ⟨key H.edgeMap, key H.nodeMap⟩

theorem HAS_ORD2_INTERPRET {α : Type*} (f : α → α) :
    hasOrders_p3 f 2 ↔ f ∘ f = id ∧ ¬(f = id) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h2, fun hc => h1 1 (by omega) (by omega) hc⟩,
   fun ⟨h1, h2⟩ => ⟨fun i hi1 hi2 hc => h2 (by rwa [show i = 1 from by omega] at hc), h1⟩⟩

theorem HYP_MAPS_INVS {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    H.edgeMap (H.edgeMap.symm x) = x ∧ H.edgeMap.symm (H.edgeMap x) = x ∧
      H.faceMap (H.faceMap.symm x) = x ∧ H.faceMap.symm (H.faceMap x) = x ∧
      H.nodeMap (H.nodeMap.symm x) = x ∧ H.nodeMap.symm (H.nodeMap x) = x :=
  ⟨H.edgeMap.apply_symm_apply x, H.edgeMap.symm_apply_apply x,
    H.faceMap.apply_symm_apply x, H.faceMap.symm_apply_apply x,
    H.nodeMap.apply_symm_apply x, H.nodeMap.symm_apply_apply x⟩

theorem ITER_CYCLIC_ORBIT {α : Type*} (f : Equiv.Perm α) {x : α} {i : ℕ} (hi : 0 < i)
    (h : (f ^ i) x = x) :
    orbitMap f x = (fun n => (f ^ n) x) '' {n : ℕ | n < i} := by
  rw [orbit_cyclic f hi.ne' h, show (↑(Finset.range i) : Set ℕ) = {n : ℕ | n < i} from
    Set.ext fun _ => Finset.mem_range]

theorem FACE_CYCLE_CARD {α : Type*} [DecidableEq α] (H : Hypermap α) {x y : α}
    (hy : y ∈ H.face x) : (H.faceMap ^ (H.face x).ncard) y = y := by
  rw [H.face_eq_of_mem hy]; exact H.pow_card_face_apply_self y

theorem INVERSE_FACE_CYCLE {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (H.faceMap.symm ^ (H.face x).ncard) x = x := by
  have h : (H.faceMap.symm ^ (H.face x).ncard * H.faceMap ^ (H.face x).ncard) x = x := by
    rw [show H.faceMap.symm = H.faceMap⁻¹ from rfl, inv_pow, inv_mul_cancel]; rfl
  rwa [Equiv.Perm.mul_apply, H.pow_card_face_apply_self x] at h

theorem INVERSE_FACE_CYCLE_ALL {α : Type*} [DecidableEq α] (H : Hypermap α) {x y : α}
    (hy : y ∈ H.face x) : (H.faceMap.symm ^ (H.face x).ncard) y = y := by
  rw [H.face_eq_of_mem hy]; exact INVERSE_FACE_CYCLE H y

theorem EE_OF_HYP_IDE_FST_SND_EQ (x : V3) (V : Set V3) (E : Set (Set V3))
    {z : V3 × V3} (hz : z ∈ dartsOfHyp_p3 E V) :
    eeOfHyp_p3 x V E z = z ↔ z.1 = z.2 := by
  simp only [eeOfHyp_p3, hz, ↓reduceIte, Prod.ext_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

theorem ENF_IMAGE_ITSELF {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    H.edge x = (H.edgeMap : α → α) '' H.edge x ∧
      H.node x = (H.nodeMap : α → α) '' H.node x ∧
      H.face x = (H.faceMap : α → α) '' H.face x := by
  have key : ∀ (p : Equiv.Perm α) (hp : PermutesOn p H.darts),
      orbitMap p x = (p : α → α) '' orbitMap p x := fun p hp =>
    W_EQ_ITS_ORBIT_IMP_EQ_ITS_IMAGE fun y hy => by
      rw [← orbitMap_eq_of_mem hp hy]
      ext z; simp [orbitMap, orbitF_p3, Equiv.Perm.coe_pow]
  exact ⟨key _ H.edgeMap_permutes, key _ H.nodeMap_permutes, key _ H.faceMap_permutes⟩

/-! ## Dart sets and face preservation under localization -/

theorem FAN_DART_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) :
    (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V := hHS.1

theorem FACE_SUBSET_DARTS {v : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN v V E)
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) : HS.face x ⊆ dartsOfHyp_p3 E V :=
  fun _ hy => hHS.1 ▸ HS.face_subset_darts (lvd_mem_darts hHS hx) hy

theorem FAN_DARTS_OF_IN_D {v : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN v V E)
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS) {x x' : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = HS.face x) (hx' : x' ∈ FF) :
    x' ∈ dartsOfHyp_p3 E V :=
  FACE_SUBSET_DARTS _hfan hHS hx (hFF ▸ hx')

theorem FAN_FACE_IMP_IVS_F_IN_F {x : V3} {V : Set V3} {E : Set (Set V3)}
    {HS : Hypermap (V3 × V3)} (_hHS : IsHypOn_p10 x V E HS) {FF : Set (V3 × V3)}
    {xx y : V3 × V3} (hFF : FF = HS.face xx) (hy : y ∈ FF) :
    (HS.faceMap.symm : V3 × V3 → V3 × V3) y ∈ FF ∧
      (HS.faceMap : V3 × V3 → V3 × V3) ∘ (HS.faceMap.symm : V3 × V3 → V3 × V3) = id ∧
      (HS.faceMap.symm : V3 × V3 → V3 × V3) ∘ (HS.faceMap : V3 × V3 → V3 × V3) = id :=
  ⟨hFF.symm ▸ Hypermap.faceMap_symm_mem_face HS (hFF ▸ hy),
    funext HS.faceMap.apply_symm_apply, funext HS.faceMap.symm_apply_apply⟩

theorem FAN_FACE_IMP_IVS_F_IN_F_DART {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {xx y : V3 × V3} (_hxx : xx ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face xx) (hy : y ∈ FF) :
    (HS.faceMap.symm : V3 × V3 → V3 × V3) y ∈ FF ∧
      (HS.faceMap : V3 × V3 → V3 × V3) ∘ (HS.faceMap.symm : V3 × V3 → V3 × V3) = id ∧
      (HS.faceMap.symm : V3 × V3 → V3 × V3) ∘ (HS.faceMap : V3 × V3 → V3 × V3) = id :=
  FAN_FACE_IMP_IVS_F_IN_F hHS hFF hy

theorem IN_FF_FACE_MAP_IDE {v : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN v V E)
    {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hx : ∃ x ∈ dartsOfHyp_p3 E V, FF = H1.face x) {x' : V3 × V3} (hx' : x' ∈ FF) :
    (H1.faceMap : V3 × V3 → V3 × V3) x' = (H2.faceMap : V3 × V3 → V3 × V3) x' := by
  obtain ⟨x, hxd, hxFF⟩ := hx
  obtain ⟨a, c⟩ := x'
  have hFFsub : ∀ y ∈ FF, y ∈ dartsOfHyp_p3 E V := fun y hy => FACE_SUBSET_DARTS _hfan h1 hxd (hxFF
    ▸ hy)
  have hx'd : (a, c) ∈ dartsOfHyp_p3 E V := hFFsub (a, c) hx'
  have hx'd' : (a, c) ∈ dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) :=
    IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx'd hx'
  have hL : (H1.faceMap : V3 × V3 → V3 × V3) (a, c) = (c, ivsAzimCycle_p3 (EE_p3 c E) v c a) := by
    rw [h1.2.2.2]; simp [ffOfHyp_p3, hx'd]
  have hR : (H2.faceMap : V3 × V3 → V3 × V3) (a, c) =
      (c, ivsAzimCycle_p3 (EE_p3 c (ePrime_p3 E FF)) v c a) := by
    rw [h2.2.2.2]; simp [ffOfHyp_p3, hx'd']
  rw [hL, hR]; congr 1
  rcases hx'd with hacE | ⟨hac, -, hEE⟩
  · have hcaE : ({c, a} : Set V3) ∈ E := Set.pair_comm a c ▸ hacE
    have hcaE' : ({c, a} : Set V3) ∈ ePrime_p3 E FF := Set.pair_comm a c ▸ ⟨a, c, rfl, hacE, hx'⟩
    have hfan' : FAN v (vPrime_p3 V FF) (ePrime_p3 E FF) := lvd_fan_vPrime_ePrime _hfan h1 hxd hxFF
    rw [IVS_AZIM_EQ_INVERSE_SIGMA_FAN _hfan hcaE, IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan' hcaE']
    set t := inverse1SigmaFan v V E c a
    have htσ : sigmaFan v V E c t = a := (INVERSE1_SIGMA_FAN _hfan).2.1 a hcaE
    have hctE : ({c, t} : Set V3) ∈ E := (INVERSE1_SIGMA_FAN _hfan).1 a hcaE
    have htV : t ∈ V := ((properties_of_setOfEdge_fan v V E c t _hfan).mp hctE).2
    have hfaceStep : ∀ d ∈ FF, (H1.faceMap : V3 × V3 → V3 × V3) d ∈ FF := fun d hd => by
      have hm : (H1.faceMap : V3 × V3 → V3 × V3) d ∈ H1.face d := by
        simpa using H1.pow_faceMap_mem_face d 1
      rwa [← H1.face_eq_of_mem (hxFF ▸ hd), ← hxFF] at hm
    have hctFF : (c, t) ∈ FF := by
      have hm := hfaceStep (a, c) hx'
      rwa [hL, IVS_AZIM_EQ_INVERSE_SIGMA_FAN _hfan hcaE] at hm
    have htw : ∃ w : V3, (t, w) ∈ FF := by
      have hm := hfaceStep (c, t) hctFF
      rw [h1.2.2.2] at hm; simp only [ffOfHyp_p3, hFFsub (c, t) hctFF, ↓reduceIte] at hm
      exact ⟨_, hm⟩
    obtain ⟨w, htw⟩ := htw
    have htSrst : t ∈ setOfEdge c (vPrime_p3 V FF) (ePrime_p3 E FF) :=
      ⟨⟨c, t, rfl, hctE, hctFF⟩, htV, w, htw⟩
    have haSrst : a ∈ setOfEdge c (vPrime_p3 V FF) (ePrime_p3 E FF) :=
      ⟨hcaE', (PAIRS_IN_UNIONS hacE _hfan.1).1, c, hx'⟩
    have hσagree := lvd_sigma_agree _hfan hfan'
      (fun _ hp => ⟨E_PRIME_SUBSET_E E FF hp.1, hp.2.1⟩) htSrst ⟨hctE, htV⟩ (htσ ▸ haSrst)
    exact mono_sigma_fan hfan' htSrst
      ((properties_of_setOfEdge_fan v _ _ c _ hfan').mp ((INVERSE1_SIGMA_FAN hfan').1 a hcaE'))
      (hσagree.symm.trans (htσ.trans ((INVERSE1_SIGMA_FAN hfan').2.1 a hcaE').symm))
  · have hEE' : EE_p3 a (ePrime_p3 E FF) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun w hw => Set.notMem_empty w (hEE ▸ SUBSET_IMP_SO_DO_EE (E_PRIME_SUBSET_E E FF) a hw)
    rw [show c = a from hac.symm, hEE, hEE', IVS_AZIM_EMPTY_IDE]

theorem LOCALIZE_PRESERVE_FACE {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) :
    FF = H2.face x := by
  have hagree : ∀ d ∈ FF, (H2.faceMap : V3 × V3 → V3 × V3) d = (H1.faceMap : V3 × V3 → V3 × V3) d :=
    fun d hd => (IN_FF_FACE_MAP_IDE _hfan h1 h2 ⟨x, hx, hFF⟩ hd).symm
  have hpow : ∀ n : ℕ, (H2.faceMap ^ n) x = (H1.faceMap ^ n) x := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact hagree _ (hFF.symm ▸ pow_apply_mem_orbitMap H1.faceMap m x)
  ext y
  rw [hFF, Hypermap.face, Hypermap.face]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, (hpow n).trans hn⟩, fun ⟨n, hn⟩ => ⟨n, (hpow n).symm.trans hn⟩⟩

theorem INVERSE_FACE_EQ_INV_FACE_LOCALLIZED {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) :
    ∀ x ∈ FF, (H1.faceMap.symm : V3 × V3 → V3 × V3) x =
      (H2.faceMap.symm : V3 × V3 → V3 × V3) x := fun y hy => by
  have hz : (H1.faceMap.symm : V3 × V3 → V3 × V3) y ∈ FF :=
    hFF.symm ▸ Hypermap.faceMap_symm_mem_face H1 (hFF ▸ hy)
  have h2y : (H2.faceMap : V3 × V3 → V3 × V3) ((H1.faceMap.symm : V3 × V3 → V3 × V3) y) = y := by
    rw [← IN_FF_FACE_MAP_IDE _hfan h1 h2 ⟨x, hx, hFF⟩ hz, H1.faceMap.apply_symm_apply]
  exact (H2.faceMap.symm_apply_apply _).symm.trans (congrArg H2.faceMap.symm h2y)

theorem IN_FF_IMP_AZIM_CYCLE_EQ {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) :
    ∀ x ∈ FF, (azimCycle_p3 (EE_p3 x.1 E) v x.1 x.2, x.1) =
      (azimCycle_p3 (EE_p3 x.1 (ePrime_p3 E FF)) v x.1 x.2, x.1) := fun y hy => by
  have hyd : y ∈ dartsOfHyp_p3 E V := FACE_SUBSET_DARTS _hfan h1 hx (hFF ▸ hy)
  have hfan' := lvd_fan_vPrime_ePrime _hfan h1 hx hFF
  rw [← lvd_faceMap_symm_eq _hfan h1 hyd,
    ← lvd_faceMap_symm_eq hfan' h2 (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hyd hy)]
  exact INVERSE_FACE_EQ_INV_FACE_LOCALLIZED _hfan h1 h2 hx hFF y hy

private theorem lvd_azimCycle_fst {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2 =
      azimCycle_p3 (EE_p3 y.1 (ePrime_p3 E FF)) x y.1 y.2 := by
  obtain ⟨H2, h2⟩ := lvd_hypCarrier (lvd_fan_vPrime_ePrime hfan hHS hv hFF)
  exact congrArg Prod.fst (IN_FF_IMP_AZIM_CYCLE_EQ hfan hHS h2 hv hFF y hy)

theorem AZIM_CY_FST_Y_IN_FF {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {xx y : V3 × V3} (hxx : xx ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face xx) (hy : y ∈ FF) :
    (azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2, y.1) ∈ FF ∧
      (HS.faceMap.symm : V3 × V3 → V3 × V3) y =
        (azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2, y.1) := by
  have hinv := lvd_faceMap_symm_eq hfan hHS (FACE_SUBSET_DARTS hfan hHS hxx (hFF ▸ hy))
  exact ⟨hinv ▸ hFF.symm ▸ Hypermap.faceMap_symm_mem_face HS (hFF ▸ hy), hinv⟩

/-! ## Fan quantities after localization -/

theorem CARD_E_GT1_EQ_CARD_E_PRIME {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    (1 < Set.ncard (EE_p3 y.1 E)) ↔ (1 < Set.ncard (EE_p3 y.1 (ePrime_p3 E FF))) := by
  obtain ⟨a, b⟩ := y; dsimp only
  have hyd := FACE_SUBSET_DARTS _hfan hHS hv (hFF ▸ hy)
  have hfan' := lvd_fan_vPrime_ePrime _hfan hHS hv hFF
  have hfin := FAN_IMP_FINITE_EE _hfan a
  have hfin' := FAN_IMP_FINITE_EE hfan' a
  have hsub := SUBSET_IMP_SO_DO_EE (E_PRIME_SUBSET_E E FF) a
  refine ⟨fun hgt => ?_, fun hgt' => lt_of_lt_of_le hgt' (Set.ncard_le_ncard hsub hfin)⟩
  have hnotsub : ¬(EE_p3 a E ⊆ {b}) := fun hc => by
    have := (Set.ncard_le_ncard hc (Set.finite_singleton b)).trans_eq (Set.ncard_singleton b)
    omega
  obtain ⟨hne, -, -⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 a E) (p := b) hnotsub hfin x a
  have hfirst := lvd_azimCycle_fst _hfan hHS hv hFF (y := (a, b)) hy
  have hEab : ({a, b} : Set V3) ∈ E := hyd.resolve_right fun ⟨_, _, hEE⟩ => by
    rw [hEE, Set.ncard_empty] at hgt; omega
  have hbE' : b ∈ EE_p3 a (ePrime_p3 E FF) := ⟨a, b, rfl, hEab, hy⟩
  have hsub' : ¬(EE_p3 a (ePrime_p3 E FF) ⊆ {b}) := fun hs =>
    hne (hfirst.trans (W_SUBSET_SINGLETON_IMP_IDE hs x a))
  obtain ⟨hne', hmem', -⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 a (ePrime_p3 E FF)) (p := b) hsub'
    hfin' x a
  have h2le : Set.ncard ({b, azimCycle_p3 (EE_p3 a (ePrime_p3 E FF)) x a b} : Set V3) ≤
      Set.ncard (EE_p3 a (ePrime_p3 E FF)) :=
    Set.ncard_le_ncard (Set.pair_subset hbE' hmem') hfin'
  rw [Set.ncard_pair hne'.symm] at h2le
  omega

theorem AZIM_IN_FAN_EQ_IZIM_E_PRIME {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN 0 V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 0 V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    azimInFan_p3 y E = azimInFan_p3 y (ePrime_p3 E FF) := by
  simp only [azimInFan_p3, CARD_E_GT1_EQ_CARD_E_PRIME _hfan hHS hv hFF hy,
    lvd_azimCycle_fst _hfan hHS hv hFF hy]

theorem EE_FST_Y_EQ_SET_SET_SNDY {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    EE_p3 y.1 E = {y.2} ↔ EE_p3 y.1 (ePrime_p3 E FF) = {y.2} := by
  obtain ⟨a, b⟩ := y; dsimp only
  have hsub := SUBSET_IMP_SO_DO_EE (E_PRIME_SUBSET_E E FF) a
  rcases FACE_SUBSET_DARTS _hfan hHS hv (hFF ▸ hy) with hEab | ⟨-, -, hEE⟩
  · constructor
    · intro hEE
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨a, b, rfl, hEab, hy⟩, fun _ hz => Set.mem_singleton_iff.mp (hEE ▸ hsub hz)⟩
    · intro hEE'
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hEab, fun z hz => ?_⟩
      by_contra hzb
      have hnotsub : ¬(EE_p3 a E ⊆ {b}) := fun hc => hzb (hc hz)
      obtain ⟨hne, -, -⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 a E) (p := b) hnotsub
        (FAN_IMP_FINITE_EE _hfan a) x a
      exact hne ((lvd_azimCycle_fst _hfan hHS hv hFF (y := (a, b)) hy).trans
        (W_SUBSET_SINGLETON_IMP_IDE (by rw [hEE']) x a))
  · have hEE' : EE_p3 a (ePrime_p3 E FF) = ∅ :=
      Set.subset_empty_iff.mp (hEE ▸ hsub)
    rw [hEE, hEE']

theorem WEDGE_IN_FAN_EQ_WITH_E_PRIME {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN 0 V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 0 V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    wedgeInFanGe_p3 y E = wedgeInFanGe_p3 y (ePrime_p3 E FF) ∧
      wedgeInFanGt_p3 y E = wedgeInFanGt_p3 y (ePrime_p3 E FF) := by
  simp only [wedgeInFanGe_p3, wedgeInFanGt_p3, CARD_E_GT1_EQ_CARD_E_PRIME _hfan hHS hv hFF hy,
    lvd_azimCycle_fst _hfan hHS hv hFF hy, EE_FST_Y_EQ_SET_SET_SNDY _hfan hHS hv hFF hy, and_self]

/-! ## Dart set and `dih2k` of the localized hypermap -/

theorem DARTS_E_PRIME_EQ_FF_UNION_SWITCH {E : Set (Set V3)} {V : Set V3}
    {FF : Set (V3 × V3)} (h : ∀ x ∈ FF, {x.1, x.2} ∈ E) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := by
  ext ⟨a, b⟩
  constructor
  · rintro (⟨u, v, hab, -, hFF⟩ | ⟨-, ⟨-, w, hwFF⟩, hEE⟩)
    · rcases Set.pair_eq_pair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hFF
      · exact Or.inr hFF
    · dsimp only at hEE
      have hm : w ∈ EE_p3 a (ePrime_p3 E FF) := ⟨a, w, rfl, h (a, w) hwFF, hwFF⟩
      rw [hEE] at hm; exact hm.elim
  · rintro (h' | h')
    · exact Or.inl ⟨a, b, rfl, h (a, b) h', h'⟩
    · exact Or.inl ⟨b, a, Set.pair_comm a b, h (b, a) h', h'⟩

theorem CARD_FF_GT1_FF_SUBSET {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hFF : FF = HS.face x)
    (hcard : 1 < Set.ncard FF) :
    ∀ y ∈ FF, {y.1, y.2} ∈ E := by
  have hxmem : x ∈ HS.darts := by
    by_contra hx
    rw [hFF, Hypermap.face, orbitMap_eq_singleton (HS.faceMap_permutes x hx), Set.ncard_singleton]
      at hcard
    omega
  intro y hy
  have hyface : y ∈ HS.face x := hFF ▸ hy
  have hyd : y ∈ dartsOfHyp_p3 E V := hHS.1 ▸ HS.face_subset_darts hxmem hyface
  refine hyd.resolve_right fun ⟨h12, _, hEE⟩ => ?_
  have hfix : HS.faceMap y = y := by
    rw [hHS.2.2.2]
    have hEE' : EE_p3 y.2 E = ∅ := h12 ▸ hEE
    simpa [ffOfHyp_p3, ivsAzimCycle_p3, hyd, hEE', Prod.ext_iff] using ⟨h12.symm, h12⟩
  rw [hFF, HS.face_eq_of_mem hyface, Hypermap.face, orbitMap_eq_singleton hfix, Set.ncard_singleton]
    at hcard
  omega

theorem DARTS_E_PRIME_GT1_SWITCH {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hFF : FF = HS.face x)
    (hcard : 1 < Set.ncard FF) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} :=
  DARTS_E_PRIME_EQ_FF_UNION_SWITCH (CARD_FF_GT1_FF_SUBSET _hfan hHS hFF hcard)

theorem FAN_FACE_GT1_IMAGE_EE_OF_HYP {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face x) (hcard : 1 < Set.ncard FF) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ (eeOfHyp_p3 v V E) '' FF := by
  rw [DARTS_E_PRIME_GT1_SWITCH _hfan hHS hFF hcard]
  congr 1
  have hFFsub : FF ⊆ dartsOfHyp_p3 E V := fun _ hz => FACE_SUBSET_DARTS _hfan hHS hx (hFF ▸ hz)
  ext ⟨a, b⟩
  refine ⟨fun hp => ⟨(b, a), hp, by simp [eeOfHyp_p3, hFFsub hp]⟩, fun ⟨q, hq, hqe⟩ => ?_⟩
  simp only [eeOfHyp_p3, hFFsub hq, ↓reduceIte] at hqe
  simpa [← hqe] using hq

theorem CARD_GT1_EE_OF_HYP_E_PRIME_EQ {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (_h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) (_hcard : 1 < Set.ncard FF) :
    ∀ x ∈ FF, eeOfHyp_p3 v V E x = eeOfHyp_p3 v (vPrime_p3 V FF) (ePrime_p3 E FF) x := fun y hy =>
      by
  have hyd := FACE_SUBSET_DARTS _hfan h1 hx (hFF ▸ hy)
  simp [eeOfHyp_p3, hyd, IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hyd hy]

theorem FF_DISJOINT_ITS_IMAGE_CARD_EQ {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) (hsimp : H2.Simple)
    (hcard : 2 < Set.ncard FF) :
    FF ∩ ((H2.nodeMap : V3 × V3 → V3 × V3) '' FF) = ∅ ∧
      Set.ncard FF = Set.ncard ((H2.nodeMap : V3 × V3 → V3 × V3) '' FF) := by
  have hface2 : FF = H2.face x := LOCALIZE_PRESERVE_FACE _hfan h1 h2 hx hFF
  have hx_d2 : x ∈ H2.darts := lvd_mem_darts h2 (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx (hFF.symm
    ▸ H1.mem_face_self x))
  have hno : ∀ z ∈ FF, (H2.nodeMap : V3 × V3 → V3 × V3) z ≠ z := fun z hz hfix => by
    have hz_d2 : z ∈ H2.darts := H2.face_subset_darts hx_d2 (hface2 ▸ hz)
    have hface_z : H2.face z = FF := (H2.face_eq_of_mem (hface2 ▸ hz)).symm.trans hface2.symm
    have hinv_e : H2.edgeMap.symm = H2.edgeMap := (EDGE_MAP_RESO_INVERSE H2).1.mp (lvd_edgeMap_sq
      h2)
    have h_inv2 : ∀ d, H2.nodeMap d = H2.edgeMap (H2.faceMap.symm d) := fun d => by
      have h := congrFun (congrArg DFunLike.coe H2.inverse2_hypermap_maps.2.1) d
      simpa [Equiv.Perm.mul_apply, hinv_e] using h
    have hf_inv : H2.faceMap.symm z = H2.edgeMap z := by
      have h := congrArg H2.edgeMap.symm ((h_inv2 z).symm.trans hfix)
      rwa [Equiv.symm_apply_apply, hinv_e] at h
    have hfe : H2.faceMap (H2.edgeMap z) = z := by
      rw [← hf_inv, Equiv.apply_symm_apply]
    have hy_face : H2.face (H2.faceMap z) = FF :=
      (H2.face_eq_of_mem (by simpa using H2.pow_faceMap_mem_face z 1)).symm.trans hface_z
    have hny : H2.nodeMap (H2.faceMap z) = H2.edgeMap z := by
      rw [h_inv2, Equiv.symm_apply_apply]
    have he_inter : H2.edgeMap z ∈ H2.node (H2.faceMap z) ∩ H2.face (H2.faceMap z) :=
      ⟨hny ▸ apply_mem_orbitMap H2.nodeMap _,
        hy_face.symm ▸ hf_inv ▸ hface_z ▸ Hypermap.faceMap_symm_mem_face H2 (H2.mem_face_self z)⟩
    have hey : H2.edgeMap z = H2.faceMap z :=
      Set.mem_singleton_iff.mp (hsimp _ (H2.faceMap_apply_mem hz_d2) ▸ he_inter)
    have hf2 : (H2.faceMap ^ 2) z = z := by rw [pow_two, Equiv.Perm.mul_apply, ← hey]; exact hfe
    have hle : Set.ncard FF ≤ 2 := by
      rw [← hface_z]; simpa [Hypermap.face] using card_orbit_le H2.faceMap two_ne_zero hf2
    omega
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyFF, z, hzFF, hzy⟩ => ?_,
    (Set.ncard_image_of_injective FF H2.nodeMap.injective).symm⟩
  have hface_z : H2.face z = FF := (H2.face_eq_of_mem (hface2 ▸ hzFF)).symm.trans hface2.symm
  have hy_inter : y ∈ H2.node z ∩ H2.face z :=
    ⟨hzy ▸ apply_mem_orbitMap H2.nodeMap z, hface_z.symm ▸ hyFF⟩
  exact hno z hzFF (hzy.trans (Set.mem_singleton_iff.mp
    (hsimp z (H2.face_subset_darts hx_d2 (hface2 ▸ hzFF)) ▸ hy_inter)))

theorem SIMPLE_FACE_DISJOINT_NODE_MAP_2 {α : Type*} [DecidableEq α] {H : Hypermap α}
    {x : α} (hx : x ∈ H.darts) (hsimple : H.Simple)
    (hdisj : H.face x ∩ ((H.nodeMap : α → α) '' H.face x) = ∅)
    (hcover : (↑H.darts : Set α) = H.face x ∪ ((H.nodeMap : α → α) '' H.face x)) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ≠ x ∧
      (H.nodeMap : α → α) ((H.nodeMap : α → α) x) = x := by
  have hdj := Set.disjoint_iff_inter_eq_empty.mpr hdisj
  have hkey : ∀ z ∈ H.face x, (H.nodeMap : α → α) ((H.nodeMap : α → α) z) = z := fun z hzf => by
    have hzd : z ∈ H.darts := H.face_subset_darts hx hzf
    have hnn_d : (H.nodeMap : α → α) ((H.nodeMap : α → α) z) ∈ (↑H.darts : Set α) :=
      H.nodeMap_apply_mem (H.nodeMap_apply_mem hzd)
    have hnn_f : (H.nodeMap : α → α) ((H.nodeMap : α → α) z) ∈ H.face x :=
      (hcover ▸ hnn_d).resolve_right fun ⟨w, hwf, hwz⟩ =>
        Set.disjoint_left.mp hdj (H.nodeMap.injective hwz ▸ hwf) ⟨z, hzf, rfl⟩
    have hmem : (H.nodeMap : α → α) ((H.nodeMap : α → α) z) ∈ H.node z ∩ H.face z :=
      ⟨by simpa [Hypermap.node, pow_two] using pow_apply_mem_orbitMap H.nodeMap 2 z,
        (H.face_eq_of_mem hzf).symm ▸ hnn_f⟩
    exact Set.mem_singleton_iff.mp (hsimple z hzd ▸ hmem)
  intro y hy
  rcases (hcover ▸ hy : y ∈ H.face x ∪ (H.nodeMap : α → α) '' H.face x) with hyf | ⟨z, hzf, rfl⟩
  · exact ⟨fun hny => Set.disjoint_left.mp hdj hyf ⟨y, hyf, hny⟩, hkey y hyf⟩
  · exact ⟨fun hny => Set.disjoint_left.mp hdj ((H.nodeMap.injective hny).symm ▸ hzf) ⟨z, hzf, rfl⟩,
      congrArg H.nodeMap (hkey z hzf)⟩

theorem DIH2K_IMP_SIMPLE_HYPERMAP2 {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) : H.Simple :=
  DIH2K_IMP_SIMPLE_HYPERMAP hd hk

theorem DIH2K_FACE_SIMPLIZED {α : Type*} [DecidableEq α] {H : Hypermap α} {x : α} :
    hasOrders_p3 (H.edgeMap : α → α) 2 ∧ x ∈ H.darts ∧ H.Simple ∧
      H.face x ∩ ((H.nodeMap : α → α) '' H.face x) = ∅ ∧
      (↑H.darts : Set α) = H.face x ∪ ((H.nodeMap : α → α) '' H.face x) ↔
      dih2k_p3 H (H.face x).ncard ∧ x ∈ H.darts := by
  have hAfin := H.face_finite x
  have hBfin := hAfin.image (H.nodeMap : α → α)
  have hBcard : ((H.nodeMap : α → α) '' H.face x).ncard = (H.face x).ncard :=
    Set.ncard_image_of_injective _ H.nodeMap.injective
  constructor
  · rintro ⟨hedge2, hx, hsimple, hdisj, hcover⟩
    have hedge_sq : (H.edgeMap * H.edgeMap : Equiv.Perm α) = 1 :=
      Equiv.ext fun y => by simpa [Equiv.Perm.mul_apply] using congrFun hedge2.2 y
    have hkey := SIMPLE_FACE_DISJOINT_NODE_MAP_2 hx hsimple hdisj hcover
    have hnode_sq : (H.nodeMap * H.nodeMap : Equiv.Perm α) = 1 := Equiv.ext fun y => by
      by_cases hy : y ∈ H.darts
      · simpa [Equiv.Perm.mul_apply] using (hkey y hy).2
      · simp [Equiv.Perm.mul_apply, H.nodeMap_permutes y hy]
    have hcommP : (H.faceMap * H.nodeMap : Equiv.Perm α) = H.nodeMap * H.faceMap.symm := by
      have hfe : H.faceMap = H.nodeMap * H.edgeMap := by
        rw [H.faceMap_eq_inv, mul_inv_rev,
          inv_eq_of_mul_eq_one_left hedge_sq, inv_eq_of_mul_eq_one_left hnode_sq]
      conv_lhs => rw [hfe]
      rw [mul_assoc, show H.edgeMap * H.nodeMap = H.faceMap.symm from H.edgeMap_mul_nodeMap]
    have hiterP : ∀ n : ℕ, (H.faceMap ^ n * H.nodeMap : Equiv.Perm α) = H.nodeMap * H.faceMap.symm ^
      n :=
      fun n => by
        induction n with
        | zero => simp
        | succ m ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hcommP, mul_assoc, ← pow_succ']
    have horbit : ∀ z ∈ H.face x, H.face (H.nodeMap z) = (H.nodeMap : α → α) '' H.face x := fun z hz
      => by
      have hzorb : orbitMap H.faceMap.symm z = H.face x :=
        (FACE_NODE_EDGE_ORBIT_INVERSE H z).1.symm.trans (H.face_eq_of_mem hz).symm
      ext u
      refine ⟨fun ⟨n, hn⟩ => ⟨(H.faceMap.symm ^ n) z, hzorb ▸ pow_apply_mem_orbitMap _ n z, ?_⟩,
        fun ⟨w, hw, hwu⟩ => ?_⟩
      · have h := congrFun (congrArg DFunLike.coe (hiterP n)) z
        simpa [Equiv.Perm.mul_apply, hn] using h.symm
      · obtain ⟨n, hn⟩ := hzorb.symm ▸ hw
        have h := congrFun (congrArg DFunLike.coe (hiterP n)) z
        exact ⟨n, by simpa [Equiv.Perm.mul_apply, hn, hwu] using h⟩
    have himg_nn : (H.nodeMap : α → α) '' ((H.nodeMap : α → α) '' H.face x) = H.face x := by
      have hsquare : ((H.nodeMap : α → α) ∘ H.nodeMap) = id := by
        funext w
        simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm α => p w) hnode_sq
      rw [← Set.image_comp, hsquare, Set.image_id]
    refine ⟨⟨?_, ?_, ⟨?_, ?_⟩, hedge2, ⟨?_, ?_⟩⟩, hx⟩
    · have h1 : (↑H.darts : Set α).ncard = (H.face x).ncard + ((H.nodeMap : α → α) '' H.face
      x).ncard := by
        rw [hcover, Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr hdisj) hAfin hBfin]
      rw [← Set.ncard_coe_finset H.darts, h1, hBcard]; ring
    · intro y hy
      rcases (hcover ▸ hy : y ∈ H.face x ∪ (H.nodeMap : α → α) '' H.face x) with hyA | ⟨z, hzA, rfl⟩
      · rw [(H.face_eq_of_mem hyA).symm, hcover]
      · rw [horbit z hzA, himg_nn, Set.union_comm, hcover]
    · intro i hi0 hik hid
      have hxi : (H.faceMap ^ i) x = x := by simpa [Equiv.Perm.coe_pow] using congrFun hid x
      have hle : (H.face x).ncard ≤ ({n : ℕ | n < i}).ncard := by
        rw [Hypermap.face, ITER_CYCLIC_ORBIT H.faceMap hi0 hxi]
        exact Set.ncard_image_le (Set.finite_lt_nat i)
      have h3 : ({n : ℕ | n < i}).ncard = i := by
        rw [show {n : ℕ | n < i} = (↑(Finset.range i) : Set ℕ) from Set.ext fun _ =>
          Finset.mem_range.symm,
          Set.ncard_coe_finset, Finset.card_range]
      omega
    · funext y
      by_cases hy : y ∈ H.darts
      · rcases (hcover ▸ hy : y ∈ H.face x ∪ (H.nodeMap : α → α) '' H.face x) with hyA | ⟨z, hzA,
        rfl⟩
        · simpa [Equiv.Perm.coe_pow] using FACE_CYCLE_CARD H hyA
        · have hnk : (H.face (H.nodeMap z)).ncard = (H.face x).ncard := by rw [horbit z hzA, hBcard]
          simpa [hnk, Equiv.Perm.coe_pow] using FACE_CYCLE_CARD H (H.mem_face_self (H.nodeMap z))
      · exact Function.iterate_fixed (H.faceMap_permutes y hy) _
    · intro i hi0 hi2 hid
      rw [show i = 1 from by omega, Function.iterate_one] at hid
      exact (hkey x hx).1 (congrFun hid x)
    · funext y
      simpa [Function.iterate_succ_apply', Equiv.Perm.mul_apply] using
        congrFun (congrArg DFunLike.coe hnode_sq) y
  · rintro ⟨hd, hx⟩
    have hk_pos : (H.face x).ncard ≠ 0 :=
      ((Set.ncard_pos hAfin).mpr ⟨x, H.mem_face_self x⟩).ne'
    have hsimple := DIH2K_IMP_SIMPLE_HYPERMAP hd hk_pos
    obtain ⟨hcard, hcover_all, _, hedgeOrd, _⟩ := hd
    have hcover := hcover_all x hx
    have h := Set.ncard_union_add_ncard_inter (H.face x) ((H.nodeMap : α → α) '' H.face x) hAfin
      hBfin
    rw [← hcover, Set.ncard_coe_finset, hcard, hBcard] at h
    have hdisj : H.face x ∩ ((H.nodeMap : α → α) '' H.face x) = ∅ :=
      (Set.ncard_eq_zero (hAfin.subset Set.inter_subset_left)).mp (by omega)
    exact ⟨hedgeOrd, hx, hsimple, hdisj, hcover⟩

theorem DIH_K_HYP_E_PRIME {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) (hsimp : H2.Simple)
    (hcard : 2 < Set.ncard FF) :
    dih2k_p3 H2 (Set.ncard FF) := by
  have hface2 : FF = H2.face x := LOCALIZE_PRESERVE_FACE _hfan h1 h2 hx hFF
  have hx_d2 : x ∈ H2.darts := lvd_mem_darts h2
    (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx (hFF.symm ▸ H1.mem_face_self x))
  have hedge_sq := lvd_edgeMap_sq h2
  have hedge2 : hasOrders_p3 (H2.edgeMap : V3 × V3 → V3 × V3) 2 := by
    rw [HAS_ORD2_INTERPRET]
    refine ⟨?_, fun hid => ?_⟩
    · funext d
      simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm (V3 × V3) => p d) hedge_sq
    · have hid' : H2.edgeMap = 1 := Equiv.ext fun d => congrFun hid d
      have hn : H2.nodeMap = H2.faceMap.symm :=
        eq_inv_of_mul_eq_one_left (by simpa [hid'] using H2.hypermap_cyclic.1)
      have hsimple := hsimp x hx_d2
      rw [Hypermap.node, hn, H2.faceMap_permutes.orbitMap_symm x, ← Hypermap.face,
        Set.inter_self, ← hface2] at hsimple
      rw [hsimple, Set.ncard_singleton] at hcard
      omega
  have hdisj : H2.face x ∩ ((H2.nodeMap : V3 × V3 → V3 × V3) '' H2.face x) = ∅ :=
    hface2 ▸ (FF_DISJOINT_ITS_IMAGE_CARD_EQ _hfan h1 h2 hx hFF hsimp hcard).1
  have hcover : (↑H2.darts : Set (V3 × V3)) =
      H2.face x ∪ ((H2.nodeMap : V3 × V3 → V3 × V3) '' H2.face x) := by
    have hgt1 : 1 < Set.ncard FF := by omega
    have hdarts : (↑H2.darts : Set (V3 × V3)) = FF ∪ (eeOfHyp_p3 v V E) '' FF :=
      h2.1.trans (FAN_FACE_GT1_IMAGE_EE_OF_HYP _hfan h1 hx hFF hgt1)
    have himg_e : (eeOfHyp_p3 v V E) '' FF = (H2.edgeMap : V3 × V3 → V3 × V3) '' FF := by
      refine Set.image_congr fun y hy => ?_
      rw [h2.2.1]
      exact CARD_GT1_EE_OF_HYP_E_PRIME_EQ _hfan h1 h2 hx hFF hgt1 y hy
    have hmul : H2.nodeMap * H2.faceMap = H2.edgeMap :=
      (eq_inv_of_mul_eq_one_left H2.hypermap_cyclic.1).trans (inv_eq_of_mul_eq_one_left hedge_sq)
    have hcomp : (H2.edgeMap : V3 × V3 → V3 × V3) = (H2.nodeMap : V3 × V3 → V3 × V3) ∘ H2.faceMap :=
      funext fun d => by simpa [Equiv.Perm.mul_apply] using (congrFun (congrArg DFunLike.coe hmul)
        d).symm
    rw [hdarts, himg_e, hcomp, Set.image_comp, hface2, ← (ENF_IMAGE_ITSELF H2 x).2.2]
  have hres := (DIH2K_FACE_SIMPLIZED (H := H2) (x := x)).mp ⟨hedge2, hx_d2, hsimp, hdisj, hcover⟩
  exact hface2.symm ▸ hres.1

/-! ## The main theorem `LVDUCXU` -/

theorem LVDUCXU {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    (hFF : FF = H1.face x) {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2) :
    FF = H2.face x ∧
      (∀ y ∈ FF, azimInFan_p3 y E = azimInFan_p3 y (ePrime_p3 E FF) ∧
        wedgeInFanGe_p3 y E = wedgeInFanGe_p3 y (ePrime_p3 E FF) ∧
        wedgeInFanGt_p3 y E = wedgeInFanGt_p3 y (ePrime_p3 E FF)) ∧
      (2 < Set.ncard FF ∧ H2.Simple →
        localFan_p3 (vPrime_p3 V FF) (ePrime_p3 E FF) FF) := by
  have hface2 := LOCALIZE_PRESERVE_FACE _hfan h1 h2 hx hFF
  exact ⟨hface2, fun y hy => ⟨AZIM_IN_FAN_EQ_IZIM_E_PRIME _hfan h1 hx hFF hy,
      WEDGE_IN_FAN_EQ_WITH_E_PRIME _hfan h1 hx hFF hy⟩,
    fun ⟨hcard, hsimp⟩ => ⟨H2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
      lvd_fan_vPrime_ePrime _hfan h1 hx hFF,
      ⟨x, lvd_mem_darts h2 (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx (hFF.symm ▸ H1.mem_face_self
          x)), hface2⟩,
      DIH_K_HYP_E_PRIME _hfan h1 h2 hx hFF hsimp hcard⟩⟩

end Kepler.Text
end

/-! ### Section: `FullySurroundedSlice` -/
section
/-!
# Kepler.Text.Local.FullySurroundedSlice

Consolidated `FullySurrounded → ConvexLocalFan` face-slice localization module,
providing `p21_hL_of_fullySurrounded`, `p20_face_representation`, and
face-orbit / angle helpers for LP split-fan estimates.
-/


namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Kepler.Text.TameLp

theorem p20_face_representation {α : Type*} [DecidableEq α] (H : Hypermap α)
    {u : Set α} (hu : u ∈ H.faceSet) :
    ∃ x, x ∈ H.darts ∧ u = H.face x :=
  let ⟨x, hx, hxu⟩ := hu; ⟨x, hx, hxu.symm⟩

/-! ## 1. Face Size ≥ 3 and Fully-Surrounded Degree / `fan80` / Conforming -/

theorem p22c3_cardFaceGe3_of_degGt1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    3 ≤ ((hypermapOfFanTl V E hfan).face d).ncard := by
  set H := hypermapOfFanTl V E hfan
  have hdarts : d ∈ H.darts := mem_dartsTl hd
  have hf_d_eq : H.faceMap d = (d.2, inverseSigmaFan 0 V E d.2 d.1) := by
    rw [faceMapTl_apply hd]; rfl
  have hne : H.faceMap d ≠ d := fun he =>
    edge_ne_of_fan hfan hd (by rw [hf_d_eq, Prod.mk.injEq] at he; exact he.1.symm)
  have hfd1 : H.faceMap d ∈ dart1OfFan V E := dartsTl_coe ▸ H.faceMap_permutes.apply_mem hdarts
  have hfin : (H.face d).Finite := orbitMap_finite H.faceMap_permutes d
  have hpair : ({d, H.faceMap d} : Set (V3 × V3)) ⊆ H.face d := fun _ hz => by
    rcases hz with h | h
    · exact h ▸ H.mem_face_self d
    · exact h ▸ apply_mem_orbitMap H.faceMap d
  have h2 : 2 ≤ (H.face d).ncard :=
    Set.ncard_pair hne.symm ▸ Set.ncard_le_ncard hpair hfin
  by_contra hcon
  have hsub_eq : ({d, H.faceMap d} : Set (V3 × V3)) = H.face d :=
    Set.eq_of_subset_of_ncard_le hpair (by rw [Set.ncard_pair hne.symm]; omega) hfin
  have hf2 : H.faceMap (H.faceMap d) ∈ ({d, H.faceMap d} : Set (V3 × V3)) := by
    rw [hsub_eq]
    have h := pow_apply_mem_orbitMap H.faceMap 2 d
    rwa [pow_two, Equiv.Perm.mul_apply] at h
  rcases hf2 with h22 | h22
  · have hι : inverseSigmaFan 0 V E d.2 d.1 = d.1 := by
      have h : H.faceMap (H.faceMap d) = (d.1, d.2) := h22
      rw [faceMapTl_apply hfd1, hf_d_eq] at h
      exact (Prod.mk.injEq .. ▸ h).1
    have hfan21 := FAN_in_setOfEdge 0 V E d.2 d.1 hfan (Set.pair_comm d.2 d.1 ▸ hd)
    obtain ⟨hmem, hsig⟩ := inverseSigmaFan_eq hfan hfan21.2.2.1 hι
    have hne1 : setOfEdge d.2 V E ≠ {d.1} := fun he => by
      have := hcard d.2 hfan21.1; rw [he, Set.ncard_singleton] at this; omega
    exact (SIGMA_FAN hne1 hfan hmem).2.1 hsig
  · exact hne (H.faceMap.injective h22)

theorem p22c3_cardSetOfEdgeGt1ImpCardFaceGe3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {x : V3 × V3} (hx : x ∈ dartOfFan V E) :
    3 ≤ ((hypermapOfFanTl V E hfan).face x).ncard := by
  rcases hx with ⟨-, h1V, hiso⟩ | h
  · have := hcard x.1 h1V; simp [hiso] at this
  · exact p22c3_cardFaceGe3_of_degGt1 (d := x) hfan h hcard

theorem p22a_fs_has_edge {V : Set V3} {E : Set (Set V3)} (hfs : FullySurrounded V E) :
    ∀ v ∈ V, ∃ w, {v, w} ∈ E := fun v hv => by
  by_contra hcon
  have hiso : setOfEdge v V E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => hcon ⟨w, hw.1⟩
  have hπ := hfs (v, v) (Or.inl ⟨rfl, hv, hiso⟩)
  unfold azimDart at hπ; simp only [↓reduceIte] at hπ; linarith [Real.pi_pos]

theorem p22a_fs_ncard_gt1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := fun v hv =>
  let ⟨w, hw⟩ := p22a_fs_has_edge hfs v hv
  yk6_fs_ncard_gt1 hfan hfs (show (v, w) ∈ dart1OfFan V E from hw)

theorem p22a_fully_surrounded_imp_conforming {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (h80 : fan80 0 V E) :
    conformingFan 0 V E hfan :=
  PIIJBJK 0 V E hfan ⟨hfan, p22a_fs_ncard_gt1 hfan hfs, h80⟩

theorem p22b_inE_imp_in_dart {V : Set V3} {E : Set (Set V3)} {v u : V3}
    (h : {v, u} ∈ E) : (v, u) ∈ dartOfFan V E :=
  Or.inr h

theorem p22b_azimDart_dart1 {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hfan : FAN 0 V E) (hd : d ∈ dart1OfFan V E)
    (hcard : 1 < (setOfEdge d.1 V E).ncard) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  unfold Fan.azimDart Fan.azimFan
  simp [edge_ne_of_fan hfan hd, hcard]

theorem p22b_fs_dartOfFan_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E := by
  have hempty : {d : V3 × V3 | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun d ⟨_, h1V, hiso⟩ => by
      obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs d.1 h1V
      have hmem : w ∈ setOfEdge d.1 V E := (properties_of_setOfEdge_fan 0 V E d.1 w hfan).mp hw
      exact (hiso ▸ hmem).elim
  unfold dartOfFan; rw [hempty, Set.empty_union]

theorem p22b_fs_azimDart_eq {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hd : d ∈ dartOfFan V E) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  have hd1 : d ∈ dart1OfFan V E := p22b_fs_dartOfFan_eq hfan hfs ▸ hd
  exact p22b_azimDart_dart1 hfan hd1
    (p22a_fs_ncard_gt1 hfan hfs d.1 (hfan.1 (Set.mem_sUnion_of_mem (by simp) hd1)))

theorem p22b_azimDart_pos {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    ∀ d ∈ dartOfFan V E, 0 < azimDart V E d := by
  intro d hd
  unfold Fan.azimDart Fan.azimFan
  by_cases heq : d.1 = d.2
  · simp [heq, Real.pi_pos]
  · simp only [heq, ↓reduceIte]
    by_cases hcard : 1 < (setOfEdge d.1 V E).ncard
    · simp only [hcard, ↓reduceIte]
      have hd1 : d ∈ dart1OfFan V E := hd.resolve_left fun h => heq h.1
      have hmem : d.2 ∈ setOfEdge d.1 V E := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
      have hne : setOfEdge d.1 V E ≠ {d.2} := fun h => by
        rw [h, Set.ncard_singleton] at hcard; omega
      obtain ⟨hσmem, hσne, -⟩ := SIGMA_FAN hne hfan hmem
      refine lt_of_le_of_ne (azim_nonneg _ _ _ _) fun h0 => hσne.symm <|
        unique_azim0_point_fan hfan hd1 ((properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr hσmem)
          h0.symm
    · simp [hcard, Real.pi_pos]

theorem p22b_fully_surrounded_imp_fan80 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) : fan80 0 V E := fun v u hvu => by
  have hd : (v, u) ∈ dartOfFan V E := Or.inr hvu
  rw [← p22b_fs_azimDart_eq hfan hfs hd]
  exact ⟨p22b_azimDart_pos hfan (v, u) hd, hfs (v, u) hd⟩

/-! ## 2. `azimDart` ↔ `azimInFan_p3` and Localization Conditionals -/

theorem p22c_azimDart_eq_azimInFan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {x : V3 × V3} (hx : {x.1, x.2} ∈ E) :
    azimDart V E x = azimInFan_p3 x E := by
  have hEE : EE_p3 x.1 E = setOfEdge x.1 V E := Set.ext fun w =>
    ⟨fun h => ⟨h, hfan.1 (Set.mem_sUnion_of_mem (by simp) h)⟩, fun h => h.1⟩
  have hmem : x.2 ∈ setOfEdge x.1 V E := ⟨hx, hfan.1 (Set.mem_sUnion_of_mem (by simp) hx)⟩
  unfold Fan.azimDart Fan.azimFan azimInFan_p3
  rw [ite_eq_right_iff.mpr fun h => absurd h (edge_ne_of_fan hfan hx), hEE]
  by_cases hc : 1 < (setOfEdge x.1 V E).ncard
  · simp only [hc, ↓reduceIte]
    rw [show azimCycle_p3 (setOfEdge x.1 V E) 0 x.1 x.2 = sigmaFan 0 V E x.1 x.2 from
      AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hmem]
  · simp [hc]

theorem p22c2_face_subset_darts {α : Type*} [DecidableEq α] (H : Hypermap α)
    {x : α} (hx : x ∈ H.darts) :
    H.face x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.faceMap_permutes hx

theorem p22c2_dartsOfHyp_subset {V : Set V3} {E : Set (Set V3)} (hfs : FullySurrounded V E) :
    dartsOfHyp_p3 E V ⊆ {d : V3 × V3 | {d.1, d.2} ∈ E} := by
  rintro d (hord | hself)
  · exact hord
  · obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs d.1 hself.2.1
    exact (hself.2.2 ▸ (show w ∈ EE_p3 d.1 E from hw)).elim

theorem p22c2_f_surr_localization_cond {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hcard : 2 < FF.ncard) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) := by
  obtain ⟨hface2, hazimWedge, hlocal⟩ := LVDUCXU hfan h1 hx hFF h2
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
  refine ⟨LocalFan.of_localFan_p3 (hlocal ⟨hcard, hsimple⟩) hno, hface2, fun y hy => ?_,
    fun y hy => (hazimWedge y hy).2.2, fun y hy => (hazimWedge y hy).2.1⟩
  have hyE : {y.1, y.2} ∈ E := p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)
  calc azimDart V E y = azimInFan_p3 y E := p22c_azimDart_eq_azimInFan hfan hyE
    _ = azimInFan_p3 y (ePrime_p3 E FF) := (hazimWedge y hy).1
    _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y :=
        (p22c_azimDart_eq_azimInFan hfan' ⟨y.1, y.2, rfl, hyE, hy⟩).symm

theorem p22c3_fullySurrounded_cardFaceGe3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {x : V3 × V3} (hx : x ∈ dartOfFan V E) :
    3 ≤ ((hypermapOfFanTl V E hfan).face x).ncard :=
  p22c3_cardSetOfEdgeGt1ImpCardFaceGe3 hfan (p22a_fs_ncard_gt1 hfan hfs) hx

theorem p22c3_hcard_bridge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    {FF : Set (V3 × V3)} (hFF : FF = H1.face x) (hfs : FullySurrounded V E) :
    2 < FF.ncard := by
  have h3 := p22c3_fullySurrounded_cardFaceGe3 hfan hfs (Or.inr (p22c2_dartsOfHyp_subset hfs hx))
  have hperm : H1.faceMap = (hypermapOfFanTl V E hfan).faceMap := Equiv.ext fun d => by
    rw [congrFun h1.2.2.2 d, ffOfHyp_p3_eq_faceMap hfan d]; rfl
  have hface : H1.face x = (hypermapOfFanTl V E hfan).face x := by
    change orbitMap H1.faceMap x = orbitMap (hypermapOfFanTl V E hfan).faceMap x
    rw [hperm]
  rw [hFF, hface]; omega

theorem p22c2_f_surr_localization_cond_noHcard {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) :=
  p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs
    (p22c3_hcard_bridge hfan h1 hx hFF hfs) hsimple hno

theorem p22c2_vPrime_subset_sUnion {V : Set V3} {E : Set (Set V3)}
    {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    (hfs : FullySurrounded V E) :
    vPrime_p3 V FF ⊆ ⋃₀ ePrime_p3 E FF := by
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1
    (Finset.mem_coe.mp (h1.1.symm ▸ hx))
  rintro y ⟨-, w, hyw⟩
  exact Set.mem_sUnion.mpr
    ⟨{y, w}, ⟨y, w, rfl, p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hyw), hyw⟩, by simp⟩

private theorem noIsolated_of_hsub_slice {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) (hsub : V ⊆ ⋃₀ E) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  obtain ⟨e, heE, hev⟩ := Set.mem_sUnion.mp (hsub hv)
  obtain ⟨hfin, h2⟩ := hfan.2.1 e heE
  have ⟨w, hws, hwv⟩ : ∃ w ∈ hfin.toFinset, w ≠ v := by
    by_contra hcon; push Not at hcon
    have hle := (Finset.card_le_card fun x hx => Finset.mem_singleton.mpr (hcon x hx)).trans
      (Finset.card_singleton v).le
    omega
  have hsubVW : ({v, w} : Set V3) ⊆ e := by
    rintro _ (rfl | rfl); exacts [hev, hfin.mem_toFinset.mp hws]
  have hEq : ({v, w} : Set V3) = e := Set.eq_of_subset_of_ncard_le hsubVW (by
    rw [Set.ncard_pair hwv.symm, ← hfin.coe_toFinset, Set.ncard_coe_finset]; omega) hfin
  exact ⟨w, hEq ▸ heE⟩

theorem p22c2_noSlot_slice {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    (hfs : FullySurrounded V E) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF) :=
  hno_of_no_isolated <| noIsolated_of_hsub_slice
    (IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, Finset.mem_coe.mp
      (h1.1.symm ▸ hx), hFF⟩)
    (p22c2_vPrime_subset_sUnion h1 hx hFF hfs)

/-! ## 3. Non-Collinearity, Hypermap Equality, `Simple`, and `locSimple` -/

theorem p22d_dart1NotCollinear2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    ¬ Collinear3 (0 : V3) v w ∧ ¬ Collinear3 (0 : V3) v (sigmaFan 0 V E v w) := by
  have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw
  have hσ : sigmaFan 0 V E v w ∈ setOfEdge v V E := by
    by_cases hne : setOfEdge v V E = {w}
    · unfold sigmaFan; simp [hne]
    · exact (SIGMA_FAN hne hfan hw).1
  exact ⟨hfan.2.2.2.2.1 {v, w} hvw,
    hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσ)⟩

theorem p22d_isHypOn_maps_eq {V : Set V3} {E : Set (Set V3)}
    {H1 H2 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) (h2 : IsHypOn_p10 0 V E H2) :
    H1.darts = H2.darts ∧ (H1.edgeMap : V3 × V3 → V3 × V3) = H2.edgeMap ∧
      (H1.nodeMap : V3 × V3 → V3 × V3) = H2.nodeMap ∧
      (H1.faceMap : V3 × V3 → V3 × V3) = H2.faceMap :=
  ⟨Finset.coe_injective (h1.1.trans h2.1.symm), h1.2.1.trans h2.2.1.symm,
    h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩

theorem p22d_simple_congr {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (hn : H1.nodeMap = H2.nodeMap) (hf : H1.faceMap = H2.faceMap)
    (hd : H1.darts = H2.darts) (hs : H1.Simple) : H2.Simple := fun x hx => by
  have h := hs x (hd ▸ hx); rwa [Hypermap.node, Hypermap.face, hn, hf] at h

theorem p22d_simple_of_isHypOn {V : Set V3} {E : Set (Set V3)}
    {H1 H2 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) (h2 : IsHypOn_p10 0 V E H2)
    (hs : H1.Simple) : H2.Simple :=
  let ⟨hd, _, hn, hf⟩ := p22d_isHypOn_maps_eq h1 h2
  p22d_simple_congr (Equiv.ext (congrFun hn)) (Equiv.ext (congrFun hf)) hd hs

theorem p22d_slice_azimDart_lt_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hcard : 2 < FF.ncard) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF))
    {y : V3 × V3} (hy : y ∈ FF) :
    azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y < Real.pi := by
  rw [← (p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard hsimple hno).2.2.1 y hy]
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1
    (Finset.mem_coe.mp (h1.1.symm ▸ hx))
  exact hfs y (Or.inr (p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)))

theorem p22d_simple_expand {α : Type*} [DecidableEq α] (H : Hypermap α) :
    H.Simple ↔ ∀ x ∈ H.darts,
      orbitMap H.nodeMap x ∩ orbitMap H.faceMap x = ({x} : Set α) := by
  simp only [Hypermap.Simple, Hypermap.node, Hypermap.face]

private theorem p22dG_mem_darts {x : V3} {V : Set V3} {E : Set (Set V3)}
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E V) : d ∈ HS.darts :=
  Finset.mem_coe.mp (hHS.1.symm ▸ hd)

private theorem p22dG_nn_fst_iter (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (n : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[n] d).1 = d.1
  | 0, _ => rfl
  | k + 1, d => by
    rw [Function.iterate_succ_apply']
    have h1 : (nnOfHyp_p3 x V E ((nnOfHyp_p3 x V E)^[k] d)).1 = ((nnOfHyp_p3 x V E)^[k] d).1 := by
      unfold nnOfHyp_p3; split_ifs <;> rfl
    exact h1.trans (p22dG_nn_fst_iter x V E k d)

private theorem p22dG_node_iter {α : Type*} [DecidableEq α] {H : Hypermap α}
    {f : α → α} (hn : (H.nodeMap : α → α) = f) (d y : α) :
    y ∈ H.node d ↔ ∃ n : ℕ, f^[n] d = y := by
  rw [Hypermap.mem_node_iff]
  exact ⟨fun ⟨n, h⟩ => ⟨n, hn ▸ (congrFun (Equiv.Perm.coe_pow H.nodeMap n) d).symm.trans h.symm⟩,
    fun ⟨n, h⟩ => ⟨n, h.symm.trans (by rw [← hn]; exact (congrFun (Equiv.Perm.coe_pow H.nodeMap n)
      d).symm)⟩⟩

private theorem p22dG_face_start_unique {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x z : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    (hz : z ∈ FF) {y : V3 × V3} (hy : y ∈ FF) (hy1 : y.1 = z.1) : y = z := by
  have hdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := fun d hd =>
    h1.1 ▸ H1.face_subset_darts (p22dG_mem_darts h1 hx) (hFF ▸ hd)
  have hzface : H1.face z = FF := hFF ▸ (H1.face_eq_of_mem (hFF ▸ hz)).symm
  have hedge := CARD_FF_GT1_FF_SUBSET hfan h1 hFF hcard
  have hzEE : z.2 ∈ EE_p3 z.1 E := (IN_EE_IFF_IN_E z.1 z.2).mpr (hedge z hz)
  have hyEE : y.2 ∈ EE_p3 z.1 E := hy1 ▸ (IN_EE_IFF_IN_E y.1 y.2).mpr (hedge y hy)
  have hst := CYCLIC_SET_IMP_STABLE_SET2 hfan (hedge z hz) z.2 hzEE
  rw [hst] at hyEE
  obtain ⟨n, hn⟩ := hyEE
  have hnn : (nnOfHyp_p3 0 V E)^[n] z = y := by
    have hN := N_HYP_TO_AZIM_CYCLE_LEM hfan (u := z.1) (v := z.2) (hdarts z hz) n
    simpa [hn, Prod.ext_iff, hy1] using hN
  have hnode : y ∈ H1.node z := (p22dG_node_iter h1.2.2.1 z y).mpr ⟨n, hnn⟩
  have hmem : y ∈ H1.node z ∩ H1.face z := ⟨hnode, hzface ▸ hy⟩
  rw [hsimp z (p22dG_mem_darts h1 (hdarts z hz))] at hmem
  exact Set.mem_singleton_iff.mp hmem

private theorem p22dG_face_end_unique {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {u w : V3} (huw : (u, w) ∈ FF) {y : V3 × V3} (hy : y ∈ FF) (hy2 : y.2 = w) :
    y = (u, w) := by
  have hdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := fun d hd =>
    h1.1 ▸ H1.face_subset_darts (p22dG_mem_darts h1 hx) (hFF ▸ hd)
  have hstep : ∀ d ∈ FF, (H1.faceMap : V3 × V3 → V3 × V3) d ∈ FF ∧
      ((H1.faceMap : V3 × V3 → V3 × V3) d).1 = d.2 := fun d hd => by
    refine ⟨?_, ?_⟩
    · have hm : H1.faceMap d ∈ H1.face d := by simpa using H1.pow_faceMap_mem_face d 1
      have hfd : H1.face d = FF := hFF ▸ (H1.face_eq_of_mem (hFF ▸ hd)).symm
      rwa [hfd] at hm
    · rw [h1.2.2.2]; unfold ffOfHyp_p3; simp [hdarts d hd]
  exact H1.faceMap.injective <| p22dG_face_start_unique hfan h1 hFF hx hcard hsimp
    (hstep _ huw).1 (hstep y hy).1 ((hstep y hy).2.trans (hy2.trans (hstep _ huw).2.symm))

private theorem p22dG_rev_step {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {u w : V3} (huw : (u, w) ∈ FF) :
    (ivsAzimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u w, u) ∈ FF := by
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, p22dG_mem_darts h1 hx,
      hFF⟩
  have hedge := CARD_FF_GT1_FF_SUBSET hfan h1 hFF hcard
  have hξFF : (azimCycle_p3 (EE_p3 u E) 0 u w, u) ∈ FF := (AZIM_CY_FST_Y_IN_FF hfan h1 hx hFF huw).1
  have hwE' : w ∈ EE_p3 u (ePrime_p3 E FF) := (IN_EE_IFF_IN_E u w).mpr ⟨u, w, rfl, hedge _ huw, huw⟩
  have hξE' : azimCycle_p3 (EE_p3 u E) 0 u w ∈ EE_p3 u (ePrime_p3 E FF) :=
    (IN_EE_IFF_IN_E u _).mpr ⟨_, u, Set.pair_comm u _, hedge _ hξFF, hξFF⟩
  have hEEeq : EE_p3 u (ePrime_p3 E FF) = ({w, azimCycle_p3 (EE_p3 u E) 0 u w} : Set V3) := by
    refine Set.Subset.antisymm (fun a ha => ?_) (by rintro _ (rfl | rfl); exacts [hwE', hξE'])
    obtain ⟨p, q, hpq, -, hpqFF⟩ := (IN_EE_IFF_IN_E u a).mp ha
    rcases Set.pair_eq_pair_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (congrArg Prod.snd (p22dG_face_start_unique hfan h1 hFF hx hcard hsimp huw hpqFF
      rfl))
    · exact Or.inr (congrArg Prod.fst (p22dG_face_end_unique hfan h1 hFF hx hcard hsimp hξFF hpqFF
      rfl))
  have hξcycle : azimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u (azimCycle_p3 (EE_p3 u E) 0 u w) = w :=
    by
    by_cases hsub : EE_p3 u (ePrime_p3 E FF) ⊆ {azimCycle_p3 (EE_p3 u E) 0 u w}
    · rw [W_SUBSET_SINGLETON_IMP_IDE hsub]; exact (Set.mem_singleton_iff.mp (hsub hwE')).symm
    · have hp := AZIM_CYCLE_PROPERTIES hsub
        (by rw [hEEeq]; exact (Set.finite_singleton _).insert _) 0 u
      rw [hEEeq] at hp ⊢
      exact hp.2.1.resolve_right fun h => hp.1 (Set.mem_singleton_iff.mp h)
  have hprop := PROPERTIES_OF_IVS_AZIM_CYCLE2 hfan' hwE'
  have hivs := (BIJ_AZIM_CYCLE_EE hfan' u).1 hprop.1 hξE' (hprop.2.trans hξcycle.symm)
  rwa [hivs]

private theorem p22dG_rev_face_iter {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    {z : V3 × V3} (hzrev : (z.2, z.1) ∈ FF) :
    ∀ n : ℕ, (((H2.faceMap ^ n) z).2, ((H2.faceMap ^ n) z).1) ∈ FF
  | 0 => hzrev
  | k + 1 => by
    have ih := p22dG_rev_face_iter hfan h1 hFF hx hcard hsimp h2 hzrev k
    rw [pow_succ', Equiv.Perm.mul_apply, h2.2.2.2]
    unfold ffOfHyp_p3
    split_ifs
    · exact p22dG_rev_step hfan h1 hFF hx hcard hsimp ih
    · exact ih

theorem p22d_locSimple_hypermap {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) {FF : Set (V3 × V3)}
    (hFF : FF = H1.face x) {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hcard : 2 ≤ FF.ncard) (hsimp : H1.Simple) : H2.Simple := by
  have hgt1 : 1 < FF.ncard := by omega
  have hffx : FF = H2.face x := (LVDUCXU hfan h1 hx hFF h2).1
  have hdarts' := DARTS_E_PRIME_GT1_SWITCH hfan h1 hFF hgt1
  intro z hz
  have hzS : z ∈ FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := hdarts' ▸ h2.1 ▸ (hz : z ∈ (↑H2.darts : Set
    (V3 × V3)))
  ext y; constructor
  · rintro ⟨hyn, hyf⟩
    obtain ⟨n, hn⟩ := (p22dG_node_iter h2.2.2.1 z y).mp hyn
    have hy1 : y.1 = z.1 := hn ▸ p22dG_nn_fst_iter 0 _ _ n z
    rcases hzS with hzFF | hzT
    · have hfacez : H2.face z = FF := hffx ▸ (H2.face_eq_of_mem (hffx ▸ hzFF)).symm
      exact Set.mem_singleton_iff.mpr
        (p22dG_face_start_unique hfan h1 hFF hx hgt1 hsimp hzFF (hfacez ▸ hyf) hy1)
    · obtain ⟨m, hm⟩ := hyf
      have hyrev : (y.2, y.1) ∈ FF := hm ▸ p22dG_rev_face_iter hfan h1 hFF hx hgt1 hsimp h2 hzT m
      have hp := p22dG_face_end_unique hfan h1 hFF hx hgt1 hsimp hzT hyrev hy1
      exact Set.mem_singleton_iff.mpr (Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
  · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨H2.mem_node_self z, H2.mem_face_self z⟩

/-! ## 4. Closed Wedge (`CLOSED_WEDGE`) and `wedgeInFanGt = wDartFan` -/

private theorem wedgeGeSplit (u0 u1 u2 u3 w : V3)
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (hw : w ∈ Kepler.Geom.wedge u0 u1 u2 u3) :
    ¬ Collinear3 u0 u1 w ∧
      wedgeGe u0 u1 u2 u3 = wedgeGe u0 u1 u2 w ∪ wedgeGe u0 u1 w u3 := by
  refine ⟨hw.1, Set.ext fun x => ?_⟩
  have hyx : u1 ≠ u0 := fun he => h2 (collinear3_of_eq he)
  by_cases hcol : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 u2 x = 0 := by simp [azim, hcol]
    simp only [Set.mem_union, wedgeGe, Set.mem_ofPred_eq, hx0]
    exact ⟨fun _ => Or.inl ⟨le_rfl, hw.2.1.le⟩, fun _ => ⟨le_rfl, azim_nonneg _ _ _ _⟩⟩
  · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle | hgt
    · simp only [Set.mem_union, wedgeGe, Set.mem_ofPred_eq]
      exact ⟨fun _ => Or.inl ⟨azim_nonneg _ _ _ _, hle⟩, fun _ => ⟨azim_nonneg _ _ _ _, hle.trans
        hw.2.2.le⟩⟩
    · have e1 := sum4_azim_fan hyx h2 hw.1 h3 hw.2.2.le
      have e2 := sum4_azim_fan hyx h2 hw.1 hcol hgt.le
      simp only [Set.mem_union, wedgeGe, Set.mem_ofPred_eq]
      exact ⟨fun hx => Or.inr ⟨azim_nonneg _ _ _ _, by linarith [hx.2]⟩,
        fun hx => ⟨azim_nonneg _ _ _ _, hx.elim (fun h => h.2.trans hw.2.2.le) (fun h => by linarith
          [h.2])⟩⟩

private theorem s5_affGe22 (a b x y : V3) (hdis : Disjoint ({a, b} : Set V3) ({x, y} : Set V3)) :
    affGe ({a, b} : Set V3) ({x, y} : Set V3) =
      {z : V3 | ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧
        aa + bb + xx + yy = 1 ∧ z = aa • a + bb • b + xx • x + yy • y} := by
  have hd' := Set.disjoint_left.mp hdis
  have hdisF : Disjoint ({a, b} : Finset V3) ({x, y} : Finset V3) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 => hd' (by simpa using hw1) (by simpa using hw2)
  have sum_pair_V3 : ∀ (u v : V3) (g : V3 → V3),
      ∑ w ∈ ({u, v} : Finset V3), g w = g u + (if u = v then 0 else g v) := fun u v g => by
    by_cases huv : u = v <;> simp [huv]
  have sum_pair_R : ∀ (u v : V3) (g : V3 → ℝ),
      ∑ w ∈ ({u, v} : Finset V3), g w = g u + (if u = v then 0 else g v) := fun u v g => by
    by_cases huv : u = v <;> simp [huv]
  ext z; constructor
  · rintro ⟨f, hfin, hval, hpos, hsum⟩
    have hT : hfin.toFinset = ({a, b} : Finset V3) ∪ {x, y} := by ext w; simp; tauto
    rw [hT, Finset.sum_union hdisF, sum_pair_V3, sum_pair_V3] at hval
    rw [hT, Finset.sum_union hdisF, sum_pair_R, sum_pair_R] at hsum
    refine ⟨f a, if a = b then 0 else f b, f x, if x = y then 0 else f y,
      hpos x (by simp), by split_ifs; exacts [le_rfl, hpos y (by simp)], by linarith, ?_⟩
    rw [hval]; split_ifs <;> module
  · rintro ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩
    have hfin : (({a, b} : Set V3) ∪ {x, y}).Finite := by simp
    let f : V3 → ℝ := fun w =>
      (if w = a then aa else 0) + (if w = b then bb else 0) +
      (if w = x then xx else 0) + (if w = y then yy else 0)
    have hmem : a ∈ hfin.toFinset ∧ b ∈ hfin.toFinset ∧ x ∈ hfin.toFinset ∧ y ∈ hfin.toFinset := by
      simp
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ↓reduceIte, hzy]
    · intro w hw
      have hwa : w ≠ a := fun h => hd' (by simp [h]) hw
      have hwb : w ≠ b := fun h => hd' (by simp [h]) hw
      simp only [f, hwa, hwb, ↓reduceIte, zero_add]
      split_ifs <;> linarith
    · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem.1, hmem.2.1,
        hmem.2.2.1, hmem.2.2.2, ↓reduceIte, hone]

private theorem s5_azim_eq_0_ge (v0 v1 w x : V3) (hw : ¬ Collinear ℝ ({v0, v1, w} : Set V3)) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have hv0v1 : v0 ≠ v1 := fun he => hw (collinear3_of_eq he.symm)
  have hw0 : w ≠ v0 := fun he => hw (collinear3_pair_left he)
  have hw1' : w ≠ v1 := fun he => hw (collinear3_pair_right he)
  have hdisj : Disjoint ({v0, v1} : Set V3) {w} :=
    Set.disjoint_singleton_right.mpr (by simp [hw0, hw1'])
  by_cases hxc : Collinear ℝ ({v0, v1, x} : Set V3)
  · have hax0 : azim v0 v1 w x = 0 := by unfold azim; simp [Collinear3, hxc]
    refine ⟨fun _ => ?_, fun _ => hax0⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      ((collinear_triple_iff.mp hxc).resolve_right hv0v1)
    rw [mem_affGe_pair hdisj hv0v1]
    exact ⟨1 - t, t, 0, le_rfl, by ring, by
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module⟩
  · rw [azim_eq_zero_iff_alt hw hxc]
    constructor
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      exact ⟨f, hfin, hval, fun u hu => (hpos u hu).le, hsum⟩
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      have hT : hfin.toFinset = ({v0, v1, w} : Finset V3) := by ext z; simp; tauto
      have hval' := hval; have hsum' := hsum
      rw [hT, Finset.sum_insert (by simp [hv0v1, hw0.symm]),
        Finset.sum_insert (by simp [hw1'.symm]), Finset.sum_singleton] at hval' hsum'
      have hfw : f w ≠ 0 := fun h0 => by
        rw [h0, zero_smul, add_zero] at hval'
        rw [h0, add_zero] at hsum'
        exact hxc (collinear_triple_iff.mpr (Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
          ⟨f v1, by
            rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hval',
              show f v0 = 1 - f v1 by linarith]
            module⟩)))
      exact ⟨f, hfin, hval, fun u hu => hu ▸ lt_of_le_of_ne (hpos w rfl) hfw.symm, hsum⟩

private theorem s5_wedgeGe_eq_affGe {v0 v1 w1 w2 : V3} (hlt : azim v0 v1 w1 w2 < Real.pi)
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)) :
    wedgeGe_p2 v0 v1 w1 w2 = affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
  have hv0v1 : v0 ≠ v1 := fun he => hw1 (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ v0 := fun he => hw1 (collinear3_pair_left he)
  have hw1v1 : w1 ≠ v1 := fun he => hw1 (collinear3_pair_right he)
  have hw2v0 : w2 ≠ v0 := fun he => hw2 (collinear3_pair_left he)
  have hw2v1 : w2 ≠ v1 := fun he => hw2 (collinear3_pair_right he)
  have hdisj1 : Disjoint ({v0, v1} : Set V3) {w1} :=
    Set.disjoint_singleton_right.mpr (by simp [hw1v0, hw1v1])
  have hdisj12 : Disjoint ({v0, v1} : Set V3) {w1, w2} :=
    Set.disjoint_left.mpr fun u hu1 hu2 => by
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> simp_all
  have hMono1 : ∀ z, z ∈ affGe {v0, v1} {w1} → z ∈ affGe {v0, v1} {w1, w2} := fun z hz => by
    obtain ⟨t1, t2, t3, ht3, hsumt, hzq⟩ := (mem_affGe_pair hdisj1 hv0v1).mp hz
    exact (s5_affGe22 v0 v1 w1 w2 hdisj12).symm ▸
      ⟨t1, t2, t3, 0, ht3, le_rfl, by linarith, by simp [hzq]⟩
  have hMono4 : ∀ z, z ∈ affGt {v0, v1} {w2} → z ∈ affGe {v0, v1} {w1, w2} := fun z hz => by
    obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hz
    exact (s5_affGe22 v0 v1 w1 w2 hdisj12).symm ▸
      ⟨1 - c - h, h, 0, c, le_rfl, hc.le, by ring, by
        have : z = v0 + (c • (w2 - v0) + h • (v1 - v0)) := by rw [← hzq]; module
        rw [this]; module⟩
  by_cases hw20 : azim v0 v1 w1 w2 = 0
  · ext z; constructor
    · rintro ⟨hle1, hle2⟩
      exact hMono1 z ((s5_azim_eq_0_ge v0 v1 w1 z hw1).mp (le_antisymm (hw20 ▸ hle2) hle1))
    · intro hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := (s5_affGe22 v0 v1 w1 w2 hdisj12 ▸ hz)
      obtain ⟨t1, t2, t3, ht3, hsumt, hw2q⟩ :=
        (mem_affGe_pair hdisj1 hv0v1).mp ((s5_azim_eq_0_ge v0 v1 w1 w2 hw1).mp hw20)
      have hz0 : azim v0 v1 w1 z = 0 := (s5_azim_eq_0_ge v0 v1 w1 z hw1).mpr <|
        (mem_affGe_pair hdisj1 hv0v1).mpr ⟨aa + yy * t1, bb + yy * t2, xx + yy * t3,
          add_nonneg hxx (mul_nonneg hyy ht3), by linear_combination hone + yy * hsumt,
          by rw [hzy, hw2q]; module⟩
      exact ⟨azim_nonneg _ _ _ _, by rw [hw20, hz0]⟩
  · have h0w2 : 0 < azim v0 v1 w1 w2 := lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm hw20)
    ext z; constructor
    · rintro ⟨hle1, hle2⟩
      by_cases hz0 : azim v0 v1 w1 z = 0
      · exact hMono1 z ((s5_azim_eq_0_ge v0 v1 w1 z hw1).mp hz0)
      · have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := fun hc =>
          hz0 (by unfold azim; simp [Collinear3, hc])
        by_cases heq : azim v0 v1 w1 z = azim v0 v1 w1 w2
        · exact hMono4 z ((azim_eq_azim_iff_alt hw1 hncz hw2).mp heq)
        · have hzW : z ∈ affGt {v0, v1} {w1, w2} :=
            wedge_eq_affGt hw1 hw2 h0w2 hlt ▸
              ⟨hncz, lt_of_le_of_ne hle1 (Ne.symm hz0), lt_of_le_of_ne hle2 heq⟩
          obtain ⟨t1, t2, t3, t4, ht3, ht4, hsumt, hzq⟩ := affGt2_2 hdisj12 ▸ hzW
          exact (s5_affGe22 v0 v1 w1 w2 hdisj12).symm ▸ ⟨t1, t2, t3, t4, ht3.le, ht4.le, hsumt, hzq⟩
    · intro hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := (s5_affGe22 v0 v1 w1 w2 hdisj12 ▸ hz)
      by_cases hyy0 : yy = 0
      · have haz0 : azim v0 v1 w1 z = 0 := (s5_azim_eq_0_ge v0 v1 w1 z hw1).mpr <|
          (mem_affGe_pair hdisj1 hv0v1).mpr ⟨aa, bb, xx, hxx, by linarith, by simp [hzy, hyy0]⟩
        exact ⟨azim_nonneg _ _ _ _, haz0.symm ▸ azim_nonneg _ _ _ _⟩
      · have hyypos : 0 < yy := lt_of_le_of_ne hyy (Ne.symm hyy0)
        by_cases hxx0 : xx = 0
        · have hzGt : z ∈ affGt {v0, v1} {w2} := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mpr
            ⟨yy, hyypos, bb, by
              rw [hzy, hxx0, zero_smul, add_zero, show aa = 1 - bb - yy by linarith]; module⟩
          have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := fun hcol => by
            obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hzGt
            obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
              ((collinear_triple_iff.mp hcol).resolve_right hv0v1)
            have ht2 : z - v0 = t • (v1 - v0) := by
              rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
            have h6 : w2 - v0 = ((t - h) / c) • (v1 - v0) :=
              smul_right_injective _ hc.ne' <| by
                dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc.ne', sub_smul, ← ht2, hzq]; abel
            exact hw2 (collinear_triple_iff.mpr (Or.inl
              (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
              ⟨(t - h) / c, by
                rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← h6]; module⟩)))
          exact ⟨azim_nonneg _ _ _ _, ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt).le⟩
        · have hzGt : z ∈ Kepler.Geom.wedge v0 v1 w1 w2 :=
            (wedge_eq_affGt hw1 hw2 h0w2 hlt).symm ▸ (affGt2_2 hdisj12).symm ▸
              ⟨aa, bb, xx, yy, lt_of_le_of_ne hxx (Ne.symm hxx0), hyypos, hone, hzy⟩
          exact ⟨hzGt.2.1.le, hzGt.2.2.le⟩

private theorem s5_azim_pi_wedgeGe_cross_dot {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    wedgeGe_p2 u v w ww = {x : V3 |
      0 ≤ ((WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ)
        ((w - u : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (x - u))} := by
  classical
  have hnc : ¬ Collinear3 u v w := fun hc => by
    rw [azim, ite_eq_left_iff.mpr fun h' => absurd (Or.inl hc) h'] at h
    exact Real.pi_ne_zero h.symm
  have huv : u ≠ v := fun hc => hnc (hc ▸ collinear3_of_eq rfl)
  have hsin_eq : wedgeGe_p2 u v w ww = {x : V3 | 0 ≤ Real.sin (azim u v w x)} := by
    ext z; simp only [wedgeGe_p2, Set.mem_ofPred_eq, h]
    refine ⟨fun ⟨h1, h2⟩ => Real.sin_nonneg_of_nonneg_of_le_pi h1 h2, fun hsin => ⟨azim_nonneg _ _ _
      _, ?_⟩⟩
    by_contra hcon
    exact absurd hsin (not_le.mpr (PI_TO_TWO_PI_NEG_SIN _ (not_le.mp hcon) (azim_lt_two_pi u v w
      z)))
  have hcol_sub : ∀ {a b : V3}, Collinear3 u a b ↔ Collinear3 0 (a - u) (b - u) := fun {a b} => by
    by_cases ha : a = u
    · subst ha; rw [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
    · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]; simp only [sub_zero]
  let N : V3 := WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ))
  rw [hsin_eq]; ext x; simp only [Set.mem_ofPred_eq]
  by_cases hcol : Collinear3 u v x
  · obtain ⟨s, hs⟩ := (collinear3_iff_smul huv.symm).mp hcol
    have haz : azim u v w x = 0 := by simp [azim, hcol]
    have hdot : N ⬝ᵥ (x - u) = 0 := by
      change crossProduct ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((x - u : V3) : Fin 3 → ℝ) = 0
      rw [congrArg WithLp.ofLp hs]
      change _ ⬝ᵥ (s • ((v - u : V3) : Fin 3 → ℝ)) = 0
      rw [dotProduct_smul, smul_eq_mul, (dotProduct_comm _ _).trans (dot_self_cross _ _), mul_zero]
    rw [haz, Real.sin_zero, hdot]
  · obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := v - u) (v := w - u) (w := x - u)
      (fun hc => hnc (hcol_sub.mpr hc)) (fun hc => hcol (hcol_sub.mpr hc))
    rw [azim_sub_self, hsin]
    exact ⟨fun hs => le_of_not_gt fun hc => absurd hs (not_le.mpr (mul_neg_of_pos_of_neg ht hc)),
      mul_nonneg ht.le⟩

private theorem s5_azim_reflect_eq_pi {u0 u1 u2 : V3} (h2 : ¬ Collinear3 u0 u1 u2) :
    azim u0 u1 u2 ((2 : ℝ) • u0 - u2) = Real.pi := by
  set w : V3 := (2 : ℝ) • u0 - u2
  have hsub : w - u0 = -(u2 - u0) := by dsimp only [w]; module
  have hex : u1 ≠ u0 := fun he => h2 (collinear3_of_eq he)
  have hwcol : ¬ Collinear3 u0 u1 w := fun hc => by
    obtain ⟨s, hs⟩ := (collinear3_iff_smul hex).mp hc
    rw [hsub] at hs
    exact h2 ((collinear3_iff_smul hex).mpr ⟨-s, by
      have h := congrArg Neg.neg hs; simp only [neg_neg, ← neg_smul] at h; exact h⟩)
  obtain ⟨θ, hspec⟩ := azimSpec_exists h2 hwcol
  rw [azim_eq_of_spec h2 hwcol hspec]
  refine azimSpec_unique hex hspec ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    ((u2 - u0 : V3) ⬝ᵥ (u1 - u0)) / (dist u1 u0) ^ 2,
    ((w - u0 : V3) ⬝ᵥ (u1 - u0)) / (dist u1 u0) ^ 2, ?_⟩
  intro e1 e2 e3 hon hax hex'
  have hd : 0 < dist u1 u0 := dist_pos.mpr hex'
  set A := zOf e1 e2 (u2 - u0)
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr ((zOf_ne_zero_iff hon hax hex' u2).mpr h2)
  have hdecA := rep_of_zOf hon hax hex' u2 (Complex.arg A) ‖A‖ (Complex.norm_mul_exp_arg_mul_I
    A).symm
  have hco3 : ∀ y : V3, ((y - u0 : V3) ⬝ᵥ (u1 - u0)) / (dist u1 u0) ^ 2 = ((y - u0 : V3) ⬝ᵥ e3) /
    dist u1 u0 := fun y => by
    have hdot : ((y - u0 : V3) ⬝ᵥ ((u1 - u0 : V3) : Fin 3 → ℝ)) = dist u1 u0 * ((y - u0 : V3) ⬝ᵥ e3)
      := by
      have q1 := (inner_eq_dot (y - u0) (u1 - u0)).symm
      have q2 := (inner_eq_dot (y - u0) e3).symm
      rw [q1, real_inner_comm, hax, real_inner_smul_left, real_inner_comm, ← q2]
    rw [show ((y - u0 : V3) ⬝ᵥ (u1 - u0)) = ((y - u0 : V3) ⬝ᵥ ((u1 - u0 : V3) : Fin 3 → ℝ)) from
      rfl, hdot]
    field_simp
  have hkab : ((w - u0 : V3) ⬝ᵥ e3) = -((u2 - u0 : V3) ⬝ᵥ e3) := by
    rw [hsub, ← inner_eq_dot, inner_neg_left, ← inner_eq_dot]
  refine ⟨Complex.arg A, ‖A‖, ‖A‖, by rw [hco3 u2]; exact hdecA, ?_, hApos, hApos⟩
  rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, hco3 w, hkab]
  linear_combination (norm := module) hsub - hdecA

private theorem closedWedgeLtPi {u0 u1 u2 u3 : V3}
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (hlt : azim u0 u1 u2 u3 < Real.pi) :
    IsClosed (wedgeGe u0 u1 u2 u3) := by
  change IsClosed (Kepler.Text.wedgeGe_p2 u0 u1 u2 u3)
  rw [s5_wedgeGe_eq_affGe hlt h2 h3]
  by_cases h23 : u2 = u3
  · rw [← h23, Set.pair_eq_singleton]; exact closed_aff_ge_2_1 h2
  · exact Kepler.Text.TameLp.yk10_isClosed_affGe22
      (fun he => h2 (collinear3_of_eq he.symm))
      (fun he => h2 (collinear3_pair_left he)) (fun he => h3 (collinear3_pair_left he))
      (fun he => h2 (collinear3_pair_right he)) (fun he => h3 (collinear3_pair_right he)) h23

private theorem closedWedgeEqPi {u0 u1 u2 u3 : V3} (h : azim u0 u1 u2 u3 = Real.pi) :
    IsClosed (wedgeGe u0 u1 u2 u3) := by
  change IsClosed (Kepler.Text.wedgeGe_p2 u0 u1 u2 u3)
  rw [s5_azim_pi_wedgeGe_cross_dot h]
  have hc : Continuous fun x : V3 => inner ℝ
      (WithLp.toLp 2 (crossProduct ((u1 - u0 : V3) : Fin 3 → ℝ)
        ((u2 - u0 : V3) : Fin 3 → ℝ)) : V3) (x - u0) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isClosed_Ici.preimage (by simpa only [inner_eq_dot, WithLp.ofLp_sub] using hc)

theorem p22d_closedWedge (u0 u1 u2 u3 : V3) (h2 : ¬ Collinear3 u0 u1 u2)
    (h3 : ¬ Collinear3 u0 u1 u3) : IsClosed (wedgeGe u0 u1 u2 u3) := by
  rcases lt_trichotomy (azim u0 u1 u2 u3) Real.pi with hlt | heq | hgt
  · exact closedWedgeLtPi h2 h3 hlt
  · exact closedWedgeEqPi heq
  · set w : V3 := (2 : ℝ) • u0 - u2
    have hazim : azim u0 u1 u2 w = Real.pi := s5_azim_reflect_eq_pi h2
    have hwcol : ¬ Collinear3 u0 u1 w := fun hc => Real.pi_ne_zero (hazim ▸ by simp [azim, hc])
    have hsum := sum4_azim_fan (fun (he : u1 = u0) => h2 (he ▸ collinear3_of_eq rfl)) h2 hwcol h3
      (hazim ▸ hgt.le)
    have hlt2 : azim u0 u1 w u3 < Real.pi := by linarith [(AZIM_RANGE u0 u1 u2 u3).2]
    obtain ⟨-, hsplit⟩ := wedgeGeSplit u0 u1 u2 u3 w h2 h3 ⟨hwcol, hazim ▸ Real.pi_pos, hazim ▸ hgt⟩
    rw [hsplit]
    exact (closedWedgeEqPi hazim).union (closedWedgeLtPi hwcol h3 hlt2)

theorem p22d_wedgeInFanGt_eq_wDartFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    wedgeInFanGt_p2 d E = wDartFan 0 V E (0, d.1, d.2, extensionSigmaFan 0 V E d.1 d.2) := by
  have hdm : d.2 ∈ setOfEdge d.1 V E := (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1
  have hfin : (setOfEdge d.1 V E).Finite := remark_finite_fan1 d.1 V E hfan.2.2.1.1
  simp only [wedgeInFanGt_p2, wDartFan, gt_iff_lt, EE_elim hfan d.1]
  by_cases hgt : 1 < (setOfEdge d.1 V E).ncard
  · simp only [hgt, ↓reduceIte]; rw [AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hdm]; rfl
  · have hpos : 0 < (setOfEdge d.1 V E).ncard := (Set.ncard_pos hfin).mpr ⟨d.2, hdm⟩
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by omega : (setOfEdge d.1 V E).ncard = 1)
    have hsoe : setOfEdge d.1 V E = {d.2} := by
      have : d.2 = x := Set.mem_singleton_iff.mp (hx ▸ hdm)
      rw [hx, this]
    simp only [hsoe, ↓reduceIte]; ext y; simp [Set.mem_sdiff]

/-! ## 5. `ConvexLocalFan` Assembly and `p21_hL_of_fullySurrounded` -/

theorem p22dJ_vPrime_subset_wedgeInFanGe {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x0 : V3 × V3} (hx : x0 ∈ dartsOfHyp_p3 E V)
    (hFF : FF = H1.face x0) (hfs : FullySurrounded V E)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3))
    (hazimDart : ∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y)
    {x : V3 × V3} (hxF : x ∈ FF) :
    vPrime_p3 V FF ⊆ wedgeInFanGe x (ePrime_p3 E FF) := by
  have hxH1 : x0 ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hFFdart1 : ∀ d ∈ FF, d ∈ dart1OfFan V E := fun d hd => p22c2_dartsOfHyp_subset hfs (h1.1 ▸
    hFFH1 hd)
  have hx1 : x ∈ dart1OfFan V E := hFFdart1 x hxF
  have hxE2 : ({x.1, x.2} : Set V3) ∈ ePrime_p3 E FF := ⟨x.1, x.2, rfl, hx1, hxF⟩
  have hncard1 : 1 < (setOfEdge x.1 V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs x.1 (FAN_in_setOfEdge 0 V E x.1 x.2 hfan hx1).1
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x0, hxH1, hFF⟩
  have hfan80 := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hconf := p22a_fully_surrounded_imp_conforming hfan hfs hfan80
  have hfaceOrb : H1.face x0 = orbitF_p3 (ffOfHyp_p3 0 V E) x0 := by
    change orbitMap H1.faceMap x0 = orbitF_p3 (ffOfHyp_p3 0 V E) x0
    ext; simp only [orbitMap, orbitF_p3, Equiv.Perm.coe_pow, h1.2.2.2]
  have hFFface : FF = @Hypermap.face (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) x0 := by
    change FF = orbitMap _ x0
    rw [hFF, hfaceOrb, orbitMap_LA1faceMap_eq_orbitF hfan x0]
  have hx1' : x0 ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) := by
    rw [← Finset.mem_coe, dartsLA1 0 V E hfan]; exact hFFdart1 x0 (hFF ▸ H1.mem_face_self x0)
  have hFFmem : FF ∈ (@Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) := by
    rw [hFFface]
    exact (@Hypermap.mem_darts_iff_face_mem (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) x0).mp hx1'
  have hwd : wDartFan 0 V E (0, x.1, x.2, sigmaFan 0 V E x.1 x.2) =
      Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    simp only [wDartFan, hncard1, ↓reduceIte]
  have hcl : closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2)) ⊆
      wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) :=
    closure_minimal (fun _ hy => ⟨hy.2.1.le, hy.2.2.le⟩)
      (hclosed 0 x.1 x.2 _ (p22d_dart1NotCollinear2 hfan hx1).1 (p22d_dart1NotCollinear2 hfan
        hx1).2)
  have hbrE : 1 < (ee x.1 E).ncard := by
    rw [show ee x.1 E = EE_p2 x.1 E from rfl, EE_elim hfan x.1]; exact hncard1
  have hazimIn : azimInFan x E = azimInFan x (ePrime_p3 E FF) := by
    rw [azimInFan_eq_azimInFan_p3 hfan hx1, azimInFan_eq_azimInFan_p3 hfan' hxE2,
      ← p22c_azimDart_eq_azimInFan hfan hx1, ← p22c_azimDart_eq_azimInFan hfan' hxE2]
    exact hazimDart x hxF
  rintro z ⟨hzV, w, hzw⟩
  have hzwE : ({z, w} : Set V3) ∈ E := hFFdart1 (z, w) hzw
  have hpc := POINT_IN_CLOSURE_AFF_GT_1_2 0 z w (fun he => hfan.2.2.2.1 (he ▸ hzV))
    (fun he => hfan.2.2.2.1 (he ▸ (FAN_in_setOfEdge 0 V E z w hfan hzwE).2.1))
    (edge_ne_of_fan hfan hzwE)
  have hA3 := AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl V E FF (z, w) hfan hconf.1 hfan80
    hFFmem hzw
  have hA2 := DARTSET_LEADS_INTO_SUBSET_WDART_FAN hfan hFFmem hxF hconf
  have hzwedge : z ∈ wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    have h1 := closure_mono (hA3.trans (closure_mono (hwd ▸ hA2))) hpc
    exact hcl (by rwa [closure_closure] at h1)
  unfold wedgeInFanGe
  by_cases hbr : 1 < (ee x.1 (ePrime_p3 E FF)).ncard
  · simp only [hbr, ↓reduceIte]
    unfold azimInFan at hazimIn
    simp only [hbrE, hbr, ↓reduceIte, sigmaFan_univ_eq hfan.1] at hazimIn
    exact ⟨hzwedge.1, hazimIn ▸ hzwedge.2⟩
  · simp [hbr]

theorem p22dJ_convexLocalFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3)) :
    ConvexLocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF := by
  obtain ⟨hnc1, -, hazimDartEq, -, -⟩ := p22c2_f_surr_localization_cond_noHcard
    hfan h1 hx hFF h2 hfs hsimple (p22c2_noSlot_slice hfan h1 hx hFF hfs)
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
  refine ⟨hnc1, fun y hy => ⟨?_, p22dJ_vPrime_subset_wedgeInFanGe hfan h1 hx hFF hfs hclosed
    hazimDartEq hy⟩⟩
  have hyE : ({y.1, y.2} : Set V3) ∈ E := p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)
  have hyE2 : ({y.1, y.2} : Set V3) ∈ ePrime_p3 E FF := ⟨y.1, y.2, rfl, hyE, hy⟩
  calc azimInFan y (ePrime_p3 E FF)
      = azimInFan_p3 y (ePrime_p3 E FF) := azimInFan_eq_azimInFan_p3 hfan' hyE2
    _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y := (p22c_azimDart_eq_azimInFan hfan' hyE2).symm
    _ = azimDart V E y := (hazimDartEq y hy).symm
    _ ≤ Real.pi := (hfs y (Or.inr hyE)).le

theorem p22dJ_convexLocalFan_p2 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p2 V FF) (ePrime_p2 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3)) :
    ConvexLocalFan (vPrime_p2 V FF) (ePrime_p2 E FF) FF :=
  p22dJ_convexLocalFan hfan h1 hx hFF h2 hfs hsimple hclosed

theorem p22dK_H1_simple {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {H1 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) : H1.Simple := by
  have hs := SRPRNPL hfan (p22a_fully_surrounded_imp_conforming hfan hfs
    (p22b_fully_surrounded_imp_fan80 hfan hfs))
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E := hno_of_no_isolated (p22a_fs_has_edge hfs)
  have hd : @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E
    hfan) = H1.darts :=
    Finset.coe_injective (by rw [dartsLA1 0 V E hfan, ← hno0, ← h1.1])
  have he : @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E
    hfan) = H1.edgeMap :=
    Equiv.ext fun d => congrFun ((eeOfHyp_p3_eq_edgeMapLA1_fun hfan).symm.trans h1.2.1.symm) d
  have hn : @Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E
    hfan) = H1.nodeMap :=
    Equiv.ext fun d => congrFun ((nnOfHyp_p3_eq_nodeMapLA1_fun hfan).symm.trans h1.2.2.1.symm) d
  have hf : @Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E
    hfan) = H1.faceMap :=
    Equiv.ext fun d => congrFun ((ffOfHyp_p3_eq_faceMapLA1_fun hfan).symm.trans h1.2.2.2.symm) d
  exact (Simple_congr_inst hd he hn hf).mp hs

theorem p22c2_f_surr_localization_cond_full {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) := by
  have hcard := p22c3_hcard_bridge hfan h1 hx hFF hfs
  exact p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard
    (p22d_locSimple_hypermap hfan h1 hx hFF h2 hcard.le (p22dK_H1_simple hfan hfs h1))
    (p22c2_noSlot_slice hfan h1 hx hFF hfs)

theorem p22dK_isHypOn_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    IsHypOn_p10 0 V E (hypermap_toDart (hypermapOfFan 0 V E hfan)) :=
  ⟨by show ((hypermap_toDart (hypermapOfFan 0 V E hfan)).darts : Set (V3 × V3)) = _; rw
    [toDart_darts]; exact (dartsLA1 0 V E hfan).trans hno.symm,
    (eeOfHyp_p3_eq_edgeMap_fun hfan).symm,
    (nnOfHyp_p3_eq_nodeMap_fun hfan).symm,
    (ffOfHyp_p3_eq_faceMap_fun hfan).symm⟩

theorem p21_hL_of_fullySurrounded {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    ∀ d, d ∈ (hypermapOfFanTl V E hfan).darts →
      ConvexLocalFan (vPrime_p2 V ((hypermapOfFanTl V E hfan).face d))
        (ePrime_p2 E ((hypermapOfFanTl V E hfan).face d))
        ((hypermapOfFanTl V E hfan).face d) := by
  intro d hd
  let FF := (hypermapOfFanTl V E hfan).face d
  let H1 := hypermap_toDart (hypermapOfFan 0 V E hfan)
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E := hno_of_no_isolated (p22a_fs_has_edge hfs)
  have h1 : IsHypOn_p10 0 V E H1 := p22dK_isHypOn_dart hfan hno0
  have hx : d ∈ dartsOfHyp_p3 E V := by
    have hd1 : d ∈ ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr (dartsTl_eq ▸ hd)
    rw [hno0, ← dartsLA1 0 V E hfan]; exact hd1
  have hFF : FF = H1.face d := rfl
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, d,
    Finset.mem_coe.mp (h1.1.symm ▸ hx), hFF⟩
  have h2 := p22dK_isHypOn_dart hfan' (p22c2_noSlot_slice hfan h1 hx hFF hfs)
  have hsimple := p22d_locSimple_hypermap hfan h1 hx hFF h2
    (p22c3_hcard_bridge hfan h1 hx hFF hfs).le (p22dK_H1_simple hfan hfs h1)
  exact p22dJ_convexLocalFan_p2 hfan h1 hx hFF h2 hfs hsimple p22d_closedWedge

theorem p21_azimInFan_lt_pi_of_fullySurrounded {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    ∀ d, d ∈ (hypermapOfFanTl V E hfan).darts →
      ∀ y ∈ (hypermapOfFanTl V E hfan).face d,
        azimInFan y (ePrime_p2 E ((hypermapOfFanTl V E hfan).face d)) < Real.pi := by
  intro d hd y hy
  let FF := (hypermapOfFanTl V E hfan).face d
  let H1 := hypermap_toDart (hypermapOfFan 0 V E hfan)
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E := hno_of_no_isolated (p22a_fs_has_edge hfs)
  have h1 : IsHypOn_p10 0 V E H1 := p22dK_isHypOn_dart hfan hno0
  have hx : d ∈ dartsOfHyp_p3 E V := by
    have hd1 : d ∈ ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr (dartsTl_eq ▸ hd)
    rw [hno0, ← dartsLA1 0 V E hfan]; exact hd1
  have hFF : FF = H1.face d := rfl
  have hxH1 : d ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, d, hxH1, hFF⟩
  have h2 := p22dK_isHypOn_dart hfan' (p22c2_noSlot_slice hfan h1 hx hFF hfs)
  have hsimple := p22d_locSimple_hypermap hfan h1 hx hFF h2
    (p22c3_hcard_bridge hfan h1 hx hFF hfs).le (p22dK_H1_simple hfan hfs h1)
  obtain ⟨-, -, hazimDartEq, -, -⟩ := p22c2_f_surr_localization_cond_noHcard
    hfan h1 hx hFF h2 hfs hsimple (p22c2_noSlot_slice hfan h1 hx hFF hfs)
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hyE : ({y.1, y.2} : Set V3) ∈ E := p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)
  have hyE2 : ({y.1, y.2} : Set V3) ∈ ePrime_p3 E FF := ⟨y.1, y.2, rfl, hyE, hy⟩
  calc azimInFan y (ePrime_p2 E FF)
      = azimInFan_p3 y (ePrime_p3 E FF) := azimInFan_eq_azimInFan_p3 hfan' hyE2
    _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y := (p22c_azimDart_eq_azimInFan hfan' hyE2).symm
    _ = azimDart V E y := (hazimDartEq y hy).symm
    _ < Real.pi := hfs y (Or.inr hyE)

end Kepler.Text
end
