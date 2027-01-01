/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimPrune

/-!
# Sound S7Azim Main

Main Soundness Theorem for `CheckerS7Azim.pruneAzimTauS7A`
  (`Kepler.Graphs.StaticCert.SoundS7AzimMain`).

  ZERO imports of `FAN`, `Text.Local`, or `ArchiveData`!
  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

private theorem nat_add_eq' (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq' (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_sub_eq' (a b : ℕ) : Nat.sub a b = a - b := rfl

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private theorem natContains_iff' (x : ℕ) (xs : List ℕ) : natContains x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [natContains]
  | cons y ys ih =>
    unfold natContains
    by_cases h : x = y
    · simp [h]
    · have hb : Nat.beq x y = false := by
        cases hh : Nat.beq x y with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hh) h
      simp [hb, h, ih]

private theorem azAddRangeP_mono_other {base c n a t tOther : ℕ} {cont : ℕ → ℕ → Bool}
    (hcont : ∀ a' t', cont a' t' = true → tOther < 2 ^ 64)
    (hrun : azAddRangeP base c n a t cont = true) :
    tOther < 2 ^ 64 := by
  induction n generalizing base a t with
  | zero => exact hcont a t hrun
  | succ n ih => exact ih hrun

private theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (he : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by
  subst he; rfl

/-! ## §1 Column Bounds & `azFinish_sound` -/

private theorem azFinish_scalar_columns (maxFace : ℕ) {L : fgraph ℕ} {hL : GoodList L}
    (W : AzimTauWitness L) {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {H_faces : List (List (List ℕ))} (H_int : List (List ℕ))
    (hH_len : H_faces.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten)
    (hUniq : AllUniq L) :
    let m := azBuildMeta maxFace P
    let x := azColVal P m H_faces H_int W φ
    (∀ (j : ℕ) (hj : j < P.finals.length),
      (azFaceLoSC (P.finals[j]'hj).length : ℝ) ≤ (1000000 : ℝ) * x j ∧
      (1000000 : ℝ) * x j ≤ (azTgtSC : ℝ)) ∧
    (∀ j < m.nh,
      (0 : ℝ) ≤ (1000000 : ℝ) * x (m.nf + j) ∧
      (true = true → (1000000 : ℝ) * x (m.nf + j) ≤ (azTgtSC : ℝ))) ∧
    (∀ j < m.nh, (0 : ℝ) ≤ (1000000 : ℝ) * x (m.khBase + j) ∧ (false = true → (1000000 :
    ℝ) * x (m.khBase + j) ≤ (0 : ℝ))) ∧
    (∀ j < m.nv, (2000000 : ℝ) ≤ (1000000 : ℝ) * x (m.yBase + j) ∧ (true = true → (1000000
    : ℝ) * x (m.yBase + j) ≤ (2520000 : ℝ))) ∧
    (∀ j < m.ne, (2000000 : ℝ) ≤ (1000000 : ℝ) * x (m.eBase + j) ∧ (true = true → (1000000
    : ℝ) * x (m.eBase + j) ≤ (2520000 : ℝ))) := by
  intro m x
  have hm : m.nv = P.nv ∧ m.nf = P.finals.length ∧ m.nh = P.holes.length ∧ m.ne = P.nv * (P.nv - 1)
    / 2 ∧
      m.nd = (P.finals.map List.length).sum ∧ m.nhv = (P.holes.map List.length).sum ∧
      m.khBase = m.nf + m.nh ∧ m.yBase = m.khBase + m.nh ∧ m.eBase = m.yBase + m.nv ∧
      m.afBase = m.eBase + m.ne ∧ m.rfBase = m.afBase + m.nd ∧ m.ahBase = m.rfBase + m.nd ∧
      m.rhBase = m.ahBase + m.nhv ∧ m.effMaxF = effSplitMaxFaceS7 maxFace (faceSqSum P.finals) ∧
      m.fOff.length = P.finals.length ∧ m.hOff.length = P.holes.length ∧
      (∀ i (_ : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' = ((P.finals.take
        i).map List.length).sum) ∧
      (∀ i (_ : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' = ((P.holes.take
        i).map List.length).sum) :=
    azMeta_eqs (maxFace := maxFace) (P := P)
  obtain ⟨h_nv, h_nf, h_nh, h_ne, h_nd, h_nhv, h_khB, h_yB, h_eB, h_afB, h_rfB, h_ahB, h_rhB, _, _,
    _, _, _⟩ := hm
  have hperm_u : ∀ F ∈ H_faces.flatten, F ∈ L := fun F hF =>
    (mem_unplacedFaces_iff.mp (hH_perm.symm.subset hF)).1
  have hb_τf : ∀ (j : ℕ) (hj : j < P.finals.length),
      (azFaceLoSC (P.finals[j]'hj).length : ℝ) ≤ (1000000 : ℝ) * x j ∧
      (1000000 : ℝ) * x j ≤ (azTgtSC : ℝ) := by
    intro j hj
    have hj_nf : j < m.nf := by omega
    have hxj : x j = W.τ (faceOfFinal P L φ (P.finals[j]'hj)) := by
      simp only [x, azColVal, hj_nf, ↓reduceIte, list_getD_eq _ _ hj]
    have hF_spec := faceOfFinal_spec hemb (List.getElem_mem hj)
    have hF_len := length_faceOfFinal hemb (List.getElem_mem hj)
    rw [hxj]
    refine ⟨?_, ?_⟩
    · simp only [azFaceLoSC]
      split
      · rename_i heq
        have h := W.hτ_quad _ hF_spec.1 (by omega)
        have h' : (205800 : ℝ) / 1000000 ≤ W.τ (faceOfFinal P L φ (P.finals[j]'hj)) := by
          rw [show (205800 : ℝ) / 1000000 = 0.2058 by norm_num]
          exact h
        exact_mod_cast (div_le_iff₀' (by norm_num : (0 : ℝ) < 1000000)).mp h'
      · rename_i heq
        have h := W.hτ_pent _ hF_spec.1 (by omega)
        have h' : (481900 : ℝ) / 1000000 ≤ W.τ (faceOfFinal P L φ (P.finals[j]'hj)) := by
          rw [show (481900 : ℝ) / 1000000 = 0.4819 by norm_num]
          exact h
        exact_mod_cast (div_le_iff₀' (by norm_num : (0 : ℝ) < 1000000)).mp h'
      · rename_i heq
        have h := W.hτ_hex _ hF_spec.1 (by omega)
        have h' : (712000 : ℝ) / 1000000 ≤ W.τ (faceOfFinal P L φ (P.finals[j]'hj)) := by
          rw [show (712000 : ℝ) / 1000000 = 0.712 by norm_num]
          exact h
        exact_mod_cast (div_le_iff₀' (by norm_num : (0 : ℝ) < 1000000)).mp h'
      · have h := W.hτ_nn _ hF_spec.1
        push_cast; exact mul_nonneg (by positivity) h
    · have h := az_τ_le_tgt W hF_spec.1
      have h' : W.τ (faceOfFinal P L φ (P.finals[j]'hj)) ≤ (1540659 : ℝ) / 1000000 := by
        rw [show (1540659 : ℝ) / 1000000 = 1.540659 by norm_num]
        exact h
      simp only [azTgtSC]; exact_mod_cast (le_div_iff₀' (by norm_num : (0 : ℝ) < 1000000)).mp h'
  have hb_τh : ∀ j < m.nh,
      (0 : ℝ) ≤ (1000000 : ℝ) * x (m.nf + j) ∧
      (true = true → (1000000 : ℝ) * x (m.nf + j) ≤ (azTgtSC : ℝ)) := by
    intro j hj
    have h1 : ¬(m.nf + j < m.nf) := by omega
    have h2 : m.nf + j < m.khBase := by omega
    have hjH : j < H_faces.length := by omega
    have hxj : x (m.nf + j) = ((H_faces[j]'hjH).map W.τ).sum := by
      simp only [x, azColVal, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, list_getD_eq _ _ hjH]
    rw [hxj]
    constructor
    · have hnn : 0 ≤ ((H_faces[j]'hjH).map W.τ).sum :=
        List.sum_nonneg fun r hr => by
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hr
          exact W.hτ_nn F (hperm_u F (List.mem_flatten.mpr ⟨_, List.getElem_mem hjH, hF⟩))
      exact mul_nonneg (by positivity) hnn
    · intro _
      have hle_fl : ((H_faces[j]'hjH).map W.τ).sum ≤ (H_faces.flatten.map W.τ).sum := by
        have hfl_p : H_faces.flatten.Perm (H_faces[j]'hjH ++ (H_faces.eraseIdx j).flatten) := by
          have hsp := List.take_append_drop j H_faces
          have hdr := List.drop_eq_getElem_cons hjH
          rw [List.eraseIdx_eq_take_drop_succ, List.flatten_append]
          conv_lhs => rw [← hsp, hdr, List.flatten_append, List.flatten_cons]
          exact List.perm_append_comm.trans (by
            rw [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm)
        rw [(hfl_p.map W.τ).sum_eq, List.map_append, List.sum_append]
        have hnn : 0 ≤ (((H_faces.eraseIdx j).flatten).map W.τ).sum :=
          List.sum_nonneg fun r hr => by
            obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hr
            refine W.hτ_nn F (hperm_u F (hfl_p.symm.subset (List.mem_append_right _ hF)))
        linarith only [hnn]
      have hle_L : (H_faces.flatten.map W.τ).sum ≤ (L.map W.τ).sum := by
        rw [((perm_L_finals_unplaced hUniq hemb).map W.τ).sum_eq, List.map_append, List.sum_append,
            (hH_perm.map W.τ).sum_eq]
        have hnn : 0 ≤ ((P.finals.map (faceOfFinal P L φ)).map W.τ).sum :=
          List.sum_nonneg fun r hr => by
            obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hr
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hG
            exact W.hτ_nn _ (faceOfFinal_spec hemb hf).1
        linarith only [hnn]
      have h' : ((H_faces[j]'hjH).map W.τ).sum ≤ (1540659 : ℝ) / 1000000 := by
        rw [show (1540659 : ℝ) / 1000000 = 1.540659 by norm_num]
        linarith only [hle_fl, hle_L, W.hsum_τ_lt]
      simp only [azTgtSC]; exact_mod_cast (le_div_iff₀' (by norm_num : (0 : ℝ) < 1000000)).mp h'
  have hb_kh : ∀ j < m.nh, (0 : ℝ) ≤ (1000000 : ℝ) * x (m.khBase + j) ∧ (false = true → (1000000 :
    ℝ) * x (m.khBase + j) ≤ (0 : ℝ)) := by
    intro j hj
    have hxj : x (m.khBase + j) = ((H_int.getD j []).length : ℝ) := by
      simp only [x, azColVal, show ¬(m.khBase + j < m.nf) by omega, show ¬(m.khBase + j < m.khBase)
        by omega,
        show m.khBase + j < m.yBase by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hxj]; exact ⟨by positivity, fun h => Bool.noConfusion h⟩
  have hb_y : ∀ j < m.nv, (2000000 : ℝ) ≤ (1000000 : ℝ) * x (m.yBase + j) ∧ (true = true → (1000000
    : ℝ) * x (m.yBase + j) ≤ (2520000 : ℝ)) := by
    intro j hj
    have hxj : x (m.yBase + j) = azYVal W φ j := by
      simp only [x, azColVal, show ¬(m.yBase + j < m.nf) by omega, show ¬(m.yBase + j < m.khBase) by
        omega,
        show ¬(m.yBase + j < m.yBase) by omega, show m.yBase + j < m.eBase by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
    rw [hxj]; obtain ⟨h1, h2⟩ := azYVal_bounds W φ j; exact ⟨by linarith only [h1], fun _ => by
      linarith only [h2]⟩
  have hb_e : ∀ j < m.ne, (2000000 : ℝ) ≤ (1000000 : ℝ) * x (m.eBase + j) ∧ (true = true → (1000000
    : ℝ) * x (m.eBase + j) ≤ (2520000 : ℝ)) := by
    intro j hj
    have hxj : x (m.eBase + j) = azEdgeVal W φ m.nv j := by
      simp only [x, azColVal, show ¬(m.eBase + j < m.nf) by omega, show ¬(m.eBase + j < m.khBase) by
        omega,
        show ¬(m.eBase + j < m.yBase) by omega, show ¬(m.eBase + j < m.eBase) by omega,
        show m.eBase + j < m.afBase by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hxj]; obtain ⟨h1, h2⟩ := azEdgeVal_bounds W φ m.nv j; exact ⟨by linarith only [h1], fun _ =>
      by linarith only [h2]⟩
  exact ⟨hb_τf, hb_τh, hb_kh, hb_y, hb_e⟩

private theorem azFinish_dart_columns (maxFace : ℕ) {L : fgraph ℕ} {hL : GoodList L}
    (W : AzimTauWitness L) {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {H_faces : List (List (List ℕ))} (H_int : List (List ℕ))
    (hH_len : H_faces.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten)
    (ht9 : tame9aF L)
    (hH_cov : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ),
      v ∈ P.holes[j]'hj → ∃ F ∈ H_faces[j]'hj', φ v ∈ F)
    (hnd_H : (H_faces.flatten.flatMap listPairs).Nodup) :
    let m := azBuildMeta maxFace P
    let x := azColVal P m H_faces H_int W φ
    (∀ (isR : Bool) (fi : ℕ) (hfi : fi < P.finals.length) (j : ℕ) (_ : j <
    (P.finals[fi]'hfi).length),
      let base := if isR then m.rfBase else m.afBase
      let k := (P.finals[fi]'hfi).length
      ((if k = 3 then 852000 else 1150000 : ℕ) : ℝ) ≤ (1000000 : ℝ) * x (base + ((P.finals.take
        fi).map List.length).sum + j) ∧
      (1000000 : ℝ) * x (base + ((P.finals.take fi).map List.length).sum + j) ≤
        ((if isR = true then (if k = 3 then 2226000 else 3693000) else (if k = 3 then 1893000 else
          3141593) : ℕ) : ℝ)) ∧
    (∀ j < m.nhv, (852000 : ℝ) ≤ (1000000 : ℝ) * x (m.ahBase + j) ∧ (true = true →
    (1000000 : ℝ) * x (m.ahBase + j) ≤ (azTwoPiHi : ℝ))) ∧
    (∀ j < m.nhv, (852000 : ℝ) ≤ (1000000 : ℝ) * x (m.rhBase + j) ∧ (true = true →
    (1000000 : ℝ) * x (m.rhBase + j) ≤ (7386000 : ℝ))) := by
  intro m x
  have hm : m.nv = P.nv ∧ m.nf = P.finals.length ∧ m.nh = P.holes.length ∧ m.ne = P.nv * (P.nv - 1)
    / 2 ∧
      m.nd = (P.finals.map List.length).sum ∧ m.nhv = (P.holes.map List.length).sum ∧
      m.khBase = m.nf + m.nh ∧ m.yBase = m.khBase + m.nh ∧ m.eBase = m.yBase + m.nv ∧
      m.afBase = m.eBase + m.ne ∧ m.rfBase = m.afBase + m.nd ∧ m.ahBase = m.rfBase + m.nd ∧
      m.rhBase = m.ahBase + m.nhv ∧ m.effMaxF = effSplitMaxFaceS7 maxFace (faceSqSum P.finals) ∧
      m.fOff.length = P.finals.length ∧ m.hOff.length = P.holes.length ∧
      (∀ i (_ : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' = ((P.finals.take
        i).map List.length).sum) ∧
      (∀ i (_ : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' = ((P.holes.take
        i).map List.length).sum) :=
    azMeta_eqs (maxFace := maxFace) (P := P)
  obtain ⟨h_nv, h_nf, h_nh, h_ne, h_nd, h_nhv, h_khB, h_yB, h_eB, h_afB, h_rfB, h_ahB, h_rhB, _, _,
    _, _, _⟩ := hm
  have hperm_u : ∀ F ∈ H_faces.flatten, F ∈ L := fun F hF =>
    (mem_unplacedFaces_iff.mp (hH_perm.symm.subset hF)).1
  have hb_dart : ∀ (isR : Bool) (fi : ℕ) (hfi : fi < P.finals.length) (j : ℕ) (hj : j <
    (P.finals[fi]'hfi).length),
      let base := if isR then m.rfBase else m.afBase
      let k := (P.finals[fi]'hfi).length
      ((if k = 3 then 852000 else 1150000 : ℕ) : ℝ) ≤ (1000000 : ℝ) * x (base + ((P.finals.take
        fi).map List.length).sum + j) ∧
      (1000000 : ℝ) * x (base + ((P.finals.take fi).map List.length).sum + j) ≤
        ((if isR = true then (if k = 3 then 2226000 else 3693000) else (if k = 3 then 1893000 else
          3141593) : ℕ) : ℝ) := by
    intro isR fi hfi j hj
    have htake_lt : ((P.finals.take fi).map List.length).sum + j < m.nd := by
      rw [h_nd]
      have hsp := List.take_append_drop fi P.finals
      have hdr := List.drop_eq_getElem_cons hfi
      have hsum : (P.finals.map List.length).sum =
          ((P.finals.take fi).map List.length).sum + (P.finals[fi]'hfi).length + ((P.finals.drop (fi
            + 1)).map List.length).sum := by
        conv_lhs => rw [← hsp, hdr, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      omega
    obtain ⟨hFL, hc⟩ := faceOfFinal_spec hemb (List.getElem_mem hfi)
    obtain ⟨jF, hjF, hlen_eq, h0, h1, _⟩ := cong_shift_getElem hc hj
    set F := faceOfFinal P L φ (P.finals[fi]'hfi)
    have hd_in : (φ ((P.finals[fi]'hfi)[j]'hj), φ ((P.finals[fi]'hfi)[(j + 1) %
      (P.finals[fi]'hfi).length]'(Nat.mod_lt _ (by omega)))) ∈ listPairs F := by
      rw [← h0, ← h1, ← listPairs_getElem hjF]; exact List.getElem_mem _
    have hbd := az_a_r_bounds W hFL (ht9 F hFL).1 hd_in
    cases isR
    · have hxj : x (m.afBase + ((P.finals.take fi).map List.length).sum + j) =
          azDartValFrom W.a φ P.finals (((P.finals.take fi).map List.length).sum + j) := by
        simp only [x, azColVal, show ¬(m.afBase + ((P.finals.take fi).map List.length).sum + j <
          m.nf) by omega, show ¬(m.afBase + ((P.finals.take fi).map List.length).sum + j < m.khBase)
          by omega, show ¬(m.afBase + ((P.finals.take fi).map List.length).sum + j < m.yBase) by
          omega, show ¬(m.afBase + ((P.finals.take fi).map List.length).sum + j < m.eBase) by omega,
          show ¬(m.afBase + ((P.finals.take fi).map List.length).sum + j < m.afBase) by omega, show
          m.afBase + ((P.finals.take fi).map List.length).sum + j < m.rfBase by omega, ↓reduceIte]
        congr 1; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hxj, azDartValFrom_off W.a φ P.finals fi hfi j hj]
      by_cases h3 : (P.finals[fi]'hfi).length = 3
      · obtain ⟨ha1, ha2, _, _⟩ := hbd.2.2.2.2.1 (by omega)
        simp only [h3, ↓reduceIte] at ha1 ha2 ⊢; constructor <;> (push_cast; linarith only [ha1,
          ha2])
      · obtain ⟨ha1, ha2, _, _⟩ := hbd.2.2.2.2.2 (by have := (ht9 F hFL).1; omega)
        simp only [h3, ↓reduceIte] at ha1 ha2 ⊢; constructor <;> (push_cast; linarith only [ha1,
          ha2])
    · have hxj : x (m.rfBase + ((P.finals.take fi).map List.length).sum + j) =
          azDartValFrom W.r φ P.finals (((P.finals.take fi).map List.length).sum + j) := by
        simp only [x, azColVal, show ¬(m.rfBase + ((P.finals.take fi).map List.length).sum + j <
          m.nf) by omega, show ¬(m.rfBase + ((P.finals.take fi).map List.length).sum + j < m.khBase)
          by omega, show ¬(m.rfBase + ((P.finals.take fi).map List.length).sum + j < m.yBase) by
          omega, show ¬(m.rfBase + ((P.finals.take fi).map List.length).sum + j < m.eBase) by omega,
          show ¬(m.rfBase + ((P.finals.take fi).map List.length).sum + j < m.afBase) by omega, show
          ¬(m.rfBase + ((P.finals.take fi).map List.length).sum + j < m.rfBase) by omega, show
          m.rfBase + ((P.finals.take fi).map List.length).sum + j < m.ahBase by omega, ↓reduceIte]
        congr 1; omega
      simp only [↓reduceIte]
      rw [hxj, azDartValFrom_off W.r φ P.finals fi hfi j hj]
      by_cases h3 : (P.finals[fi]'hfi).length = 3
      · obtain ⟨_, _, hr1, hr2⟩ := hbd.2.2.2.2.1 (by omega)
        simp only [h3, ↓reduceIte] at hr1 hr2 ⊢; constructor <;> (push_cast; linarith only [hr1,
          hr2])
      · obtain ⟨_, _, hr1, hr2⟩ := hbd.2.2.2.2.2 (by have := (ht9 F hFL).1; omega)
        simp only [h3, ↓reduceIte] at hr1 hr2 ⊢; constructor <;> (push_cast; linarith only [hr1,
          hr2])
  have hb_hole_idx : ∀ idx < m.nhv,
      ∃ (hi : ℕ) (hhi : hi < P.holes.length) (j : ℕ) (hj : j < (P.holes[hi]'hhi).length),
        idx = ((P.holes.take hi).map List.length).sum + j := by
    have haux : ∀ (hs : List (List ℕ)) (i : ℕ), i < (hs.map List.length).sum →
        ∃ (hi : ℕ) (hhi : hi < hs.length) (j : ℕ) (hj : j < (hs[hi]'hhi).length),
          i = ((hs.take hi).map List.length).sum + j := by
      intro hs; induction hs with
      | nil => intro i hi; simp at hi
      | cons h hs ih =>
        intro i hi; simp only [List.map_cons, List.sum_cons] at hi
        by_cases hlt : i < h.length
        · exact ⟨0, by simp, i, by simpa using hlt, by simp⟩
        · obtain ⟨hi', hhi', j', hj', heq⟩ := ih (i - h.length) (by omega)
          exact ⟨hi' + 1, by simp; omega, j', by simpa using hj', by
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩
    intro idx hidx; exact haux P.holes idx (h_nhv ▸ hidx)
  have hb_ah : ∀ j < m.nhv, (852000 : ℝ) ≤ (1000000 : ℝ) * x (m.ahBase + j) ∧ (true = true →
    (1000000 : ℝ) * x (m.ahBase + j) ≤ (azTwoPiHi : ℝ)) := by
    intro j hj
    obtain ⟨hi, hhi, k, hk, rfl⟩ := hb_hole_idx j hj
    have hxj : x (m.ahBase + (((P.holes.take hi).map List.length).sum + k)) =
        azHoleDartSum W.a (H_faces[hi]'(by omega)) (φ ((P.holes[hi]'hhi)[k]'hk)) := by
      set off := ((P.holes.take hi).map List.length).sum + k
      have hlt_nhv : off < m.nhv := by
        have hsp := List.take_append_drop hi P.holes
        have hdr := List.drop_eq_getElem_cons hhi
        rw [h_nhv]
        conv_rhs => rw [← hsp, hdr, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      simp only [x, azColVal, show ¬(m.ahBase + off < m.nf) by omega, show ¬(m.ahBase + off <
        m.khBase) by omega,
        show ¬(m.ahBase + off < m.yBase) by omega, show ¬(m.ahBase + off < m.eBase) by omega,
        show ¬(m.ahBase + off < m.afBase) by omega, show ¬(m.ahBase + off < m.rfBase) by omega,
        show ¬(m.ahBase + off < m.ahBase) by omega, show m.ahBase + off < m.rhBase by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
      exact azHoleValFrom_off W.a φ P.holes H_faces hH_len hi hhi k hk
    have hvL := mem_vertsF_of_lt_nv hemb (hemb.holes_verts _ (List.getElem_mem hhi) _
      (List.getElem_mem hk))
    have hbd := azHoleDartSum_bounds_t9 ht9 W hperm_u hnd_H (by omega : hi < H_faces.length) hvL
      (hH_cov hi hhi (by omega) _ (List.getElem_mem hk))
    rw [hxj]
    simp only [azTwoPiHi]
    refine ⟨by linarith only [hbd.1], fun _ => ?_⟩
    push_cast
    linarith only [hbd.2.1]
  have hb_rh : ∀ j < m.nhv, (852000 : ℝ) ≤ (1000000 : ℝ) * x (m.rhBase + j) ∧ (true = true →
    (1000000 : ℝ) * x (m.rhBase + j) ≤ (7386000 : ℝ)) := by
    intro j hj
    obtain ⟨hi, hhi, k, hk, rfl⟩ := hb_hole_idx j hj
    have hxj : x (m.rhBase + (((P.holes.take hi).map List.length).sum + k)) =
        azHoleDartSum W.r (H_faces[hi]'(by omega)) (φ ((P.holes[hi]'hhi)[k]'hk)) := by
      set off := ((P.holes.take hi).map List.length).sum + k
      simp only [x, azColVal, show ¬(m.rhBase + off < m.nf) by omega, show ¬(m.rhBase + off <
        m.khBase) by omega,
        show ¬(m.rhBase + off < m.yBase) by omega, show ¬(m.rhBase + off < m.eBase) by omega,
        show ¬(m.rhBase + off < m.afBase) by omega, show ¬(m.rhBase + off < m.rfBase) by omega,
        show ¬(m.rhBase + off < m.ahBase) by omega, show ¬(m.rhBase + off < m.rhBase) by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
      exact azHoleValFrom_off W.r φ P.holes H_faces hH_len hi hhi k hk
    have hvL := mem_vertsF_of_lt_nv hemb (hemb.holes_verts _ (List.getElem_mem hhi) _
      (List.getElem_mem hk))
    have hbd := azHoleDartSum_bounds_t9 ht9 W hperm_u hnd_H (by omega : hi < H_faces.length) hvL
      (hH_cov hi hhi (by omega) _ (List.getElem_mem hk))
    rw [hxj]; exact ⟨by linarith only [hbd.2.2.1], fun _ => by linarith only [hbd.2.2.2.1]⟩
  exact ⟨hb_dart, hb_ah, hb_rh⟩

private theorem azFinish_sound {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    (ht9 : tame9aF L) (W : AzimTauWitness L) {P : PeelState} {φ : ℕ → ℕ}
    (hemb : Embeds P L hL φ) {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hH_len : H_faces.length = P.holes.length) (hI_len : H_int.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten)
    (hH_cov : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ),
      v ∈ P.holes[j]'hj → ∃ F ∈ H_faces[j]'hj', φ v ∈ F)
    (hnd_H : (H_faces.flatten.flatMap listPairs).Nodup) {maxFace D aP aN tP tN gp gn : ℕ}
    (hD : 0 < D) (hinv : AzInv ((azBuildMeta maxFace P).rhBase + (azBuildMeta maxFace P).nhv)
      (azColVal P (azBuildMeta maxFace P) H_faces H_int W φ) aP aN tP tN gp gn)
    (hrun : azFinish P (azBuildMeta maxFace P) D aP aN tP tN gp gn = true) :
    False := by
  set m := azBuildMeta maxFace P
  set x := azColVal P m H_faces H_int W φ
  set N := m.rhBase + m.nhv
  have hm : m.nv = P.nv ∧ m.nf = P.finals.length ∧ m.nh = P.holes.length ∧ m.ne = P.nv *
    (P.nv - 1) / 2 ∧ m.nd = (P.finals.map List.length).sum ∧ m.nhv = (P.holes.map List.length).sum
    ∧ m.khBase = m.nf + m.nh ∧ m.yBase = m.khBase + m.nh ∧ m.eBase = m.yBase + m.nv ∧ m.afBase =
    m.eBase + m.ne ∧ m.rfBase = m.afBase + m.nd ∧ m.ahBase = m.rfBase + m.nd ∧ m.rhBase = m.ahBase
    + m.nhv ∧ m.effMaxF = effSplitMaxFaceS7 maxFace (faceSqSum P.finals) ∧ m.fOff.length =
    P.finals.length ∧ m.hOff.length = P.holes.length ∧ (∀ i (hi : i < P.finals.length)
    (hi' : i < m.fOff.length), m.fOff[i]'hi' = ((P.finals.take i).map List.length).sum) ∧ (∀ i
    (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' =
    ((P.holes.take i).map List.length).sum) := azMeta_eqs (maxFace := maxFace) (P := P)
  obtain ⟨h_nv, h_nf, h_nh, h_ne, h_nd, h_nhv, h_khB, h_yB, h_eB, h_afB, h_rfB, h_ahB, h_rhB, _, _,
    _, _, _⟩ := hm
  unfold azFinish at hrun
  simp only [Bool.and_eq_true, Nat.ble_eq, azLim64_eq] at hrun
  split_ifs at hrun with hlim
  obtain ⟨hb_τf, hb_τh, hb_kh, hb_y, hb_e⟩ :=
    azFinish_scalar_columns maxFace W hemb H_int hH_len hH_perm hUniq
  obtain ⟨hb_dart, hb_ah, hb_rh⟩ :=
    azFinish_dart_columns maxFace W hemb H_int hH_len hH_perm ht9 hH_cov hnd_H
  -- Chain the 9 close steps!
  have hsh : ∀ a n k, azGet64 (a / 2 ^ (64 * n)) k = azGet64 a (n + k) := fun a n k => by
    unfold azGet64; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 3; omega
  have hdiv : ∀ a n k, a / 2 ^ (64 * n) / 2 ^ (64 * k) = a / 2 ^ (64 * (n + k)) := fun a n k => by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  set dShift := D * azSC
  obtain ⟨gp1, gn1, hc1, hl1⟩ := azCloseTauF_sound (x := x) (dShift := dShift) P.finals 0
    (fun j hj => by simpa using hb_τf j hj) hrun
  obtain ⟨gp2, gn2, hc2, hl2⟩ := azCloseConst_sound (x := x) m.nh m.nf
    (fun j hj => by simpa using hb_τh j hj) hc1
  obtain ⟨gp3, gn3, hc3, hl3⟩ := azCloseConst_sound (x := x) m.nh m.khBase
    (fun j hj => by simpa using hb_kh j hj) hc2
  obtain ⟨gp4, gn4, hc4, hl4⟩ := azCloseConst_sound (x := x) m.nv m.yBase hb_y hc3
  obtain ⟨gp5, gn5, hc5, hl5⟩ := azCloseConst_sound (x := x) m.ne m.eBase hb_e hc4
  obtain ⟨gp6, gn6, hc6, hl6⟩ := azCloseFaceDarts_sound (x := x) false P.finals m.afBase
    (fun fi hfi j hj => by simpa [Nat.add_assoc] using hb_dart false fi hfi j hj) hc5
  obtain ⟨gp7, gn7, hc7, hl7⟩ := azCloseFaceDarts_sound (x := x) true P.finals m.rfBase
    (fun fi hfi j hj => by simpa [Nat.add_assoc] using hb_dart true fi hfi j hj) hc6
  obtain ⟨gp8, gn8, hc8, hl8⟩ := azCloseConst_sound (x := x) m.nhv m.ahBase hb_ah hc7
  obtain ⟨gp9, gn9, hc9, hl9⟩ := azCloseConst_sound (x := x) m.nhv m.rhBase hb_rh hc8
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nat_add_eq', nat_mul_eq'] at hc9
  obtain ⟨⟨_, _⟩, hfin_le⟩ := hc9
  -- Collapse the 9 sums into `azDot N x aN - azDot N x aP + dShift * sum_τ`.
  have hsum_τ : ∑ j ∈ Finset.range m.nf, x j + ∑ j ∈ Finset.range m.nh, x (m.nf + j) < (1.540659 :
    ℝ) := by
    have hs1 : ∑ j ∈ Finset.range m.nf, x j = ((P.finals.map (faceOfFinal P L φ)).map W.τ).sum := by
      rw [h_nf]
      have haux : ∀ (k : ℕ), k ≤ P.finals.length →
          ∑ j ∈ Finset.range k, x j = (((P.finals.take k).map (faceOfFinal P L φ)).map W.τ).sum :=
            by
        intro k; induction k with
        | zero => intros; simp
        | succ k ih =>
          intro hk; rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega),
            List.map_append, List.map_append, List.sum_append, List.map_singleton,
            List.map_singleton, List.sum_singleton, ih (by omega)]
          have hxk : x k = W.τ (faceOfFinal P L φ (P.finals[k]'(by omega))) := by
            have hknf : k < m.nf := by omega
            have hkfl : k < P.finals.length := by omega
            simp only [x, azColVal, hknf, ↓reduceIte, list_getD_eq _ _ hkfl]
          rw [hxk]
      simpa [List.take_of_length_le (le_refl _)] using haux P.finals.length (le_refl _)
    have hs2 : ∑ j ∈ Finset.range m.nh, x (m.nf + j) = (H_faces.flatten.map W.τ).sum := by
      rw [h_nh, ← hH_len]
      have haux : ∀ (k : ℕ), k ≤ H_faces.length →
          ∑ j ∈ Finset.range k, x (m.nf + j) = (((H_faces.take k).flatten).map W.τ).sum := by
        intro k; induction k with
        | zero => intros; simp
        | succ k ih =>
          intro hk; rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega),
            List.flatten_append, List.flatten_singleton, List.map_append, List.sum_append, ih (by
              omega)]
          have hxk : x (m.nf + k) = ((H_faces[k]'(by omega)).map W.τ).sum := by
            have hkH : k < H_faces.length := by omega
            simp only [x, azColVal, show ¬(m.nf + k < m.nf) by omega, show m.nf + k < m.khBase by
              omega,
              ↓reduceIte, Nat.add_sub_cancel_left, list_getD_eq _ _ hkH]
          rw [hxk]
      simpa [List.take_of_length_le (le_refl _)] using haux H_faces.length (le_refl _)
    rw [hs1, hs2, ← (hH_perm.map W.τ).sum_eq, ← List.sum_append, ← List.map_append,
        ← ((perm_L_finals_unplaced hUniq hemb).map W.τ).sum_eq]
    exact W.hsum_τ_lt
  have hshift_sum : ∀ (base len : ℕ) (ds : ℝ), ∑ j ∈ Finset.range len,
      (ds + ((azGet64 (aN / 2 ^ (64 * base)) j : ℝ) - (azGet64 (aP / 2 ^ (64 * base)) j : ℝ))) * x
      (base + j) = ds * ∑ j ∈ Finset.range len, x (base + j) + ∑ j ∈ Finset.range len,
      ((azGet64 aN (base + j) : ℝ) - (azGet64 aP (base + j) : ℝ)) * x (base + j) := by
    intro base len ds
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hsh aN base j, hsh aP base j]; ring
  simp only [Nat.zero_add, hdiv, ← h_nf, ← h_nd] at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9
  have h1 := hshift_sum 0 m.nf dShift; simp only [Nat.zero_add] at h1
  have h2 := hshift_sum m.nf m.nh dShift
  have h3 := hshift_sum m.khBase m.nh 0; simp only [zero_mul, zero_add] at h3
  have h4 := hshift_sum m.yBase m.nv 0; simp only [zero_mul, zero_add] at h4
  have h5 := hshift_sum m.eBase m.ne 0; simp only [zero_mul, zero_add] at h5
  have h6 := hshift_sum m.afBase m.nd 0; simp only [zero_mul, zero_add] at h6
  have h7 := hshift_sum m.rfBase m.nd 0; simp only [zero_mul, zero_add] at h7
  have h8 := hshift_sum m.ahBase m.nhv 0; simp only [zero_mul, zero_add] at h8
  have h9 := hshift_sum m.rhBase m.nhv 0; simp only [zero_mul, zero_add] at h9
  have hdot_split : azDot N x aN - azDot N x aP = ∑ j ∈ Finset.range m.nf,
      ((azGet64 aN j : ℝ) - (azGet64 aP j : ℝ)) * x j + ∑ j ∈ Finset.range m.nh,
      ((azGet64 aN (m.nf + j) : ℝ) - (azGet64 aP (m.nf + j) : ℝ)) * x (m.nf + j) + ∑ j ∈
      Finset.range m.nh, ((azGet64 aN (m.khBase + j) : ℝ) - (azGet64 aP (m.khBase + j) : ℝ)) * x
      (m.khBase + j) + ∑ j ∈ Finset.range m.nv,
      ((azGet64 aN (m.yBase + j) : ℝ) - (azGet64 aP (m.yBase + j) : ℝ)) * x (m.yBase + j) + ∑ j ∈
      Finset.range m.ne, ((azGet64 aN (m.eBase + j) : ℝ) - (azGet64 aP (m.eBase + j) : ℝ)) * x
      (m.eBase + j) + ∑ j ∈ Finset.range m.nd,
      ((azGet64 aN (m.afBase + j) : ℝ) - (azGet64 aP (m.afBase + j) : ℝ)) * x (m.afBase + j) + ∑ j
      ∈ Finset.range m.nd, ((azGet64 aN (m.rfBase + j) : ℝ) - (azGet64 aP (m.rfBase + j) : ℝ)) * x
      (m.rfBase + j) + ∑ j ∈ Finset.range m.nhv,
      ((azGet64 aN (m.ahBase + j) : ℝ) - (azGet64 aP (m.ahBase + j) : ℝ)) * x (m.ahBase + j) + ∑ j
      ∈ Finset.range m.nhv, ((azGet64 aN (m.rhBase + j) : ℝ) - (azGet64 aP (m.rhBase + j) : ℝ)) *
      x (m.rhBase + j) := by
    have hd : azDot N x aN - azDot N x aP =
        ∑ j ∈ Finset.range N, ((azGet64 aN j : ℝ) - (azGet64 aP j : ℝ)) * x j := by
      unfold azDot; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hd]
    have hN_eq : N = m.nf + m.nh + m.nh + m.nv + m.ne + m.nd + m.nd + m.nhv + m.nhv := by omega
    rw [hN_eq, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_range_add]
    rw [show m.nf + m.nh = m.khBase by omega,
        show m.khBase + m.nh = m.yBase by omega,
        show m.yBase + m.nv = m.eBase by omega,
        show m.eBase + m.ne = m.afBase by omega,
        show m.afBase + m.nd = m.rfBase by omega,
        show m.rfBase + m.nd = m.ahBase by omega,
        show m.ahBase + m.nhv = m.rhBase by omega]
  -- Normalize the `aP / 2^(64 * ...)` arguments in `hl1..hl9`.
  simp only [Nat.cast_zero, zero_add] at hl3 hl4 hl5 hl6 hl7 hl8 hl9
  have hL1 : ((gp1 : ℝ) - (gn1 : ℝ)) - ((gp : ℝ) - (gn : ℝ)) ≤ (1000000 : ℝ) * ((dShift : ℝ) * ∑ j ∈
    Finset.range m.nf, x j + ∑ j ∈ Finset.range m.nf, ((azGet64 aN j : ℝ) - (azGet64 aP j : ℝ)) * x
    j) := by rw [← h1]; convert hl1 using 2; exact Finset.sum_congr rfl fun j _ => by simp [azGet64]
  have hL2 : ((gp2 : ℝ) - (gn2 : ℝ)) - ((gp1 : ℝ) - (gn1 : ℝ)) ≤ (1000000 : ℝ) * ((dShift : ℝ) * ∑ j
    ∈ Finset.range m.nh, x (m.nf + j) + ∑ j ∈ Finset.range m.nh, ((azGet64 aN (m.nf + j) : ℝ) -
    (azGet64 aP (m.nf + j) : ℝ)) * x (m.nf + j)) := by rw [← h2]; exact hl2
  have hL3 : ((gp3 : ℝ) - (gn3 : ℝ)) - ((gp2 : ℝ) - (gn2 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.nh, ((azGet64 aN (m.khBase + j) : ℝ) - (azGet64 aP (m.khBase + j) : ℝ)) * x (m.khBase + j) :=
    by rw [← h3]; rw [← h_khB] at hl3; exact hl3
  have hL4 : ((gp4 : ℝ) - (gn4 : ℝ)) - ((gp3 : ℝ) - (gn3 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.nv, ((azGet64 aN (m.yBase + j) : ℝ) - (azGet64 aP (m.yBase + j) : ℝ)) * x (m.yBase + j) := by
    rw [← h4]; rw [show m.nf + m.nh + m.nh = m.yBase by omega] at hl4; exact hl4
  have hL5 : ((gp5 : ℝ) - (gn5 : ℝ)) - ((gp4 : ℝ) - (gn4 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.ne, ((azGet64 aN (m.eBase + j) : ℝ) - (azGet64 aP (m.eBase + j) : ℝ)) * x (m.eBase + j) := by
    rw [← h5]; rw [show m.nf + m.nh + m.nh + m.nv = m.eBase by omega] at hl5; exact hl5
  have hL6 : ((gp6 : ℝ) - (gn6 : ℝ)) - ((gp5 : ℝ) - (gn5 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.nd, ((azGet64 aN (m.afBase + j) : ℝ) - (azGet64 aP (m.afBase + j) : ℝ)) * x (m.afBase + j) :=
    by rw [← h6]; rw [show m.nf + m.nh + m.nh + m.nv + m.ne = m.afBase by omega] at hl6; exact hl6
  have hL7 : ((gp7 : ℝ) - (gn7 : ℝ)) - ((gp6 : ℝ) - (gn6 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.nd, ((azGet64 aN (m.rfBase + j) : ℝ) - (azGet64 aP (m.rfBase + j) : ℝ)) *
      x (m.rfBase + j) := by
    rw [← h7]
    have hbase : m.nf + m.nh + m.nh + m.nv + m.ne + m.nd = m.rfBase := by omega
    rw [hbase] at hl7
    exact hl7
  have hL8 : ((gp8 : ℝ) - (gn8 : ℝ)) - ((gp7 : ℝ) - (gn7 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.nhv, ((azGet64 aN (m.ahBase + j) : ℝ) - (azGet64 aP (m.ahBase + j) : ℝ)) *
      x (m.ahBase + j) := by
    rw [← h8]
    have hbase : m.nf + m.nh + m.nh + m.nv + m.ne + m.nd + m.nd = m.ahBase := by omega
    rw [hbase] at hl8
    exact hl8
  have hL9 : ((gp9 : ℝ) - (gn9 : ℝ)) - ((gp8 : ℝ) - (gn8 : ℝ)) ≤ (1000000 : ℝ) * ∑ j ∈ Finset.range
    m.nhv, ((azGet64 aN (m.rhBase + j) : ℝ) - (azGet64 aP (m.rhBase + j) : ℝ)) * x (m.rhBase + j) :=
    by rw [← h9]; rw [show m.nf + m.nh + m.nh + m.nv + m.ne + m.nd + m.nd + m.nhv = m.rhBase by
    omega] at hl9; exact hl9
  have hfin_r : (azTgtSC : ℝ) * (D : ℝ) * (azSC : ℝ) ≤ (gp9 : ℝ) - (gn9 : ℝ) := by
    have : (gn9 + azTgtSC * D * azSC : ℕ) ≤ gp9 := hfin_le
    have hcast : (gn9 : ℝ) + (azTgtSC : ℝ) * (D : ℝ) * (azSC : ℝ) ≤ (gp9 : ℝ) := by exact_mod_cast
      this
    linarith only [hcast]
  have hdpos : (0 : ℝ) < (dShift : ℝ) := by
    have : 0 < D * azSC := Nat.mul_pos hD (by decide : 0 < azSC)
    exact_mod_cast this
  have hds_eq : (dShift : ℝ) = (D : ℝ) * (azSC : ℝ) := by simp [dShift]
  simp only [azTgtSC, azSC] at hfin_r hds_eq
  push_cast at hfin_r hds_eq
  have hLsum : ((gp9 : ℝ) - (gn9 : ℝ)) - ((gp : ℝ) - (gn : ℝ)) ≤
      (1000000 : ℝ) * ((dShift : ℝ) * (∑ j ∈ Finset.range m.nf, x j + ∑ j ∈ Finset.range m.nh, x
        (m.nf + j)) + (azDot N x aN - azDot N x aP)) := by
    rw [hdot_split]; linarith only [hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9]
  have hmul_lt : (1000000 : ℝ) * ((dShift : ℝ) * (∑ j ∈ Finset.range m.nf, x j + ∑ j ∈ Finset.range
    m.nh, x (m.nf + j))) < (1000000 : ℝ) * ((dShift : ℝ) * (1.540659 : ℝ)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsum_τ hdpos) (by positivity)
  have hfin_lt : (1000000 : ℝ) * ((dShift : ℝ) * (1.540659 : ℝ)) = (1540659 : ℝ) * (D : ℝ) *
    (1000000 : ℝ) := by
    rw [hds_eq, show (1.540659 : ℝ) = 1540659 / 1000000 by norm_num]; ring
  linarith only [hinv.ineq, hLsum, hfin_r, hmul_lt, hfin_lt]

/-! ## §2 `azApplyRow_sound` (Kinds `0..22`) -/

private theorem azDartSum_finals_eq {L : fgraph ℕ} {hL : GoodList L} {P : PeelState}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {m : AzMeta} {H_faces : List (List (List ℕ))}
    {H_int : List (List ℕ)} {W : AzimTauWitness L} (g : ℕ × ℕ → ℝ) (base v : ℕ)
    (hcol : ∀ (fi : ℕ) (hfi : fi < P.finals.length) (j : ℕ) (hj : j < (P.finals[fi]'hfi).length),
      azColVal P m H_faces H_int W φ (base + ((P.finals.take fi).map List.length).sum + j) =
        g (φ ((P.finals[fi]'hfi)[j]'hj), φ ((P.finals[fi]'hfi)[(j + 1) %
          (P.finals[fi]'hfi).length]'(Nat.mod_lt _ (by omega)))))
    (hv : v < P.nv)
    (hoff_len : m.fOff.length = P.finals.length)
    (hoff_eq : ∀ (i : ℕ) (_ : i < P.finals.length) (hi' : i < m.fOff.length),
      m.fOff[i]'hi' = ((P.finals.take i).map List.length).sum) :
    (((P.finals.zip m.fOff).zipIdx 0).map fun ((f, off), _) =>
      (((f.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map
        (fun p => azColVal P m H_faces H_int W φ (base + off + p.2))).sum).sum =
    ((((P.finals.map (faceOfFinal P L φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ
      v))).map g).sum := by
  have haux : ∀ (fs : List (List ℕ)) (offs : List ℕ) (k : ℕ),
      offs.length = fs.length → k + fs.length = P.finals.length →
      (∀ i (hi : i < fs.length) (hki : k + i < P.finals.length), fs[i]'hi = P.finals[k + i]'hki) →
      (∀ i (hi : i < offs.length), offs[i]'hi = ((P.finals.take (k + i)).map List.length).sum) →
      (((fs.zip offs).zipIdx k).map fun ((f, off), _) =>
        (((f.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map
          (fun p => azColVal P m H_faces H_int W φ (base + off + p.2))).sum).sum =
      ((((fs.map (faceOfFinal P L φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ v))).map
        g).sum := by
    intro fs; induction fs with
    | nil => intro offs _ hl; cases offs <;> simp at hl ⊢
    | cons f fs ih =>
      intro offs k hl hk hfe hoe
      cases offs with | nil => simp at hl | cons off offs =>
        have hkl : k < P.finals.length := by simp only [List.length_cons] at hk; omega
        have hfk : f = P.finals[k]'hkl := by have := hfe 0 (by simp) (by omega); simpa only
          [List.getElem_cons_zero, Nat.add_zero] using this
        have hok : off = ((P.finals.take k).map List.length).sum := by
          have := hoe 0 (by simp); simpa only [List.getElem_cons_zero, Nat.add_zero] using this
        have hfm : f ∈ P.finals := hfk ▸ List.getElem_mem hkl
        have hF_spec := faceOfFinal_spec hemb hfm
        simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
          List.flatMap_cons, List.filter_append, List.map_append, List.sum_append]
        congr 1
        · have hcg := filter_listPairs_sum_eq_zipIdx hF_spec.2 g v
            (fun u hu heq => hemb.inj (hemb.finals_verts f hfm u hu) hv heq)
          rw [← hcg]
          congr 1; refine List.map_congr_left fun p hp => ?_
          have hpl : p.2 < f.length := by
            have := (List.mem_iff_getElem.mp (List.mem_filter.mp hp).1)
            obtain ⟨i, hi, heq⟩ := this
            have hif : i < f.length := by simpa using hi
            rw [List.getElem_zipIdx] at heq
            have : i = p.2 := by have := congrArg Prod.snd heq; omega
            omega
          rw [dite_eq_left hpl, hok]
          have hpl' : p.2 < (P.finals[k]'hkl).length := by rwa [← hfk]
          have hc := hcol k hkl p.2 hpl'
          have hget_pair : ∀ (l₁ l₂ : List ℕ) (he : l₁ = l₂) (j : ℕ) (h1 : j < l₁.length) (h2 : j <
            l₂.length),
              (l₁[j]'h1, l₁[(j + 1) % l₁.length]'(Nat.mod_lt _ (by omega))) =
              (l₂[j]'h2, l₂[(j + 1) % l₂.length]'(Nat.mod_lt _ (by omega))) := by
            rintro _ _ rfl _ _ _; rfl
          rw [hc]
          have hpp := hget_pair (P.finals[k]'hkl) f hfk.symm p.2 hpl' hpl
          exact congrArg (fun q : ℕ × ℕ => g (φ q.1, φ q.2)) hpp
        · exact ih offs (k + 1) (by simpa using hl) (by simp only [List.length_cons] at hk; omega)
            (fun i hi hki => by have := hfe (i + 1) (by simp; omega) (by omega); simpa [show k + (i
              + 1) = k + 1 + i by omega] using this)
            (fun i hi => by
              have := hoe (i + 1) (by simp; omega)
              simpa [show k + (i + 1) = k + 1 + i by omega] using this)
  exact haux P.finals m.fOff 0 hoff_len (by simp) (fun _ _ _ => by simp) (fun i hi => by
    simpa using hoff_eq i (by omega) hi)

private theorem azDartSum_holes_eq {L : fgraph ℕ} {hL : GoodList L} {P : PeelState}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {m : AzMeta} {H_faces : List (List (List ℕ))}
    {H_int : List (List ℕ)} {W : AzimTauWitness L} (g : ℕ × ℕ → ℝ) (base v : ℕ)
    (hH_len : H_faces.length = P.holes.length)
    (hcol : ∀ (hi : ℕ) (hhi : hi < P.holes.length) (j : ℕ) (hj : j < (P.holes[hi]'hhi).length),
      azColVal P m H_faces H_int W φ (base + ((P.holes.take hi).map List.length).sum + j) =
        azHoleDartSum g (H_faces[hi]'(by omega)) (φ ((P.holes[hi]'hhi)[j]'hj)))
    (hv : v < P.nv)
    (hoff_len : m.hOff.length = P.holes.length)
    (hoff_eq : ∀ (i : ℕ) (_ : i < P.holes.length) (hi' : i < m.hOff.length),
      m.hOff[i]'hi' = ((P.holes.take i).map List.length).sum)
    (hown : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ),
      F ∈ H_faces[j]'hj' → ∀ u < P.nv, φ u ∈ F → u ∈ P.holes[j]'hj) :
    (((P.holes.zip m.hOff).zipIdx 0).map fun ((h, off), _) =>
      (((h.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map
        (fun p => azColVal P m H_faces H_int W φ (base + off + p.2))).sum).sum =
    (((H_faces.flatten.flatMap listPairs).filter (fun d => Nat.beq d.1 (φ v))).map g).sum := by
  have haux : ∀ (hs : List (List ℕ)) (offs : List ℕ) (HF : List (List (List ℕ))) (k : ℕ),
      offs.length = hs.length → HF.length = hs.length → k + hs.length = P.holes.length →
      (∀ i (hi : i < hs.length) (hki : k + i < P.holes.length), hs[i]'hi = P.holes[k + i]'hki) →
      (∀ i (hi : i < offs.length), offs[i]'hi = ((P.holes.take (k + i)).map List.length).sum) →
      (∀ i (hi : i < HF.length) (hki : k + i < H_faces.length), HF[i]'hi = H_faces[k + i]'hki) →
      (((hs.zip offs).zipIdx k).map fun ((h, off), _) =>
        (((h.zipIdx 0).filter (fun p => Nat.beq p.1 v)).map
          (fun p => azColVal P m H_faces H_int W φ (base + off + p.2))).sum).sum =
      (((HF.flatten.flatMap listPairs).filter (fun d => Nat.beq d.1 (φ v))).map g).sum := by
    intro hs; induction hs with
    | nil => intro offs HF _ hl hfl; cases offs <;> cases HF <;> simp at hl hfl ⊢
    | cons h hs ih =>
      intro offs HF k hl hfl hk hhe hoe hFe
      cases offs with | nil => simp at hl | cons off offs =>
        cases HF with | nil => simp at hfl | cons Fs Fss =>
          have hkl : k < P.holes.length := by simp only [List.length_cons] at hk; omega
          have hhk : h = P.holes[k]'hkl := by have := hhe 0 (by simp) (by omega); simpa only
            [List.getElem_cons_zero, Nat.add_zero] using this
          have hok : off = ((P.holes.take k).map List.length).sum := by
            have := hoe 0 (by simp); simpa only [List.getElem_cons_zero, Nat.add_zero] using this
          have hFk : Fs = H_faces[k]'(by omega) := by have := hFe 0 (by simp) (by omega); simpa only
            [List.getElem_cons_zero, Nat.add_zero] using this
          have hhm : h ∈ P.holes := hhk ▸ List.getElem_mem hkl
          have hh_nd : h.Nodup := List.Nodup.of_map φ (hemb.holes_valid h hhm).2.1
          simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
            List.flatten_cons, List.flatMap_append, List.filter_append, List.map_append,
              List.sum_append]
          congr 1
          · by_cases hv_h : v ∈ h
            · obtain ⟨j₀, hj₀, hhj₀⟩ := List.mem_iff_getElem.mp hv_h
              have hfilt_eq : (h.zipIdx 0).filter (fun p => Nat.beq p.1 v) = [(v, j₀)] := by
                have hnd_z : (h.zipIdx 0).Nodup := by
                  have hmap_fst : (h.zipIdx 0).map Prod.fst = h := by
                    have hgen : ∀ (l : List ℕ) (n : ℕ), (l.zipIdx n).map Prod.fst = l := by
                      intro l; induction l with | nil => intros; rfl | cons a as ih => intro n; simp
                        [List.zipIdx_cons, ih]
                    exact hgen h 0
                  exact List.Nodup.of_map Prod.fst (hmap_fst.symm ▸ hh_nd)
                have hmem_z : (v, j₀) ∈ (h.zipIdx 0).filter (fun p => Nat.beq p.1 v) :=
                  List.mem_filter.mpr ⟨by
                    rw [List.mem_iff_getElem]
                    exact ⟨j₀, by simpa using hj₀, by rw [List.getElem_zipIdx, Nat.zero_add, hhj₀]⟩,
                      Nat.beq_refl v⟩
                cases hf : (h.zipIdx 0).filter (fun p => Nat.beq p.1 v) with
                | nil => rw [hf] at hmem_z; cases hmem_z
                | cons p ps =>
                  have hidx_eq : ∀ q ∈ (h.zipIdx 0).filter (fun p => Nat.beq p.1 v), q = (v, j₀) :=
                    by
                    intro q hq
                    obtain ⟨hqz, hq1⟩ := List.mem_filter.mp hq
                    have hq1' : q.1 = v := Nat.beq_eq.mp hq1
                    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hqz
                    have hih : i < h.length := by simpa using hi
                    rw [List.getElem_zipIdx, Nat.zero_add] at heq
                    have hi1 : h[i]'hih = v := (congrArg Prod.fst heq).trans hq1'
                    have hij : i = j₀ := by
                      have hinj := (List.nodup_iff_getElem?_ne_getElem?.mp hh_nd)
                      by_contra hne
                      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                      · exact hinj i j₀ hlt hj₀ (by simp [List.getElem?_eq_getElem hih,
                        List.getElem?_eq_getElem hj₀, hi1, hhj₀])
                      · exact hinj j₀ i hgt hih (by simp [List.getElem?_eq_getElem hih,
                        List.getElem?_eq_getElem hj₀, hi1, hhj₀])
                    subst hij; exact heq.symm.trans (Prod.ext hhj₀ rfl)
                  have hp_eq := hidx_eq p (hf ▸ List.mem_cons_self)
                  have hps_nil : ps = [] := by
                    cases ps with
                    | nil => rfl
                    | cons q qs =>
                      have hq_eq := hidx_eq q (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      have hnd_f : ((h.zipIdx 0).filter (fun p => Nat.beq p.1 v)).Nodup :=
                        hnd_z.filter _
                      rw [hf, List.nodup_cons] at hnd_f
                      exact absurd (hp_eq.trans hq_eq.symm ▸ List.mem_cons_self) hnd_f.1
                  rw [hp_eq, hps_nil]
              rw [hfilt_eq, List.map_singleton, List.sum_singleton, hok]
              have hval : (P.holes[k]'hkl)[j₀]'(by rwa [← hhk]) = v := by
                have := hhj₀; simp only [← hhk] at this ⊢; exact this
              have hc := hcol k hkl j₀ (by rwa [← hhk])
              rw [hval] at hc
              rw [← hFk] at hc
              exact hc
            · have hfilt_nil : (h.zipIdx 0).filter (fun p => Nat.beq p.1 v) = [] :=
                List.filter_eq_nil_iff.mpr fun p hp => by
                  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
                  rw [List.getElem_zipIdx] at heq
                  have hp1 : h[i]'(by simpa using hi) = p.1 := congrArg Prod.fst heq
                  cases hb : Nat.beq p.1 v
                  · simp
                  · exact absurd (Nat.beq_eq.mp hb ▸ hp1 ▸ List.getElem_mem _) hv_h
              have hH_nil : (Fs.flatMap listPairs).filter (fun d => Nat.beq d.1 (φ v)) = [] :=
                List.filter_eq_nil_iff.mpr fun d hd => by
                  cases hb : Nat.beq d.1 (φ v)
                  · simp
                  · obtain ⟨F, hFFs, hdF⟩ := List.mem_flatMap.mp hd
                    have hFv : φ v ∈ F := Nat.beq_eq.mp hb ▸ (List.of_mem_zip hdF).1
                    exact absurd (hhk ▸ hown k (by omega) (by omega) F (hFk ▸ hFFs) v hv hFv) hv_h
              simp [hfilt_nil, hH_nil]
          · exact ih offs Fss (k + 1) (by simpa using hl) (by simpa using hfl)
              (by simp only [List.length_cons] at hk; omega)
              (fun i hi hki => by have := hhe (i + 1) (by simp; omega) (by omega); simpa [show k +
                (i + 1) = k + 1 + i by omega] using this)
              (fun i hi => by
                have := hoe (i + 1) (by simp; omega)
                simpa [show k + (i + 1) = k + 1 + i by omega] using this)
              (fun i hi hki => by have := hFe (i + 1) (by simp; omega) (by omega); simpa [show k +
                (i + 1) = k + 1 + i by omega] using this)
  exact haux P.holes m.hOff H_faces 0 hoff_len hH_len (by simp)
    (fun i hi _ => by simp) (fun i hi => by simpa using hoff_eq i (by omega) hi) (fun i hi _ => by
      simp)

private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hh) h

private theorem az_mul_step_pos {mult : ℕ} {a b rhs : ℝ} (hs : rhs ≤ a * b)
    (hm : (mult : ℝ) * (1000000000000 : ℝ) * rhs = (mult : ℝ) * (rhs * 1000000000000)) :
    (mult : ℝ) * (rhs * 1000000000000) ≤ (mult : ℝ) * 1000000000000 * (a * b) := by
  rw [← hm]; exact mul_le_mul_of_nonneg_left hs (by positivity)

private structure AzRowCtx (maxFace : ℕ) {L : fgraph ℕ} (hL : GoodList L) (W : AzimTauWitness L)
    (P : PeelState) (φ : ℕ → ℕ) (H_faces : List (List (List ℕ))) (H_int : List (List ℕ))
    (m : AzMeta) : Prop where
  hm_def : m = azBuildMeta maxFace P
  h_nv : m.nv = P.nv
  h_nf : m.nf = P.finals.length
  h_nh : m.nh = P.holes.length
  h_ne : m.ne = P.nv * (P.nv - 1) / 2
  h_nd : m.nd = (P.finals.map List.length).sum
  h_nhv : m.nhv = (P.holes.map List.length).sum
  h_khB : m.khBase = m.nf + m.nh
  h_yB : m.yBase = m.khBase + m.nh
  h_eB : m.eBase = m.yBase + m.nv
  h_afB : m.afBase = m.eBase + m.ne
  h_rfB : m.rfBase = m.afBase + m.nd
  h_ahB : m.ahBase = m.rfBase + m.nd
  h_rhB : m.rhBase = m.ahBase + m.nhv
  h_eff : m.effMaxF = effSplitMaxFaceS7 maxFace (faceSqSum P.finals)
  h_foL : m.fOff.length = P.finals.length
  h_hoL : m.hOff.length = P.holes.length
  h_foE : ∀ i (_ : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' = ((P.finals.take
    i).map List.length).sum
  h_hoE : ∀ i (_ : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' = ((P.holes.take
    i).map List.length).sum
  hoff_lt_f : ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' +
    (P.finals[i]'hi).length ≤ m.nd
  hoff_lt_h : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' +
    (P.holes[i]'hi).length ≤ m.nhv
  hx_τf : ∀ i (hi : i < P.finals.length), azColVal P m H_faces H_int W φ i = W.τ (faceOfFinal P L φ
    (P.finals[i]'hi))
  hx_τh : ∀ i (_ : i < P.holes.length) (hiH : i < H_faces.length), azColVal P m H_faces H_int W φ
    (m.nf + i) = ((H_faces[i]'hiH).map W.τ).sum
  hx_kh : ∀ i (_ : i < P.holes.length) (hiI : i < H_int.length), azColVal P m H_faces H_int W φ
    (m.khBase + i) = ((H_int[i]'hiI).length : ℝ)
  hx_y : ∀ v (_ : v < P.nv), azColVal P m H_faces H_int W φ (m.yBase + v) = W.y (φ v)
  hx_e : ∀ (F : List ℕ), F ∈ L → ∀ u v, u < P.nv → v < P.nv → u ≠ v → (φ u, φ v) ∈ listPairs F →
      azColVal P m H_faces H_int W φ (m.eBase + azEIdx u v) = W.e (φ u, φ v)
  hx_af : ∀ (fi : ℕ) (hfi : fi < P.finals.length) (j : ℕ) (hj : j < (P.finals[fi]'hfi).length),
      azColVal P m H_faces H_int W φ (m.afBase + ((P.finals.take fi).map List.length).sum + j) =
        W.a (φ ((P.finals[fi]'hfi)[j]'hj), φ ((P.finals[fi]'hfi)[(j + 1) %
          (P.finals[fi]'hfi).length]'(Nat.mod_lt _ (by omega))))
  hx_rf : ∀ (fi : ℕ) (hfi : fi < P.finals.length) (j : ℕ) (hj : j < (P.finals[fi]'hfi).length),
      azColVal P m H_faces H_int W φ (m.rfBase + ((P.finals.take fi).map List.length).sum + j) =
        W.r (φ ((P.finals[fi]'hfi)[j]'hj), φ ((P.finals[fi]'hfi)[(j + 1) %
          (P.finals[fi]'hfi).length]'(Nat.mod_lt _ (by omega))))
  hx_ah : ∀ (hi : ℕ) (hhi : hi < P.holes.length) (hiH : hi < H_faces.length) (j : ℕ) (hj : j <
    (P.holes[hi]'hhi).length),
      azColVal P m H_faces H_int W φ (m.ahBase + ((P.holes.take hi).map List.length).sum + j) =
        azHoleDartSum W.a (H_faces[hi]'hiH) (φ ((P.holes[hi]'hhi)[j]'hj))
  hx_rh : ∀ (hi : ℕ) (hhi : hi < P.holes.length) (hiH : hi < H_faces.length) (j : ℕ) (hj : j <
    (P.holes[hi]'hhi).length),
      azColVal P m H_faces H_int W φ (m.rhBase + ((P.holes.take hi).map List.length).sum + j) =
        azHoleDartSum W.r (H_faces[hi]'hiH) (φ ((P.holes[hi]'hhi)[j]'hj))
  hsum_L_split : ∀ (g : ℕ × ℕ → ℝ) (v : ℕ),
      ((((P.finals.map (faceOfFinal P L φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ
        v))).map g).sum +
      (((H_faces.flatten.flatMap listPairs).filter (fun d => Nat.beq d.1 (φ v))).map g).sum =
      (((L.flatMap listPairs).filter (fun d => Nat.beq d.1 (φ v))).map g).sum
  hclosed_type : ∀ (v : ℕ), v < P.nv → vCountHoles P v = 0 →
      vertextypeF L (φ v) = ((vCountFinals P v).t, (vCountFinals P v).q, (vCountFinals P v).r5 +
        (vCountFinals P v).r6)
  hperm_u : ∀ F ∈ H_faces.flatten, F ∈ L
  hnd_H : (H_faces.flatten.flatMap listPairs).Nodup
  hvf_s : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ (∀ v ∈ f, v < P.nv) ∧ (∀ j (hj : j <
    f.length), f[j]'hj ≠ f[(j + 1) % f.length]'(Nat.mod_lt _ (by omega)))
  hvh_s : ∀ h ∈ P.holes, 2 ≤ h.length ∧ h.length ≤ 15 ∧ (∀ v ∈ h, v < P.nv)

/-- The metadata indexing a checked row context. -/
private abbrev AzRowCtx.m {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)} {metadata : AzMeta}
    (_ : AzRowCtx maxFace hL W P φ H_faces H_int metadata) : AzMeta :=
  metadata

private theorem azRow_vertex_column_ranges {maxFace : ℕ} {L : fgraph ℕ}
    {hL : GoodList L} {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata) (mode : ℕ) (hm : mode ≤ 3) :
    let m := C.m
    let N := m.rhBase + m.nhv
    ((mode = 0 ∨ mode = 1 → ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.afBase +
        m.fOff[i]'hi' + (P.finals[i]'hi).length ≤ N) ∧
      (mode = 2 ∨ mode = 3 → ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.rfBase +
        m.fOff[i]'hi' + (P.finals[i]'hi).length ≤ N)) ∧
    ((mode = 0 ∨ mode = 1 → ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.ahBase +
        m.hOff[i]'hi' + (P.holes[i]'hi).length ≤ N) ∧
      (mode = 2 ∨ mode = 3 → ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.rhBase +
        m.hOff[i]'hi' + (P.holes[i]'hi).length ≤ N)) := by
  intro m N
  have h_rfB : m.rfBase = m.afBase + m.nd := C.h_rfB
  have h_ahB : m.ahBase = m.rfBase + m.nd := C.h_ahB
  have h_rhB : m.rhBase = m.ahBase + m.nhv := C.h_rhB
  have hoff_lt_f : ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length),
      m.fOff[i]'hi' + (P.finals[i]'hi).length ≤ m.nd := C.hoff_lt_f
  have hoff_lt_h : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length),
      m.hOff[i]'hi' + (P.holes[i]'hi).length ≤ m.nhv := C.hoff_lt_h
  have hfb : ∀ mode, mode ≤ 3 →
      (mode = 0 ∨ mode = 1 → ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.afBase +
        m.fOff[i]'hi' + (P.finals[i]'hi).length ≤ N) ∧
      (mode = 2 ∨ mode = 3 → ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.rfBase +
        m.fOff[i]'hi' + (P.finals[i]'hi).length ≤ N) :=
    fun _ _ => ⟨fun _ i hi hi' => by have := hoff_lt_f i hi hi'; omega, fun _ i hi hi' => by
        have := hoff_lt_f i hi hi'
        omega⟩
  have hhb : ∀ mode, mode ≤ 3 →
      (mode = 0 ∨ mode = 1 → ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.ahBase +
        m.hOff[i]'hi' + (P.holes[i]'hi).length ≤ N) ∧
      (mode = 2 ∨ mode = 3 → ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.rhBase +
        m.hOff[i]'hi' + (P.holes[i]'hi).length ≤ N) :=
    fun _ _ => ⟨fun _ i hi hi' => by have := hoff_lt_h i hi hi'; omega, fun _ i hi hi' => by
        have := hoff_lt_h i hi hi'
        omega⟩
  exact ⟨hfb mode hm, hhb mode hm⟩

private theorem azRow_k0_1 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L} {W : AzimTauWitness L}
    {P : PeelState} {φ : ℕ → ℕ} {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) (hH_len : H_faces.length = P.holes.length)
    (hH_own : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ),
      F ∈ H_faces[j]'hj' → ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj)
    {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hk : kind ≤ 1) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ; set N := m.rhBase + m.nhv
  have hc := pi_s0_bounds W.hs0_lo W.hs0_hi
  have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) := Nat.cast_nonneg _
  have h_nv : m.nv = P.nv := C.h_nv; have h_nd : m.nd = (P.finals.map List.length).sum := C.h_nd
  have h_nhv : m.nhv = (P.holes.map List.length).sum := C.h_nhv
  have h_khB : m.khBase = m.nf + m.nh := C.h_khB; have h_yB : m.yBase = m.khBase + m.nh := C.h_yB
  have h_eB : m.eBase = m.yBase + m.nv := C.h_eB; have h_afB : m.afBase = m.eBase + m.ne := C.h_afB
  have h_rfB : m.rfBase = m.afBase + m.nd := C.h_rfB; have h_ahB : m.ahBase = m.rfBase + m.nd :=
    C.h_ahB
  have h_rhB : m.rhBase = m.ahBase + m.nhv := C.h_rhB
  have hx_y : ∀ v (_ : v < P.nv), x (m.yBase + v) = W.y (φ v) := C.hx_y
  have h_foL : m.fOff.length = P.finals.length := C.h_foL
  have h_hoE : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' =
    ((P.holes.take i).map List.length).sum := C.h_hoE
  have h_hoL : m.hOff.length = P.holes.length := C.h_hoL
  have hoff_lt_f : ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' +
    (P.finals[i]'hi).length ≤ m.nd := C.hoff_lt_f
  have hoff_lt_h : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' +
    (P.holes[i]'hi).length ≤ m.nhv := C.hoff_lt_h
  have hfb := fun mode hm => (azRow_vertex_column_ranges C mode hm).1
  have hhb := fun mode hm => (azRow_vertex_column_ranges C mode hm).2
  have hkc : kind = 0 ∨ kind = 1 := by omega
  rcases hkc with rfl | rfl
  · unfold azApplyRow at hrun; rw [hm0] at hrun; simp only [Nat.beq_refl, Bool.false_eq_true,
    ↓reduceIte, nat_add_eq', nat_mul_eq'] at hrun
    by_cases ha : arg < m.nv
    · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun; have hv : arg < P.nv := by omega
      have hlt_h : ∀ aP' aN' tP' tN' gp' gn' h1, azAccumHolesV m 0 arg mult P.holes m.hOff 0 aP' aN'
        tP' tN' gp' gn' h1
          (fun aP aN tP tN gp gn h2 => if h2 then cont aP aN tP tN (gp + mult * 6283185000000) gn
            else false) = true → tP' < 2 ^ 64 ∧ tN' < 2 ^ 64 :=
        fun _ _ _ _ _ _ _ hh => azAccumHolesV_mono m 0 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ h2 hh2 => by
            cases h2
            · cases hh2
            · exact hlt_cont _ _ _ _ _ _ hh2) hh
      refine azAccumFinalsV_spec (x := x) m 0 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp
        gn false _ C.h_foL (hfb 0 (by decide)).1 (hfb 0 (by decide)).2 (by omega) hinv.sP hinv.sN
        hlt_h
        (fun a1 aN1 t1 tN1 gp1 gn1 h1 hh1 hP1 hN1 hgp1 hgn1 hd1 =>
          azAccumHolesV_spec (x := x) m 0 arg mult (by decide) P.holes m.hOff 0 a1 aN1 t1 tN1 gp1
            gn1 h1 _ C.h_hoL (hhb 0 (by decide)).1 (hhb 0 (by decide)).2 (by omega) hP1 hN1
            (fun _ _ _ _ _ _ h2 hh2 => by
            cases h2
            · cases hh2
            · exact hlt_cont _ _ _ _ _ _ hh2)
            (fun a2 aN2 t2 tN2 gp2 gn2 h2 hh2 hP2 hN2 hgp2 hgn2 hd2 => by
              cases h2
              case false => cases hh2
              have hfS := azDartSum_finals_eq hemb W.a m.afBase arg C.hx_af hv C.h_foL C.h_foE
              have hhS := azDartSum_holes_eq hemb W.a m.ahBase arg hH_len (fun i hi j hj => C.hx_ah
                i hi (by omega) j hj) hv C.h_hoL C.h_hoE hH_own
              have hsum := (C.hsum_L_split W.a arg).trans (W.hsum_a (φ arg) (mem_vertsF_of_lt_nv
                hemb hv))
              refine hcont a2 aN2 t2 tN2 (gp2 + mult * 6283185000000) gn2 hh2 ⟨hP2, hN2, ?_⟩
              rw [hgp2, hgp1, hgn2, hgn1, hd2.1, hd1.1, hd2.2, hd1.2]
              simp only [show ¬(0 = 1 ∨ 0 = 3) by decide, show ¬(0 = 4) by decide, show ¬(0 = 5) by
                decide, show ¬(0 = 6) by decide, true_or, ↓reduceIte, azSC] at *
              rw [hfS, hhS]; push_cast
              have hbd : (6283185 : ℝ) ≤ (1000000 : ℝ) * (2 * Real.pi) := by linarith only [hc.1]
              have hcomb : (1000000 : ℝ) * (↑mult * 1000000 * ((((P.finals.map (faceOfFinal P L
                φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ arg))).map W.a).sum +
                  ↑mult * 1000000 * (((H_faces.flatten.flatMap listPairs).filter (fun d => Nat.beq
                    d.1 (φ arg))).map W.a).sum) =
                  ↑mult * 1000000 * ((1000000 : ℝ) * (2 * Real.pi)) := by rw [← mul_add, hsum]; ring
              linarith only [hinv.ineq, hcomb, mul_le_mul_of_nonneg_left hbd (mul_nonneg hmult_nn
                (by positivity : (0 : ℝ) ≤ 1000000))]) hh1) hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun
  · unfold azApplyRow at hrun; rw [hm0] at hrun; simp only [show Nat.beq 1 0 = false from rfl,
    Nat.beq_refl, Bool.false_eq_true, ↓reduceIte, nat_add_eq', nat_mul_eq'] at hrun
    by_cases ha : arg < m.nv
    · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun; have hv : arg < P.nv := by omega
      have hlt_h : ∀ aP' aN' tP' tN' gp' gn' h1, azAccumHolesV m 1 arg mult P.holes m.hOff 0 aP' aN'
        tP' tN' gp' gn' h1
          (fun aP aN tP tN gp gn h2 => if h2 then cont aP aN tP tN gp (gn + mult * 6283186000000)
            else false) = true → tP' < 2 ^ 64 ∧ tN' < 2 ^ 64 :=
        fun _ _ _ _ _ _ _ hh => azAccumHolesV_mono m 1 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ h2 hh2 => by
            cases h2
            · cases hh2
            · exact hlt_cont _ _ _ _ _ _ hh2) hh
      refine azAccumFinalsV_spec (x := x) m 1 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp
        gn false _ C.h_foL (hfb 1 (by decide)).1 (hfb 1 (by decide)).2 (by omega) hinv.sP hinv.sN
        hlt_h
        (fun a1 aN1 t1 tN1 gp1 gn1 h1 hh1 hP1 hN1 hgp1 hgn1 hd1 =>
          azAccumHolesV_spec (x := x) m 1 arg mult (by decide) P.holes m.hOff 0 a1 aN1 t1 tN1 gp1
            gn1 h1 _ C.h_hoL (hhb 1 (by decide)).1 (hhb 1 (by decide)).2 (by omega) hP1 hN1
            (fun _ _ _ _ _ _ h2 hh2 => by
            cases h2
            · cases hh2
            · exact hlt_cont _ _ _ _ _ _ hh2)
            (fun a2 aN2 t2 tN2 gp2 gn2 h2 hh2 hP2 hN2 hgp2 hgn2 hd2 => by
              cases h2
              case false => cases hh2
              have hfS := azDartSum_finals_eq hemb W.a m.afBase arg C.hx_af hv C.h_foL C.h_foE
              have hhS := azDartSum_holes_eq hemb W.a m.ahBase arg hH_len (fun i hi j hj => C.hx_ah
                i hi (by omega) j hj) hv C.h_hoL C.h_hoE hH_own
              have hsum := (C.hsum_L_split W.a arg).trans (W.hsum_a (φ arg) (mem_vertsF_of_lt_nv
                hemb hv))
              refine hcont a2 aN2 t2 tN2 gp2 (gn2 + mult * 6283186000000) hh2 ⟨hP2, hN2, ?_⟩
              rw [hgp2, hgp1, hgn2, hgn1, hd2.1, hd1.1, hd2.2, hd1.2]
              simp only [show ¬(1 = 4) by decide, show ¬(1 = 5) by decide, show ¬(1 = 6) by decide,
                or_true, true_or, ↓reduceIte, azSC] at *
              rw [hfS, hhS]; push_cast
              have hbd : (1000000 : ℝ) * (2 * Real.pi) ≤ (6283186 : ℝ) := by linarith only [hc.2.1]
              have hcomb : (1000000 : ℝ) * (↑mult * 1000000 * ((((P.finals.map (faceOfFinal P L
                φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ arg))).map W.a).sum +
                  ↑mult * 1000000 * (((H_faces.flatten.flatMap listPairs).filter (fun d => Nat.beq
                    d.1 (φ arg))).map W.a).sum) =
                  ↑mult * 1000000 * ((1000000 : ℝ) * (2 * Real.pi)) := by rw [← mul_add, hsum]; ring
              linarith only [hinv.ineq, hcomb, mul_le_mul_of_nonneg_left hbd (mul_nonneg hmult_nn
                (by positivity : (0 : ℝ) ≤ 1000000))]) hh1) hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun

private theorem azRow_k2_3 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L} {W : AzimTauWitness L}
    {P : PeelState} {φ : ℕ → ℕ} {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) (hH_len : H_faces.length = P.holes.length)
    (hH_own : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ),
      F ∈ H_faces[j]'hj' → ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj)
    {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hklo : 2 ≤ kind) (hk : kind ≤ 3) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ; set N := m.rhBase + m.nhv
  have hc := pi_s0_bounds W.hs0_lo W.hs0_hi
  have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) := Nat.cast_nonneg _
  have h_nv : m.nv = P.nv := C.h_nv; have h_nd : m.nd = (P.finals.map List.length).sum := C.h_nd
  have h_nhv : m.nhv = (P.holes.map List.length).sum := C.h_nhv
  have h_khB : m.khBase = m.nf + m.nh := C.h_khB; have h_yB : m.yBase = m.khBase + m.nh := C.h_yB
  have h_eB : m.eBase = m.yBase + m.nv := C.h_eB; have h_afB : m.afBase = m.eBase + m.ne := C.h_afB
  have h_rfB : m.rfBase = m.afBase + m.nd := C.h_rfB; have h_ahB : m.ahBase = m.rfBase + m.nd :=
    C.h_ahB
  have h_rhB : m.rhBase = m.ahBase + m.nhv := C.h_rhB
  have hx_y : ∀ v (_ : v < P.nv), x (m.yBase + v) = W.y (φ v) := C.hx_y
  have h_foL : m.fOff.length = P.finals.length := C.h_foL
  have h_hoE : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' =
    ((P.holes.take i).map List.length).sum := C.h_hoE
  have h_hoL : m.hOff.length = P.holes.length := C.h_hoL
  have hoff_lt_f : ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' +
    (P.finals[i]'hi).length ≤ m.nd := C.hoff_lt_f
  have hoff_lt_h : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' +
    (P.holes[i]'hi).length ≤ m.nhv := C.hoff_lt_h
  have hfb := fun mode hm => (azRow_vertex_column_ranges C mode hm).1
  have hhb := fun mode hm => (azRow_vertex_column_ranges C mode hm).2
  have hkc : kind = 2 ∨ kind = 3 := by omega
  rcases hkc with rfl | rfl
  · unfold azApplyRow at hrun; rw [hm0] at hrun; simp only [show Nat.beq 2 0 = false from rfl, show
    Nat.beq 2 1 = false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte, nat_add_eq',
    nat_mul_eq'] at hrun
    by_cases ha : arg < m.nv
    · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun; have hv : arg < P.nv := by omega
      have hlt_h : ∀ aP' aN' tP' tN' gp' gn' h1, azAccumHolesV m 2 arg mult P.holes m.hOff 0 aP' aN'
        tP' tN' gp' gn' h1
          (fun aP aN tP tN gp gn h2 => if h2 then cont aP (azAddSlot aN tN (m.yBase + arg) (mult *
            2120329)).1 tP (azAddSlot aN tN (m.yBase + arg) (mult * 2120329)).2 (gp + mult *
            2042527000000) gn else false) = true → tP' < 2 ^ 64 ∧ tN' < 2 ^ 64 :=
        fun _ _ _ _ _ _ _ hh => azAccumHolesV_mono m 2 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ h2 hh2 => by
            cases h2
            · cases hh2
            · have hbound := hlt_cont _ _ _ _ _ _ hh2
              rw [azAddSlot_snd] at hbound
              omega) hh
      refine azAccumFinalsV_spec (x := x) m 2 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp
        gn false _ C.h_foL (hfb 2 (by decide)).1 (hfb 2 (by decide)).2 (by omega) hinv.sP hinv.sN
        hlt_h
        (fun a1 aN1 t1 tN1 gp1 gn1 h1 hh1 hP1 hN1 hgp1 hgn1 hd1 =>
          azAccumHolesV_spec (x := x) m 2 arg mult (by decide) P.holes m.hOff 0 a1 aN1 t1 tN1 gp1
            gn1 h1 _ C.h_hoL (hhb 2 (by decide)).1 (hhb 2 (by decide)).2 (by omega) hP1 hN1
            (fun _ _ _ _ _ _ h2 hh2 => by
              cases h2
              · cases hh2
              · have hbound := hlt_cont _ _ _ _ _ _ hh2
                rw [azAddSlot_snd] at hbound
                omega)
            (fun a2 aN2 t2 tN2 gp2 gn2 h2 hh2 hP2 hN2 hgp2 hgn2 hd2 => by
              cases h2
              case false => cases hh2
              have hstep : tN2 + mult * 2120329 < 2 ^ 64 := by
                have hbound := hlt_cont _ _ _ _ _ _ hh2
                rw [azAddSlot_snd] at hbound
                exact hbound.2
              have hybound : m.yBase + arg < N := by omega
              obtain ⟨hN3, hd3⟩ := azSlots_add (col := m.yBase + arg) (x := x) hN2 hybound hstep
              have hfS := azDartSum_finals_eq hemb W.r m.rfBase arg C.hx_rf hv C.h_foL C.h_foE
              have hhS := azDartSum_holes_eq hemb W.r m.rhBase arg hH_len (fun i hi j hj => C.hx_rh
                i hi (by omega) j hj) hv C.h_hoL C.h_hoE hH_own
              have hsum := (C.hsum_L_split W.r arg).trans (W.hsum_r (φ arg) (mem_vertsF_of_lt_nv
                hemb hv))
              have hy := W.hy_bounds (φ arg) (mem_vertsF_of_lt_nv hemb hv)
              refine hcont a2 _ t2 _ (gp2 + mult * 2042527000000) gn2 hh2 ⟨hP2, hN3, ?_⟩
              rw [hgp2, hgp1, hgn2, hgn1, hd3, hd2.1, hd1.1, hd2.2, hd1.2]
              simp only [show ¬(2 = 1 ∨ 2 = 3) by decide, show ¬(2 = 4) by decide, show ¬(2 = 5) by
                decide, show ¬(2 = 6) by decide, show ¬(2 = 0 ∨ 2 = 1) by decide, ↓reduceIte, azSC]
                at *
              rw [hfS, hhS, hx_y arg hv]; push_cast
              have hs0y : (2.120329 : ℝ) * (W.y (φ arg) - 2) ≤ (50 / 13 : ℝ) * W.s0 * (W.y (φ arg) -
                2) :=
                mul_le_mul_of_nonneg_right hc.2.2.2.2.2.1 (by linarith only [hy.1])
              have hbd : (2042527 : ℝ) ≤ (1000000 : ℝ) * (2 * Real.pi + (50 / 13 : ℝ) * W.s0 * (W.y
                (φ arg) - 2)) - (2120329 : ℝ) * W.y (φ arg) := by
                linarith only [hc.1, hs0y]
              have hcomb : (1000000 : ℝ) * (↑mult * 1000000 * ((((P.finals.map (faceOfFinal P L
                φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ arg))).map W.r).sum +
                  ↑mult * 1000000 * (((H_faces.flatten.flatMap listPairs).filter (fun d => Nat.beq
                    d.1 (φ arg))).map W.r).sum) =
                  ↑mult * 1000000 * ((1000000 : ℝ) * (2 * Real.pi + (50 / 13 : ℝ) * W.s0 * (W.y (φ
                    arg) - 2))) := by rw [← mul_add, hsum]; ring
              linarith only [hinv.ineq, hcomb, mul_le_mul_of_nonneg_left hbd (mul_nonneg hmult_nn
                (by positivity : (0 : ℝ) ≤ 1000000))]) hh1) hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun
  · unfold azApplyRow at hrun; rw [hm0] at hrun; simp only [show Nat.beq 3 0 = false from rfl, show
    Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl, Nat.beq_refl,
    Bool.false_eq_true, ↓reduceIte, nat_add_eq', nat_mul_eq'] at hrun
    by_cases ha : arg < m.nv
    · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun; have hv : arg < P.nv := by omega
      have hlt_h : ∀ aP' aN' tP' tN' gp' gn' h1, azAccumHolesV m 3 arg mult P.holes m.hOff 0 aP' aN'
        tP' tN' gp' gn' h1
          (fun aP aN tP tN gp gn h2 => if h2 then cont (azAddSlot aP tP (m.yBase + arg) (mult *
            2120330)).1 aN (azAddSlot aP tP (m.yBase + arg) (mult * 2120330)).2 tN gp (gn + mult *
            2042526000000) else false) = true → tP' < 2 ^ 64 ∧ tN' < 2 ^ 64 :=
        fun _ _ _ _ _ _ _ hh => azAccumHolesV_mono m 3 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ h2 hh2 => by
            cases h2
            · cases hh2
            · have hbound := hlt_cont _ _ _ _ _ _ hh2
              rw [azAddSlot_snd] at hbound
              omega) hh
      refine azAccumFinalsV_spec (x := x) m 3 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp
        gn false _ C.h_foL (hfb 3 (by decide)).1 (hfb 3 (by decide)).2 (by omega) hinv.sP hinv.sN
        hlt_h
        (fun a1 aN1 t1 tN1 gp1 gn1 h1 hh1 hP1 hN1 hgp1 hgn1 hd1 =>
          azAccumHolesV_spec (x := x) m 3 arg mult (by decide) P.holes m.hOff 0 a1 aN1 t1 tN1 gp1
            gn1 h1 _ C.h_hoL (hhb 3 (by decide)).1 (hhb 3 (by decide)).2 (by omega) hP1 hN1
            (fun _ _ _ _ _ _ h2 hh2 => by
              cases h2
              · cases hh2
              · have hbound := hlt_cont _ _ _ _ _ _ hh2
                rw [azAddSlot_snd] at hbound
                omega)
            (fun a2 aN2 t2 tN2 gp2 gn2 h2 hh2 hP2 hN2 hgp2 hgn2 hd2 => by
              cases h2
              case false => cases hh2
              have hstep : t2 + mult * 2120330 < 2 ^ 64 := by
                have hbound := hlt_cont _ _ _ _ _ _ hh2
                rw [azAddSlot_snd] at hbound
                exact hbound.1
              have hybound : m.yBase + arg < N := by omega
              obtain ⟨hP3, hd3⟩ := azSlots_add (col := m.yBase + arg) (x := x) hP2 hybound hstep
              have hfS := azDartSum_finals_eq hemb W.r m.rfBase arg C.hx_rf hv C.h_foL C.h_foE
              have hhS := azDartSum_holes_eq hemb W.r m.rhBase arg hH_len (fun i hi j hj => C.hx_rh
                i hi (by omega) j hj) hv C.h_hoL C.h_hoE hH_own
              have hsum := (C.hsum_L_split W.r arg).trans (W.hsum_r (φ arg) (mem_vertsF_of_lt_nv
                hemb hv))
              have hy := W.hy_bounds (φ arg) (mem_vertsF_of_lt_nv hemb hv)
              refine hcont _ aN2 _ tN2 gp2 (gn2 + mult * 2042526000000) hh2 ⟨hP3, hN2, ?_⟩
              rw [hgp2, hgp1, hgn2, hgn1, hd3, hd2.1, hd1.1, hd2.2, hd1.2]
              simp only [or_true, show ¬(3 = 4) by decide, show ¬(3 = 5) by decide, show ¬(3 = 6) by
                decide, show ¬(3 = 0 ∨ 3 = 1) by decide, ↓reduceIte, azSC] at *
              rw [hfS, hhS, hx_y arg hv]; push_cast
              have hs0y : (50 / 13 : ℝ) * W.s0 * (W.y (φ arg) - 2) ≤ (2.120330 : ℝ) * (W.y (φ arg) -
                2) :=
                mul_le_mul_of_nonneg_right hc.2.2.2.2.2.2.1 (by linarith only [hy.1])
              have hbd : (1000000 : ℝ) * (2 * Real.pi + (50 / 13 : ℝ) * W.s0 * (W.y (φ arg) - 2)) -
                (2120330 : ℝ) * W.y (φ arg) ≤ (2042526 : ℝ) := by
                linarith only [hc.2.1, hs0y]
              have hcomb : (1000000 : ℝ) * (↑mult * 1000000 * ((((P.finals.map (faceOfFinal P L
                φ)).flatMap listPairs).filter (fun d => Nat.beq d.1 (φ arg))).map W.r).sum +
                  ↑mult * 1000000 * (((H_faces.flatten.flatMap listPairs).filter (fun d => Nat.beq
                    d.1 (φ arg))).map W.r).sum) =
                  ↑mult * 1000000 * ((1000000 : ℝ) * (2 * Real.pi + (50 / 13 : ℝ) * W.s0 * (W.y (φ
                    arg) - 2))) := by rw [← mul_add, hsum]; ring
              linarith only [hinv.ineq, hcomb, mul_le_mul_of_nonneg_left hbd (mul_nonneg hmult_nn
                (by positivity : (0 : ℝ) ≤ 1000000))]) hh1) hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun

private theorem azRow_k0_3 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L} {W : AzimTauWitness L}
    {P : PeelState} {φ : ℕ → ℕ} {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) (hH_len : H_faces.length = P.holes.length)
    (hH_own : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ),
      F ∈ H_faces[j]'hj' → ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj)
    {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hk : kind ≤ 3) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  by_cases hk' : kind ≤ 1
  · exact azRow_k0_1 hemb hH_len hH_own C hk' hm0 hinv hlt_cont hcont hrun
  · exact azRow_k2_3 hemb hH_len hH_own C (by omega) hk hm0 hinv hlt_cont hcont hrun

private theorem azRow_k4 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L)
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {W : AzimTauWitness L}
    {P : PeelState} {φ : ℕ → ℕ} {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) (hH_len : H_faces.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten) (hH_own : ∀ (j : ℕ)
    (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ v <
    P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata) {arg mult aP aN tP tN gp gn : ℕ}
    {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧
    tN' < 2 ^ 64) (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → AzInv
    (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' → False)
    (hrun : azApplyRow P C.m 4 arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ
  have h_nv : m.nv = P.nv := C.h_nv; have h_nf : m.nf = P.finals.length := C.h_nf
  have h_nh : m.nh = P.holes.length := C.h_nh; have h_khB : m.khBase = m.nf + m.nh := C.h_khB
  have h_yB : m.yBase = m.khBase + m.nh := C.h_yB; have h_eB : m.eBase = m.yBase + m.nv := C.h_eB
  have h_afB : m.afBase = m.eBase + m.ne := C.h_afB; have h_rfB : m.rfBase = m.afBase + m.nd :=
    C.h_rfB
  have h_ahB : m.ahBase = m.rfBase + m.nd := C.h_ahB; have h_rhB : m.rhBase = m.ahBase + m.nhv :=
    C.h_rhB
  have hx_τf : ∀ i (hi : i < P.finals.length), x i = W.τ (faceOfFinal P L φ (P.finals[i]'hi)) :=
    C.hx_τf
  have hx_τh : ∀ i (hi : i < P.holes.length) (hiH : i < H_faces.length), x (m.nf + i) =
    ((H_faces[i]'hiH).map W.τ).sum := C.hx_τh
  unfold azApplyRow at hrun; rw [hm0] at hrun
  simp only [show Nat.beq 4 0 = false from rfl, show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2
    = false from rfl,
    show Nat.beq 4 3 = false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte, nat_add_eq',
      nat_mul_eq'] at hrun
  by_cases ha : arg < m.nv
  · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun
    split_ifs at hrun with hlt_w
    have hv : arg < P.nv := by omega
    have hlt_h : ∀ aP' aN' tP' tN' gp' gn' h1,
        azAccumHolesV m 4 arg mult P.holes m.hOff 0 aP' aN' tP' tN' gp' gn' h1
          (fun aP aN tP tN gp gn _ => cont aP aN tP tN (gp + mult * (minVertexWeightS7 m.effMaxF
            (vCountFinals P arg) (vCountHoles P arg) * 100000000)) gn) = true →
        tP' < 2 ^ 64 ∧ tN' < 2 ^ 64 := fun _ _ _ _ _ _ _ hh =>
      azAccumHolesV_mono m 4 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ =>
        hlt_cont _ _ _ _ _ _) hh
    refine azAccumFinalsV_spec (x := x) m 4 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp gn
      false _ C.h_foL (by omega) (by omega) (fun _ => by omega) hinv.sP hinv.sN hlt_h
      (fun a1 aN1 t1 tN1 gp1 gn1 h1 hh1 hP1 hN1 hgp1 hgn1 hd1 =>
        azAccumHolesV_spec (x := x) m 4 arg mult (by decide) P.holes m.hOff 0 a1 aN1 t1 tN1 gp1 gn1
          h1 _
          C.h_hoL (by omega) (by omega) (fun _ => by omega) hP1 hN1 (fun _ _ _ _ _ _ _ => hlt_cont _
            _ _ _ _ _)
          (fun a2 aN2 t2 tN2 gp2 gn2 _ hh2 hP2 hN2 hgp2 hgn2 hd2 => by
            simp only [show ¬(4 = 1 ∨ 4 = 3) by decide, ↓reduceIte] at hd1 hd2
            have hfin_eq : (((P.finals.zip m.fOff).zipIdx 0).map fun ((f, _), idx) =>
                if natContains arg f = true then x idx else 0).sum =
                (((P.finals.filter fun f => decide (arg ∈ f)).map (faceOfFinal P L φ)).map W.τ).sum
                  := by
              have haux : ∀ (fs : List (List ℕ)) (offs : List ℕ) (k : ℕ),
                  offs.length = fs.length → k + fs.length = P.finals.length →
                  (∀ i (hi : i < fs.length) (hki : k + i < P.finals.length), fs[i]'hi = P.finals[k +
                    i]'hki) →
                  (((fs.zip offs).zipIdx k).map fun ((f, _), idx) => if natContains arg f = true
                    then x idx else 0).sum =
                  (((fs.filter fun f => decide (arg ∈ f)).map (faceOfFinal P L φ)).map W.τ).sum :=
                    by
                intro fs
                induction fs with
                | nil => intro offs _ hl; cases offs <;> simp at hl ⊢
                | cons f fs ih =>
                  intro offs k hl hk hfe
                  cases offs with
                  | nil => simp at hl
                  | cons off offs =>
                    have hkl : k < P.finals.length := by simp only [List.length_cons] at hk; omega
                    have hfk : f = P.finals[k]'hkl := by have := hfe 0 (by simp) (by omega); simpa
                      only [List.getElem_cons_zero, Nat.add_zero] using this
                    simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
                      List.filter_cons]
                    rw [ih offs (k + 1) (by simpa using hl)
                      (by simp only [List.length_cons] at hk; omega) (fun i hi hki => by
                        have := hfe (i + 1) (by simp; omega) (by omega)
                        simpa [show k + (i + 1) = k + 1 + i by omega] using this)]
                    by_cases hm : arg ∈ f
                    · simp only [(natContains_iff' arg f).mpr hm, hm, decide_true, ↓reduceIte,
                      List.map_cons, List.sum_cons]
                      rw [hx_τf k hkl, hfk]
                    · have hfalse : natContains arg f = false :=
                        Bool.eq_false_iff.mpr (fun hh => hm ((natContains_iff' _ _).mp hh))
                      simp [hfalse, hm]
              exact haux P.finals m.fOff 0 C.h_foL (by simp) (fun _ _ _ => by simp)
            have hhol_ge : (((unplacedFaces P φ L).filter fun F => F.contains (φ arg)).map W.τ).sum
              ≤ (((P.holes.zip m.hOff).zipIdx 0).map fun ((h, _), idx) =>
                  if natContains arg h = true then x (m.nf + idx) else 0).sum := by
              have hfl_ge : ∀ (hs : List (List ℕ)) (offs : List ℕ) (HF : List (List (List ℕ)))
                (k : ℕ), offs.length = hs.length → HF.length = hs.length → k + hs.length =
                P.holes.length → (∀ i (hi : i < hs.length) (hki : k + i < P.holes.length),
                hs[i]'hi = P.holes[k + i]'hki) → (∀ i (hi : i < HF.length)
                (hki : k + i < H_faces.length), HF[i]'hi = H_faces[k + i]'hki) →
                (((HF.flatten).filter fun F => F.contains (φ arg)).map W.τ).sum ≤
                (((hs.zip offs).zipIdx k).map fun ((h, _), idx) =>
                    if natContains arg h = true then x (m.nf + idx) else 0).sum := by
                intro hs
                induction hs with
                | nil =>
                  intro offs HF _ hl hfl
                  cases offs <;> cases HF <;> simp at hl hfl ⊢
                | cons h hs ih =>
                  intro offs HF k hl hfl hk hhe hFe
                  cases offs with
                  | nil => simp at hl
                  | cons off offs =>
                    cases HF with
                    | nil => simp at hfl
                    | cons Fs Fss =>
                      have hkl : k < P.holes.length := by simp only [List.length_cons] at hk; omega
                      have hhk : h = P.holes[k]'hkl := by
                        have := hhe 0 (by simp) (by omega)
                        simpa only [List.getElem_cons_zero, Nat.add_zero] using this
                      have hFk : Fs = H_faces[k]'(by omega) := by
                        have := hFe 0 (by simp) (by omega)
                        simpa only [List.getElem_cons_zero, Nat.add_zero] using this
                      simp only [List.flatten_cons, List.filter_append, List.map_append,
                        List.sum_append, List.zip_cons_cons, List.zipIdx_cons, List.map_cons,
                        List.sum_cons]
                      have hih := ih offs Fss (k + 1) (by simpa using hl) (by simpa using hfl) (by
                        simp only [List.length_cons] at hk; omega)
                        (fun i hi hki => by have := hhe (i + 1) (by simp; omega) (by omega); simpa
                          [show k + (i + 1) = k + 1 + i by omega] using this)
                        (fun i hi hki => by have := hFe (i + 1) (by simp; omega) (by omega); simpa
                          [show k + (i + 1) = k + 1 + i by omega] using this)
                      by_cases hm : arg ∈ h
                      · simp only [(natContains_iff' arg h).mpr hm, ↓reduceIte, hx_τh k hkl (by
                        omega), ← hFk]
                        have hsub : ((Fs.filter fun F => F.contains (φ arg)).map W.τ).sum ≤ (Fs.map
                          W.τ).sum := by
                          have hp := ((list_perm_filter_partition (fun F => F.contains (φ arg))
                            Fs).map W.τ).sum_eq
                          rw [List.map_append, List.sum_append] at hp
                          have hnn : 0 ≤ ((Fs.filter fun F => !F.contains (φ arg)).map W.τ).sum :=
                            List.sum_nonneg fun r hr => by
                              obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hr
                              exact W.hτ_nn F (C.hperm_u F (List.mem_flatten.mpr
                                ⟨Fs, hFk ▸ List.getElem_mem _, (List.mem_filter.mp hF).1⟩))
                          linarith only [hp, hnn]
                        exact add_le_add hsub hih
                      · have hb : natContains arg h = false :=
                          Bool.eq_false_iff.mpr (fun hh => hm ((natContains_iff' _ _).mp hh))
                        have hnil : Fs.filter (fun F => F.contains (φ arg)) = [] :=
                          List.filter_eq_nil_iff.mpr fun F hF => by
                            cases hcb : F.contains (φ arg)
                            · simp
                            · exact absurd (hhk ▸ hH_own k hkl (by omega) F (hFk ▸ hF) arg hv
                                (by simpa using hcb)) hm
                        simp only [hb, hnil, List.map_nil, List.sum_nil, Bool.false_eq_true,
                          ↓reduceIte, zero_add]; exact hih
              rw [((hH_perm.filter _).map W.τ).sum_eq]
              exact hfl_ge P.holes m.hOff H_faces 0 C.h_hoL hH_len (by simp) (fun _ _ _ => by simp)
                (fun _ _ _ => by simp)
            have hwv := minVertexWeightS7_le_facesAt hUniq hGN hRest ht hmaxF hemb W.hw_adm W.hw_lt
              hv
            have hτ_ge : ((facesAtF L (φ arg)).map W.w).sum ≤
                10000 * ((((P.finals.filter fun f => decide (arg ∈ f)).map (faceOfFinal P L φ)).map
                  W.τ).sum +
                  (((unplacedFaces P φ L).filter fun F => F.contains (φ arg)).map W.τ).sum) := by
              have hsp := ((facesAtF_perm_split hUniq hemb hv).map W.w).sum_eq
              have hsum_w : ∀ (l : List (List ℕ)), (∀ F ∈ l, F ∈ L) → ((l.map W.w).sum : ℝ) ≤ (10000
                : ℝ) * (l.map W.τ).sum := by
                intro l; induction l with | nil => intros; simp | cons F Fs ih =>
                  intro hl; simp only [List.map_cons, List.sum_cons, Nat.cast_add]
                  linarith only [W.hw_le F (hl F List.mem_cons_self), ih (fun G hG => hl G
                    (List.mem_cons_of_mem _ hG))]
              have h1 := hsum_w ((P.finals.filter fun f => decide (arg ∈ f)).map (faceOfFinal P L
                φ))
                (fun F hF => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF; exact (faceOfFinal_spec
                  hemb (List.mem_filter.mp hf).1).1)
              have h2 := hsum_w ((unplacedFaces P φ L).filter fun F => F.contains (φ arg))
                (fun F hF => (mem_unplacedFaces_iff.mp (List.mem_filter.mp hF).1).1)
              rw [hsp, List.map_append, List.sum_append, Nat.cast_add]; linarith only [h1, h2]
            refine hcont a2 aN2 t2 tN2 (gp2 + mult * (minVertexWeightS7 m.effMaxF (vCountFinals P
              arg) (vCountHoles P arg) * 100000000)) gn2 hh2 ⟨hP2, hN2, ?_⟩
            rw [hgp2, hgp1, hgn2, hgn1, hd2.1, hd1.1, hd2.2, hd1.2]
            simp only [azSC] at *
            rw [hfin_eq, C.h_eff]; push_cast
            have hwv_r : (minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum P.finals))
              (vCountFinals P arg) (vCountHoles P arg) : ℝ) ≤ ((facesAtF L (φ arg)).map W.w).sum :=
              by exact_mod_cast hwv
            have h1 : (minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum P.finals))
              (vCountFinals P arg) (vCountHoles P arg) : ℝ) * 100000000 ≤
                1000000 * (1000000 * ((((P.finals.filter fun f => decide (arg ∈ f)).map (faceOfFinal
                  P L φ)).map W.τ).sum +
                  (((P.holes.zip m.hOff).zipIdx 0).map fun ((h, _), idx) => if natContains arg h =
                    true then x (m.nf + idx) else 0).sum)) := by linarith only [hwv_r, hτ_ge,
                    hhol_ge]
            have hstep := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg mult)
            linarith only [hinv.ineq, hstep]) hh1) hrun
  · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun

private theorem azRow_k5_6 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ} {H_faces : List (List (List ℕ))} {H_int :
      List (List ℕ)}
    (hemb : Embeds P L hL φ) {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hk : kind = 5 ∨ kind = 6) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ
  have h_nv : m.nv = P.nv := C.h_nv; have h_nf : m.nf = P.finals.length := C.h_nf
  have h_nh : m.nh = P.holes.length := C.h_nh; have h_khB : m.khBase = m.nf + m.nh := C.h_khB
  have h_yB : m.yBase = m.khBase + m.nh := C.h_yB; have h_eB : m.eBase = m.yBase + m.nv := C.h_eB
  have h_afB : m.afBase = m.eBase + m.ne := C.h_afB; have h_rfB : m.rfBase = m.afBase + m.nd :=
    C.h_rfB
  have h_ahB : m.ahBase = m.rfBase + m.nd := C.h_ahB; have h_rhB : m.rhBase = m.ahBase + m.nhv :=
    C.h_rhB
  have hx_τf : ∀ i (hi : i < P.finals.length), x i = W.τ (faceOfFinal P L φ (P.finals[i]'hi)) :=
    C.hx_τf
  have hx_τh : ∀ i (hi : i < P.holes.length) (hiH : i < H_faces.length), x (m.nf + i) =
    ((H_faces[i]'hiH).map W.τ).sum := C.hx_τh
  have hclosed_k : ∀ (kPred : ℕ → Bool) (v : ℕ), v < P.nv → vCountHoles P v = 0 →
      ((((facesAtF L (φ v)).filter fun F => kPred F.length).map W.w).sum : ℝ) ≤
      (10000 : ℝ) * (((P.finals.zip m.fOff).zipIdx 0).map fun ((f, _), idx) =>
        if kPred f.length = true ∧ natContains v f = true then x idx else 0).sum := by
    intro kPred v hv h0
    have hsplit := facesAtF_perm_split hUniq hemb hv
    rw [(vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv).2 h0,
      List.append_nil] at hsplit
    rw [((hsplit.filter _).map W.w).sum_eq, List.filter_map, List.map_map]
    have haux : ∀ (fs : List (List ℕ)) (offs : List ℕ) (k : ℕ),
        offs.length = fs.length → k + fs.length = P.finals.length →
        (∀ i (hi : i < fs.length) (hki : k + i < P.finals.length), fs[i]'hi = P.finals[k + i]'hki) →
        ((((fs.filter fun f => decide (v ∈ f)).filter (fun f => kPred (faceOfFinal P L φ
          f).length)).map (W.w ∘ faceOfFinal P L φ)).sum : ℝ) ≤
        (10000 : ℝ) * (((fs.zip offs).zipIdx k).map fun ((f, _), idx) =>
          if kPred f.length = true ∧ natContains v f = true then x idx else 0).sum := by
      intro fs
      induction fs with
      | nil =>
        intro offs _ hl
        cases offs <;> simp at hl ⊢
      | cons f fs ih =>
        intro offs k hl hk hfe
        cases offs with
        | nil => simp at hl
        | cons off offs =>
          have hkl : k < P.finals.length := by simp only [List.length_cons] at hk; omega
          have hfk : f = P.finals[k]'hkl := by have := hfe 0 (by simp) (by omega); simpa only
            [List.getElem_cons_zero, Nat.add_zero] using this
          have hfm : f ∈ P.finals := hfk ▸ List.getElem_mem hkl
          have hlen_f := length_faceOfFinal hemb hfm
          simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
            List.filter_cons]
          have hih := ih offs (k + 1) (by simpa using hl) (by
            simp only [List.length_cons] at hk
            omega)
            (fun i hi hki => by have := hfe (i + 1) (by simp; omega) (by omega); simpa [show k + (i
              + 1) = k + 1 + i by omega] using this)
          by_cases hv_f : v ∈ f
          · by_cases hp : kPred f.length = true
            · simp only [hv_f, decide_true, ↓reduceIte, List.filter_cons, hlen_f, hp,
              (natContains_iff' v f).mpr hv_f, List.map_cons, List.sum_cons, Nat.cast_add,
              Function.comp_apply, and_self]
              have h1 := W.hw_le _ (faceOfFinal_spec hemb hfm).1
              rw [show x k = W.τ (faceOfFinal P L φ f) by
                exact (C.hx_τf k hkl).trans (by rw [hfk])]
              linarith only [h1, hih]
            · simp only [hv_f, decide_true, ↓reduceIte, List.filter_cons, hlen_f,
              Bool.eq_false_iff.mpr hp, Bool.false_eq_true, false_and, zero_add]; exact hih
          · have hfalse : natContains v f = false :=
              Bool.eq_false_iff.mpr (fun hh => hv_f ((natContains_iff' _ _).mp hh))
            simp only [hv_f, decide_false, Bool.false_eq_true, ↓reduceIte, hfalse, and_false,
              zero_add]
            exact hih
    exact haux P.finals m.fOff 0 C.h_foL (by simp) (fun _ _ _ => by simp)
  rcases hk with rfl | rfl
  · unfold azApplyRow at hrun; rw [hm0] at hrun
    simp only [show Nat.beq 5 0 = false from rfl, show Nat.beq 5 1 = false from rfl, show Nat.beq 5
      2 = false from rfl,
      show Nat.beq 5 3 = false from rfl, show Nat.beq 5 4 = false from rfl, Nat.beq_refl,
        Bool.false_eq_true, ↓reduceIte, nat_add_eq', nat_mul_eq'] at hrun
    by_cases ha : arg < m.nv
    · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun; simp only [Bool.and_eq_true, Nat.beq_eq,
      Nat.blt_eq] at hrun
      split_ifs at hrun with hcond; obtain ⟨⟨hh0, _⟩, hte_pos⟩ := hcond
      have hv : arg < P.nv := by omega
      have hvL := mem_vertsF_of_lt_nv hemb hv
      have hvt := C.hclosed_type arg hv hh0
      set vc := vCountFinals P arg; set te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
      have hte_le : te ≤ (((facesAtF L (φ arg)).filter fun F => Nat.beq F.length 3).map W.w).sum :=
        by
        unfold te azTriExcessS7 at hte_pos ⊢; simp only [Bool.and_eq_true, Nat.beq_eq] at hte_pos ⊢
        split_ifs at hte_pos ⊢ with h1 h2 h3
        · exact W.hw_adm.2.2.1 (φ arg) hvL (by rw [hvt]; exact Prod.ext h1.1.1 (Prod.ext h1.1.2
          h1.2))
        · exact W.hw_adm.2.2.2.1.1 (φ arg) hvL (by rw [hvt]; exact Prod.ext h2.1.1 (Prod.ext h2.1.2
          h2.2))
        · exact W.hw_adm.2.2.2.1.2 (φ arg) hvL (by rw [hvt]; exact Prod.ext h3.1.1 (Prod.ext h3.1.2
          h3.2))
        · omega
      refine azAccumFinalsV_spec (x := x) m 5 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp
        gn false _
        C.h_foL (by omega) (by omega) (fun _ => by omega) hinv.sP hinv.sN
        (fun _ _ _ _ _ _ hit hh => by
          cases hit
          · cases hh
          · exact hlt_cont _ _ _ _ _ _ hh)
        (fun a1 aN1 t1 tN1 gp1 gn1 hit hh1 hP1 hN1 hgp1 hgn1 hd1 => by
          cases hit
          case false => cases hh1
          simp only [show ¬(5 = 1 ∨ 5 = 3) by decide, show ¬(5 = 4) by decide,
            ↓reduceIte] at hd1
          have hck := hclosed_k (fun n => Nat.beq n 3) arg hv hh0
          refine hcont a1 aN1 t1 tN1 (gp1 + mult * (te * 100000000)) gn1 hh1 ⟨hP1, hN1, ?_⟩
          rw [hgp1, hgn1, hd1.1, hd1.2]; push_cast; simp only [azSC] at *
          have hte_r : (te : ℝ) ≤ ((((facesAtF L (φ arg)).filter fun F => Nat.beq F.length 3).map
            W.w).sum : ℝ) := by exact_mod_cast hte_le
          have hsum_eq : (((P.finals.zip m.fOff).zipIdx 0).map fun x_1 => if x_1.1.1.length = 3 ∧
            natContains arg x_1.1.1 = true then x x_1.2 else 0).sum =
              (((P.finals.zip m.fOff).zipIdx 0).map fun ((f, _), idx) => if Nat.beq f.length 3 =
                true ∧ natContains arg f = true then x idx else 0).sum := by
            congr 1; refine List.map_congr_left fun ((f, _), _) _ => by simp [Nat.beq_eq]
          rw [← hsum_eq] at hck
          have hstep := mul_le_mul_of_nonneg_left (show (te : ℝ) * 100000000 ≤ 1000000000000 *
            (((P.finals.zip m.fOff).zipIdx 0).map fun x_1 => if x_1.1.1.length = 3 ∧ natContains arg
            x_1.1.1 = true then x x_1.2 else 0).sum by linarith only [hte_r, hck]) (Nat.cast_nonneg
            mult)
          simp only [Nat.cast_ofNat]; linarith only [hinv.ineq, hstep]) hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun
  · unfold azApplyRow at hrun; rw [hm0] at hrun
    simp only [show Nat.beq 6 0 = false from rfl, show Nat.beq 6 1 = false from rfl, show Nat.beq 6
      2 = false from rfl,
      show Nat.beq 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false
        from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte, nat_add_eq', nat_mul_eq'] at hrun
    by_cases ha : arg < m.nv
    · rw [ite_eq_left (Nat.blt_eq.mpr ha)] at hrun; simp only [Bool.and_eq_true, Nat.beq_eq,
      Nat.blt_eq] at hrun
      split_ifs at hrun with hcond; obtain ⟨⟨hh0, _⟩, hte_pos⟩ := hcond
      have hv : arg < P.nv := by omega
      have hvL := mem_vertsF_of_lt_nv hemb hv
      have hvt := C.hclosed_type arg hv hh0
      set vc := vCountFinals P arg; set te := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
      have hte_le : te ≤ (((facesAtF L (φ arg)).filter fun F => Nat.ble F.length 4).map W.w).sum :=
        by
        unfold te azTQExcessS7 at hte_pos ⊢; simp only [Bool.and_eq_true, Nat.beq_eq] at hte_pos ⊢
        split_ifs at hte_pos ⊢ with h1 h2 h3
        · exact W.hw_adm.2.2.2.2.1.1 (φ arg) hvL (by rw [hvt]; exact Prod.ext h1.1.1 (Prod.ext
          h1.1.2 h1.2))
        · exact W.hw_adm.2.2.2.2.1.2.1 (φ arg) hvL (by rw [hvt]; exact Prod.ext h2.1.1 (Prod.ext
          h2.1.2 h2.2))
        · exact W.hw_adm.2.2.2.2.1.2.2 (φ arg) hvL (by rw [hvt]; exact Prod.ext h3.1.1 (Prod.ext
          h3.1.2 h3.2))
        · omega
      refine azAccumFinalsV_spec (x := x) m 6 arg mult (by decide) P.finals m.fOff 0 aP aN tP tN gp
        gn false _
        C.h_foL (by omega) (by omega) (fun _ => by omega) hinv.sP hinv.sN
        (fun _ _ _ _ _ _ hit hh => by
          cases hit
          · cases hh
          · exact hlt_cont _ _ _ _ _ _ hh)
        (fun a1 aN1 t1 tN1 gp1 gn1 hit hh1 hP1 hN1 hgp1 hgn1 hd1 => by
          cases hit
          case false => cases hh1
          simp only [show ¬(6 = 1 ∨ 6 = 3) by decide, show ¬(6 = 4) by decide,
            show ¬(6 = 5) by decide, ↓reduceIte] at hd1
          have hck := hclosed_k (fun n => Nat.ble n 4) arg hv hh0
          refine hcont a1 aN1 t1 tN1 (gp1 + mult * (te * 100000000)) gn1 hh1 ⟨hP1, hN1, ?_⟩
          rw [hgp1, hgn1, hd1.1, hd1.2]; push_cast; simp only [azSC] at *
          have hte_r : (te : ℝ) ≤ ((((facesAtF L (φ arg)).filter fun F => Nat.ble F.length 4).map
            W.w).sum : ℝ) := by exact_mod_cast hte_le
          have hsum_eq : (((P.finals.zip m.fOff).zipIdx 0).map fun x_1 => if x_1.1.1.length ≤ 4 ∧
            natContains arg x_1.1.1 = true then x x_1.2 else 0).sum =
              (((P.finals.zip m.fOff).zipIdx 0).map fun ((f, _), idx) => if Nat.ble f.length 4 =
                true ∧ natContains arg f = true then x idx else 0).sum := by
            congr 1; refine List.map_congr_left fun ((f, _), _) _ => by simp [Nat.ble_eq]
          rw [← hsum_eq] at hck
          have hstep := mul_le_mul_of_nonneg_left (show (te : ℝ) * 100000000 ≤ 1000000000000 *
            (((P.finals.zip m.fOff).zipIdx 0).map fun x_1 => if x_1.1.1.length ≤ 4 ∧ natContains arg
            x_1.1.1 = true then x x_1.2 else 0).sum by linarith only [hte_r, hck]) (Nat.cast_nonneg
            mult)
          simp only [Nat.cast_ofNat]; linarith only [hinv.ineq, hstep]) hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, ha])] at hrun; cases hrun

private theorem azRow_k7_8 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (ht : tameTightS7Fgraph L) {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hk : kind = 7 ∨ kind = 8) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ; set N := m.rhBase + m.nhv
  have hc := pi_s0_bounds W.hs0_lo W.hs0_hi
  have h_nf : m.nf = P.finals.length := C.h_nf; have h_khB : m.khBase = m.nf + m.nh := C.h_khB
  have h_yB : m.yBase = m.khBase + m.nh := C.h_yB; have h_eB : m.eBase = m.yBase + m.nv := C.h_eB
  have h_afB : m.afBase = m.eBase + m.ne := C.h_afB; have h_rfB : m.rfBase = m.afBase + m.nd :=
    C.h_rfB
  have h_ahB : m.ahBase = m.rfBase + m.nd := C.h_ahB; have h_rhB : m.rhBase = m.ahBase + m.nhv :=
    C.h_rhB
  have h_foL : m.fOff.length = P.finals.length := C.h_foL
  have hoff_lt_f : ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' +
    (P.finals[i]'hi).length ≤ m.nd := C.hoff_lt_f
  have hx_τf : ∀ i (hi : i < P.finals.length), x i = W.τ (faceOfFinal P L φ (P.finals[i]'hi)) :=
    C.hx_τf
  have hsum_rf : ∀ (f : List ℕ) (hfi : arg < P.finals.length), P.finals[arg]'hfi = f →
      ∑ j ∈ Finset.range f.length, x (m.rfBase + m.fOff[arg]'(by omega) + j) = ((listPairs
        (faceOfFinal P L φ f)).map W.r).sum := by
    intro f hfi hfeq
    obtain ⟨_, rn, hrn⟩ := faceOfFinal_spec hemb (hfeq ▸ List.getElem_mem hfi)
    rw [hrn, sum_map_listPairs_rotate, sum_map_listPairs_range, show f.length = (f.map φ).length
      from (List.length_map _).symm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjf : j < f.length := by rw [← List.length_map (f := φ)]; exact Finset.mem_range.mp hj
    rw [dite_eq_left (by simpa [List.length_map] using hjf), List.getElem_map, List.getElem_map,
      C.h_foE arg hfi (by change arg < m.fOff.length; omega), show x _ = _ from C.hx_rf arg hfi j
      (by rwa [hfeq])]; simp [hfeq]
  rcases hk with rfl | rfl
  · unfold azApplyRow at hrun; rw [hm0] at hrun
    simp only [show Nat.beq 7 0 = false from rfl, show Nat.beq 7 1 = false from rfl, show Nat.beq 7
      2 = false from rfl,
      show Nat.beq 7 3 = false from rfl, show Nat.beq 7 4 = false from rfl, show Nat.beq 7 5 = false
        from rfl,
      show Nat.beq 7 6 = false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte, nat_add_eq',
        nat_mul_eq', nat_sub_eq'] at hrun
    cases hg : azGetOpt P.finals arg with
    | none => rw [hg] at hrun; cases hrun
    | some f =>
      rw [hg] at hrun; dsimp only at hrun
      obtain ⟨hfi, hfeq⟩ := azGetOpt_eq_some hg
      rw [show listLenAux f 0 = f.length by simpa using listLenAux_nat_eq f 0, azGetNat_eq_getElem
        (by omega : arg < m.fOff.length)] at hrun
      have hlt_P : tP + mult * azSC < 2 ^ 64 := by
        have := azAddRangeP_mono_other (tOther := (azAddSlot aP tP arg (mult * azSC)).2) (fun _ _ hh
          => (hlt_cont _ _ _ _ _ _ hh).1) hrun
        rwa [azAddSlot_snd] at this
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := arg) (x := x) hinv.sP (by omega) hlt_P
      have hbound : m.rfBase + m.fOff[arg]'(by omega) + f.length ≤ N := by
        have := hoff_lt_f arg hfi (by omega)
        rw [hfeq] at this
        omega
      refine azAddRangeP_spec (x := x) f.length _ _ _ hbound hinv.sN (fun _ _ hh => (hlt_cont _ _ _
        _ _ _ hh).2)
        (fun aN1 tN1 hh hN1 hdN1 => by
          obtain ⟨hFL, _⟩ := faceOfFinal_spec hemb (hfeq ▸ List.getElem_mem hfi)
          have hge2 : 2 ≤ f.length := by have := (ht.1 _ hFL).1; rw [length_faceOfFinal hemb (hfeq ▸
            List.getElem_mem hfi)] at this; omega
          have hτeq := W.hτ_eq _ hFL
          rw [length_faceOfFinal hemb (hfeq ▸ List.getElem_mem hfi)] at hτeq
          refine hcont _ aN1 _ tN1 gp (gn + mult * ((f.length - 2) * 3692879000000)) hh ⟨hP1, hN1,
            ?_⟩
          rw [hdP1, hdN1, hx_τf arg hfi, hfeq, hsum_rf f hfi hfeq, hτeq]; push_cast; rw
            [Nat.cast_sub hge2]; push_cast
          have hmk : 0 ≤ (↑mult : ℝ) * ((f.length : ℝ) - 2) := mul_nonneg (Nat.cast_nonneg _) (by
            linarith only [show (2 : ℝ) ≤ (f.length : ℝ) by exact_mod_cast hge2])
          have hstep := mul_le_mul_of_nonneg_left hc.2.2.2.1 (show 0 ≤ (↑mult : ℝ) * ((f.length : ℝ)
            - 2) * 1000000000000 by positivity)
          simp only [azSC, Nat.cast_ofNat] at *; linarith only [hinv.ineq, hstep]) hrun
  · unfold azApplyRow at hrun; rw [hm0] at hrun
    simp only [show Nat.beq 8 0 = false from rfl, show Nat.beq 8 1 = false from rfl, show Nat.beq 8
      2 = false from rfl,
      show Nat.beq 8 3 = false from rfl, show Nat.beq 8 4 = false from rfl, show Nat.beq 8 5 = false
        from rfl,
      show Nat.beq 8 6 = false from rfl, show Nat.beq 8 7 = false from rfl, Nat.beq_refl,
        Bool.false_eq_true, ↓reduceIte, nat_add_eq', nat_mul_eq', nat_sub_eq'] at hrun
    cases hg : azGetOpt P.finals arg with
    | none => rw [hg] at hrun; cases hrun
    | some f =>
      rw [hg] at hrun; dsimp only at hrun
      obtain ⟨hfi, hfeq⟩ := azGetOpt_eq_some hg
      rw [show listLenAux f 0 = f.length by simpa using listLenAux_nat_eq f 0, azGetNat_eq_getElem
        (by omega : arg < m.fOff.length)] at hrun
      have hlt_N : tN + mult * azSC < 2 ^ 64 := by
        have := azAddRangeP_mono_other (tOther := (azAddSlot aN tN arg (mult * azSC)).2) (fun _ _ hh
          => (hlt_cont _ _ _ _ _ _ hh).2) hrun
        rwa [azAddSlot_snd] at this
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := arg) (x := x) hinv.sN (by omega) hlt_N
      have hbound : m.rfBase + m.fOff[arg]'(by omega) + f.length ≤ N := by
        have := hoff_lt_f arg hfi (by omega)
        rw [hfeq] at this
        omega
      refine azAddRangeP_spec (x := x) f.length _ _ _ hbound hinv.sP (fun _ _ hh => (hlt_cont _ _ _
        _ _ _ hh).1)
        (fun aP1 tP1 hh hP1 hdP1 => by
          obtain ⟨hFL, _⟩ := faceOfFinal_spec hemb (hfeq ▸ List.getElem_mem hfi)
          have hge2 : 2 ≤ f.length := by have := (ht.1 _ hFL).1; rw [length_faceOfFinal hemb (hfeq ▸
            List.getElem_mem hfi)] at this; omega
          have hτeq := W.hτ_eq _ hFL
          rw [length_faceOfFinal hemb (hfeq ▸ List.getElem_mem hfi)] at hτeq
          refine hcont aP1 _ tP1 _ (gp + mult * ((f.length - 2) * 3692878000000)) gn hh ⟨hP1, hN1,
            ?_⟩
          rw [hdP1, hdN1, hx_τf arg hfi, hfeq, hsum_rf f hfi hfeq, hτeq]; push_cast; rw
            [Nat.cast_sub hge2]; push_cast
          have hmk : 0 ≤ (↑mult : ℝ) * ((f.length : ℝ) - 2) := mul_nonneg (Nat.cast_nonneg _) (by
            linarith only [show (2 : ℝ) ≤ (f.length : ℝ) by exact_mod_cast hge2])
          have hstep := mul_le_mul_of_nonneg_left hc.2.2.1 (show 0 ≤ (↑mult : ℝ) * ((f.length : ℝ) -
            2) * 1000000000000 by positivity)
          simp only [azSC, Nat.cast_ofNat] at *; linarith only [hinv.ineq, hstep]) hrun

private theorem azTriangleFaceRow {L : fgraph ℕ} {W : AzimTauWitness L} {φ : ℕ → ℕ}
    {F : List ℕ} {m : AzMeta} {kind k fi j off v vn vp mult aP aN tP tN gp gn N : ℕ}
    {x : ℕ → ℝ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hFL : F ∈ L) (hsize : F.length = k) (hd_n : (φ v, φ vn) ∈ listPairs F)
    (jF : ℕ) (hjF : jF < F.length) (hF0 : F[jF] = φ v)
    (hF1 : F[(jF + 1) % F.length]'(Nat.mod_lt _ (by omega)) = φ vn)
    (hF2 : F[(jF + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega)) = φ vp)
    (h_τf : x fi = W.τ F) (h_ac : x (m.afBase + off + j) = W.a (φ v, φ vn))
    (h_rc : x (m.rfBase + off + j) = W.r (φ v, φ vn))
    (hyv : x (m.yBase + v) = W.y (φ v)) (hyvn : x (m.yBase + vn) = W.y (φ vn))
    (hyvp : x (m.yBase + vp) = W.y (φ vp))
    (h_e1 : x (m.eBase + azEIdx v vn) = W.e (φ v, φ vn))
    (h_e2 : x (m.eBase + azEIdx v vp) = W.e (φ v, φ vp))
    (hfi : fi < N) (hac : m.afBase + off + j < N) (hrc : m.rfBase + off + j < N)
    (hy0 : m.yBase + v < N) (hy1 : m.yBase + vn < N) (hy2 : m.yBase + vp < N)
    (he1 : m.eBase + azEIdx v vn < N) (he2 : m.eBase + azEIdx v vp < N)
    (hk1 : 9 ≤ kind) (hk2 : kind ≤ 13)
    (hinv : AzInv N x aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      tP' < 2 ^ 64 ∧ tN' < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv N x aP' aN' tP' tN' gp' gn' → False)
    (hrun : azApplyFaceRow m kind k fi j off v vn vp mult aP aN tP tN gp gn cont = true) :
    False := by
  have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) * 1000000000000 := by positivity
  simp only [azApplyFaceRow, azSC, nat_add_eq', nat_mul_eq'] at hrun
  have hkc : kind = 9 ∨ kind = 10 ∨ kind = 11 ∨ kind = 12 ∨ kind = 13 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.beq_refl, ↓reduceIte] at hrun
    by_cases hk3 : k = 3
    · rw [ite_eq_left (Nat.beq_eq.mpr hk3)] at hrun
      obtain ⟨hP_lt, _⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := fi) (val := mult * 1000000) (x := x) hinv.sP (by
        omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 626000) (x :=
        x) hP1 (by omega) (by rw [azAddSlot_snd]; omega)
      have hst := mul_le_mul_of_nonneg_left (W.htri_p1 F hFL (by omega) (φ v, φ vn) hd_n)
        hmult_nn
      refine hcont _ aN _ tN (gp + mult * 770000000000) gn hrun ⟨hP2, hinv.sN, ?_⟩
      rw [hdP2, hdP1, h_τf, h_ac]; push_cast; linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk3])] at hrun; cases hrun
  · simp only [show Nat.beq 10 9 = false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte]
    at hrun
    by_cases hk3 : k = 3
    · rw [ite_eq_left (Nat.beq_eq.mpr hk3)] at hrun
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := fi) (val := mult * 1000000) (x := x) hinv.sP (by
        omega) (by omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 259000) (x :=
        x) hinv.sN (by omega) hN_lt
      have hst := mul_le_mul_of_nonneg_left (W.htri_p2 F hFL (by omega) (φ v, φ vn) hd_n)
        hmult_nn
      refine hcont _ _ _ _ gp (gn + mult * 320000000000) hrun ⟨hP1, hN1, ?_⟩
      rw [hdP1, hdN1, h_τf, h_ac]; push_cast; linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk3])] at hrun; cases hrun
  · simp only [show Nat.beq 11 9 = false from rfl, show Nat.beq 11 10 = false from rfl,
    Nat.beq_refl, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hk3 : k = 3
    · rw [ite_eq_left (Nat.beq_eq.mpr hk3)] at hrun
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := fi) (val := mult * 1000000) (x := x) hinv.sP (by
        omega) (by omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 507000) (x :=
        x) hinv.sN (by omega) hN_lt
      have hst := mul_le_mul_of_nonneg_left (W.htri_p3 F hFL (by omega) (φ v, φ vn) hd_n)
        hmult_nn
      refine hcont _ _ _ _ gp (gn + mult * 724000000000) hrun ⟨hP1, hN1, ?_⟩
      rw [hdP1, hdN1, h_τf, h_ac]; push_cast; linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk3])] at hrun; cases hrun
  · simp only [show Nat.beq 12 9 = false from rfl, show Nat.beq 12 10 = false from rfl, show
    Nat.beq 12 11 = false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hk3 : k = 3
    · rw [ite_eq_left (Nat.beq_eq.mpr hk3)] at hrun
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := fi) (val := mult * 1000000) (x := x) hinv.sP (by
        omega) (by omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.yBase + v) (val := mult * 180000) (x := x)
        hinv.sN (by omega) (by omega)
      obtain ⟨hN2, hdN2⟩ := azSlots_add (col := m.yBase + vn) (val := mult * 180000) (x := x)
        hN1 (by omega) (by rw [azAddSlot_snd]; omega)
      obtain ⟨hN3, hdN3⟩ := azSlots_add (col := m.yBase + vp) (val := mult * 180000) (x := x)
        hN2 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hN4, hdN4⟩ := azSlots_add (col := m.eBase + azEIdx v vn) (val := mult * 125000) (x
        := x) hN3 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hN5, hdN5⟩ := azSlots_add (col := m.eBase + azEIdx v vp) (val := mult * 125000) (x
        := x) hN4 (by omega) (by simp only [azAddSlot_snd]; omega)
      have htr := W.htri_112 F hFL (by omega) jF hjF; dsimp only at htr; rw [hF0, hF1, hF2] at htr
      have hst := mul_le_mul_of_nonneg_left htr hmult_nn
      refine hcont _ _ _ _ gp (gn + mult * 1581000000000) hrun ⟨hP1, hN5, ?_⟩
      rw [hdP1, hdN5, hdN4, hdN3, hdN2, hdN1, h_τf, hyv, hyvn, hyvp, h_e1, h_e2]
      push_cast
      linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk3])] at hrun; cases hrun
  · simp only [show Nat.beq 13 9 = false from rfl, show Nat.beq 13 10 = false from rfl, show
    Nat.beq 13 11 = false from rfl, show Nat.beq 13 12 = false from rfl, Nat.beq_refl,
    Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hk3 : k = 3
    · rw [ite_eq_left (Nat.beq_eq.mpr hk3)] at hrun
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.rfBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sP (by omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.yBase + vn) (val := mult * 363900) (x := x)
        hP1 (by omega) (by rw [azAddSlot_snd]; omega)
      obtain ⟨hP3, hdP3⟩ := azSlots_add (col := m.yBase + vp) (val := mult * 363900) (x := x)
        hP2 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hP4, hdP4⟩ := azSlots_add (col := m.eBase + azEIdx v vn) (val := mult * 363900) (x
        := x) hP3 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hP5, hdP5⟩ := azSlots_add (col := m.eBase + azEIdx v vp) (val := mult * 363900) (x
        := x) hP4 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.yBase + v) (val := mult * 600000) (x := x)
        hinv.sN (by omega) hN_lt
      have htr := W.htri_107 F hFL (by omega) jF hjF; dsimp only at htr; rw [hF0, hF1, hF2] at htr
      have hst := mul_le_mul_of_nonneg_left htr hmult_nn
      refine hcont _ _ _ _ (gp + mult * 2942000000000) gn hrun ⟨hP5, hN1, ?_⟩
      rw [hdP5, hdP4, hdP3, hdP2, hdP1, hdN1, h_rc, hyv, hyvn, hyvp, h_e1, h_e2]
      push_cast
      linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk3])] at hrun; cases hrun

private theorem azRemainingFaceRow {L : fgraph ℕ} {W : AzimTauWitness L} {φ : ℕ → ℕ}
    {F : List ℕ} {m : AzMeta} {kind k fi j off v vn vp mult aP aN tP tN gp gn N : ℕ}
    {x : ℕ → ℝ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hFL : F ∈ L) (hsize : F.length = k) (hd_n : (φ v, φ vn) ∈ listPairs F)
    (jF : ℕ) (hjF : jF < F.length) (hF0 : F[jF] = φ v)
    (hF1 : F[(jF + 1) % F.length]'(Nat.mod_lt _ (by omega)) = φ vn)
    (hF2 : F[(jF + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega)) = φ vp)
    (h_τf : x fi = W.τ F) (h_ac : x (m.afBase + off + j) = W.a (φ v, φ vn))
    (h_rc : x (m.rfBase + off + j) = W.r (φ v, φ vn))
    (hyv : x (m.yBase + v) = W.y (φ v)) (hyvn : x (m.yBase + vn) = W.y (φ vn))
    (hyvp : x (m.yBase + vp) = W.y (φ vp))
    (h_e1 : x (m.eBase + azEIdx v vn) = W.e (φ v, φ vn))
    (h_e2 : x (m.eBase + azEIdx v vp) = W.e (φ v, φ vp))
    (hfi : fi < N) (hac : m.afBase + off + j < N) (hrc : m.rfBase + off + j < N)
    (hy0 : m.yBase + v < N) (hy1 : m.yBase + vn < N) (hy2 : m.yBase + vp < N)
    (he1 : m.eBase + azEIdx v vn < N) (he2 : m.eBase + azEIdx v vp < N)
    (ht : tameTightS7Fgraph L) (hk1 : 14 ≤ kind) (hk2 : kind ≤ 18)
    (hinv : AzInv N x aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      tP' < 2 ^ 64 ∧ tN' < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv N x aP' aN' tP' tN' gp' gn' → False)
    (hrun : azApplyFaceRow m kind k fi j off v vn vp mult aP aN tP tN gp gn cont = true) :
    False := by
  have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) * 1000000000000 := by positivity
  simp only [azApplyFaceRow, azSC, nat_add_eq', nat_mul_eq'] at hrun
  have hkc : kind = 14 ∨ kind = 15 ∨ kind = 16 ∨ kind = 17 ∨ kind = 18 := by omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl
  · simp only [show Nat.beq 14 9 = false from rfl, show Nat.beq 14 10 = false from rfl, show
    Nat.beq 14 11 = false from rfl, show Nat.beq 14 12 = false from rfl, show Nat.beq 14 13 =
    false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte] at hrun
    have hmc := (az_mcc_f_bounds W hFL (ht.1 F hFL).1 hd_n).1; dsimp only at hmc; rw [hsize]
      at hmc
    by_cases hk3 : k = 3
    · simp only [Nat.beq_eq.mpr hk3, ↓reduceIte] at hrun; simp only [hk3, ↓reduceIte] at hmc
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.rfBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sP (by omega) (by omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sN (by omega) (by omega)
      obtain ⟨hN2, hdN2⟩ := azSlots_add (col := m.yBase + v) (val := mult * 287515) (x := x) hN1
        (by omega) (by rw [azAddSlot_snd]; omega)
      have hst := mul_le_mul_of_nonneg_left hmc hmult_nn
      refine hcont _ _ _ _ gp (gn + mult * 575030000000) hrun ⟨hP1, hN2, ?_⟩
      rw [hdP1, hdN2, hdN1, h_rc, h_ac, hyv]; push_cast; linarith only [hinv.ineq, hst]
    · simp only [nat_beq_false hk3, Bool.false_eq_true, ↓reduceIte] at hrun
      simp only [hk3, ↓reduceIte] at hmc
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.rfBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sP (by omega) (by omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sN (by omega) (by omega)
      obtain ⟨hN2, hdN2⟩ := azSlots_add (col := m.yBase + v) (val := mult * 388079) (x := x) hN1
        (by omega) (by rw [azAddSlot_snd]; omega)
      have hst := mul_le_mul_of_nonneg_left hmc hmult_nn
      refine hcont _ _ _ _ gp (gn + mult * 776158000000) hrun ⟨hP1, hN2, ?_⟩
      rw [hdP1, hdN2, hdN1, h_rc, h_ac, hyv]; push_cast; linarith only [hinv.ineq, hst]
  · simp only [show Nat.beq 15 9 = false from rfl, show Nat.beq 15 10 = false from rfl, show
    Nat.beq 15 11 = false from rfl, show Nat.beq 15 12 = false from rfl, show Nat.beq 15 13 =
    false from rfl, show Nat.beq 15 14 = false from rfl, Nat.beq_refl, Bool.false_eq_true,
    ↓reduceIte] at hrun
    have hmc := (az_mcc_f_bounds W hFL (ht.1 F hFL).1 hd_n).2; dsimp only at hmc; rw [hsize]
      at hmc
    by_cases hk3 : k = 3
    · simp only [Nat.beq_eq.mpr hk3, ↓reduceIte] at hrun; simp only [hk3, ↓reduceIte] at hmc
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.rfBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sN (by omega) (by omega)
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sP (by omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.yBase + v) (val := mult * 638816) (x := x) hP1
        (by omega) (by rw [azAddSlot_snd]; omega)
      have hst := mul_le_mul_of_nonneg_left hmc hmult_nn
      refine hcont _ _ _ _ (gp + mult * 1277632000000) gn hrun ⟨hP2, hN1, ?_⟩
      rw [hdP2, hdP1, hdN1, h_rc, h_ac, hyv]; push_cast; linarith only [hinv.ineq, hst]
    · simp only [nat_beq_false hk3, Bool.false_eq_true, ↓reduceIte] at hrun
      simp only [hk3, ↓reduceIte] at hmc
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.rfBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sN (by omega) (by omega)
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sP (by omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.yBase + v) (val := mult * 1060169) (x := x)
        hP1 (by omega) (by rw [azAddSlot_snd]; omega)
      have hst := mul_le_mul_of_nonneg_left hmc hmult_nn
      refine hcont _ _ _ _ (gp + mult * 2120338000000) gn hrun ⟨hP2, hN1, ?_⟩
      rw [hdP2, hdP1, hdN1, h_rc, h_ac, hyv]; push_cast; linarith only [hinv.ineq, hst]
  · simp only [show Nat.beq 16 9 = false from rfl, show Nat.beq 16 10 = false from rfl, show
    Nat.beq 16 11 = false from rfl, show Nat.beq 16 12 = false from rfl, show Nat.beq 16 13 =
    false from rfl, show Nat.beq 16 14 = false from rfl, show Nat.beq 16 15 = false from rfl,
    Nat.beq_refl, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hk4 : k = 4
    · rw [ite_eq_left (Nat.beq_eq.mpr hk4)] at hrun
      obtain ⟨hP_lt, _⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := fi) (val := mult * 1000000) (x := x) hinv.sP (by
        omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 757300) (x :=
        x) hP1 (by omega) (by rw [azAddSlot_snd]; omega)
      have hst := mul_le_mul_of_nonneg_left (W.hquad_q3 F hFL (by omega) (φ v, φ vn) hd_n)
        hmult_nn
      refine hcont _ aN _ tN (gp + mult * 1433000000000) gn hrun ⟨hP2, hinv.sN, ?_⟩
      rw [hdP2, hdP1, h_τf, h_ac]; push_cast; linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk4])] at hrun; cases hrun
  · simp only [show Nat.beq 17 9 = false from rfl, show Nat.beq 17 10 = false from rfl, show
    Nat.beq 17 11 = false from rfl, show Nat.beq 17 12 = false from rfl, show Nat.beq 17 13 =
    false from rfl, show Nat.beq 17 14 = false from rfl, show Nat.beq 17 15 = false from rfl,
    show Nat.beq 17 16 = false from rfl, Nat.beq_refl, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hk4 : k = 4
    · rw [ite_eq_left (Nat.beq_eq.mpr hk4)] at hrun
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := fi) (val := mult * 1000000) (x := x) hinv.sP (by
        omega) (by omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 453000) (x :=
        x) hinv.sN (by omega) hN_lt
      have hst := mul_le_mul_of_nonneg_left (W.hquad_q4 F hFL (by omega) (φ v, φ vn) hd_n)
        hmult_nn
      refine hcont _ _ _ _ gp (gn + mult * 777000000000) hrun ⟨hP1, hN1, ?_⟩
      rw [hdP1, hdN1, h_τf, h_ac]; push_cast; linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [nat_beq_false hk4])] at hrun; cases hrun
  · simp only [show Nat.beq 18 9 = false from rfl, show Nat.beq 18 10 = false from rfl, show
    Nat.beq 18 11 = false from rfl, show Nat.beq 18 12 = false from rfl, show Nat.beq 18 13 =
    false from rfl, show Nat.beq 18 14 = false from rfl, show Nat.beq 18 15 = false from rfl,
    show Nat.beq 18 16 = false from rfl, show Nat.beq 18 17 = false from rfl,
    Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hk4 : 3 < k
    · rw [ite_eq_left (Nat.blt_eq.mpr hk4)] at hrun
      obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
      simp only [azAddSlot_snd] at hP_lt hN_lt
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.afBase + off + j) (val := mult * 1000000) (x
        := x) hinv.sP (by omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.yBase + vn) (val := mult * 402000) (x := x)
        hP1 (by omega) (by rw [azAddSlot_snd]; omega)
      obtain ⟨hP3, hdP3⟩ := azSlots_add (col := m.yBase + vp) (val := mult * 402000) (x := x)
        hP2 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hP4, hdP4⟩ := azSlots_add (col := m.eBase + azEIdx v vn) (val := mult * 402000) (x
        := x) hP3 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hP5, hdP5⟩ := azSlots_add (col := m.eBase + azEIdx v vp) (val := mult * 402000) (x
        := x) hP4 (by omega) (by simp only [azAddSlot_snd]; omega)
      obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.yBase + v) (val := mult * 315000) (x := x)
        hinv.sN (by omega) hN_lt
      have hnt := W.hnontri_106 F hFL (by omega) jF hjF
      dsimp only at hnt
      rw [hF0, hF1, hF2] at hnt
      have hst := mul_le_mul_of_nonneg_left hnt hmult_nn
      refine hcont _ _ _ _ (gp + mult * 4215000000000) gn hrun ⟨hP5, hN1, ?_⟩
      rw [hdP5, hdP4, hdP3, hdP2, hdP1, hdN1, h_ac, hyv, hyvn, hyvp, h_e1, h_e2]
      push_cast
      linarith only [hinv.ineq, hst]
    · rw [ite_eq_right (by simp [Nat.blt_eq, hk4])] at hrun; cases hrun

private theorem azRow_k9_18 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (ht : tameTightS7Fgraph L) {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hk1 : 9 ≤ kind) (hk2 : kind ≤ 18) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ; set N := m.rhBase + m.nhv
  have h_nv : m.nv = P.nv := C.h_nv; have h_nf : m.nf = P.finals.length := C.h_nf; have h_ne : m.ne
    = P.nv * (P.nv - 1) / 2 := C.h_ne
  have h_nd : m.nd = (P.finals.map List.length).sum := C.h_nd; have h_nhv : m.nhv = (P.holes.map
    List.length).sum := C.h_nhv
  have h_khB : m.khBase = m.nf + m.nh := C.h_khB; have h_yB : m.yBase = m.khBase + m.nh := C.h_yB
  have h_eB : m.eBase = m.yBase + m.nv := C.h_eB; have h_afB : m.afBase = m.eBase + m.ne := C.h_afB
  have h_rfB : m.rfBase = m.afBase + m.nd := C.h_rfB; have h_ahB : m.ahBase = m.rfBase + m.nd :=
    C.h_ahB
  have h_rhB : m.rhBase = m.ahBase + m.nhv := C.h_rhB; have h_foL : m.fOff.length = P.finals.length
    := C.h_foL
  have hx_τf : ∀ i (hi : i < P.finals.length), x i = W.τ (faceOfFinal P L φ (P.finals[i]'hi)) :=
    C.hx_τf
  have hx_y : ∀ v (_ : v < P.nv), x (m.yBase + v) = W.y (φ v) := C.hx_y
  unfold azApplyRow at hrun; rw [hm0] at hrun
  simp only [nat_beq_false (show kind ≠ 0 by omega), nat_beq_false (show kind ≠ 1 by omega),
    nat_beq_false (show kind ≠ 2 by omega), nat_beq_false (show kind ≠ 3 by omega),
    nat_beq_false (show kind ≠ 4 by omega), nat_beq_false (show kind ≠ 5 by omega),
    nat_beq_false (show kind ≠ 6 by omega), nat_beq_false (show kind ≠ 7 by omega),
    nat_beq_false (show kind ≠ 8 by omega), Nat.ble_eq.mpr hk1, Nat.ble_eq.mpr hk2,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, nat_add_eq', nat_sub_eq'] at hrun
  set fi := Nat.shiftRight arg 3; set j := Nat.land arg 7
  cases hg : azGetOpt P.finals fi with
  | none => rw [hg] at hrun; cases hrun
  | some f =>
    rw [hg] at hrun; dsimp only at hrun
    obtain ⟨hfi, hfeq⟩ := azGetOpt_eq_some hg
    rw [show listLenAux f 0 = f.length by simpa using listLenAux_nat_eq f 0] at hrun
    by_cases hj : j < f.length
    · rw [ite_eq_left (Nat.blt_eq.mpr hj)] at hrun
      simp only [show ∀ a b : ℕ, Nat.mod a b = a % b from fun _ _ => rfl] at hrun
      set off := m.fOff[fi]'(by omega); set k := f.length
      have hpos_k : 0 < k := by omega
      have hj1_lt : (j + 1) % k < k := Nat.mod_lt _ hpos_k
      have hjp_lt : (j + (k - 1)) % k < k := Nat.mod_lt _ hpos_k
      rw [azGetNat_eq_getElem (by omega : fi < m.fOff.length), azGetNat_eq_getElem hj,
        azGetNat_eq_getElem hj1_lt, azGetNat_eq_getElem hjp_lt] at hrun
      set v := f[j]'hj; set vn := f[(j + 1) % k]'hj1_lt; set vp := f[(j + (k - 1)) % k]'hjp_lt
      have hfm : f ∈ P.finals := hfeq ▸ List.getElem_mem hfi
      have hv_lt : v < P.nv := (C.hvf_s f hfm).2.2.1 v (List.getElem_mem hj)
      have hvn_lt : vn < P.nv := (C.hvf_s f hfm).2.2.1 vn (List.getElem_mem hj1_lt)
      have hvp_lt : vp < P.nv := (C.hvf_s f hfm).2.2.1 vp (List.getElem_mem hjp_lt)
      have hno_adj := (C.hvf_s f hfm).2.2.2
      have hne_n : v ≠ vn := hno_adj j hj
      have hne_p : v ≠ vp := fun heq => hno_adj ((j + (k - 1)) % k) hjp_lt (by
        have hnxt : ((j + (k - 1)) % k + 1) % k = j := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (k - 1) + 1 = j + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hf_eq : ∀ a b (ha : a < f.length) (hb : b < f.length), a = b → f[a]'ha = f[b]'hb := fun
          _ _ _ _ h => by subst h; rfl
        exact heq.symm.trans (hf_eq j _ hj (Nat.mod_lt _ hpos_k) hnxt.symm))
      obtain ⟨hFL, hcF⟩ := faceOfFinal_spec hemb hfm
      obtain ⟨jF, hjF, hlen_eq, hF0, hF1, hF2⟩ := cong_shift_getElem hcF hj
      set F := faceOfFinal P L φ f
      have hd_n : (φ v, φ vn) ∈ listPairs F := by
        rw [← hF0, ← hF1, ← listPairs_getElem hjF]
        exact List.getElem_mem _
      have hd_p : (φ vp, φ v) ∈ listPairs F := by
        have hjFp : (jF + F.length - 1) % F.length < F.length := Nat.mod_lt _ (by omega)
        have hnxt : ((jF + F.length - 1) % F.length + 1) % F.length = jF := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show jF + F.length - 1 + 1 = jF + F.length by
            omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjF]
        have hF_idx : ∀ a b (ha : a < F.length) (hb : b < F.length), a = b → F[a]'ha = F[b]'hb :=
          fun _ _ _ _ h => by subst h; rfl
        have hf_idx : ∀ a b (ha : a < f.length) (hb : b < f.length), a = b → f[a]'ha = f[b]'hb :=
          fun _ _ _ _ h => by subst h; rfl
        have heq_d : (listPairs F)[(jF + F.length - 1) % F.length]'(by rw [listPairs_length]; exact
          hjFp) = (φ vp, φ v) := by
          rw [listPairs_getElem hjFp]
          refine Prod.ext ?_ ?_
          · exact hF2.trans (congrArg φ (hf_idx _ _ (Nat.mod_lt _ (by omega)) hjp_lt (by
              change (j + k - 1) % k = (j + (k - 1)) % k
              rw [show j + k - 1 = j + (k - 1) by omega])))
          · exact (hF_idx _ jF (Nat.mod_lt _ (by omega)) hjF hnxt).trans hF0
        rw [← heq_d]; exact List.getElem_mem _
      have h_e1 : x (m.eBase + azEIdx v vn) = W.e (φ v, φ vn) := C.hx_e F hFL v vn hv_lt hvn_lt
        hne_n hd_n
      have h_e2 : x (m.eBase + azEIdx v vp) = W.e (φ v, φ vp) := by
        have := C.hx_e F hFL vp v hvp_lt hv_lt hne_p.symm hd_p; rwa [azEIdx_sym vp v, W.he_sym (φ
          vp) (φ v)] at this
      have h_fo_lt : fi < C.m.fOff.length := by change fi < m.fOff.length; omega
      have h_ac : x (m.afBase + off + j) = W.a (φ v, φ vn) := by
        have := C.hx_af fi hfi j (by rwa [hfeq]); rw [← C.h_foE fi hfi h_fo_lt] at this; simpa
          [hfeq, v, vn] using this
      have h_rc : x (m.rfBase + off + j) = W.r (φ v, φ vn) := by
        have := C.hx_rf fi hfi j (by rwa [hfeq]); rw [← C.h_foE fi hfi h_fo_lt] at this; simpa
          [hfeq, v, vn] using this
      have h_τf : x fi = W.τ F := by rw [hx_τf fi hfi, hfeq]
      have h_off_lt : off + j < m.nd := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by
        simpa [hfeq] using C.hoff_lt_f fi hfi h_fo_lt)
      have h_e1_lt : azEIdx v vn < m.ne := by rw [h_ne]; exact azEIdx_lt hv_lt hvn_lt hne_n
      have h_e2_lt : azEIdx v vp < m.ne := by rw [h_ne]; exact azEIdx_lt hv_lt hvp_lt hne_p
      have hF2' : F[(jF + F.length - 1) % F.length]'(Nat.mod_lt _ (by omega)) = φ vp := by
        have hprev : j + f.length - 1 = j + (k - 1) := by omega
        simpa only [hprev, vp] using hF2
      have hfiN : fi < N := by omega
      have hacN : m.afBase + off + j < N := by omega
      have hrcN : m.rfBase + off + j < N := by omega
      have hyvN : m.yBase + v < N := by omega
      have hyvnN : m.yBase + vn < N := by omega
      have hyvpN : m.yBase + vp < N := by omega
      have he1N : m.eBase + azEIdx v vn < N := by omega
      have he2N : m.eBase + azEIdx v vp < N := by omega
      by_cases hkind : kind ≤ 13
      · exact azTriangleFaceRow hFL hlen_eq hd_n jF hjF hF0 hF1 hF2' h_τf h_ac h_rc (hx_y v hv_lt)
          (hx_y vn hvn_lt) (hx_y vp hvp_lt) h_e1 h_e2 hfiN hacN hrcN hyvN hyvnN hyvpN he1N he2N
          hk1 hkind hinv hlt_cont hcont hrun
      · exact azRemainingFaceRow hFL hlen_eq hd_n jF hjF hF0 hF1 hF2' h_τf h_ac h_rc (hx_y v hv_lt)
          (hx_y vn hvn_lt) (hx_y vp hvp_lt) h_e1 h_e2 hfiN hacN hrcN hyvN hyvnN hyvpN he1N he2N
          ht (by omega) hk2 hinv hlt_cont hcont hrun
    · rw [ite_eq_right (by simp [Nat.blt_eq, hj])] at hrun; cases hrun

private theorem azInteriorVertexCount {L : fgraph ℕ} {hL : GoodList L}
    {P : PeelState} {φ : ℕ → ℕ} {H_int : List (List ℕ)}
    (ht : tameTightS7Fgraph L) (hemb : Embeds P L hL φ)
    (hI_nd : H_int.flatten.Nodup)
    (hI_disj : ∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x) :
    H_int.flatten.length ≤ 15 - P.nv := by
  have hphi_sub : ((List.range P.nv).map φ).Nodup := List.nodup_range.map_on fun a ha b hb
    hab => hemb.inj (List.mem_range.mp ha) (List.mem_range.mp hb) hab
  have hboth_nd : (H_int.flatten ++ (List.range P.nv).map φ).Nodup := by
    rw [List.nodup_append]
    refine ⟨hI_nd, hphi_sub, fun a ha b hb hab => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    exact (hI_disj a ha).2 u (List.mem_range.mp hu) hab.symm
  have hsub : H_int.flatten ++ (List.range P.nv).map φ ⊆ vertsF L := fun y hy => by
    rcases List.mem_append.mp hy with h1 | h2
    · exact (hI_disj y h1).1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      exact mem_vertsF_of_lt_nv hemb (List.mem_range.mp hu)
  have hle_v := (List.subperm_of_subset hboth_nd hsub).length_le
  rw [List.length_append, List.length_map, List.length_range] at hle_v; have := ht.2.1.2;
    omega

/-- The row that counts interior vertices contradicts the continuation invariant. -/
private theorem azRow_k22 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (ht : tameTightS7Fgraph L) {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) (hI_len : H_int.length = P.holes.length)
    (hI_nd : H_int.flatten.Nodup)
    (hI_disj : ∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x)
    {metadata : AzMeta} (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      tP' < 2 ^ 64 ∧ tN' < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m 22 arg mult aP aN tP tN gp gn cont = true) : False := by
  set m := C.m; set x := azColVal P m H_faces H_int W φ; set N := m.rhBase + m.nhv
  have h_nv : m.nv = P.nv := C.h_nv
  have h_nh : m.nh = P.holes.length := C.h_nh
  have h_yB : m.yBase = m.khBase + m.nh := C.h_yB
  have h_eB : m.eBase = m.yBase + m.nv := C.h_eB
  have h_afB : m.afBase = m.eBase + m.ne := C.h_afB
  have h_rfB : m.rfBase = m.afBase + m.nd := C.h_rfB
  have h_ahB : m.ahBase = m.rfBase + m.nd := C.h_ahB
  have h_rhB : m.rhBase = m.ahBase + m.nhv := C.h_rhB
  have hx_kh : ∀ i (hi : i < P.holes.length) (hiI : i < H_int.length), x (m.khBase + i) =
    ((H_int[i]'hiI).length : ℝ) := C.hx_kh
  have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) * 1000000000000 := by positivity
  unfold azApplyRow at hrun
  rw [hm0] at hrun
  simp only [show (Nat.ble 9 22 && Nat.ble 22 18) = false by decide,
    show Nat.beq 22 0 = false by decide, show Nat.beq 22 1 = false by decide, show Nat.beq 22 2 =
    false by decide, show Nat.beq 22 3 = false by decide, show Nat.beq 22 4 = false by decide, show
    Nat.beq 22 5 = false by decide, show Nat.beq 22 6 = false by decide, show Nat.beq 22 7 = false
    by decide, show Nat.beq 22 8 = false by decide, show Nat.beq 22 19 = false by decide, show
    Nat.beq 22 20 = false by decide, show Nat.beq 22 21 = false by decide, Nat.beq_refl,
    Bool.false_eq_true, ↓reduceIte, nat_add_eq',
    nat_mul_eq', nat_sub_eq', Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hrun
  split_ifs at hrun
  refine azAddRangeP_spec (x := x) m.nh _ _ _ (by omega : m.khBase + m.nh ≤ N) hinv.sN
    (fun _ _ hh => (hlt_cont _ _ _ _ _ _ hh).2)
    (fun aN1 tN1 hh hN1 hdN1 => by
      have hsum_k : ∑ j ∈ Finset.range m.nh, x (m.khBase + j) = (H_int.flatten.length : ℝ) := by
        rw [h_nh, ← hI_len]
        have haux : ∀ (k : ℕ), k ≤ H_int.length → ∑ j ∈ Finset.range k, x (m.khBase + j) =
          (((H_int.take k).flatten).length : ℝ) := by
          intro k; induction k with | zero => intros; simp | succ k ih =>
            intro hk; rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega),
              List.flatten_append, List.flatten_singleton, List.length_append, Nat.cast_add, ih
              (by omega), hx_kh k (by omega) (by omega)]
        simpa [List.take_of_length_le (le_refl _)] using haux H_int.length (le_refl _)
      have hlen_le := azInteriorVertexCount ht hemb hI_nd hI_disj
      refine hcont aP aN1 tP tN1 gp (gn + mult * ((15 - m.nv) * 1000000000000)) hh ⟨hinv.sP, hN1,
        ?_⟩
      rw [hdN1, hsum_k]; push_cast
      have hkr : (H_int.flatten.length : ℝ) ≤ ((15 - m.nv : ℕ) : ℝ) := by exact_mod_cast (h_nv ▸
        hlen_le)
      have hst := mul_le_mul_of_nonneg_left hkr hmult_nn
      simp only [azSC, Nat.cast_ofNat] at *; linarith only [hinv.ineq, hst]) hrun

/-- The two column values for a hole dart at its stored offset. -/
private theorem azHoleSlotValues {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    {W : AzimTauWitness L} {P : PeelState} {φ : ℕ → ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)} {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {i j : ℕ} {h : List ℕ} (hi : i < P.holes.length) (hiH : i < H_faces.length)
    (hiOff : i < C.m.hOff.length) (hh : P.holes[i]'hi = h) (hj : j < h.length) :
    let off := C.m.hOff[i]'hiOff
    let v := h[j]'hj
    let x := azColVal P C.m H_faces H_int W φ
    x (C.m.ahBase + off + j) = azHoleDartSum W.a (H_faces[i]'hiH) (φ v) ∧
      x (C.m.rhBase + off + j) = azHoleDartSum W.r (H_faces[i]'hiH) (φ v) := by
  have ha := C.hx_ah i hi hiH j (by rwa [hh])
  have hr := C.hx_rh i hi hiH j (by rwa [hh])
  rw [← C.h_hoE i hi hiOff] at ha hr
  simpa [hh] using And.intro ha hr

private theorem azRow_k19_22 {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (ht : tameTightS7Fgraph L) {W : AzimTauWitness L} {P : PeelState} {φ : ℕ →
      ℕ}
    {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hemb : Embeds P L hL φ) (hH_len : H_faces.length = P.holes.length) (hI_len : H_int.length =
      P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten) (hI_nd : H_int.flatten.Nodup)
    (hI_disj : ∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x)
    (hI_eul : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j <
        H_int.length),
      ((H_faces[j]'hj').map (fun F => F.length - 2)).sum = ((P.holes[j]'hj).length - 2) + 2 *
        (H_int[j]'hj'').length)
    (hH_cov : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ),
      v ∈ P.holes[j]'hj → ∃ F ∈ H_faces[j]'hj', φ v ∈ F)
    (hH_vert : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j <
      H_int.length)
      (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
    {metadata : AzMeta}
    (C : AzRowCtx maxFace hL W P φ H_faces H_int metadata)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hk1 : 19 ≤ kind) (hm0 : Nat.beq mult 0 = false)
    (hinv : AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP aN tP tN gp gn)
    (hlt_cont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN'
      < 2 ^ 64)
    (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true →
      AzInv (C.m.rhBase + C.m.nhv) (azColVal P C.m H_faces H_int W φ) aP' aN' tP' tN' gp' gn' →
        False)
    (hrun : azApplyRow P C.m kind arg mult aP aN tP tN gp gn cont = true) : False := by
  by_cases hk22 : kind = 22
  · subst kind
    exact azRow_k22 ht hemb hI_len hI_nd hI_disj C hm0 hinv hlt_cont hcont hrun
  set m := C.m; set x := azColVal P m H_faces H_int W φ; set N := m.rhBase + m.nhv
  have h_nv : m.nv = P.nv := C.h_nv; have h_nf : m.nf = P.finals.length := C.h_nf
  have h_nh : m.nh = P.holes.length := C.h_nh; have h_nd : m.nd = (P.finals.map List.length).sum :=
    C.h_nd
  have h_nhv : m.nhv = (P.holes.map List.length).sum := C.h_nhv
  have h_khB : m.khBase = m.nf + m.nh := C.h_khB; have h_yB : m.yBase = m.khBase + m.nh := C.h_yB
  have h_eB : m.eBase = m.yBase + m.nv := C.h_eB; have h_afB : m.afBase = m.eBase + m.ne := C.h_afB
  have h_rfB : m.rfBase = m.afBase + m.nd := C.h_rfB; have h_ahB : m.ahBase = m.rfBase + m.nd :=
    C.h_ahB
  have h_rhB : m.rhBase = m.ahBase + m.nhv := C.h_rhB
  have h_hoE : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' =
    ((P.holes.take i).map List.length).sum := C.h_hoE
  have h_hoL : m.hOff.length = P.holes.length := C.h_hoL
  have hoff_lt_h : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' +
    (P.holes[i]'hi).length ≤ m.nhv := C.hoff_lt_h
  have hx_τh : ∀ i (hi : i < P.holes.length) (hiH : i < H_faces.length), x (m.nf + i) =
    ((H_faces[i]'hiH).map W.τ).sum := C.hx_τh
  have hx_kh : ∀ i (hi : i < P.holes.length) (hiI : i < H_int.length), x (m.khBase + i) =
    ((H_int[i]'hiI).length : ℝ) := C.hx_kh
  have hx_y : ∀ v (_ : v < P.nv), x (m.yBase + v) = W.y (φ v) := C.hx_y
  have hx_rh : ∀ hi hhi hiH j hj, x (m.rhBase + ((P.holes.take hi).map List.length).sum + j) =
    azHoleDartSum W.r (H_faces[hi]'hiH) (φ ((P.holes[hi]'hhi)[j]'hj)) := C.hx_rh
  have hmult_nn : (0 : ℝ) ≤ (mult : ℝ) * 1000000000000 := by positivity
  unfold azApplyRow at hrun; rw [hm0] at hrun
  have hnb18 : (Nat.ble 9 kind && Nat.ble kind 18) = false := by
    cases h : Nat.ble kind 18
    · simp
    · have := Nat.ble_eq.mp h
      omega
  simp only [nat_beq_false (show kind ≠ 0 by omega), nat_beq_false (show kind ≠ 1 by omega),
    nat_beq_false (show kind ≠ 2 by omega), nat_beq_false (show kind ≠ 3 by omega),
    nat_beq_false (show kind ≠ 4 by omega), nat_beq_false (show kind ≠ 5 by omega),
    nat_beq_false (show kind ≠ 6 by omega), nat_beq_false (show kind ≠ 7 by omega),
    nat_beq_false (show kind ≠ 8 by omega), hnb18, Bool.false_eq_true, ↓reduceIte, nat_add_eq',
      nat_mul_eq', nat_sub_eq'] at hrun
  by_cases hk19 : kind = 19
  · subst hk19; simp only [Nat.beq_refl, ↓reduceIte] at hrun
    cases hg : azGetOpt P.holes arg with
    | none => rw [hg] at hrun; cases hrun
    | some h =>
      rw [hg] at hrun; dsimp only at hrun; obtain ⟨hhi, hheq⟩ := azGetOpt_eq_some hg
      rw [show listLenAux h 0 = h.length by simpa using listLenAux_nat_eq h 0, azGetNat_eq_getElem
        (by omega : arg < m.hOff.length)] at hrun
      have hlt_P : tP + mult * 1000000 + mult * 1102572 < 2 ^ 64 := by
        have := azAddRangeP_mono_other (tOther := (azAddSlot (azAddSlot aP tP (m.nf + arg) (mult *
          azSC)).1 (azAddSlot aP tP (m.nf + arg) (mult * azSC)).2 (m.khBase + arg) (mult *
          azTwoS0Hi)).2)
          (fun _ _ hh => (hlt_cont _ _ _ _ _ _ hh).1) hrun
        simp only [azAddSlot_snd, azSC, azTwoS0Hi] at this; exact this
      obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.nf + arg) (val := mult * 1000000) (x := x) hinv.sP
        (by omega) (by omega)
      obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.khBase + arg) (val := mult * 1102572) (x := x) hP1
        (by omega) (by rw [azAddSlot_snd]; omega)
      have hbound : m.rhBase + m.hOff[arg]'(by omega) + h.length ≤ N := by
        have := hoff_lt_h arg hhi (by omega)
        rw [hheq] at this
        omega
      refine azAddRangeP_spec (x := x) h.length _ _ _ hbound hinv.sN (fun _ _ hh => (hlt_cont _ _ _
        _ _ _ hh).2)
        (fun aN1 tN1 hh hN1 hdN1 => by
          have heul := hole_euler_ineq hL hUniq ht.1 W hemb hH_len hI_len hH_perm hI_nd hI_disj
            hI_eul hH_vert hhi; dsimp only at heul
          have hsum_rh : ∑ j ∈ Finset.range h.length, x (m.rhBase + m.hOff[arg]'(by omega) + j) =
              ((P.holes[arg]'hhi).map fun u => azHoleDartSum W.r (H_faces[arg]'(by omega)) (φ
                u)).sum := by
            rw [h_hoE arg hhi (by omega), hheq]
            have haux : ∀ (k : ℕ), k ≤ (P.holes[arg]'hhi).length →
                ∑ j ∈ Finset.range k, x (m.rhBase + ((P.holes.take arg).map List.length).sum + j) =
                (((P.holes[arg]'hhi).take k).map fun u => azHoleDartSum W.r (H_faces[arg]'(by
                  omega)) (φ u)).sum := by
              intro k; induction k with | zero => intros; simp | succ k ih =>
                intro hk; rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega),
                  List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by
                  omega), hx_rh arg hhi (by omega) k (by omega)]
            have hh' := haux (P.holes[arg]'hhi).length (le_refl _); rw [List.take_of_length_le
              (le_refl _)] at hh'; rwa [hheq] at hh'
          refine hcont _ aN1 _ tN1 gp (gn + mult * ((h.length - 2) * 3692879000000)) hh ⟨hP2, hN1,
            ?_⟩
          simp only [azSC, azTwoS0Hi] at hh hN1 hdN1 ⊢
          rw [hdP2, hdP1, hdN1, hx_τh arg hhi (by omega), hx_kh arg hhi (by omega), hsum_rh, hheq];
            push_cast
          have hst := mul_le_mul_of_nonneg_left heul hmult_nn
          rw [← hheq] at *; linarith only [hinv.ineq, hst]) hrun
  simp only [nat_beq_false hk19, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases hk20 : kind = 20
  · subst hk20; simp only [Nat.beq_refl, ↓reduceIte] at hrun
    set hi := Nat.shiftRight arg 4; set j := Nat.land arg 15
    cases hg : azGetOpt P.holes hi with
    | none => rw [hg] at hrun; cases hrun
    | some h =>
      rw [hg] at hrun; dsimp only at hrun; obtain ⟨hhi, hheq⟩ := azGetOpt_eq_some hg
      rw [show listLenAux h 0 = h.length by simpa using listLenAux_nat_eq h 0] at hrun
      by_cases hj : j < h.length
      · rw [ite_eq_left (Nat.blt_eq.mpr hj)] at hrun
        rw [azGetNat_eq_getElem (by omega : hi < m.hOff.length), azGetNat_eq_getElem hj] at hrun
        set off := m.hOff[hi]'(by omega); set v := h[j]'hj
        have hv_lt : v < P.nv := (C.hvh_s h (hheq ▸ List.getElem_mem hhi)).2.2 v (List.getElem_mem
          hj)
        have h_off_lt : off + j < m.nhv := by
          have := hoff_lt_h hi hhi (by omega)
          rw [hheq] at this
          omega
        obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
        simp only [azAddSlot_snd, azSC] at hP_lt hN_lt
        simp only [azSC] at hrun
        obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.rhBase + off + j) (val := mult * 1000000) (x :=
          x) hinv.sP (by omega) hP_lt
        obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.ahBase + off + j) (val := mult * 1000000) (x :=
          x) hinv.sN (by omega) (by omega)
        obtain ⟨hN2, hdN2⟩ := azSlots_add (col := m.yBase + v) (val := mult * 287515) (x := x) hN1
          (by omega) (by rw [azAddSlot_snd]; omega)
        have hbd := (azHoleDartSum_bounds_t9 ht.1 W C.hperm_u C.hnd_H (by omega : hi <
          H_faces.length) (mem_vertsF_of_lt_nv hemb hv_lt) (hH_cov hi hhi (by omega) v (by
            rw [hheq]
            exact List.getElem_mem hj))).2.2.2.2.1
        obtain ⟨h_ah, h_rh⟩ :
            x (m.ahBase + off + j) = azHoleDartSum W.a (H_faces[hi]'(by omega)) (φ v) ∧
            x (m.rhBase + off + j) = azHoleDartSum W.r (H_faces[hi]'(by omega)) (φ v) :=
          azHoleSlotValues C hhi (by omega) (show hi < m.hOff.length by omega) hheq hj
        have hst := mul_le_mul_of_nonneg_left hbd hmult_nn
        refine hcont _ _ _ _ gp (gn + mult * 575030000000) hrun ⟨hP1, hN2, ?_⟩
        rw [hdP1, hdN2, hdN1, h_rh, h_ah, hx_y v hv_lt]; push_cast; linarith only [hinv.ineq, hst]
      · rw [ite_eq_right (by simp [Nat.blt_eq, hj])] at hrun; cases hrun
  simp only [nat_beq_false hk20, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases hk21 : kind = 21
  · subst hk21; simp only [Nat.beq_refl, ↓reduceIte] at hrun
    set hi := Nat.shiftRight arg 4; set j := Nat.land arg 15
    cases hg : azGetOpt P.holes hi with
    | none => rw [hg] at hrun; cases hrun
    | some h =>
      rw [hg] at hrun; dsimp only at hrun; obtain ⟨hhi, hheq⟩ := azGetOpt_eq_some hg
      rw [show listLenAux h 0 = h.length by simpa using listLenAux_nat_eq h 0] at hrun
      by_cases hj : j < h.length
      · rw [ite_eq_left (Nat.blt_eq.mpr hj)] at hrun
        rw [azGetNat_eq_getElem (by omega : hi < m.hOff.length), azGetNat_eq_getElem hj] at hrun
        set off := m.hOff[hi]'(by omega); set v := h[j]'hj
        have hv_lt : v < P.nv := (C.hvh_s h (hheq ▸ List.getElem_mem hhi)).2.2 v (List.getElem_mem
          hj)
        have h_off_lt : off + j < m.nhv := by
          have := hoff_lt_h hi hhi (by omega)
          rw [hheq] at this
          omega
        obtain ⟨hP_lt, hN_lt⟩ := hlt_cont _ _ _ _ _ _ hrun
        simp only [azAddSlot_snd, azSC] at hP_lt hN_lt
        simp only [azSC] at hrun
        obtain ⟨hN1, hdN1⟩ := azSlots_add (col := m.rhBase + off + j) (val := mult * 1000000) (x :=
          x) hinv.sN (by omega) hN_lt
        obtain ⟨hP1, hdP1⟩ := azSlots_add (col := m.ahBase + off + j) (val := mult * 1000000) (x :=
          x) hinv.sP (by omega) (by omega)
        obtain ⟨hP2, hdP2⟩ := azSlots_add (col := m.yBase + v) (val := mult * 2120330) (x := x) hP1
          (by omega) (by rw [azAddSlot_snd]; omega)
        have hbd := (azHoleDartSum_bounds_t9 ht.1 W C.hperm_u C.hnd_H (by omega : hi <
          H_faces.length) (mem_vertsF_of_lt_nv hemb hv_lt) (hH_cov hi hhi (by omega) v (by
            rw [hheq]
            exact List.getElem_mem hj))).2.2.2.2.2
        obtain ⟨h_ah, h_rh⟩ :
            x (m.ahBase + off + j) = azHoleDartSum W.a (H_faces[hi]'(by omega)) (φ v) ∧
            x (m.rhBase + off + j) = azHoleDartSum W.r (H_faces[hi]'(by omega)) (φ v) :=
          azHoleSlotValues C hhi (by omega) (show hi < m.hOff.length by omega) hheq hj
        have hst := mul_le_mul_of_nonneg_left hbd hmult_nn
        refine hcont _ _ _ _ (gp + mult * 4240660000000) gn hrun ⟨hP2, hN1, ?_⟩
        rw [hdP2, hdP1, hdN1, h_rh, h_ah, hx_y v hv_lt]; push_cast; linarith only [hinv.ineq, hst]
      · rw [ite_eq_right (by simp [Nat.blt_eq, hj])] at hrun; cases hrun
  simp only [nat_beq_false hk21, Bool.false_eq_true, ↓reduceIte] at hrun
  simp only [nat_beq_false hk22, Bool.false_eq_true, ↓reduceIte] at hrun

private theorem azApplyRow_sound {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) (W : AzimTauWitness L)
    {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {H_faces : List (List (List ℕ))}
    {H_int : List (List ℕ)} (hH_len : H_faces.length = P.holes.length)
    (hI_len : H_int.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten) (hI_nd : H_int.flatten.Nodup)
    (hI_disj : ∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x) (hI_eul : ∀ (j : ℕ)
    (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length),
    ((H_faces[j]'hj').map (fun F => F.length - 2)).sum = ((P.holes[j]'hj).length - 2) + 2 *
    (H_int[j]'hj'').length) (hH_cov : ∀ (j : ℕ) (hj : j < P.holes.length)
    (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj → ∃ F ∈ H_faces[j]'hj', φ v ∈ F) (hH_own
    : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
    H_faces[j]'hj' → ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) (hH_vert : ∀ (j : ℕ)
    (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j < H_int.length) (F : List ℕ), F
    ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
    (hvf : azValidFinals P.nv P.finals = true) (hvh : azValidHoles P.nv P.holes = true)
    {kind arg mult aP aN tP tN gp gn : ℕ} {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hinv : AzInv
    ((azBuildMeta maxFace P).rhBase + (azBuildMeta maxFace P).nhv)
    (azColVal P (azBuildMeta maxFace P) H_faces H_int W φ) aP aN tP tN gp gn) (hlt_cont : ∀ aP'
    aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN' < 2 ^ 64) (hcont
    : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → AzInv
    ((azBuildMeta maxFace P).rhBase + (azBuildMeta maxFace P).nhv)
    (azColVal P (azBuildMeta maxFace P) H_faces H_int W φ) aP' aN' tP' tN' gp' gn' → False)
    (hrun : azApplyRow P (azBuildMeta maxFace P) kind arg mult aP aN tP tN gp gn cont = true) :
    False := by
  set m := azBuildMeta maxFace P
  obtain ⟨h_nv, h_nf, h_nh, h_ne, h_nd, h_nhv, h_khB, h_yB, h_eB, h_afB, h_rfB, h_ahB, h_rhB, h_eff,
    h_foL, h_hoL, h_foE, h_hoE⟩ :
      m.nv = P.nv ∧ m.nf = P.finals.length ∧ m.nh = P.holes.length ∧ m.ne = P.nv * (P.nv - 1) / 2 ∧
      m.nd = (P.finals.map List.length).sum ∧ m.nhv = (P.holes.map List.length).sum ∧
      m.khBase = m.nf + m.nh ∧ m.yBase = m.khBase + m.nh ∧ m.eBase = m.yBase + m.nv ∧
      m.afBase = m.eBase + m.ne ∧ m.rfBase = m.afBase + m.nd ∧ m.ahBase = m.rfBase + m.nd ∧
      m.rhBase = m.ahBase + m.nhv ∧ m.effMaxF = effSplitMaxFaceS7 maxFace (faceSqSum P.finals) ∧
      m.fOff.length = P.finals.length ∧ m.hOff.length = P.holes.length ∧
      (∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' = ((P.finals.take
        i).map List.length).sum) ∧
      (∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' = ((P.holes.take
        i).map List.length).sum) :=
    azMeta_eqs (maxFace := maxFace) (P := P)
  have hperm_u : ∀ F ∈ H_faces.flatten, F ∈ L := fun F hF => (mem_unplacedFaces_iff.mp
    (hH_perm.symm.subset hF)).1
  have hnd_H : (H_faces.flatten.flatMap listPairs).Nodup := by
    have hnd_L := (((perm_L_finals_unplaced hUniq hemb).trans (List.Perm.append_left _
      hH_perm)).flatMap fun _ _ => List.Perm.refl _).nodup_iff.mp hL.1
    rw [List.flatMap_append] at hnd_L; exact (List.nodup_append.mp hnd_L).2.1
  have hoff_lt_f : ∀ i (hi : i < P.finals.length) (hi' : i < m.fOff.length), m.fOff[i]'hi' +
    (P.finals[i]'hi).length ≤ m.nd := by
    intro i hi hi'; rw [h_foE i hi hi', h_nd]
    conv_rhs => rw [← List.take_append_drop i P.finals, List.drop_eq_getElem_cons hi,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  have hoff_lt_h : ∀ i (hi : i < P.holes.length) (hi' : i < m.hOff.length), m.hOff[i]'hi' +
    (P.holes[i]'hi).length ≤ m.nhv := by
    intro i hi hi'; rw [h_hoE i hi hi', h_nhv]
    conv_rhs => rw [← List.take_append_drop i P.holes, List.drop_eq_getElem_cons hi,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  have C : AzRowCtx maxFace hL W P φ H_faces H_int m := {
    hm_def := rfl, h_nv := h_nv, h_nf := h_nf, h_nh := h_nh, h_ne := h_ne, h_nd := h_nd,
      h_nhv := h_nhv,
    h_khB := h_khB, h_yB := h_yB, h_eB := h_eB, h_afB := h_afB, h_rfB := h_rfB, h_ahB := h_ahB,
      h_rhB := h_rhB,
    h_eff := h_eff, h_foL := h_foL, h_hoL := h_hoL, h_foE := h_foE, h_hoE := h_hoE,
    hoff_lt_f := hoff_lt_f, hoff_lt_h := hoff_lt_h,
    hx_τf := fun i hi => by simp only [azColVal, show i < m.nf by omega, ↓reduceIte, list_getD_eq _
      _ hi],
    hx_τh := fun i hi hiH => by simp only [azColVal, show ¬(m.nf + i < m.nf) by omega, show m.nf + i
      < m.khBase by omega, ↓reduceIte, Nat.add_sub_cancel_left, list_getD_eq _ _ hiH],
    hx_kh := fun i hi hiI => by simp only [azColVal, show ¬(m.khBase + i < m.nf) by omega, show
      ¬(m.khBase + i < m.khBase) by omega, show m.khBase + i < m.yBase by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, list_getD_eq _ _ hiI],
    hx_y := fun v hv => by simp only [azColVal, show ¬(m.yBase + v < m.nf) by omega, show ¬(m.yBase
      + v < m.khBase) by omega, show ¬(m.yBase + v < m.yBase) by omega, show m.yBase + v < m.eBase
      by omega, ↓reduceIte, Nat.add_sub_cancel_left, azYVal, ite_eq_left (W.hy_bounds (φ v)
      (mem_vertsF_of_lt_nv hemb hv))],
    hx_e := fun F hFL u v hu hv hne hd => by
      have hlt := azEIdx_lt hu hv hne
      simp only [azColVal, show ¬(m.eBase + azEIdx u v < m.nf) by omega, show ¬(m.eBase + azEIdx u v
        < m.khBase) by omega, show ¬(m.eBase + azEIdx u v < m.yBase) by omega, show ¬(m.eBase +
        azEIdx u v < m.eBase) by omega, show m.eBase + azEIdx u v < m.afBase by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact azEdgeVal_eq W φ (by omega) (by omega) hne (W.he_bounds F hFL _ hd),
    hx_af := fun fi hfi j hj => by
      set off := ((P.finals.take fi).map List.length).sum
      have hlt : off + j < m.nd := by
        have := hoff_lt_f fi hfi (by omega)
        rw [h_foE fi hfi (by omega)] at this
        omega
      simp only [azColVal, show ¬(m.afBase + off + j < m.nf) by omega, show ¬(m.afBase + off + j <
        m.khBase) by omega, show ¬(m.afBase + off + j < m.yBase) by omega, show ¬(m.afBase + off + j
        < m.eBase) by omega, show ¬(m.afBase + off + j < m.afBase) by omega, show m.afBase + off + j
        < m.rfBase by omega, ↓reduceIte]
      rw [show m.afBase + off + j - m.afBase = off + j by omega]; exact azDartValFrom_off W.a φ
        P.finals fi hfi j hj,
    hx_rf := fun fi hfi j hj => by
      set off := ((P.finals.take fi).map List.length).sum
      have hlt : off + j < m.nd := by
        have := hoff_lt_f fi hfi (by omega)
        rw [h_foE fi hfi (by omega)] at this
        omega
      simp only [azColVal, show ¬(m.rfBase + off + j < m.nf) by omega, show ¬(m.rfBase + off + j <
        m.khBase) by omega, show ¬(m.rfBase + off + j < m.yBase) by omega, show ¬(m.rfBase + off + j
        < m.eBase) by omega, show ¬(m.rfBase + off + j < m.afBase) by omega, show ¬(m.rfBase + off +
        j < m.rfBase) by omega, show m.rfBase + off + j < m.ahBase by omega, ↓reduceIte]
      rw [show m.rfBase + off + j - m.rfBase = off + j by omega]; exact azDartValFrom_off W.r φ
        P.finals fi hfi j hj,
    hx_ah := fun hi hhi hiH j hj => by
      set off := ((P.holes.take hi).map List.length).sum
      have hlt : off + j < m.nhv := by
        have := hoff_lt_h hi hhi (by omega)
        rw [h_hoE hi hhi (by omega)] at this
        omega
      simp only [azColVal, show ¬(m.ahBase + off + j < m.nf) by omega, show ¬(m.ahBase + off + j <
        m.khBase) by omega, show ¬(m.ahBase + off + j < m.yBase) by omega, show ¬(m.ahBase + off + j
        < m.eBase) by omega, show ¬(m.ahBase + off + j < m.afBase) by omega, show ¬(m.ahBase + off +
        j < m.rfBase) by omega, show ¬(m.ahBase + off + j < m.ahBase) by omega, show m.ahBase + off
        + j < m.rhBase by omega, ↓reduceIte]
      rw [show m.ahBase + off + j - m.ahBase = off + j by omega]; exact azHoleValFrom_off W.a φ
        P.holes H_faces hH_len hi hhi j hj,
    hx_rh := fun hi hhi hiH j hj => by
      set off := ((P.holes.take hi).map List.length).sum
      have hlt : off + j < m.nhv := by
        have := hoff_lt_h hi hhi (by omega)
        rw [h_hoE hi hhi (by omega)] at this
        omega
      simp only [azColVal, show ¬(m.rhBase + off + j < m.nf) by omega, show ¬(m.rhBase + off + j <
        m.khBase) by omega, show ¬(m.rhBase + off + j < m.yBase) by omega, show ¬(m.rhBase + off + j
        < m.eBase) by omega, show ¬(m.rhBase + off + j < m.afBase) by omega, show ¬(m.rhBase + off +
        j < m.rfBase) by omega, show ¬(m.rhBase + off + j < m.ahBase) by omega, show ¬(m.rhBase +
        off + j < m.rhBase) by omega, ↓reduceIte]
      rw [show m.rhBase + off + j - m.rhBase = off + j by omega]; exact azHoleValFrom_off W.r φ
        P.holes H_faces hH_len hi hhi j hj,
    hsum_L_split := fun g v => by
      have hp := (((perm_L_finals_unplaced hUniq hemb).trans (List.Perm.append_left _
        hH_perm)).flatMap fun (F : List ℕ) _ => List.Perm.refl (listPairs F)).filter (fun (d : ℕ ×
        ℕ) => Nat.beq d.1 (φ v))
      rw [(hp.map g).sum_eq, List.flatMap_append, List.filter_append, List.map_append,
        List.sum_append],
    hclosed_type := fun v hv h0 => by
      have hsplit := facesAtF_perm_split hUniq hemb hv
      rw [(vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv).2 h0,
        List.append_nil] at hsplit
      have hc_eq : vCountFinals P v = ⟨(P.finals.filter fun f => decide (v ∈ f ∧ f.length =
        3)).length, (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 4)).length,
          (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 5)).length,
          (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 6)).length⟩ := by
        simpa [vCountFinals] using vCountFinalsAux_eq v P.finals 0 0 0 0
      have hfk : ∀ k, (((facesAtF L (φ v)).filter fun F => Nat.beq F.length k).length) =
        (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length := fun k => by
        rw [(hsplit.filter _).length_eq, List.filter_map, List.length_map, List.filter_filter]
        congr 1
        have hcg : ∀ (l : List (List ℕ)), (∀ f ∈ l, f ∈ P.finals) → l.filter (fun a => ((fun F =>
          Nat.beq F.length k) ∘ faceOfFinal P L φ) a && decide (v ∈ a)) = l.filter (fun f => decide
          (v ∈ f ∧ f.length = k)) := by
          intro l; induction l with | nil => intros; rfl | cons a as ih =>
            intro hl; simp only [List.filter_cons, Function.comp_apply, length_faceOfFinal hemb (hl
              a List.mem_cons_self)]
            have hih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)); simp only
              [Function.comp_apply] at hih
            by_cases h1 : a.length = k <;> by_cases h2 : v ∈ a <;> simp [h1, h2, Nat.beq_eq,
              Bool.false_eq_true, hih]
        exact hcg P.finals (fun _ h => h)
      have h56 : exceptF L (φ v) = ((facesAtF L (φ v)).filter fun F => Nat.beq F.length 5).length +
        ((facesAtF L (φ v)).filter fun F => Nat.beq F.length 6).length := by
        unfold exceptF
        have haux : ∀ (l : List (List ℕ)), (∀ F ∈ l, 3 ≤ F.length ∧ F.length ≤ 6) → (l.filter fun F
          => Nat.ble 5 F.length).length = (l.filter fun F => Nat.beq F.length 5).length + (l.filter
          fun F => Nat.beq F.length 6).length := by
          intro l; induction l with | nil => intros; simp | cons F Fs ih =>
            intro hl; obtain ⟨h3, h6⟩ := hl F List.mem_cons_self; have hih := ih (fun G hG => hl G
              (List.mem_cons_of_mem _ hG))
            have hk : F.length = 3 ∨ F.length = 4 ∨ F.length = 5 ∨ F.length = 6 := by omega
            rcases hk with h | h | h | h <;> simp [h, hih] <;> omega
        exact haux (facesAtF L (φ v)) (fun F hF => ht.1 F (List.mem_filter.mp hF).1)
      rw [vertextypeF, hc_eq]; unfold triF quadF; rw [hfk 3, hfk 4, h56, hfk 5, hfk 6],
    hperm_u := hperm_u, hnd_H := hnd_H, hvf_s := azValidFinals_spec hvf, hvh_s := azValidHoles_spec
      hvh }
  cases hm0 : Nat.beq mult 0 with
  | true => unfold azApplyRow at hrun; rw [hm0] at hrun; cases hrun
  | false =>
    by_cases h03 : kind ≤ 3
    · exact azRow_k0_3 hemb hH_len hH_own C h03 hm0 hinv hlt_cont hcont hrun
    · by_cases h4 : kind = 4
      · subst h4
        exact azRow_k4 hUniq hGN hRest ht hmaxF hemb hH_len hH_perm hH_own C hm0 hinv
          hlt_cont hcont hrun
      · by_cases h56 : kind = 5 ∨ kind = 6
        · exact azRow_k5_6 hUniq hGN hRest ht hmaxF hemb C h56 hm0 hinv hlt_cont hcont hrun
        · by_cases h78 : kind = 7 ∨ kind = 8
          · exact azRow_k7_8 ht hemb C h78 hm0 hinv hlt_cont hcont hrun
          · by_cases h918 : 9 ≤ kind ∧ kind ≤ 18
            · exact azRow_k9_18 ht hemb C h918.1 h918.2 hm0 hinv hlt_cont hcont hrun
            · exact azRow_k19_22 hUniq ht hemb hH_len hI_len hH_perm hI_nd hI_disj hI_eul hH_cov
                hH_vert C (by omega) hm0 hinv hlt_cont hcont hrun

/-! ## §3 Stream Induction & Top-Level `pruneAzimTauS7A_sound` -/

private theorem azRunStream_mono {fuel : ℕ} {P : PeelState} {m : AzMeta} {D mb mMask stream aP aN tP
  tN gp gn : ℕ}
    (hrun : azRunStream fuel P m D mb mMask stream aP aN tP tN gp gn = true) :
    tP < 2 ^ 64 ∧ tN < 2 ^ 64 := by
  induction fuel generalizing stream aP aN tP tN gp gn with
  | zero =>
    unfold azRunStream at hrun
    split_ifs at hrun
    unfold azFinish at hrun
    simp only [Bool.and_eq_true, Nat.ble_eq, azLim64_eq] at hrun
    split_ifs at hrun with hlim
    exact ⟨by omega, by omega⟩
  | succ fuel ih =>
    unfold azRunStream at hrun
    by_cases hs : stream = 0
    · simp only [Nat.beq_eq.mpr hs, ↓reduceIte] at hrun
      unfold azFinish at hrun
      simp only [Bool.and_eq_true, Nat.ble_eq, azLim64_eq] at hrun
      split_ifs at hrun with hlim
      exact ⟨by omega, by omega⟩
    · have hb : Nat.beq stream 0 = false := nat_beq_false hs
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
      exact azApplyRow_mono (fun _ _ _ _ _ _ hh => ih hh) hrun
where
  bool_ite_imp {c t e : Bool} {P : Prop}
      (ht : c = true → t = true → P) (he : c = false → e = true → P)
      (h : (if c = true then t else e) = true) : P := by
    cases c
    · exact he rfl h
    · exact ht rfl h
  bool_ite_f {c t : Bool} {P : Prop}
      (ht : c = true → t = true → P)
      (h : (if c = true then t else false) = true) : P := by
    cases c
    · cases h
    · exact ht rfl h
  azApplyRow_mono {P : PeelState} {m : AzMeta} {kind arg mult aP aN tP tN gp gn : ℕ}
      {cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
      (hcont : ∀ aP' aN' tP' tN' gp' gn', cont aP' aN' tP' tN' gp' gn' = true → tP' < 2 ^ 64 ∧ tN' <
        2 ^ 64)
      (hrun : azApplyRow P m kind arg mult aP aN tP tN gp gn cont = true) :
      tP < 2 ^ 64 ∧ tN < 2 ^ 64 := by
    have hsl : ∀ {a t c v}, (azAddSlot a t c v).2 < 2 ^ 64 → t < 2 ^ 64 := fun hh =>
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hh
    unfold azApplyRow at hrun
    refine bool_ite_imp (fun _ h => by cases h) (fun _ h => ?_) hrun
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 0 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ hh =>
        azAccumHolesV_mono m 0 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ h2 hh2 =>
          by exact bool_ite_f (fun _ hh => hcont _ _ _ _ _ _ hh) hh2) hh) h) h) (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 1 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ hh =>
        azAccumHolesV_mono m 1 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ h2 hh2 =>
          by exact bool_ite_f (fun _ hh => hcont _ _ _ _ _ _ hh) hh2) hh) h) h) (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 2 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ hh =>
        azAccumHolesV_mono m 2 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ h2 hh2 =>
          bool_ite_f (fun _ hh => by
            obtain ⟨hhP, hhN⟩ := hcont _ _ _ _ _ _ hh
            exact ⟨hhP, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hhN⟩) hh2) hh) h) h)
      (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 3 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ hh =>
        azAccumHolesV_mono m 3 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ h2 hh2 =>
          bool_ite_f (fun _ hh => by
            obtain ⟨hhP, hhN⟩ := hcont _ _ _ _ _ _ hh
            exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hhP, hhN⟩) hh2) hh) h) h)
      (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 4 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ hh =>
        azAccumHolesV_mono m 4 arg mult P.holes m.hOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ hh2 =>
          hcont _ _ _ _ _ _ hh2) hh) h) h) h) (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 5 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ h2 hh2 =>
        by exact bool_ite_f (fun _ hh => hcont _ _ _ _ _ _ hh) hh2) h) h) h) (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => bool_ite_f (fun _ h => bool_ite_f (fun _ h =>
      azAccumFinalsV_mono m 6 arg mult P.finals m.fOff 0 _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ h2 hh2 =>
        by exact bool_ite_f (fun _ hh => hcont _ _ _ _ _ _ hh) hh2) h) h) h) (fun _ h => ?_) h
    refine bool_ite_imp (fun _ h => ?_) (fun _ h => ?_) h
    · cases hg : azGetOpt P.finals arg with | none => rw [hg] at h; cases h | some f =>
        rw [hg] at h; dsimp only at h
        have h1 := azAddRangeP_mono_other (tOther := (azAddSlot aP tP arg (Nat.mul mult azSC)).2)
          (fun _ _ hh => (hcont _ _ _ _ _ _ hh).1) h
        have h2 := azAddRangeP_mono (fun _ _ hh => (hcont _ _ _ _ _ _ hh).2) h
        exact ⟨hsl h1, h2.1⟩
    refine bool_ite_imp (fun _ h => ?_) (fun _ h => ?_) h
    · cases hg : azGetOpt P.finals arg with | none => rw [hg] at h; cases h | some f =>
        rw [hg] at h; dsimp only at h
        have h1 := azAddRangeP_mono_other (tOther := (azAddSlot aN tN arg (Nat.mul mult azSC)).2)
          (fun _ _ hh => (hcont _ _ _ _ _ _ hh).2) h
        have h2 := azAddRangeP_mono (fun _ _ hh => (hcont _ _ _ _ _ _ hh).1) h
        exact ⟨h2.1, hsl h1⟩
    refine bool_ite_imp (fun _ h => ?_) (fun _ h => ?_) h
    · dsimp only at h
      cases hg : azGetOpt P.finals (Nat.shiftRight arg 3) with
      | none => rw [hg] at h; cases h
      | some f =>
        rw [hg] at h
        refine bool_ite_f (fun _ h => ?_) h
        unfold azApplyFaceRow at h
        have hslot : ∀ {c : Bool} {t : Bool}, (if c = true then t else false) = true → t = true :=
          fun {c _} hh => by
            cases c
            · cases hh
            · exact hh
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        refine bool_ite_imp ?_ (fun _ h => ?_) h
        · intro _ h
          cases hf : Nat.beq (listLenAux f 0) 3 <;> rw [hf] at h
          all_goals
            obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ h
            simp only [nat_add_eq'] at h1 h2
            exact ⟨by omega, by omega⟩
        refine bool_ite_imp ?_ (fun _ h => ?_) h
        · intro _ h
          cases hf : Nat.beq (listLenAux f 0) 3 <;> rw [hf] at h
          all_goals
            obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ h
            simp only [nat_add_eq'] at h1 h2
            exact ⟨by omega, by omega⟩
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        refine bool_ite_imp (fun _ h => by
          obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
          simp only [nat_add_eq'] at h1 h2
          exact ⟨by omega, by omega⟩) (fun _ h => ?_) h
        obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ (hslot h)
        simp only [nat_add_eq'] at h1 h2
        exact ⟨by omega, by omega⟩
    refine bool_ite_imp (fun _ h => ?_) (fun _ h => ?_) h
    · cases hg : azGetOpt P.holes arg with | none => rw [hg] at h; cases h | some h' =>
        rw [hg] at h; dsimp only at h
        have h1 := azAddRangeP_mono_other (tOther := (azAddSlot (azAddSlot aP tP (Nat.add m.nf arg)
          (Nat.mul mult azSC)).1 (azAddSlot aP tP (Nat.add m.nf arg) (Nat.mul mult azSC)).2 (Nat.add
          m.khBase arg) (Nat.mul mult azTwoS0Hi)).2) (fun _ _ hh => (hcont _ _ _ _ _ _ hh).1) h
        have h2 := azAddRangeP_mono (fun _ _ hh => (hcont _ _ _ _ _ _ hh).2) h
        exact ⟨hsl (hsl h1), h2.1⟩
    refine bool_ite_imp (fun _ h => ?_) (fun _ h => ?_) h
    · dsimp only at h
      cases hg : azGetOpt P.holes (Nat.shiftRight arg 4) with
      | none => rw [hg] at h; cases h
      | some h' =>
        rw [hg] at h
        exact bool_ite_f (fun _ h => by obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ h; exact ⟨hsl h1, hsl
          (hsl h2)⟩) h
    refine bool_ite_imp (fun _ h => ?_) (fun _ h => ?_) h
    · dsimp only at h
      cases hg : azGetOpt P.holes (Nat.shiftRight arg 4) with
      | none => rw [hg] at h; cases h
      | some h' =>
        rw [hg] at h
        exact bool_ite_f (fun _ h => by obtain ⟨h1, h2⟩ := hcont _ _ _ _ _ _ h; exact ⟨hsl (hsl h1),
          hsl h2⟩) h
    refine bool_ite_f (fun _ h => bool_ite_f (fun _ h => by
      have h2 := azAddRangeP_mono (fun _ _ hh => (hcont _ _ _ _ _ _ hh).2) h
      have h1 := azAddRangeP_mono_other (tOther := tP) (fun _ _ hh => (hcont _ _ _ _ _ _ hh).1) h
      exact ⟨h1, h2.1⟩) h) h

private theorem azRunStream_sound {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (W : AzimTauWitness L) {P : PeelState} {φ : ℕ → ℕ}
    (hemb : Embeds P L hL φ) {H_faces : List (List (List ℕ))} {H_int : List (List ℕ)}
    (hH_len : H_faces.length = P.holes.length)
    (hI_len : H_int.length = P.holes.length)
    (hH_perm : (unplacedFaces P φ L).Perm H_faces.flatten)
    (hI_nd : H_int.flatten.Nodup)
    (hI_disj : ∀ x ∈ H_int.flatten, x ∈ vertsF L ∧ ∀ v < P.nv, φ v ≠ x)
    (hI_eul : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j <
        H_int.length),
      ((H_faces[j]'hj').map (fun F => F.length - 2)).sum =
        ((P.holes[j]'hj).length - 2) + 2 * (H_int[j]'hj'').length)
    (hH_cov : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ),
      v ∈ P.holes[j]'hj → ∃ F ∈ H_faces[j]'hj', φ v ∈ F)
    (hH_own : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ),
      F ∈ H_faces[j]'hj' → ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj)
    (hH_vert : ∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (hj'' : j <
      H_int.length)
      (F : List ℕ), F ∈ H_faces[j]'hj' → ∀ x ∈ F, x ∈ (P.holes[j]'hj).map φ ∨ x ∈ H_int[j]'hj'')
    (hnd_H : (H_faces.flatten.flatMap listPairs).Nodup)
    (hvf : azValidFinals P.nv P.finals = true)
    (hvh : azValidHoles P.nv P.holes = true)
    {D mb mMask : ℕ} (hD : 0 < D) :
    ∀ (fuel stream aP aN tP tN gp gn : ℕ),
      AzInv ((azBuildMeta maxFace P).rhBase + (azBuildMeta maxFace P).nhv)
        (azColVal P (azBuildMeta maxFace P) H_faces H_int W φ) aP aN tP tN gp gn →
      azRunStream fuel P (azBuildMeta maxFace P) D mb mMask stream aP aN tP tN gp gn = true →
      False := by
  intro fuel; induction fuel with
  | zero =>
    intro stream aP aN tP tN gp gn hinv hrun
    unfold azRunStream at hrun
    by_cases hs : stream = 0
    · simp only [Nat.beq_eq.mpr hs, ↓reduceIte] at hrun
      exact azFinish_sound hL hUniq ht.1 W hemb hH_len hI_len hH_perm hH_cov hnd_H hD hinv hrun
    · have hb : Nat.beq stream 0 = false := nat_beq_false hs
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
  | succ fuel ih =>
    intro stream aP aN tP tN gp gn hinv hrun
    unfold azRunStream at hrun
    by_cases hs : stream = 0
    · simp only [Nat.beq_eq.mpr hs, ↓reduceIte] at hrun
      exact azFinish_sound hL hUniq ht.1 W hemb hH_len hI_len hH_perm hH_cov hnd_H hD hinv hrun
    · have hb : Nat.beq stream 0 = false := nat_beq_false hs
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
      exact azApplyRow_sound hUniq hGN hRest ht hmaxF W hemb hH_len hI_len hH_perm hI_nd hI_disj
        hI_eul hH_cov hH_own hH_vert hvf hvh hinv
        (fun _ _ _ _ _ _ hh => azRunStream_mono hh)
        (fun _ _ _ _ _ _ hh hinv' => ih _ _ _ _ _ _ _ hinv' hh) hrun

/-- **Main Soundness Theorem for `pruneAzimTauS7A` (`tag = 5, D = 0`)**:
If `pruneAzimTauS7A maxFace P payload = true`, no `tameTightS7_fgraph` graph `L` with an
`AzimTauWitness L` can contain an embedding of `P`. -/
theorem pruneAzimTauS7A_sound {maxFace : ℕ} {P : PeelState} {payload : ℕ}
    (hok : pruneAzimTauS7A maxFace P payload = true)
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (W : AzimTauWitness L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    False := by
  unfold pruneAzimTauS7A at hok
  dsimp only at hok
  split_ifs at hok with hcond
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, azValidState] at hcond
  obtain ⟨⟨⟨hD, _⟩, _⟩, hvf, hvh⟩ := hcond
  obtain ⟨H_faces, H_int, hH_len, hI_len, hH_perm, hI_nd, hI_disj, hI_eul, hH_cov, hH_own, hH_vert⟩
    :=
    hole_partition_euler_of_embeds hUniq hGN hRest ht.2.1 hmaxF hemb
  have hnd_H : (H_faces.flatten.flatMap listPairs).Nodup := by
    have hpm_u := (perm_L_finals_unplaced hUniq hemb).trans (List.Perm.append_left _ hH_perm)
    have hnd_L := (hpm_u.flatMap fun _ _ => List.Perm.refl _).nodup_iff.mp hL.1
    rw [List.flatMap_append] at hnd_L
    exact (List.nodup_append.mp hnd_L).2.1
  exact azRunStream_sound hUniq hGN hRest ht hmaxF W hemb hH_len hI_len hH_perm hI_nd hI_disj
    hI_eul hH_cov hH_own hH_vert hnd_H hvf.2 hvh hD 1024 _ 0 0 0 0 0 0 (azInv_zero _ _) hok

end Kepler.Graphs.StaticCert
