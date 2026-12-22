/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7Base
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7Kernel

/-!
# Sound S7

Pure-Additive Soundness of the Pure-Kernel `StaticPeel` S7 Iso-DAG Checker (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.SoundS7`).

  Proves `checkPackedStaticDagS7_sound` and `checkPackedStaticDagS7_sound_arch` for ALL
  `maxFace ≤ 6` (`Tri`, `Quad`, `Pent`, `Hex`) with ZERO edits to `Defs`, `Checker`, `Sound`,
  `SoundMirror`, `SoundFastEq`, `TriCert*`, or `QuadCert*`.
  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §4 `placedFaceSq` (All `3..6`), Closed `Tri`/`TQ` Excess, & S7 Pruners -/

private theorem placedFaceSq_eq_s7 {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (ht9 : tame9aF L) {v : ℕ} :
    placedFaceSq (vCountFinals P v) =
      ((P.finals.filter fun f => decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
  have haux : ∀ (fs : List (List ℕ)), (∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6) →
      placedFaceSq (vCountFinalsAux v fs 0 0 0 0) =
        ((fs.filter fun f => decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
    intro fs hfs
    rw [vCountFinalsAux_eq]; simp only [Nat.zero_add, placedFaceSq]
    have hsq3 : squanderFace 3 = 0 := rfl
    have hsq4 : squanderFace 4 = 2058 := rfl
    have hsq5 : squanderFace 5 = 4819 := rfl
    have hsq6 : squanderFace 6 = 7120 := rfl
    induction fs with
    | nil => simp
    | cons f rest ih =>
      have hih := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
      have ⟨h3, h6⟩ := hfs f List.mem_cons_self
      have hcases : f.length = 3 ∨ f.length = 4 ∨ f.length = 5 ∨ f.length = 6 := by omega
      by_cases hv : v ∈ f
      · rcases hcases with h | h | h | h <;>
          (simp [hv, h, hsq3, hsq4, hsq5, hsq6] at hih ⊢; omega)
      · simp only [List.filter_cons, hv, decide_false, Bool.false_eq_true, ↓reduceIte,
          false_and] at hih ⊢
        exact hih
  exact haux P.finals fun f hf => by
    have hFL := (faceOfFinal_spec hemb hf).1
    have hl := length_faceOfFinal hemb hf
    have h9 := ht9 _ hFL; omega

private theorem closed_vertex_counts {maxFace : ℕ} {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) (hclosed : vCountHoles P v = 0) :
    triF L (φ v) = (vCountFinals P v).t ∧
    quadF L (φ v) = (vCountFinals P v).q ∧
    exceptF L (φ v) = (vCountFinals P v).r5 + (vCountFinals P v).r6 ∧
    ((unplacedFaces P φ L).filter fun F => F.contains (φ v)) = [] := by
  have hUnil := (vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv).2 hclosed
  have hsplit := facesAtF_perm_split hUniq hemb hv
  rw [hUnil, List.append_nil] at hsplit
  have hc_eq : vCountFinals P v = ⟨(P.finals.filter fun f => decide (v ∈ f ∧ f.length = 3)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 4)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 5)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 6)).length⟩ := by
    simpa [vCountFinals] using vCountFinalsAux_eq v P.finals 0 0 0 0
  have hfilt_k : ∀ (k : ℕ),
      (((P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ)).filter fun F => Nat.beq
        F.length k).length =
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length := by
    intro k
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    have hcongr : ∀ (l : List (List ℕ)), (∀ f ∈ l, f ∈ P.finals) →
        l.filter (fun a => ((fun F => Nat.beq F.length k) ∘ faceOfFinal P L φ) a && decide (v ∈ a))
          =
        l.filter (fun f => decide (v ∈ f ∧ f.length = k)) := by
      intro l hl; induction l with
      | nil => rfl
      | cons a rest ih =>
        have ha := hl a List.mem_cons_self
        have heq : (((fun F => Nat.beq F.length k) ∘ faceOfFinal P L φ) a && decide (v ∈ a)) =
          decide (v ∈ a ∧ a.length = k) := by
          apply Bool.eq_iff_iff.mpr; simp [length_faceOfFinal hemb ha, Nat.beq_eq, and_comm]
        simp only [List.filter_cons, heq, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact hcongr P.finals (fun _ h => h)
  have ht_eq : triF L (φ v) = (vCountFinals P v).t := by
    unfold triF; rw [(hsplit.filter _).length_eq, hfilt_k 3, hc_eq]
  have hq_eq : quadF L (φ v) = (vCountFinals P v).q := by
    unfold quadF; rw [(hsplit.filter _).length_eq, hfilt_k 4, hc_eq]
  have hr5_eq : pentF L (φ v) = (vCountFinals P v).r5 := by
    unfold pentF; rw [(hsplit.filter _).length_eq, hfilt_k 5, hc_eq]
  have hr6_eq : hexF L (φ v) = (vCountFinals P v).r6 := by
    unfold hexF; rw [(hsplit.filter _).length_eq, hfilt_k 6, hc_eq]
  refine ⟨ht_eq, hq_eq, ?_, hUnil⟩
  rw [exceptF_eq_pent_add_hex L ht.1 (φ v), hr5_eq, hr6_eq]

private theorem triExcessS7_le_facesAt {maxFace : ℕ} {P : PeelState} {L : fgraph ℕ} {hL : GoodList
  L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {w : List ℕ → ℕ} (hadm : admissibleS7F w L)
    {v : ℕ} (hv : v < P.nv) (hclosed : vCountHoles P v = 0) :
    triExcessS7 (vCountFinals P v) ≤
      (((facesAtF L (φ v)).filter fun F => Nat.beq F.length 3).map w).sum := by
  have hvv : φ v ∈ vertsF L := mem_vertsF_of_lt_nv hemb hv
  obtain ⟨ht_eq, hq_eq, he_eq, _⟩ := closed_vertex_counts hUniq hGN hRest ht hmaxF hemb hv hclosed
  have hvt : vertextypeF L (φ v) = ((vCountFinals P v).t, (vCountFinals P v).q,
      (vCountFinals P v).r5 + (vCountFinals P v).r6) := by
    unfold vertextypeF; rw [ht_eq, hq_eq, he_eq]
  unfold triExcessS7
  dsimp only
  split
  · rename_i hqr
    simp only [Bool.and_eq_true, Nat.beq_eq] at hqr
    match hct : (vCountFinals P v).t with
    | 5 => exact hadm.2.2.1 (φ v) hvv (by rw [hvt, hct, hqr.1, hqr.2])
    | 2 => exact hadm.2.2.2.1.1 (φ v) hvv (by rw [hvt, hct, hqr.1, hqr.2])
    | 4 => exact hadm.2.2.2.1.2 (φ v) hvv (by rw [hvt, hct, hqr.1, hqr.2])
    | 0 | 1 | 3 | _ + 6 => exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem tqExcessS7_le_facesAt {maxFace : ℕ} {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {w : List ℕ → ℕ} (hadm : admissibleS7F w L)
    {v : ℕ} (hv : v < P.nv) (hclosed : vCountHoles P v = 0) :
    tqExcessS7 (vCountFinals P v) ≤
      (((facesAtF L (φ v)).filter fun F => Nat.ble F.length 4).map w).sum := by
  have hvv : φ v ∈ vertsF L := mem_vertsF_of_lt_nv hemb hv
  obtain ⟨ht_eq, hq_eq, he_eq, _⟩ := closed_vertex_counts hUniq hGN hRest ht hmaxF hemb hv hclosed
  have hvt : vertextypeF L (φ v) = ((vCountFinals P v).t, (vCountFinals P v).q,
      (vCountFinals P v).r5 + (vCountFinals P v).r6) := by
    unfold vertextypeF; rw [ht_eq, hq_eq, he_eq]
  unfold tqExcessS7
  dsimp only
  split
  · rename_i ht3 hq1 hr1; exact hadm.2.2.2.2.1.1 (φ v) hvv (by rw [hvt, ht3, hq1, hr1])
  · rename_i ht2 hq2 hr1; exact hadm.2.2.2.2.1.2.1 (φ v) hvv (by rw [hvt, ht2, hq2, hr1])
  · rename_i ht2 hq1 hr2; exact hadm.2.2.2.2.1.2.2 (φ v) hvv (by rw [hvt, ht2, hq1, hr2])
  · exact Nat.zero_le _

theorem pruneSingleVS7_sound {maxFace : ℕ} {P : PeelState} {v : ℕ}
    (hpr : pruneSingleVS7 maxFace P v = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  unfold pruneSingleVS7 at hpr
  by_cases hv : P.nv ≤ v
  · rw [ite_eq_left (Nat.ble_eq.mpr hv)] at hpr; exact Bool.noConfusion hpr
  · have hvb : Nat.ble P.nv v = false := by
      cases hb : Nat.ble P.nv v with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hb) hv
    rw [ite_eq_right (by rw [hvb]; simp)] at hpr
    rw [singleVScanFinals_eq] at hpr
    dsimp only at hpr
    have hble := Nat.ble_eq.mp hpr
    obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
    have hminW := minVertexWeightS7_le_facesAt hUniq hGN hRest ht hmaxF hemb hadm hw_lt (by omega :
      v < P.nv)
    have hP_part := list_perm_filter_partition (fun f => decide (v ∈ f)) P.finals
    have hfsq_split : faceSqSum P.finals =
        placedFaceSq (vCountFinals P v) +
        ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
      rw [faceSqSum_eq, (hP_part.map _).sum_eq, List.map_append, List.sum_append]
      rw [placedFaceSq_eq_s7 hemb ht.1]
    have hnotv_le : ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => squanderFace
      f.length).sum ≤
        ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => w (faceOfFinal P L φ f)).sum := by
      refine list_sum_map_le _ _ _ fun f hf => ?_
      have hfP : f ∈ P.finals := (List.mem_filter.mp hf).1
      rw [← length_faceOfFinal hemb hfP]
      exact hadm.1 _ (faceOfFinal_spec hemb hfP).1
    have hsum_L : ((facesAtF L (φ v)).map w).sum +
        ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => w (faceOfFinal P L φ f)).sum ≤
          (L.map w).sum := by
      have hpL := (perm_L_finals_unplaced hUniq hemb).map w
      have hpF := ((hP_part.map (faceOfFinal P L φ)).map w).sum_eq
      have hpAt := (facesAtF_perm_split hUniq hemb (by omega : v < P.nv)).map w
      have hpU := (list_perm_filter_partition (fun F => F.contains (φ v)) (unplacedFaces P φ L)).map
        w
      rw [hpL.sum_eq, List.map_append, List.sum_append, hpF, List.map_append, List.map_append,
        List.sum_append,
          hpU.sum_eq, List.map_append, List.sum_append, hpAt.sum_eq, List.map_append,
            List.sum_append]
      simp only [List.map_map, Function.comp_def]; omega
    have hfsq_eq : faceSqSumAux P.finals 0 = faceSqSum P.finals := rfl
    have hvcf_eq : vCountFinalsAux v P.finals 0 0 0 0 = vCountFinals P v := rfl
    rw [hfsq_eq, hvcf_eq] at hble
    omega

theorem prunePairVS7_sound {maxFace : ℕ} {P : PeelState} {u v : ℕ}
    (hpr : prunePairVS7 maxFace P u v = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  unfold prunePairVS7 at hpr
  by_cases hbad : (Nat.ble P.nv u || Nat.ble P.nv v || Nat.beq u v) = true
  · rw [ite_eq_left hbad] at hpr; exact Bool.noConfusion hpr
  · rw [ite_eq_right hbad] at hpr
    have hu_lt : u < P.nv := by
      by_contra h; apply hbad; simp [Nat.ble_eq.mpr (Nat.le_of_not_lt h)]
    have hv_lt : v < P.nv := by
      by_contra h; apply hbad; simp [Nat.ble_eq.mpr (Nat.le_of_not_lt h)]
    cases hH : pairVScanHoles u v P.holes 0 0 with
    | none => rw [hH] at hpr; exact Bool.noConfusion hpr
    | some pH =>
      rw [hH] at hpr
      cases hF : pairVScanFinals u v P.finals 0 0 0 0 0 0 0 0 0 with
      | none => rw [hF] at hpr; exact Bool.noConfusion hpr
      | some pF =>
        rw [hF] at hpr
        obtain ⟨hH_disj, rfl⟩ := pairVScanHoles_eq hH
        obtain ⟨hF_disj, rfl⟩ := pairVScanFinals_eq hF
        dsimp only at hpr
        have hble := Nat.ble_eq.mp hpr
        obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
        have hwu := minVertexWeightS7_le_facesAt hUniq hGN hRest ht hmaxF hemb hadm hw_lt hu_lt
        have hwv := minVertexWeightS7_le_facesAt hUniq hGN hRest ht hmaxF hemb hadm hw_lt hv_lt
        obtain ⟨H_faces, hlen, hperm, _, hown⟩ := hole_partition_of_embeds hUniq hGN hRest ht.2.1
          hmaxF hemb
        have hU_disj : ∀ F ∈ unplacedFaces P φ L, ¬(φ u ∈ F ∧ φ v ∈ F) := by
          intro F hFu ⟨hFu1, hFv1⟩
          obtain ⟨Lj, hLj, hFLj⟩ := List.mem_flatten.mp (hperm.subset hFu)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hLj
          have hjP : j < P.holes.length := by omega
          exact hH_disj _ (List.getElem_mem hjP) ⟨hown j hjP hj F hFLj u hu_lt hFu1, hown j hjP hj F
            hFLj v hv_lt hFv1⟩
        have hsum_U : (((unplacedFaces P φ L).filter fun F => F.contains (φ u)).map w).sum +
            (((unplacedFaces P φ L).filter fun F => F.contains (φ v)).map w).sum ≤
            ((unplacedFaces P φ L).map w).sum := by
          have haux : ∀ (l : List (List ℕ)), (∀ F ∈ l, ¬(φ u ∈ F ∧ φ v ∈ F)) →
              ((l.filter fun F => F.contains (φ u)).map w).sum +
              ((l.filter fun F => F.contains (φ v)).map w).sum ≤ (l.map w).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons F rest ih =>
              have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              by_cases huF : φ u ∈ F
              · have hvF : φ v ∉ F := fun hvF => hl F List.mem_cons_self ⟨huF, hvF⟩
                have hcu : F.contains (φ u) = true := List.contains_iff_mem.mpr huF
                have hcv : F.contains (φ v) = false := by
                  cases hb : F.contains (φ v) with
                  | false => rfl
                  | true => exact absurd (List.contains_iff_mem.mp hb) hvF
                simp only [List.filter_cons, List.map_cons, List.sum_cons, hcu, hcv, ↓reduceIte,
                  Bool.false_eq_true]; omega
              · have hcu : F.contains (φ u) = false := by
                  cases hb : F.contains (φ u) with
                  | false => rfl
                  | true => exact absurd (List.contains_iff_mem.mp hb) huF
                by_cases hvF : φ v ∈ F
                · have hcv : F.contains (φ v) = true := List.contains_iff_mem.mpr hvF
                  simp only [List.filter_cons, List.map_cons, List.sum_cons, hcu, hcv, ↓reduceIte,
                    Bool.false_eq_true]; omega
                · have hcv : F.contains (φ v) = false := by
                    cases hb : F.contains (φ v) with
                    | false => rfl
                    | true => exact absurd (List.contains_iff_mem.mp hb) hvF
                  simp only [List.filter_cons, List.map_cons, List.sum_cons, hcu, hcv,
                    Bool.false_eq_true, ↓reduceIte]; omega
          exact haux (unplacedFaces P φ L) hU_disj
        have hsum_P : faceSqSum P.finals +
            (((P.finals.filter fun f => decide (u ∈ f)).map (faceOfFinal P L φ)).map w).sum +
            (((P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ)).map w).sum ≤
            (P.finals.map fun f => w (faceOfFinal P L φ f)).sum +
              placedFaceSq (vCountFinals P u) + placedFaceSq (vCountFinals P v) := by
          rw [faceSqSum_eq, placedFaceSq_eq_s7 hemb ht.1, placedFaceSq_eq_s7 hemb ht.1]
          have haux : ∀ (fs : List (List ℕ)), (∀ f ∈ fs, f ∈ P.finals) → (∀ f ∈ fs, ¬(u ∈ f ∧ v ∈
            f)) →
              (fs.map fun f => squanderFace f.length).sum +
              (((fs.filter fun f => decide (u ∈ f)).map (faceOfFinal P L φ)).map w).sum +
              (((fs.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ)).map w).sum ≤
              (fs.map fun f => w (faceOfFinal P L φ f)).sum +
              ((fs.filter fun f => decide (u ∈ f)).map fun f => squanderFace f.length).sum +
              ((fs.filter fun f => decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
            intro fs hfs hd; induction fs with
            | nil => simp
            | cons f rest ih =>
              have hfP := hfs f List.mem_cons_self
              have hih := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x
                (List.mem_cons_of_mem _ hx))
              have hsq_le : squanderFace f.length ≤ w (faceOfFinal P L φ f) := by
                rw [← length_faceOfFinal hemb hfP]; exact hadm.1 _ (faceOfFinal_spec hemb hfP).1
              by_cases huf : u ∈ f
              · have hvf : v ∉ f := fun hvf => hd f List.mem_cons_self ⟨huf, hvf⟩
                simp only [List.filter_cons, List.map_cons, List.sum_cons, huf, hvf, decide_true,
                  decide_false, Bool.false_eq_true, ↓reduceIte]; omega
              · by_cases hvf : v ∈ f
                · simp only [List.filter_cons, List.map_cons, List.sum_cons, huf, hvf, decide_true,
                  decide_false, Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [List.filter_cons, List.map_cons, List.sum_cons, huf, hvf, decide_false,
                  Bool.false_eq_true, ↓reduceIte]; omega
          exact haux P.finals (fun _ h => h) hF_disj
        have hpL := ((perm_L_finals_unplaced hUniq hemb).map w).sum_eq
        rw [List.map_append, List.sum_append, List.map_map] at hpL
        have hpu := ((facesAtF_perm_split hUniq hemb hu_lt).map w).sum_eq
        rw [List.map_append, List.sum_append] at hpu
        have hpv := ((facesAtF_perm_split hUniq hemb hv_lt).map w).sum_eq
        rw [List.map_append, List.sum_append] at hpv
        have hfsq_eq : faceSqSumAux P.finals 0 = faceSqSum P.finals := rfl
        have hcu_eq : vCountFinalsAux u P.finals 0 0 0 0 = vCountFinals P u := rfl
        have hcv_eq : vCountFinalsAux v P.finals 0 0 0 0 = vCountFinals P v := rfl
        have hhu_eq : vCountHolesAux u P.holes 0 = vCountHoles P u := rfl
        have hhv_eq : vCountHolesAux v P.holes 0 = vCountHoles P v := rfl
        rw [hfsq_eq, hcu_eq, hcv_eq, hhu_eq, hhv_eq] at hble
        simp only [Function.comp_def] at hpL
        omega

/-! ### Multi-Kind (`All` + `Tri` + `TQ`) S7 Farkas LP Soundness -/

private def activeKindLen (kind flen : ℕ) : Bool :=
  if Nat.beq kind 0 then true
  else if Nat.beq kind 1 then Nat.beq flen 3
  else Nat.ble flen 4

private theorem dualSumOnFaceS7_eq (f : List ℕ) (flen : ℕ) (duals : List (ℕ × ℕ × ℕ)) (acc : ℕ) :
    dualSumOnFaceS7 f flen duals acc =
      acc + (duals.map fun p => if activeKindLen p.1 flen && decide (p.2.1 ∈ f) then p.2.2 else
        0).sum := by
  induction duals generalizing acc with
  | nil => simp [dualSumOnFaceS7]
  | cons p rest ih =>
    rcases p with ⟨kind, v, y⟩
    unfold dualSumOnFaceS7
    change (if activeKindLen kind flen && natContains v f then _ else _) = _
    have hnc : natContains v f = decide (v ∈ f) := by
      apply Bool.eq_iff_iff.mpr; simp [natContains_eq]
    rw [hnc]
    by_cases ha : (activeKindLen kind flen && decide (v ∈ f)) = true
    · rw [ite_eq_left ha, ih]; simp only [List.map_cons, List.sum_cons, ha, ↓reduceIte]; omega
    · have haf : (activeKindLen kind flen && decide (v ∈ f)) = false := Bool.eq_false_iff.mpr ha
      rw [ite_eq_right ha, ih]; simp only [List.map_cons, List.sum_cons, haf, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add]

private theorem dualSumOnHoleS7_eq (h : List ℕ) (duals : List (ℕ × ℕ × ℕ)) (acc : ℕ) :
    dualSumOnHoleS7 h duals acc =
      acc + (duals.map fun p => if Nat.beq p.1 0 && decide (p.2.1 ∈ h) then p.2.2 else 0).sum := by
  induction duals generalizing acc with
  | nil => simp [dualSumOnHoleS7]
  | cons p rest ih =>
    rcases p with ⟨kind, v, y⟩
    unfold dualSumOnHoleS7
    have hnc : natContains v h = decide (v ∈ h) := by
      apply Bool.eq_iff_iff.mpr; simp [natContains_eq]
    rw [hnc]
    by_cases ha : (Nat.beq kind 0 && decide (v ∈ h)) = true
    · rw [ite_eq_left ha, ih]; simp only [List.map_cons, List.sum_cons, ha, ↓reduceIte]; omega
    · have haf : (Nat.beq kind 0 && decide (v ∈ h)) = false := Bool.eq_false_iff.mpr ha
      rw [ite_eq_right ha, ih]; simp only [List.map_cons, List.sum_cons, haf, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add]

private theorem sumDualRhsS7_sound {effMaxF : ℕ} {P : PeelState}
    {duals : List (ℕ × ℕ × ℕ)} {acc res : ℕ}
    (h : sumDualRhsS7 effMaxF P duals acc = some res) :
    (∀ p ∈ duals, p.2.1 < P.nv ∧ (p.1 = 0 ∨ (p.1 = 1 ∧ vCountHoles P p.2.1 = 0) ∨ (p.1 = 2 ∧
      vCountHoles P p.2.1 = 0))) ∧
    res = acc + (duals.map fun p => p.2.2 *
      (if p.1 = 0 then minVertexWeightS7 effMaxF (vCountFinals P p.2.1) (vCountHoles P p.2.1)
       else if p.1 = 1 then triExcessS7 (vCountFinals P p.2.1)
       else tqExcessS7 (vCountFinals P p.2.1))).sum := by
  induction duals generalizing acc with
  | nil =>
    simp only [sumDualRhsS7, Option.some.injEq] at h
    exact ⟨fun _ hp => absurd hp (List.not_mem_nil), by simp [h]⟩
  | cons p rest ih =>
    rcases p with ⟨kind, v, y⟩
    simp only [sumDualRhsS7] at h
    by_cases hv : P.nv ≤ v
    · rw [ite_eq_left (Nat.ble_eq.mpr hv)] at h; cases h
    · have hvb : Nat.ble P.nv v = false := by
        cases hb : Nat.ble P.nv v with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hb) hv
      rw [ite_eq_right (by rw [hvb]; simp)] at h
      by_cases hk0 : kind = 0
      · subst hk0
        have h0 : Nat.beq 0 0 = true := rfl
        rw [h0] at h; simp only [↓reduceIte] at h
        obtain ⟨hr, hres⟩ := ih h
        refine ⟨fun q hq => ?_, by
          simp only [List.map_cons, List.sum_cons, hres, ↓reduceIte]
          omega⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact ⟨by dsimp only; omega, Or.inl rfl⟩
        · exact hr q hqr
      · have hk0b : Nat.beq kind 0 = false := by
          cases hb : Nat.beq kind 0 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hb) hk0
        rw [ite_eq_right (by rw [hk0b]; simp)] at h
        by_cases hk1 : kind = 1
        · subst hk1
          have h1 : Nat.beq 1 1 = true := rfl
          rw [h1] at h; simp only [↓reduceIte] at h
          by_cases hcl : vCountHoles P v = 0
          · rw [ite_eq_left (Nat.beq_eq.mpr hcl)] at h
            obtain ⟨hr, hres⟩ := ih h
            refine ⟨fun q hq => ?_, by simp only [List.map_cons, List.sum_cons, hres,
              Nat.one_ne_zero, ↓reduceIte]; omega⟩
            rcases List.mem_cons.mp hq with rfl | hqr
            · exact ⟨by dsimp only; omega, Or.inr (Or.inl ⟨rfl, hcl⟩)⟩
            · exact hr q hqr
          · have hclb : Nat.beq (vCountHoles P v) 0 = false := by
              cases hb : Nat.beq _ 0 with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hb) hcl
            rw [ite_eq_right (by rw [hclb]; simp)] at h; cases h
        · have hk1b : Nat.beq kind 1 = false := by
            cases hb : Nat.beq kind 1 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true hb) hk1
          rw [ite_eq_right (by rw [hk1b]; simp)] at h
          by_cases hk2 : kind = 2
          · subst hk2
            have h2 : Nat.beq 2 2 = true := rfl
            rw [h2] at h; simp only [↓reduceIte] at h
            by_cases hcl : vCountHoles P v = 0
            · rw [ite_eq_left (Nat.beq_eq.mpr hcl)] at h
              obtain ⟨hr, hres⟩ := ih h
              refine ⟨fun q hq => ?_, by simp only [List.map_cons, List.sum_cons, hres,
                OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; omega⟩
              rcases List.mem_cons.mp hq with rfl | hqr
              · exact ⟨by dsimp only; omega, Or.inr (Or.inr ⟨rfl, hcl⟩)⟩
              · exact hr q hqr
            · have hclb : Nat.beq (vCountHoles P v) 0 = false := by
                cases hb : Nat.beq (vCountHoles P v) 0 with
                | false => rfl
                | true => exact absurd (Nat.eq_of_beq_eq_true hb) hcl
              rw [ite_eq_right (by rw [hclb]; simp)] at h; cases h
          · have hk2b : Nat.beq kind 2 = false := by
              cases hb : Nat.beq kind 2 with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hb) hk2
            rw [ite_eq_right (by rw [hk2b]; simp)] at h; cases h

private theorem checkFinalsDualS7_sound {D : ℕ} {duals : List (ℕ × ℕ × ℕ)} {fs : List (List ℕ)} {acc
  res : ℕ}
    (h : checkFinalsDualS7 D duals fs acc = some res) :
    (∀ f ∈ fs, dualSumOnFaceS7 f f.length duals 0 ≤ D) ∧
    res = acc + (fs.map fun f => (D - dualSumOnFaceS7 f f.length duals 0) * squanderFace
      f.length).sum := by
  induction fs generalizing acc with
  | nil =>
    simp only [checkFinalsDualS7, Option.some.injEq] at h
    exact ⟨fun _ hf => absurd hf (List.not_mem_nil), by simp [h]⟩
  | cons f rest ih =>
    simp only [checkFinalsDualS7, listLenAux_eq, Nat.zero_add] at h
    by_cases hgt : D < dualSumOnFaceS7 f f.length duals 0
    · rw [ite_eq_left (Nat.blt_eq.mpr hgt)] at h; cases h
    · have hbf : Nat.blt D (dualSumOnFaceS7 f f.length duals 0) = false := by
        cases hb : Nat.blt D _ with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hb) hgt
      rw [ite_eq_right (by rw [hbf]; simp)] at h
      obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hgr
        · omega
        · exact hr g hgr
      · simp only [List.map_cons, List.sum_cons, hres, squanderFaceFast_eq]; omega

private theorem checkHolesDualS7_sound {D : ℕ} {duals : List (ℕ × ℕ × ℕ)} {hs : List (List ℕ)}
    (h : checkHolesDualS7 D duals hs = true) :
    ∀ hc ∈ hs, dualSumOnHoleS7 hc duals 0 ≤ D := by
  induction hs with
  | nil => intro _ hx; cases hx
  | cons hc rest ih =>
    simp only [checkHolesDualS7] at h
    by_cases hgt : D < dualSumOnHoleS7 hc duals 0
    · rw [ite_eq_left (Nat.blt_eq.mpr hgt)] at h; exact Bool.noConfusion h
    · have hbf : Nat.blt D (dualSumOnHoleS7 hc duals 0) = false := by
        cases hb : Nat.blt D _ with
        | false => rfl
        | true => exact absurd (Nat.blt_eq.mp hb) hgt
      rw [ite_eq_right (by rw [hbf]; simp)] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · exact ih h x hxr

private theorem sum_dualsS7_swap (duals : List (ℕ × ℕ × ℕ)) (L : List (List ℕ)) (φ : ℕ → ℕ) (w :
  List ℕ → ℕ) :
    (duals.map fun p => p.2.2 *
      ((L.filter fun F => activeKindLen p.1 F.length && F.contains (φ p.2.1)).map w).sum).sum =
    (L.map fun F => (duals.map fun p => if activeKindLen p.1 F.length && decide (φ p.2.1 ∈ F) then
      p.2.2 else 0).sum * w F).sum := by
  induction duals with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨kind, v, y⟩
    simp only [List.map_cons, List.sum_cons, ih]
    have hsingle : y * ((L.filter fun F => activeKindLen kind F.length && F.contains (φ v)).map
      w).sum =
        (L.map fun F => (if activeKindLen kind F.length && decide (φ v ∈ F) then y else 0) * w
          F).sum := by
      clear ih
      induction L with
      | nil => simp
      | cons F tl ihtl =>
        have hcf : F.contains (φ v) = decide (φ v ∈ F) := by
          apply Bool.eq_iff_iff.mpr; simp
        rw [List.filter_cons, hcf]
        by_cases ha : (activeKindLen kind F.length && decide (φ v ∈ F)) = true
        · simp only [ha, ↓reduceIte, List.map_cons, List.sum_cons, Nat.mul_add, ihtl]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.zero_mul,
          Nat.zero_add, ihtl]
    rw [hsingle]
    clear ih hsingle
    induction L with
    | nil => simp
    | cons F tl ihtl =>
      simp only [List.map_cons, List.sum_cons, ← ihtl]
      rw [Nat.add_mul]; omega

private theorem pruneFarkasS7_sound {maxFace : ℕ} {P : PeelState}
    {D : ℕ} {duals : List (ℕ × ℕ × ℕ)} (hpr : pruneFarkasS7 maxFace P D duals = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  unfold pruneFarkasS7 at hpr
  dsimp only at hpr
  by_cases hD0 : D = 0
  · rw [ite_eq_left (Nat.beq_eq.mpr hD0)] at hpr; exact Bool.noConfusion hpr
  · have hDb : Nat.beq D 0 = false := by
      cases hb : Nat.beq D 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hD0
    rw [ite_eq_right (by rw [hDb]; simp)] at hpr
    set effMaxF := effSplitMaxFaceS7 maxFace (faceSqSum P.finals)
    cases hR0 : sumDualRhsS7 effMaxF P duals 0 with
    | none => rw [hR0] at hpr; exact Bool.noConfusion hpr
    | some rhs0 =>
      rw [hR0] at hpr; dsimp only at hpr
      cases hFD : checkFinalsDualS7 D duals P.finals rhs0 with
      | none => rw [hFD] at hpr; exact Bool.noConfusion hpr
      | some rhs =>
        rw [hFD] at hpr; dsimp only at hpr
        cases hHD : checkHolesDualS7 D duals P.holes with
        | false => rw [hHD] at hpr; exact Bool.noConfusion hpr
        | true =>
          rw [hHD] at hpr; simp only [↓reduceIte] at hpr
          have hble := Nat.ble_eq.mp hpr
          obtain ⟨hduals_ok, hrhs0⟩ := sumDualRhsS7_sound hR0
          obtain ⟨hfin_leD, hrhs⟩ := checkFinalsDualS7_sound hFD
          have hhol_leD := checkHolesDualS7_sound hHD
          obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
          have hrhs0_le : rhs0 ≤
              (L.map fun F => (duals.map fun p => if activeKindLen p.1 F.length && decide (φ p.2.1 ∈
                F) then p.2.2 else 0).sum * w F).sum := by
            rw [hrhs0, Nat.zero_add, ← sum_dualsS7_swap]
            refine list_sum_map_le duals _ _ fun p hp => Nat.mul_le_mul_left p.2.2 ?_
            obtain ⟨hv_lt, hkind⟩ := hduals_ok p hp
            rcases hkind with hk0 | ⟨hk1, hcl⟩ | ⟨hk2, hcl⟩
            · simp only [hk0, ↓reduceIte, activeKindLen]; have h00 : Nat.beq 0 0 = true := rfl; rw
              [h00]; simp only [↓reduceIte, Bool.true_and]
              exact minVertexWeightS7_le_facesAt hUniq hGN hRest ht hmaxF hemb hadm hw_lt hv_lt
            · simp only [hk1, Nat.one_ne_zero, ↓reduceIte, activeKindLen]
              have h10 : Nat.beq 1 0 = false := rfl
              have h11 : Nat.beq 1 1 = true := rfl
              rw [h10, h11]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hfilt : (L.filter fun F => Nat.beq F.length 3 && F.contains (φ p.2.1)) =
                  (facesAtF L (φ p.2.1)).filter (fun F => Nat.beq F.length 3) := by
                unfold facesAtF; rw [List.filter_filter]
              rw [hfilt]
              exact triExcessS7_le_facesAt hUniq hGN hRest ht hmaxF hemb hadm hv_lt hcl
            · simp only [hk2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, activeKindLen]
              have h20 : Nat.beq 2 0 = false := rfl
              have h21 : Nat.beq 2 1 = false := rfl
              rw [h20, h21]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hfilt : (L.filter fun F => Nat.ble F.length 4 && F.contains (φ p.2.1)) =
                  (facesAtF L (φ p.2.1)).filter (fun F => Nat.ble F.length 4) := by
                unfold facesAtF; rw [List.filter_filter]
              rw [hfilt]
              exact tqExcessS7_le_facesAt hUniq hGN hRest ht hmaxF hemb hadm hv_lt hcl
          have hL_split := (perm_L_finals_unplaced hUniq hemb).map
            (fun F => (duals.map fun p => if activeKindLen p.1 F.length && decide (φ p.2.1 ∈ F) then
              p.2.2 else 0).sum * w F)
          have hL_Dw := (perm_L_finals_unplaced hUniq hemb).map (fun F => D * w F)
          have hD_sum : D * (L.map w).sum = (L.map fun F => D * w F).sum := by
            have hmul : ∀ l : List (List ℕ), D * (l.map w).sum = (l.map fun F => D * w F).sum := by
              intro l; induction l with | nil => simp | cons F tl ih => simp [Nat.mul_add, ih]
            exact hmul L
          have hplaced_le :
              (P.finals.map fun f => (D - dualSumOnFaceS7 f f.length duals 0) * squanderFace
                f.length).sum +
              ((P.finals.map (faceOfFinal P L φ)).map fun F =>
                (duals.map fun p => if activeKindLen p.1 F.length && decide (φ p.2.1 ∈ F) then p.2.2
                  else 0).sum * w F).sum ≤
              ((P.finals.map (faceOfFinal P L φ)).map fun F => D * w F).sum := by
            rw [List.map_map, List.map_map]
            have haux : ∀ (fs : List (List ℕ)), (∀ f ∈ fs, f ∈ P.finals) →
                (fs.map fun f => (D - dualSumOnFaceS7 f f.length duals 0) * squanderFace
                  f.length).sum +
                (fs.map fun f => (duals.map fun p => if activeKindLen p.1 (faceOfFinal P L φ
                  f).length && decide (φ p.2.1 ∈ faceOfFinal P L φ f) then p.2.2 else 0).sum * w
                  (faceOfFinal P L φ f)).sum ≤
                (fs.map fun f => D * w (faceOfFinal P L φ f)).sum := by
              intro fs hfs; induction fs with
              | nil => simp
              | cons f rest ih =>
                have hfP := hfs f List.mem_cons_self
                have hih := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
                have hcs_eq : (duals.map fun p => if activeKindLen p.1 (faceOfFinal P L φ f).length
                  && decide (φ p.2.1 ∈ faceOfFinal P L φ f) then p.2.2 else 0).sum =
                    dualSumOnFaceS7 f f.length duals 0 := by
                  rw [dualSumOnFaceS7_eq, Nat.zero_add]
                  congr 1; apply List.map_congr_left
                  intro p hp
                  rw [length_faceOfFinal hemb hfP]
                  simp [mem_faceOfFinal_iff hemb hfP (hduals_ok p hp).1]
                have hleD := hfin_leD f hfP
                have hsq_le : squanderFace f.length ≤ w (faceOfFinal P L φ f) := by
                  rw [← length_faceOfFinal hemb hfP]; exact hadm.1 _ (faceOfFinal_spec hemb hfP).1
                have h1 : (D - dualSumOnFaceS7 f f.length duals 0) * squanderFace f.length ≤
                    (D - dualSumOnFaceS7 f f.length duals 0) * w (faceOfFinal P L φ f) :=
                      Nat.mul_le_mul_left _ hsq_le
                have h2 : (D - dualSumOnFaceS7 f f.length duals 0) * w (faceOfFinal P L φ f) +
                    dualSumOnFaceS7 f f.length duals 0 * w (faceOfFinal P L φ f) = D * w
                      (faceOfFinal P L φ f) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hleD]
                simp only [List.map_cons, List.sum_cons, hcs_eq]; omega
            exact haux P.finals (fun _ h => h)
          obtain ⟨H_faces, hlen, hperm, _, hown⟩ := hole_partition_of_embeds hUniq hGN hRest ht.2.1
            hmaxF hemb
          have hunp_le :
              ((unplacedFaces P φ L).map fun F =>
                (duals.map fun p => if activeKindLen p.1 F.length && decide (φ p.2.1 ∈ F) then p.2.2
                  else 0).sum * w F).sum ≤
              ((unplacedFaces P φ L).map fun F => D * w F).sum := by
            refine list_sum_map_le _ _ _ fun F hFu => Nat.mul_le_mul_right (w F) ?_
            obtain ⟨Lj, hLj, hFLj⟩ := List.mem_flatten.mp (hperm.subset hFu)
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hLj
            have hjP : j < P.holes.length := by omega
            refine le_trans ?_ (hhol_leD _ (List.getElem_mem hjP))
            rw [dualSumOnHoleS7_eq, Nat.zero_add]
            refine list_sum_map_le duals _ _ fun p hp => ?_
            obtain ⟨hv_lt, hkind⟩ := hduals_ok p hp
            rcases hkind with hk0 | ⟨hk1, hcl⟩ | ⟨hk2, hcl⟩
            · by_cases hFv : φ p.2.1 ∈ F
              · have hvh : p.2.1 ∈ P.holes[j]'hjP := hown j hjP hj F hFLj p.2.1 hv_lt hFv
                simp [hk0, activeKindLen, hFv, hvh]
              · simp [hFv]
            · -- `vCountHoles P p.2.1 = 0` → `φ p.2.1 ∉ F` for ANY unplaced face `F`!
              have hUnil := (vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv_lt).2 hcl
              have hnotF : φ p.2.1 ∉ F := by
                intro hFv
                have hmem : F ∈ (unplacedFaces P φ L).filter (fun X => X.contains (φ p.2.1)) :=
                  List.mem_filter.mpr ⟨hFu, List.contains_iff_mem.mpr hFv⟩
                rw [hUnil] at hmem; cases hmem
              simp [hnotF]
            · have hUnil := (vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv_lt).2 hcl
              have hnotF : φ p.2.1 ∉ F := by
                intro hFv
                have hmem : F ∈ (unplacedFaces P φ L).filter (fun X => X.contains (φ p.2.1)) :=
                  List.mem_filter.mpr ⟨hFu, List.contains_iff_mem.mpr hFv⟩
                rw [hUnil] at hmem; cases hmem
              simp [hnotF]
          have hrhs_le_Dw : rhs ≤ D * (L.map w).sum := by
            rw [hrhs, hD_sum, hL_Dw.sum_eq, List.map_append, List.sum_append]
            rw [hL_split.sum_eq, List.map_append, List.sum_append] at hrhs0_le
            omega
          have hlt_Dw : D * (L.map w).sum < squanderTarget * D := by
            rw [Nat.mul_comm squanderTarget D]
            exact Nat.mul_lt_mul_of_pos_left hw_lt (Nat.pos_of_ne_zero hD0)
          omega

/-! ## §5 `effSplitMaxFaceS7` Step Lemma (`6 → 5 → 4 → 3`) -/

private def specLen : PeelSpec → ℕ
  | ⟨[], pClose⟩ => pClose
  | ⟨(_, p) :: rest, pClose⟩ => p + 1 + specLen ⟨rest, pClose⟩

private theorem applyContacts_len {C : List ℕ} {cs : List (ℕ × ℕ)} {lastCi nextV : ℕ}
    {faceAcc : List ℕ} {holesAcc : List (List ℕ)} :
    (applyContacts C cs lastCi nextV faceAcc holesAcc).2.2.1.length =
      faceAcc.length + (cs.map fun c => c.2 + 1).sum := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => simp [applyContacts]
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    simp only [applyContacts, ih, List.length_append, List.length_singleton, freshRange,
      List.length_map, List.length_range, List.map_cons, List.sum_cons]
    omega

private theorem applyPeelSpec_newFace_len (P : PeelState) (holeIdx rot : ℕ) (sp : PeelSpec) :
    ((applyPeelSpec P holeIdx rot sp).finals.head (by simp [applyPeelSpec])).length =
      2 + specLen sp := by
  unfold applyPeelSpec
  simp only [List.head_cons, List.length_append, applyContacts_len, freshRange,
    List.length_map, List.length_range, List.length_cons, List.length_nil]
  have hsp : (sp.contacts.map fun c => c.2 + 1).sum + sp.pClose = specLen sp := by
    rcases sp with ⟨cs, pc⟩
    induction cs with
    | nil => simp [specLen]
    | cons hd tl ih => rcases hd with ⟨_, p⟩; simp [specLen, ← ih]; omega
  omega

private theorem validPeelSpecsAux_shrink {maxFace maxFace' maxVerts : ℕ} {P : PeelState} {C : List
  ℕ}
    {m fuel fuel' lastCi curLen curFresh : ℕ} {sp : PeelSpec}
    (hsp : sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh)
    (hlen : curLen + specLen sp ≤ maxFace')
    (hfuel : sp.contacts.length < fuel') :
    sp ∈ validPeelSpecsAux maxFace' maxVerts P C m fuel' lastCi curLen curFresh := by
  induction fuel generalizing fuel' lastCi curLen curFresh sp with
  | zero => simp [validPeelSpecsAux] at hsp
  | succ f ih =>
    cases fuel' with
    | zero => omega
    | succ f' =>
      unfold validPeelSpecsAux at hsp ⊢
      dsimp only at hsp ⊢
      rcases List.mem_append.mp hsp with hcl | hco
      · apply List.mem_append_left
        split at hcl
        · rename_i hc1
          by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
              (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else
                maxVerts - (P.nv + curFresh))
          · rw [ite_eq_left hmp] at hcl
            obtain ⟨dp, hdp, hfm⟩ := List.mem_filterMap.mp hcl
            by_cases hnoedge : ((if curLen < 3 then 3 - curLen else 0) + dp == 0 && decide (lastCi +
              1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
            · rw [ite_eq_left hnoedge] at hfm; cases hfm
            · rw [ite_eq_right hnoedge] at hfm
              cases hfm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
              simp only [specLen] at hlen
              rw [List.mem_range] at hdp
              have hc1' : (decide (curLen ≤ maxFace') && decide (P.nv + curFresh ≤ maxVerts)) = true
                := by
                simp; omega
              rw [ite_eq_left hc1']
              have hmp' : (if curLen < 3 then 3 - curLen else 0) ≤
                  (if maxFace' - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace' - curLen else
                    maxVerts - (P.nv + curFresh)) := by
                by_cases hlt3 : curLen < 3 <;> by_cases hle1 : maxFace' - curLen ≤ maxVerts - (P.nv
                  + curFresh) <;>
                  by_cases hle2 : maxFace - curLen ≤ maxVerts - (P.nv + curFresh) <;>
                  simp only [hlt3, hle1, hle2, ↓reduceIte] at hdp hlen hmp ⊢ <;> omega
              rw [ite_eq_left hmp']
              refine List.mem_filterMap.mpr ⟨dp, List.mem_range.mpr ?_, ?_⟩
              · by_cases hlt3 : curLen < 3 <;> by_cases hle1 : maxFace' - curLen ≤ maxVerts - (P.nv
                + curFresh) <;>
                  by_cases hle2 : maxFace - curLen ≤ maxVerts - (P.nv + curFresh) <;>
                  simp only [hlt3, hle1, hle2, ↓reduceIte] at hdp hlen hmp ⊢ <;> omega
              · rw [ite_eq_right hnoedge]
          · rw [ite_eq_right hmp] at hcl; cases hcl
        · cases hcl
      · apply List.mem_append_right
        split at hco
        · rename_i hc2
          obtain ⟨dci, hdci, hco1⟩ := List.mem_flatMap.mp hco
          obtain ⟨p, hp, hco2⟩ := List.mem_flatMap.mp hco1
          split at hco2
          · cases hco2
          · rename_i hnoedge
            obtain ⟨sp', hsp', rfl⟩ := List.mem_map.mp hco2
            rcases sp' with ⟨cs', pc'⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
            simp only [specLen] at hlen
            simp only [List.length_cons] at hfuel
            rw [List.mem_range] at hp
            have hc2' : (decide (curLen + 1 ≤ maxFace') && decide (P.nv + curFresh ≤ maxVerts) &&
              decide (lastCi + 1 < m)) = true := by
              simp; omega
            rw [ite_eq_left hc2']
            refine List.mem_flatMap.mpr ⟨dci, hdci, List.mem_flatMap.mpr ⟨p, List.mem_range.mpr ?_,
              ?_⟩⟩
            · by_cases hle1 : maxFace' - (curLen + 1) ≤ maxVerts - (P.nv + curFresh) <;>
                by_cases hle2 : maxFace - (curLen + 1) ≤ maxVerts - (P.nv + curFresh) <;>
                simp only [hle1, hle2, ↓reduceIte] at hp ⊢ <;> omega
            · rw [ite_eq_right hnoedge]
              exact List.mem_map.mpr ⟨⟨cs', pc'⟩, ih hsp' (by omega) (by dsimp only; omega), rfl⟩
        · cases hco

theorem staticPeel_step_effS7 {maxFace : ℕ} {P : PeelState}
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {holeIdx rot : ℕ} (hidx : holeIdx < P.holes.length) :
    ∃ P' ∈ staticPeelSuccs (effSplitMaxFaceS7 maxFace (faceSqSum P.finals)) 15 P holeIdx rot,
      ∃ φ', Embeds P' L hL φ' := by
  obtain ⟨P', hP'_mem, φ', hφ_eq, hemb', _⟩ :=
    staticPeel_step hUniq hGN hRest hemb hmaxF (maxV_of_tame10 ht.2.1) hidx rot
  obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
  unfold staticPeelSuccs at hP'_mem ⊢
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hP'_mem
  let P' := applyPeelSpec P holeIdx rot sp
  have hnf_in : P'.finals.head (by simp [P', applyPeelSpec]) ∈ P'.finals := List.head_mem _
  set newFace := P'.finals.head (by simp [P', applyPeelSpec])
  let F₀ := faceOfFinal P' L φ' newFace
  have hF₀_unp : F₀ ∈ unplacedFaces P φ L := by
    refine mem_unplacedFaces_iff.mpr ⟨(faceOfFinal_spec hemb' hnf_in).1, fun f hf hc => ?_⟩
    have hnd := finals_map_faceOfFinal_nodup hUniq hemb'
    have hP'fin : P'.finals = newFace :: P.finals := rfl
    rw [hP'fin, List.map_cons, List.nodup_cons] at hnd
    apply hnd.1
    refine List.mem_map.mpr ⟨f, hf, ?_⟩
    have hmf : f.map φ' = f.map φ := List.map_congr_left fun u hu => hφ_eq u (hemb.finals_verts f hf
      u hu)
    obtain ⟨hFL1, hc1⟩ := faceOfFinal_spec hemb' (by rw [hP'fin]; exact List.mem_cons_of_mem _ hf)
    obtain ⟨hFL0, _⟩ := faceOfFinal_spec hemb' hnf_in
    rw [hmf] at hc1
    exact cong_eq_of_allUniq hL hUniq hFL1 hFL0 (cong_trans (cong_sym hc1) hc)
  have hF₀_le : F₀.length ≤ effSplitMaxFaceS7 maxFace (faceSqSum P.finals) :=
    unplaced_len_le_effSplitMaxFaceS7 hUniq hemb hadm.1 hw_lt hmaxF hF₀_unp
  have hnf_le : newFace.length ≤ effSplitMaxFaceS7 maxFace (faceSqSum P.finals) := by
    rwa [← length_faceOfFinal hemb' hnf_in]
  have hsp_len : 2 + specLen sp ≤ effSplitMaxFaceS7 maxFace (faceSqSum P.finals) := by
    rwa [← applyPeelSpec_newFace_len P holeIdx rot sp]
  have hcs_len : sp.contacts.length < effSplitMaxFaceS7 maxFace (faceSqSum P.finals) := by
    have hge : ∀ (cs : List (ℕ × ℕ)) (pc : ℕ), cs.length ≤ specLen ⟨cs, pc⟩ := by
      intro cs; induction cs with
      | nil => intro _; simp [specLen]
      | cons hd tl ih => intro pc; rcases hd with ⟨_, p⟩; have := ih pc; simp only [specLen,
        List.length_cons]; omega
    rcases sp with ⟨cs, pc⟩
    have := hge cs pc
    dsimp only; omega
  have hsp' : sp ∈ validPeelSpecs (effSplitMaxFaceS7 maxFace (faceSqSum P.finals)) 15 P
      (rotateList (P.holes.getD holeIdx []) rot) :=
    validPeelSpecsAux_shrink hsp hsp_len hcs_len
  exact ⟨P', List.mem_map.mpr ⟨sp, hsp', rfl⟩, φ', hemb'⟩

/-! ## §6 Stack Machine Invariant & `checkPackedStaticDagS7_sound` -/

/-- Every state stored in the certificate table is backed by the S7 soundness predicate. -/
def AllCertTableS7 (maxFace : ℕ) (arch : List (List (List ℕ))) (tbl : StaticCertMap) : Prop :=
  ∀ slot Q, tbl.get slot = some Q → CertifiedS7 maxFace arch Q

/-- Each frame on the S7 replay stack satisfies the completion invariant. -/
def StackAllDoneS7 (maxFace : ℕ) (arch : List (List (List ℕ))) : List StaticDagFrame → Prop
  | [] => True
  | .todo P :: rest => CertifiedS7 maxFace arch P ∧ StackAllDoneS7 maxFace arch rest
  | .commit _ P :: rest => CertifiedS7 maxFace arch P → StackAllDoneS7 maxFace arch rest

private theorem vCountFinals_cons_mem_len {v : ℕ} {nf : List ℕ} {fs : List (List ℕ)}
    (hv : v ∈ nf) :
    vCountFinalsAux v (nf :: fs) 0 0 0 0 =
      let c := vCountFinalsAux v fs 0 0 0 0
      match nf.length with
      | 3 => ⟨c.t + 1, c.q, c.r5, c.r6⟩
      | 4 => ⟨c.t, c.q + 1, c.r5, c.r6⟩
      | 5 => ⟨c.t, c.q, c.r5 + 1, c.r6⟩
      | 6 => ⟨c.t, c.q, c.r5, c.r6 + 1⟩
      | _ => c := by
  rw [vCountFinalsAux_eq, vCountFinalsAux_eq]
  simp only [Nat.zero_add, List.filter_cons]
  match nf.length with
  | 3 => simp [hv]
  | 4 => simp [hv]
  | 5 => simp [hv]
  | 6 => simp [hv]
  | 0 | 1 | 2 | _ + 7 => simp [hv]

private theorem faceSqSum_cons_len (nf : List ℕ) (fs : List (List ℕ)) :
    faceSqSum (nf :: fs) = faceSqSum fs + squanderFaceFast (listLenAux nf 0) := by
  rw [faceSqSum_eq, faceSqSum_eq, listLenAux_eq, Nat.zero_add, squanderFaceFast_eq]
  simp only [List.map_cons, List.sum_cons]; omega

theorem embeds_nv_le_15 {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (ht10 : tame10F L) : P.nv ≤ 15 := by
  have himg_nd : ((List.range P.nv).map φ).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hemb.inj (List.mem_range.mp ha) (List.mem_range.mp hb)
      hab)
      List.nodup_range
  have hsub : ∀ x ∈ (List.range P.nv).map φ, x ∈ vertsF L := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact mem_vertsF_of_lt_nv hemb (List.mem_range.mp hv)
  have hlen : ((List.range P.nv).map φ).length ≤ (vertsF L).length :=
    (List.toFinset_card_of_nodup himg_nd).symm.trans_le
      ((Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp
        hx))).trans
        (List.toFinset_card_le (vertsF L)))
  rw [List.length_map, List.length_range] at hlen
  have := ht10.2
  omega

theorem embeds_vCount_lt_16 {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (ht : tameTightS7_fgraph L)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (v : ℕ) :
    (vCountFinalsAux v P.finals 0 0 0 0).t < 16 ∧
    (vCountFinalsAux v P.finals 0 0 0 0).q < 16 ∧
    (vCountFinalsAux v P.finals 0 0 0 0).r5 < 16 ∧
    (vCountFinalsAux v P.finals 0 0 0 0).r6 < 16 := by
  by_cases hv : v < P.nv
  · have hdeg := ht.2.2.2.1 (φ v) (mem_vertsF_of_lt_nv hemb hv)
    have hsplit := facesAtF_perm_split hUniq hemb hv
    have hpl_le : (P.finals.filter fun f => decide (v ∈ f)).length ≤ (facesAtF L (φ v)).length := by
      have hlen := hsplit.length_eq
      rw [List.length_append, List.length_map] at hlen
      omega
    have hfilt_le : ∀ k, (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length ≤
        (P.finals.filter fun f => decide (v ∈ f)).length := by
      intro k
      have : ∀ (l : List (List ℕ)), (l.filter fun f => decide (v ∈ f ∧ f.length = k)).length ≤
          (l.filter fun f => decide (v ∈ f)).length := by
        intro l; induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.filter_cons]
          by_cases h1 : v ∈ a <;> by_cases h2 : a.length = k <;>
            simp only [h1, h2, and_self, and_false, false_and, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact this P.finals
    rw [vCountFinalsAux_eq]; simp only [Nat.zero_add]
    have h3 := hfilt_le 3; have h4 := hfilt_le 4; have h5 := hfilt_le 5; have h6 := hfilt_le 6
    unfold degF at hdeg
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have hzero : ∀ k, (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length = 0 := by
      intro k; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro f hf hmem
      exact hv (hemb.finals_verts f hf v (of_decide_eq_true hmem).1)
    rw [vCountFinalsAux_eq]; simp only [Nat.zero_add, hzero]; omega

/-! ### GMP Farkas S7 Soundness (`pruneFarkasGmpS7_sound`) -/

private theorem pruneFarkasGmpS7_sound {maxFace : ℕ} {P : PeelState}
    {D : ℕ} {duals : List (ℕ × ℕ × ℕ)}
    (hd_lt : ∀ e ∈ duals, e.2.1 < 16)
    (hd_sum3 : ∀ v < 16, sumDual3 duals v < 65536)
    (hd_sum4 : ∀ v < 16, sumDual4 duals v < 65536)
    (hd_sumA : ∀ v < 16, sumDualA duals v < 65536)
    (hpr : pruneFarkasGmpS7 maxFace P D duals = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  have hnv15 : P.nv ≤ 15 := embeds_nv_le_15 hemb ht.2.1
  have hfs_props : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16 := by
    intro f hf
    have hFL := (faceOfFinal_spec hemb hf).1
    have hlen := length_faceOfFinal hemb hf
    have h9 := ht.1 _ hFL
    refine ⟨by omega, by omega, hemb.finals_nodup f hf, ?_⟩
    intro x hx
    have := hemb.finals_verts f hf x hx
    omega
  have hscan := scanFinalsGmp_eq hfs_props (fun v _ => embeds_vCount_lt_16 hUniq ht hemb v)
  have heq_farkas : pruneFarkasGmpS7 maxFace P D duals = pruneFarkasS7 maxFace P D duals := by
    unfold pruneFarkasGmpS7 pruneFarkasS7
    split
    · rfl
    · simp only [hscan.1]
      have hsum_eq : ∀ (ds : List (ℕ × ℕ × ℕ)) (acc : ℕ),
          sumDualRhsGmpS7 (effSplitMaxFaceS7 maxFace (faceSqSum P.finals)) P (scanFinalsGmp P.finals
            0 0).2 ds acc =
          sumDualRhsS7 (effSplitMaxFaceS7 maxFace (faceSqSum P.finals)) P ds acc := by
        intro ds; induction ds with
        | nil => intro _; rfl
        | cons e rest ih =>
          intro acc; rcases e with ⟨kind, v, y⟩
          simp only [sumDualRhsGmpS7, sumDualRhsS7]
          by_cases hv : Nat.ble P.nv v = true
          · rw [ite_eq_left hv, ite_eq_left hv]
          · rw [ite_eq_right hv, ite_eq_right hv]
            have hvlt : v < P.nv := by
              by_contra hge; exact hv (Nat.ble_eq.mpr (by omega))
            rw [hscan.2 v (by omega)]
            split
            · exact ih _
            · split
              · split
                · exact ih _
                · rfl
              · split
                · split
                  · exact ih _
                  · rfl
                · rfl
      rw [hsum_eq duals 0]
      cases sumDualRhsS7 (effSplitMaxFaceS7 maxFace (faceSqSum P.finals)) P duals 0 with
      | none => rfl
      | some rhs0 =>
        dsimp only
        have hdual_pack := buildDualGmpS7_eq_pack duals 0 0 0 hd_lt
        rw [Nat.zero_add, Nat.zero_add, Nat.zero_add] at hdual_pack
        rw [hdual_pack]
        dsimp only
        have hfin_eq : ∀ (fs : List (List ℕ)) (acc : ℕ),
            (∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16) →
            checkFinalsDualGmpS7 D (pack16Val (sumDual3 duals) 16) (pack16Val (sumDual4 duals) 16)
              (pack16Val (sumDualA duals) 16) fs acc =
            checkFinalsDualS7 D duals fs acc := by
          intro fs; induction fs with
          | nil => intro _ _; rfl
          | cons f rest ih =>
            intro acc hfa
            have ⟨hlo, hhi, hnd, hlt⟩ := hfa f List.mem_cons_self
            have hre := fun g hg => hfa g (List.mem_cons_of_mem _ hg)
            match f with
            | [a, b, c] =>
              simp only [checkFinalsDualGmpS7, checkFinalsDualS7, listLenAux, squanderFaceFast,
                Nat.mul_zero, Nat.add_zero]
              rw [getDual16_pack16Val (hlt a (by simp)) hd_sum3,
                  getDual16_pack16Val (hlt b (by simp)) hd_sum3,
                  getDual16_pack16Val (hlt c (by simp)) hd_sum3]
              have hcs : dualSumOnFaceS7 [a, b, c] 3 duals 0 =
                  sumDual3 duals a + sumDual3 duals b + sumDual3 duals c := by
                rw [dualSumOnFaceS7_eq_sum_nodup hnd (Or.inl rfl)]; simp; omega
              rw [hcs]
              split
              · rfl
              · exact ih _ hre
            | [a, b, c, d] =>
              simp only [checkFinalsDualGmpS7, checkFinalsDualS7, listLenAux, squanderFaceFast]
              rw [getDual16_pack16Val (hlt a (by simp)) hd_sum4,
                  getDual16_pack16Val (hlt b (by simp)) hd_sum4,
                  getDual16_pack16Val (hlt c (by simp)) hd_sum4,
                  getDual16_pack16Val (hlt d (by simp)) hd_sum4]
              have hcs : dualSumOnFaceS7 [a, b, c, d] 4 duals 0 =
                  sumDual4 duals a + sumDual4 duals b + sumDual4 duals c + sumDual4 duals d := by
                rw [dualSumOnFaceS7_eq_sum_nodup hnd (Or.inr (Or.inl rfl))]; simp; omega
              rw [hcs]
              split
              · rfl
              · exact ih _ hre
            | [a, b, c, d, e] =>
              simp only [checkFinalsDualGmpS7, checkFinalsDualS7, listLenAux, squanderFaceFast]
              rw [getDual16_pack16Val (hlt a (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt b (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt c (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt d (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt e (by simp)) hd_sumA]
              have hcs : dualSumOnFaceS7 [a, b, c, d, e] 5 duals 0 =
                  sumDualA duals a + sumDualA duals b + sumDualA duals c + sumDualA duals d +
                    sumDualA duals e := by
                rw [dualSumOnFaceS7_eq_sum_nodup hnd (Or.inr (Or.inr (Or.inl rfl)))]; simp; omega
              rw [hcs]
              split
              · rfl
              · exact ih _ hre
            | [a, b, c, d, e, g] =>
              simp only [checkFinalsDualGmpS7, checkFinalsDualS7, listLenAux, squanderFaceFast]
              rw [getDual16_pack16Val (hlt a (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt b (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt c (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt d (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt e (by simp)) hd_sumA,
                  getDual16_pack16Val (hlt g (by simp)) hd_sumA]
              have hcs : dualSumOnFaceS7 [a, b, c, d, e, g] 6 duals 0 =
                  sumDualA duals a + sumDualA duals b + sumDualA duals c + sumDualA duals d +
                  sumDualA duals e + sumDualA duals g := by
                rw [dualSumOnFaceS7_eq_sum_nodup hnd (Or.inr (Or.inr (Or.inr rfl)))]; simp; omega
              rw [hcs]
              split
              · rfl
              · exact ih _ hre
            | [] | [_] | [_, _] => simp at hlo hhi
            | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlo hhi; omega
        rw [hfin_eq P.finals rhs0 hfs_props]
  rw [heq_farkas] at hpr
  exact pruneFarkasS7_sound hpr hUniq hGN hRest ht hmaxF hemb

theorem drainCommits_soundS7 {maxFace : ℕ} {arch : List (List (List ℕ))}
    {st : List StaticDagFrame} {tbl : StaticCertMap}
    (htbl : AllCertTableS7 maxFace arch tbl)
    (hrest : AllCertTableS7 maxFace arch (drainCommits st tbl).2 →
      StackAllDoneS7 maxFace arch (drainCommits st tbl).1) :
    StackAllDoneS7 maxFace arch st := by
  induction st generalizing tbl with
  | nil => exact trivial
  | cons fr rest ih =>
    cases fr with
    | todo P => exact hrest htbl
    | commit slot P =>
      intro hP
      have htbl' : AllCertTableS7 maxFace arch (tbl.set slot P) := by
        intro s Q hget
        rcases StaticCertMap.get_set_mem hget with rfl | hold
        · exact hP
        · exact htbl s Q hold
      exact ih htbl' hrest

theorem checkPackedStaticStepS7_sound
    {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ}
    {w : ℕ} {P : PeelState} {rest : List StaticDagFrame} {tbl : StaticCertMap}
    {cont : List StaticDagFrame → StaticCertMap → Bool}
    (htbl : AllCertTableS7 maxFace (arch.toListAux []) tbl)
    (hcont : ∀ st' tbl', AllCertTableS7 maxFace (arch.toListAux []) tbl' →
      cont st' tbl' = true → StackAllDoneS7 maxFace (arch.toListAux []) st')
    (hok : checkPackedStaticStepS7 maxFace arch archDepth w P rest tbl cont = true) :
    CertifiedS7 maxFace (arch.toListAux []) P ∧ StackAllDoneS7 maxFace (arch.toListAux []) rest :=
      by
  unfold checkPackedStaticStepS7 at hok
  by_cases htag01 : (Nat.beq (Nat.mod w 8) 0 || Nat.beq (Nat.mod w 8) 1) = true
  · rw [ite_eq_left htag01] at hok; exact Bool.noConfusion hok
  · rw [ite_eq_right htag01] at hok
    dsimp only at hok
    split at hok
    · -- tag = 2
      split at hok
      · -- sub = 0
        split at hok
        · rename_i hsq_b
          refine ⟨fun L hL hUniq _ _ ht _ φ hemb => ?_, hcont _ _ htbl hok⟩
          exfalso
          obtain ⟨wF, hadm, hw_lt⟩ := ht.2.2.2.2.2
          have hle := Nat.ble_eq.mp hsq_b
          have hpl := faceSqSum_le_placed_w hemb hadm.1
          have hpL := ((perm_L_finals_unplaced hUniq hemb).map wF).sum_eq
          rw [List.map_append, List.sum_append, List.map_map] at hpL
          simp only [Function.comp_def] at hpL
          omega
        · exact Bool.noConfusion hok
      · split at hok
        · -- sub = 1
          cases hph : P.holes with
          | cons _ _ => rw [hph] at hok; exact Bool.noConfusion hok
          | nil =>
            rw [hph] at hok; dsimp only at hok
            split at hok
            · rename_i hnv_b
              refine ⟨fun L hL hUniq _ hRest ht _ φ hemb => ?_, hcont _ _ htbl hok⟩
              exfalso
              obtain ⟨_, _, hvlen⟩ := holes_nil_all_placed hUniq hRest hemb hph
              have h10a := ht.2.1.1
              have h10b := ht.2.1.2
              rcases Bool.or_eq_true_iff.mp hnv_b with h1 | h2
              · have := Nat.blt_eq.mp h1; omega
              · have := Nat.blt_eq.mp h2; omega
            · exact Bool.noConfusion hok
        · split at hok
          · -- sub = 2: pruneSingleVS7
            split at hok
            · rename_i hpr
              exact ⟨fun L hL hUniq hGN hRest ht hmaxF φ hemb =>
                False.elim (pruneSingleVS7_sound hpr hUniq hGN hRest ht hmaxF hemb),
                hcont _ _ htbl hok⟩
            · exact Bool.noConfusion hok
          · -- sub = 3: prunePairVS7
            split at hok
            · rename_i hpr
              exact ⟨fun L hL hUniq hGN hRest ht hmaxF φ hemb =>
                False.elim (prunePairVS7_sound hpr hUniq hGN hRest ht hmaxF hemb),
                hcont _ _ htbl hok⟩
            · exact Bool.noConfusion hok
    · split at hok
      · -- tag = 3: pruneFarkasGmpS7 mask
        split at hok
        · rename_i hpr
          have ⟨hlen, hall⟩ := unpackMaskDualsS7_bounds 0 16 (Nat.div w 8)
          exact ⟨fun L hL hUniq hGN hRest ht hmaxF φ hemb =>
            False.elim (pruneFarkasGmpS7_sound
              (fun e he => by have := hall e he; omega)
              (fun v _ => by
                have := sum_filter_s7_le (B := 1) (fun e he => by rw [(hall e he).2.2])
                  (fun e => decide (e.2.1 = v))
                unfold sumDual3
                omega)
              (fun v _ => by
                have := sum_filter_s7_le (B := 1) (fun e he => by rw [(hall e he).2.2])
                  (fun e => decide (e.1 ≠ 1 ∧ e.2.1 = v))
                unfold sumDual4
                omega)
              (fun v _ => by
                have := sum_filter_s7_le (B := 1) (fun e he => by rw [(hall e he).2.2])
                  (fun e => decide (e.1 = 0 ∧ e.2.1 = v))
                unfold sumDualA
                omega)
              hpr hUniq hGN hRest ht hmaxF hemb),
            hcont _ _ htbl hok⟩
        · exact Bool.noConfusion hok
      · split at hok
        · -- tag = 4: pruneFarkasGmpS7 small
          split at hok
          · rename_i hpr
            have ⟨hlen, hall⟩ := unpackSmallDualsS7_bounds 32 (Nat.div (Nat.div w 8) 64)
            exact ⟨fun L hL hUniq hGN hRest ht hmaxF φ hemb =>
              False.elim (pruneFarkasGmpS7_sound
                (fun e he => (hall e he).1)
                (fun v _ => by
                  have := sum_filter_s7_le (B := 255)
                    (fun e he => by have := (hall e he).2; omega)
                    (fun e => decide (e.2.1 = v))
                  unfold sumDual3
                  omega)
                (fun v _ => by
                  have := sum_filter_s7_le (B := 255)
                    (fun e he => by have := (hall e he).2; omega)
                    (fun e => decide (e.1 ≠ 1 ∧ e.2.1 = v))
                  unfold sumDual4
                  omega)
                (fun v _ => by
                  have := sum_filter_s7_le (B := 255)
                    (fun e he => by have := (hall e he).2; omega)
                    (fun e => decide (e.1 = 0 ∧ e.2.1 = v))
                  unfold sumDualA
                  omega)
                hpr hUniq hGN hRest ht hmaxF hemb),
              hcont _ _ htbl hok⟩
          · exact Bool.noConfusion hok
        · split at hok
          · -- tag = 5: pruneFarkasS7 large
            split at hok
            · rename_i hpr
              exact ⟨fun L hL hUniq hGN hRest ht hmaxF φ hemb =>
                False.elim (pruneFarkasS7_sound hpr hUniq hGN hRest ht hmaxF hemb),
                hcont _ _ htbl hok⟩
            · exact Bool.noConfusion hok
          · split at hok
            · -- tag = 6: Iso-DAG merge (`checkPeelIsoBits`)
              cases hget : tbl.get (Nat.mod (Nat.div (Nat.div w 8) 2) 1048576) with
              | none => rw [hget] at hok; exact Bool.noConfusion hok
              | some target =>
                rw [hget] at hok; dsimp only at hok
                split at hok
                · rename_i hiso
                  have htarg : CertifiedS7 maxFace (arch.toListAux []) target := htbl _ _ hget
                  refine ⟨fun L hL hUniq hGN hRest ht hmaxF φ hemb => ?_, hcont _ _ htbl hok⟩
                  rw [checkPeelIsoBits_eq_checkPeelIso P target _ _ _ _ hemb.finals_verts
                    hemb.holes_verts] at hiso
                  rcases embeds_of_checkPeelIso hiso hUniq hGN hemb with ⟨_, φ', hemb'⟩ | ⟨_, φ',
                    hemb'⟩
                  · exact htarg L hL hUniq hGN hRest ht hmaxF φ' hemb'
                  · have hmaxF_rev : ∀ F ∈ L.map List.reverse, F.length ≤ maxFace := by
                      intro F hF; obtain ⟨F0, hF0, rfl⟩ := List.mem_map.mp hF
                      simpa using hmaxF F0 hF0
                    obtain ⟨a, ha_mem, hiso_rev⟩ := htarg (L.map List.reverse) (goodList_reverse hL)
                      (allUniq_reverse hUniq) (goodListNodesStatic_reverse hL hUniq hGN)
                      (staticIsRestricted_reverse hL hUniq hGN hRest) (tameTightS7_fgraph_reverse
                        ht)
                      hmaxF_rev φ' hemb'
                    exact ⟨a, ha_mem, iso_fgraph_reverse_left hiso_rev⟩
                · exact Bool.noConfusion hok
            · -- tag = 7: Archive leaf (14-bit `archIdx`)
              split at hok
              · rename_i hleaf
                refine ⟨fun L hL hUniq _ hRest _ _ φ hemb => ?_, hcont _ _ htbl hok⟩
                obtain ⟨a, hget, hiso⟩ := iso_fgraph_of_checkArchLeaf hleaf hUniq hRest hemb
                exact ⟨a, archTree_getAt_mem hget, hiso⟩
              · exact Bool.noConfusion hok

theorem forall_seedsS7_nil {maxFace : ℕ} {arch : List (List (List ℕ))} :
    ∀ e ∈ ([] : List (ℕ × PeelState)), CertifiedS7 maxFace arch e.2 :=
  fun _ h => nomatch h

theorem forall_seedsS7_cons {maxFace : ℕ} {arch : List (List (List ℕ))}
    {s : ℕ} {P : PeelState} {rest : List (ℕ × PeelState)}
    (hP : CertifiedS7 maxFace arch P)
    (hrest : ∀ e ∈ rest, CertifiedS7 maxFace arch e.2) :
    ∀ e ∈ (s, P) :: rest, CertifiedS7 maxFace arch e.2 :=
  fun e he => by
    rcases List.mem_cons.mp he with rfl | hr
    · exact hP
    · exact hrest e hr

end Kepler.Graphs.StaticCert
