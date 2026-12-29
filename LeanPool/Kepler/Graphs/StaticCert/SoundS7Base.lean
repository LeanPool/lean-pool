/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Spec
public import LeanPool.Kepler.Graphs.StaticCert.SoundPrePrune
public import LeanPool.Kepler.Graphs.StaticPeel.JordanPeel

/-!
# Sound S7Base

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

/-! ## §1 `CertifiedS7` Predicate & Placed / Unplaced Face Partition -/

/-- A `PeelState` `P` is `CertifiedS7` for `(maxFace, arch)` if every `S7`-tame, restricted
planar `fgraph` `L` with face lengths `≤ maxFace` that embeds `P` is isomorphic (`inIso`)
to some archive graph in `arch`. Works uniformly for ALL `maxFace ∈ {3, 4, 5, 6}`. -/
def CertifiedS7 (maxFace : ℕ) (arch : List (List (List ℕ))) (P : PeelState) : Prop :=
  ∀ (L : fgraph ℕ) (hL : GoodList L),
    AllUniq L → GoodListNodesStatic L hL → StaticIsRestricted (HL L hL) →
    tameTightS7Fgraph L → (∀ F ∈ L, F.length ≤ maxFace) →
    ∀ (φ : ℕ → ℕ), Embeds P L hL φ → inIso L {a | a ∈ arch}
theorem list_perm_filter_partition {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm

/-- Test whether the face agrees up to cyclic rotation with a relabeled closed face. -/
noncomputable def isPlacedPred (P : PeelState) (φ : ℕ → ℕ) (F : List ℕ) : Bool :=
  @decide (∃ f ∈ P.finals, cong (f.map φ) F) (Classical.propDecidable _)

private noncomputable def placedFaces (P : PeelState) (φ : ℕ → ℕ) (L : fgraph ℕ) : List (List ℕ) :=
  L.filter (isPlacedPred P φ)

/-- Filter the archive graph to keep only faces absent from the current closed-face list. -/
noncomputable def unplacedFaces (P : PeelState) (φ : ℕ → ℕ) (L : fgraph ℕ) : List (List ℕ) :=
  L.filter (fun F => !isPlacedPred P φ F)
private theorem mem_placedFaces_iff {P : PeelState} {φ : ℕ → ℕ} {L : fgraph ℕ} {F : List ℕ} :
    F ∈ placedFaces P φ L ↔ F ∈ L ∧ ∃ f ∈ P.finals, cong (f.map φ) F := by
  simp [placedFaces, isPlacedPred]
theorem mem_unplacedFaces_iff {P : PeelState} {φ : ℕ → ℕ} {L : fgraph ℕ} {F : List ℕ} :
    F ∈ unplacedFaces P φ L ↔ F ∈ L ∧ ∀ f ∈ P.finals, ¬ cong (f.map φ) F := by
  simp [unplacedFaces, isPlacedPred]
private theorem perm_placed_unplaced (P : PeelState) (φ : ℕ → ℕ) (L : fgraph ℕ) :
    L.Perm (placedFaces P φ L ++ unplacedFaces P φ L) :=
  list_perm_filter_partition (isPlacedPred P φ) L

/-- Choose the archive face matching the relabeled closed face, or the empty cycle if absent. -/
noncomputable def faceOfFinal (_P : PeelState) (L : fgraph ℕ) (φ : ℕ → ℕ)
    (f : List ℕ) : List ℕ := by
  classical
  exact if h : ∃ F ∈ L, cong (f.map φ) F then h.choose else []
theorem faceOfFinal_spec {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {f : List ℕ} (hf : f ∈ P.finals) :
    faceOfFinal P L φ f ∈ L ∧ cong (f.map φ) (faceOfFinal P L φ f) := by
  classical
  have hex : ∃ F ∈ L, cong (f.map φ) F := hemb.finals_in_L f hf
  simpa [faceOfFinal, hex] using hex.choose_spec
private theorem mem_of_mem_listPairs {F : List ℕ} {d : ℕ × ℕ} (hd : d ∈ listPairs F) :
    d.1 ∈ F ∧ d.2 ∈ F := by
  obtain ⟨h1, h2⟩ := List.of_mem_zip hd
  refine ⟨h1, ?_⟩
  rcases List.mem_append.mp h2 with h2a | h2b
  · exact List.mem_of_mem_drop h2a
  · exact List.mem_of_mem_take h2b
private theorem face_eq_of_mem_listPairs {L : fgraph ℕ} (hL : GoodList L)
    {F₁ F₂ : List ℕ} (h₁ : F₁ ∈ L) (h₂ : F₂ ∈ L) {d : ℕ × ℕ}
    (hd₁ : d ∈ listPairs F₁) (hd₂ : d ∈ listPairs F₂) : F₁ = F₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  by_contra hne
  have hij : i ≠ j := fun h => hne (by subst h; rfl)
  have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hL.1).2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact hdisj i j (by simp [hi]) (by simp [hj]) hlt (by simpa using hd₁) (by simpa using hd₂)
  · exact hdisj j i (by simp [hj]) (by simp [hi]) hgt (by simpa using hd₂) (by simpa using hd₁)
theorem cong_eq_of_allUniq {L : fgraph ℕ} (hL : GoodList L) (_hUniq : AllUniq L)
    {F₁ F₂ : List ℕ} (h₁ : F₁ ∈ L) (h₂ : F₂ ∈ L) (hc : cong F₁ F₂) : F₁ = F₂ := by
  have hne : F₁ ≠ [] := hL.2.1 F₁ h₁
  have hlp_pos : 0 < (listPairs F₁).length := by
    rw [listPairs_length]
    exact List.length_pos_of_ne_nil hne
  have hd_mem : (listPairs F₁)[0]'hlp_pos ∈ listPairs F₁ := List.getElem_mem hlp_pos
  have hd_in2 : (listPairs F₁)[0]'hlp_pos ∈ listPairs F₂ := ((listPairs_cong_iff hc).1 _).mp hd_mem
  exact face_eq_of_mem_listPairs hL h₁ h₂ hd_mem hd_in2
theorem finals_map_faceOfFinal_nodup {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (_hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    (P.finals.map (faceOfFinal P L φ)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map] at hij
  by_contra hne
  have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi : i.val < P.finals.length := by simpa using i.isLt
  have hj : j.val < P.finals.length := by simpa using j.isLt
  have hfi : P.finals[i.val]'hi ∈ P.finals := List.getElem_mem hi
  have hfj : P.finals[j.val]'hj ∈ P.finals := List.getElem_mem hj
  obtain ⟨hFiL, hci⟩ := faceOfFinal_spec hemb hfi
  obtain ⟨_, hcj⟩ := faceOfFinal_spec hemb hfj
  have hFne : (P.finals[i.val]'hi).map φ ≠ [] := by
    intro hnil
    have hlen := cong_length hci
    rw [hnil, List.length_nil] at hlen
    exact (hL.2.1 _ hFiL) (List.eq_nil_of_length_eq_zero hlen.symm)
  have hlp_len : 0 < (listPairs ((P.finals[i.val]'hi).map φ)).length := by
    rw [listPairs_length]; exact List.length_pos_of_ne_nil hFne
  set d := (listPairs ((P.finals[i.val]'hi).map φ))[0]'hlp_len
  have hdi : d ∈ listPairs ((P.finals[i.val]'hi).map φ) := List.getElem_mem hlp_len
  have hdj : d ∈ listPairs ((P.finals[j.val]'hj).map φ) := by
    have hdF : d ∈ listPairs (faceOfFinal P L φ (P.finals[i.val]'hi)) := ((listPairs_cong_iff hci).1
      d).mp hdi
    rw [hij] at hdF
    exact ((listPairs_cong_iff hcj).1 d).mpr hdF
  have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hemb.finals_darts_nodup).2
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · exact hdisj i.val j.val (by simp [hi]) (by simp [hj]) hlt (by simpa using hdi) (by simpa using
    hdj)
  · exact hdisj j.val i.val (by simp [hj]) (by simp [hi]) hgt (by simpa using hdj) (by simpa using
    hdi)
private theorem perm_finals_placedFaces {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    (P.finals.map (faceOfFinal P L φ)).Perm (placedFaces P φ L) := by
  have hnd1 : (P.finals.map (faceOfFinal P L φ)).Nodup := finals_map_faceOfFinal_nodup hUniq hemb
  have hndL : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hFne : L[i.val]'i.isLt ≠ [] := hL.2.1 _ (List.getElem_mem i.isLt)
    have hlp : 0 < (listPairs (L[i.val]'i.isLt)).length := by
      rw [listPairs_length]; exact List.length_pos_of_ne_nil hFne
    set d := (listPairs (L[i.val]'i.isLt))[0]'hlp
    have hdi : d ∈ listPairs (L[i.val]'i.isLt) := List.getElem_mem hlp
    dsimp only at hij
    have hdj : d ∈ listPairs (L[j.val]'j.isLt) := by rw [← hij]; exact hdi
    have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hL.1).2
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact hdisj i.val j.val (by simp [i.isLt]) (by simp [j.isLt]) hlt (by simpa using hdi) (by
      simpa using hdj)
    · exact hdisj j.val i.val (by simp [j.isLt]) (by simp [i.isLt]) hgt (by simpa using hdj) (by
      simpa using hdi)
  have hnd2 : (placedFaces P φ L).Nodup := hndL.filter _
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun F => ?_
  rw [List.mem_map, mem_placedFaces_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hFL, hc⟩ := faceOfFinal_spec hemb hf
    exact ⟨hFL, f, hf, hc⟩
  · rintro ⟨hFL, f, hf, hc⟩
    obtain ⟨hFL', hc'⟩ := faceOfFinal_spec hemb hf
    exact ⟨f, hf, cong_eq_of_allUniq hL hUniq hFL' hFL (cong_trans (cong_sym hc') hc)⟩
theorem perm_L_finals_unplaced {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    L.Perm (P.finals.map (faceOfFinal P L φ) ++ unplacedFaces P φ L) :=
  (perm_placed_unplaced P φ L).trans ((perm_finals_placedFaces hUniq hemb).symm.append_right _)
theorem mem_faceOfFinal_iff {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {f : List ℕ} (hf : f ∈ P.finals)
    {v : ℕ} (hv : v < P.nv) :
    φ v ∈ faceOfFinal P L φ f ↔ v ∈ f := by
  obtain ⟨_, hc⟩ := faceOfFinal_spec hemb hf
  rw [← cong_mem hc, List.mem_map]
  constructor
  · rintro ⟨u, hu, huq⟩
    have huv : u = v := hemb.inj (hemb.finals_verts f hf u hu) hv huq
    exact huv ▸ hu
  · intro hvf; exact ⟨v, hvf, rfl⟩
theorem length_faceOfFinal {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {f : List ℕ} (hf : f ∈ P.finals) :
    (faceOfFinal P L φ f).length = f.length := by
  obtain ⟨_, hc⟩ := faceOfFinal_spec hemb hf
  simpa using (cong_length hc).symm
theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem faceSqSum_le_placed_w {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {w : List ℕ → ℕ} (hadm1 : admissible1F w L) :
    faceSqSum P.finals ≤ (P.finals.map fun f => w (faceOfFinal P L φ f)).sum := by
  rw [faceSqSum_eq]
  refine list_sum_map_le P.finals _ _ fun f hf => ?_
  obtain ⟨hFL, _⟩ := faceOfFinal_spec hemb hf
  rw [← length_faceOfFinal hemb hf]
  exact hadm1 _ hFL
private theorem squanderFace_ge_of_len {n k : ℕ} (hge : k ≤ n) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    squanderFace k ≤ squanderFace n := by
  unfold squanderFace squanderTarget
  rcases Nat.lt_or_ge n 7 with hlt | hge7
  · rcases hk with rfl | rfl | rfl <;> interval_cases n <;> simp
  · have h3 : Nat.beq n 3 = false := by
      exact Bool.eq_false_iff.mpr fun h => absurd (Nat.eq_of_beq_eq_true h) (by omega)
    have h4 : Nat.beq n 4 = false := by
      exact Bool.eq_false_iff.mpr fun h => absurd (Nat.eq_of_beq_eq_true h) (by omega)
    have h5 : Nat.beq n 5 = false := by
      exact Bool.eq_false_iff.mpr fun h => absurd (Nat.eq_of_beq_eq_true h) (by omega)
    have h6 : Nat.beq n 6 = false := by
      exact Bool.eq_false_iff.mpr fun h => absurd (Nat.eq_of_beq_eq_true h) (by omega)
    rcases hk with rfl | rfl | rfl <;> simp [h3, h4, h5, h6]

/-- Cascading `effSplitMaxFaceS7` upper bound on EVERY unplaced face of `L`! -/
theorem unplaced_len_le_effSplitMaxFaceS7 {maxFace : ℕ} {P : PeelState}
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {w : List ℕ → ℕ} (hadm1 : admissible1F w L) (hw_lt : (L.map w).sum < squanderTarget)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {F : List ℕ} (hFu : F ∈ unplacedFaces P φ L) :
    F.length ≤ effSplitMaxFaceS7 maxFace (faceSqSum P.finals) := by
  have hFL : F ∈ L := (mem_unplacedFaces_iff.mp hFu).1
  have hsum : (L.map w).sum = (P.finals.map (fun f => w (faceOfFinal P L φ f))).sum +
      ((unplacedFaces P φ L).map w).sum := by
    have hp := (perm_L_finals_unplaced hUniq hemb).map w
    rw [hp.sum_eq, List.map_append, List.sum_append, List.map_map]; rfl
  have hF_le : w F ≤ ((unplacedFaces P φ L).map w).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hFu)
  have hpl := faceSqSum_le_placed_w hemb hadm1
  have hFw : squanderFace F.length ≤ w F := hadm1 F hFL
  unfold effSplitMaxFaceS7
  by_cases h1 : (Nat.ble 4 maxFace && Nat.ble squanderTarget (faceSqSum P.finals + 2058)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    by_contra hgt
    have hsq : squanderFace 4 ≤ squanderFace F.length := squanderFace_ge_of_len (by omega) (Or.inl
      rfl)
    have h4v : squanderFace 4 = 2058 := rfl
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : (Nat.ble 5 maxFace && Nat.ble squanderTarget (faceSqSum P.finals + 4819)) = true
    · rw [ite_eq_left h2]
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      by_contra hgt
      have hsq : squanderFace 5 ≤ squanderFace F.length := squanderFace_ge_of_len (by omega) (Or.inr
        (Or.inl rfl))
      have h5v : squanderFace 5 = 4819 := rfl
      omega
    · rw [ite_eq_right h2]
      by_cases h3 : (Nat.ble 6 maxFace && Nat.ble squanderTarget (faceSqSum P.finals + 7120)) = true
      · rw [ite_eq_left h3]
        simp only [Bool.and_eq_true, Nat.ble_eq] at h3
        by_contra hgt
        have hsq : squanderFace 6 ≤ squanderFace F.length := squanderFace_ge_of_len (by omega)
          (Or.inr (Or.inr rfl))
        have h6v : squanderFace 6 = 7120 := rfl
        omega
      · rw [ite_eq_right h3]
        exact hmaxF F hFL
private theorem mem_vertsF_iff {L : fgraph ℕ} {x : ℕ} :
    x ∈ vertsF L ↔ ∃ F ∈ L, x ∈ F := by
  simp [vertsF, List.mem_eraseDups, List.mem_flatten]
theorem mem_vertsF_of_lt_nv {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) :
    φ v ∈ vertsF L := by
  obtain ⟨d, hd, hd1⟩ := hemb.verts_covered v hv
  obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp (placedDarts_subset_listOfDarts hemb hd)
  exact mem_vertsF_iff.mpr ⟨F, hFL, hd1 ▸ (mem_of_mem_listPairs hdF).1⟩
theorem maxV_of_tame10 {L : fgraph ℕ} (ht10 : tame10F L) :
    ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤ 15 := by
  intro vs hnd hsub
  have hsub_v : ∀ v ∈ vs, v ∈ vertsF L := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := hsub v hv
    obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp hd
    exact mem_vertsF_iff.mpr ⟨F, hFL, (mem_of_mem_listPairs hdF).1⟩
  exact le_trans (List.Subperm.length_le (List.subperm_of_subset hnd hsub_v)) ht10.2
theorem holes_nil_all_placed {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (hnil : P.holes = []) :
    (∀ d ∈ listOfDarts L, d ∈ placedDarts P φ) ∧
    unplacedFaces P φ L = [] ∧
    (vertsF L).length = P.nv := by
  have hhd_nil : holeDarts P φ = [] := by simp [holeDarts, hnil]
  have he_closed : ∀ d ∈ placedDarts P φ, (HL L hL).edgeMap d ∈ placedDarts P φ := by
    intro d hd
    have hdL := placedDarts_subset_listOfDarts hemb hd
    rw [edgeMap_HL hL hdL]
    by_contra hnot
    have hbdry : (d.2, d.1) ∈ holeDarts P φ :=
      (hemb.holes_eq_bdry (d.2, d.1)).mpr ⟨hL.2.2 d hdL, hnot, hd⟩
    rw [hhd_nil] at hbdry; simp at hbdry
  have hf_closed : ∀ d ∈ placedDarts P φ, (HL L hL).faceMap d ∈ placedDarts P φ :=
    fun d hd => placedDarts_faceMap_closed hUniq hemb hd
  have hn_closed : ∀ d ∈ placedDarts P φ, (HL L hL).nodeMap d ∈ placedDarts P φ := by
    intro d hd
    have hdL := placedDarts_subset_listOfDarts hemb hd
    have hfi : (HL L hL).faceMap.symm d ∈ placedDarts P φ := by
      have h1 : (HL L hL).faceMap ((HL L hL).faceMap.symm d) ∈ placedDarts P φ := by simpa using hd
      exact (placedDarts_faceMap_iff hUniq hemb ((mem_darts_HL_iff hL).mp
        ((HL L hL).faceMap_permutes.symm.apply_mem ((mem_darts_HL_iff hL).mpr hdL)))).mp h1
    have hnef : (HL L hL).nodeMap d = (HL L hL).edgeMap ((HL L hL).faceMap.symm d) := by
      have := nodeMap_faceMap_eq_edgeMap_HL hL ((HL L hL).faceMap.symm d); simpa using this
    rw [hnef]; exact he_closed _ hfi
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil P.finals hemb.finals_ne_nil
  obtain ⟨F₀, hF₀L, hcong₀⟩ := hemb.finals_in_L f₀ hf₀
  have hF₀ne : F₀ ≠ [] := hL.2.1 F₀ hF₀L
  have hlp₀_ne : listPairs (f₀.map φ) ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by
      rw [listPairs_length, (listPairs_cong_iff hcong₀).2]
      exact List.length_pos_iff_ne_nil.mpr hF₀ne)
  obtain ⟨x₀, hx₀p⟩ := List.exists_mem_of_ne_nil _ hlp₀_ne
  have hx₀ : x₀ ∈ placedDarts P φ := List.mem_flatten.mpr ⟨listPairs (f₀.map φ), List.mem_map.mpr
    ⟨f₀, hf₀, rfl⟩, hx₀p⟩
  have hx₀D : x₀ ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr (placedDarts_subset_listOfDarts hemb
    hx₀)
  have hall_darts : ∀ d ∈ listOfDarts L, d ∈ placedDarts P φ := by
    intro d hd
    have hdD : d ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hd
    have hcomp_eq : (HL L hL).combComponent x₀ = (HL L hL).combComponent d := by
      have h1 : (HL L hL).combComponent x₀ ∈ (HL L hL).setOfComponents := ⟨x₀, hx₀D, rfl⟩
      have h2 : (HL L hL).combComponent d ∈ (HL L hL).setOfComponents := ⟨d, hdD, rfl⟩
      obtain ⟨C, hC⟩ := Set.ncard_eq_one.mp hRest.connected
      rw [hC] at h1 h2
      exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
    have hin : d ∈ (HL L hL).combComponent x₀ := hcomp_eq ▸ (HL L hL).mem_combComponent_self d
    obtain ⟨p, k, hp0, hpk, hp⟩ := hin
    have hstay : ∀ i ≤ k, p i ∈ placedDarts P φ := by
      intro i; induction i with
      | zero => intro _; rw [hp0]; exact hx₀
      | succ i ih =>
        intro hik
        have hst := ((HL L hL).isPath_succ p i).mp ((HL L hL).isPath_mono hp hik) |>.2
        rcases hst with h | h | h
        · rw [h]; exact he_closed _ (ih (by omega))
        · rw [h]; exact hn_closed _ (ih (by omega))
        · rw [h]; exact hf_closed _ (ih (by omega))
    rw [← hpk]; exact hstay k (le_refl k)
  have hunp : unplacedFaces P φ L = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun F hF => ?_
    obtain ⟨hFL, hnot⟩ := mem_unplacedFaces_iff.mp hF
    have hFne : F ≠ [] := hL.2.1 F hFL
    have hlp_pos : 0 < (listPairs F).length := by
      rw [listPairs_length]
      exact List.length_pos_of_ne_nil hFne
    set d := (listPairs F)[0]'hlp_pos
    have hdF : d ∈ listPairs F := List.getElem_mem hlp_pos
    have hdP : d ∈ placedDarts P φ := hall_darts d (rxMemListDarts.mpr ⟨F, hFL, hdF⟩)
    obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hdP
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
    obtain ⟨F', hF'L, hc'⟩ := hemb.finals_in_L f hf
    have hdF' : d ∈ listPairs F' := ((listPairs_cong_iff hc').1 d).mp hdlp
    have hFeq : F = F' := face_eq_of_mem_listPairs hL hFL hF'L hdF hdF'
    exact hnot f hf (hFeq ▸ hc')
  have hvlen : (vertsF L).length = P.nv := by
    let img := (List.range P.nv).map φ
    have himg_nd : img.Nodup :=
      List.Nodup.map_on (fun a ha b hb hab => hemb.inj (List.mem_range.mp ha) (List.mem_range.mp hb)
        hab) List.nodup_range
    have hperm : (vertsF L).Perm img := by
      refine (List.perm_ext_iff_of_nodup (vertsF_nodup L) himg_nd).mpr fun x => ?_
      rw [mem_vertsF_iff, List.mem_map]
      constructor
      · rintro ⟨F, hFL, hxF⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxF
        have hdF : (F[k]'hk, F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F := by
          rw [← listPairs_getElem hk]; exact List.getElem_mem _
        have hdP := hall_darts _ (rxMemListDarts.mpr ⟨F, hFL, hdF⟩)
        obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hdP
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
        obtain ⟨u, hu, huq⟩ := List.mem_map.mp (mem_of_mem_listPairs hdlp).1
        exact ⟨u, List.mem_range.mpr (hemb.finals_verts f hf u hu), huq⟩
      · rintro ⟨u, hu, rfl⟩
        exact mem_vertsF_iff.mp (mem_vertsF_of_lt_nv hemb (List.mem_range.mp hu))
    rw [hperm.length_eq, List.length_map, List.length_range]
  exact ⟨hall_darts, hunp, hvlen⟩

/-! ## §2 Hole-Ownership Partition of Unplaced Faces -/
private theorem mem_arcSlice_sub {C : List ℕ} {iStart iEnd v : ℕ}
    (hv : v ∈ arcSlice C iStart iEnd) : v ∈ C := by
  unfold arcSlice at hv
  have h1 := List.mem_of_mem_drop (List.mem_of_mem_take hv)
  rcases List.mem_append.mp h1 with hC | hT
  · exact hC
  · exact List.mem_of_mem_take hT
private theorem mem_arcSlice_of_range {C : List ℕ} {iStart iEnd k : ℕ}
    (h1 : iStart ≤ k) (h2 : k ≤ iEnd) (hk : k < C.length) :
    C[k]'hk ∈ arcSlice C iStart iEnd := by
  unfold arcSlice
  have hidx : k - iStart < (((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1)).length := by
    rw [List.length_take, List.length_drop, List.length_append]; omega
  have hget : (((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1))[k - iStart]'hidx = C[k]'hk :=
    by
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega)]
    congr 1; omega
  rw [← hget]
  exact List.getElem_mem hidx
private theorem freshRange_ge {start n v : ℕ} (hv : v ∈ freshRange start n) : start ≤ v := by
  unfold freshRange at hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  omega
private theorem applyContacts_props_aux (nv0 : ℕ) {C : List ℕ} {cs : List (ℕ × ℕ)} {lastCi nextV :
  ℕ}
    {faceAcc : List ℕ} {holesAcc : List (List ℕ)}
    (hnv : nv0 ≤ nextV)
    (hface : ∀ u ∈ faceAcc, u ∈ C ∨ nv0 ≤ u)
    (hholes : ∀ sh ∈ holesAcc, ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u)
    (hcs : ∀ c ∈ cs, c.1 < C.length) :
    let res := applyContacts C cs lastCi nextV faceAcc holesAcc
    nextV ≤ res.2.1 ∧
    (∀ u ∈ res.2.2.1, u ∈ C ∨ nv0 ≤ u) ∧
    (∀ sh ∈ res.2.2.2, ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u) ∧
    (∀ k (hk : k < C.length), lastCi < k → k ≤ res.1 →
      C[k]'hk ∈ res.2.2.1 ∨ ∃ sh ∈ res.2.2.2, C[k]'hk ∈ sh) ∧
    (∀ u ∈ faceAcc, u ∈ res.2.2.1) ∧
    (∀ sh ∈ holesAcc, sh ∈ res.2.2.2) := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil =>
    refine ⟨le_refl _, hface, hholes, fun k hk h1 h2 => ?_, fun _ h => h, fun _ h => h⟩
    simp only [applyContacts] at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    have hnc_lt : nextCi < C.length := hcs (nextCi, p) List.mem_cons_self
    have htl_cs : ∀ c ∈ tl, c.1 < C.length := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    let fresh := freshRange nextV p
    let faceAcc' := faceAcc ++ fresh ++ [C.getD nextCi 0]
    let holesAcc' :=
      if p == 0 && nextCi == lastCi + 1 then holesAcc
      else holesAcc ++ [arcSlice C lastCi nextCi ++ fresh.reverse]
    have hnc_eq : C.getD nextCi 0 = C[nextCi]'hnc_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnc_lt]; rfl
    have hnc_mem : C.getD nextCi 0 ∈ C := hnc_eq ▸ List.getElem_mem hnc_lt
    have hface' : ∀ u ∈ faceAcc', u ∈ C ∨ nv0 ≤ u := by
      intro u hu
      simp only [faceAcc', List.mem_append, List.mem_singleton] at hu
      rcases hu with (hu | hu) | rfl
      · exact hface u hu
      · exact Or.inr (le_trans hnv (freshRange_ge hu))
      · exact Or.inl hnc_mem
    have hholes' : ∀ sh ∈ holesAcc', ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u := by
      intro sh hsh u hu
      dsimp only [holesAcc'] at hsh
      split at hsh
      · exact hholes sh hsh u hu
      · rcases List.mem_append.mp hsh with hsh1 | hsh2
        · exact hholes sh hsh1 u hu
        · rw [List.mem_singleton.mp hsh2] at hu
          rcases List.mem_append.mp hu with ha | hf
          · exact Or.inl (mem_arcSlice_sub ha)
          · exact Or.inr (le_trans hnv (freshRange_ge (List.mem_reverse.mp hf)))
    have hih := ih (lastCi := nextCi) (nextV := nextV + p) (by omega) hface' hholes' htl_cs
    rcases hih with ⟨hnv', hf_res, hh_res, hcov, hsub_f, hsub_h⟩
    refine ⟨Nat.le_trans (Nat.le_add_right nextV p) hnv', hf_res, hh_res, ?_, ?_, ?_⟩
    · intro k hk hgt hle
      by_cases hk_le : k ≤ nextCi
      · by_cases hk_eq : k = nextCi
        · subst hk_eq
          left; apply hsub_f
          rw [← hnc_eq]; simp [faceAcc']
        · have hne_skip : ¬(p == 0 && nextCi == lastCi + 1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; omega
          right
          refine ⟨arcSlice C lastCi nextCi ++ fresh.reverse, ?_, ?_⟩
          · apply hsub_h; simp [holesAcc', hne_skip]
          · exact List.mem_append_left _ (mem_arcSlice_of_range (by omega) hk_le hk)
      · exact hcov k hk (by omega) hle
    · intro u hu; apply hsub_f; exact List.mem_append_left _ (List.mem_append_left _ hu)
    · intro sh hsh; apply hsub_h
      dsimp only [holesAcc']; split
      · exact hsh
      · exact List.mem_append_left _ hsh
private theorem validPeelSpecsAux_contacts_lt {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ}
    {m fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec}
    (hsp : sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh) :
    ∀ c ∈ sp.contacts, c.1 < m := by
  induction fuel generalizing lastCi curLen curFresh sp with
  | zero => simp [validPeelSpecsAux] at hsp
  | succ f ih =>
    unfold validPeelSpecsAux at hsp
    dsimp only at hsp
    rcases List.mem_append.mp hsp with hcl | hco
    · split at hcl
      · by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts
              - (P.nv + curFresh))
        · rw [ite_eq_left hmp] at hcl
          obtain ⟨dp, _, hfm⟩ := List.mem_filterMap.mp hcl
          by_cases he : ((if curLen < 3 then 3 - curLen else 0) + dp == 0 && decide (lastCi + 1 < m)
            && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
          · rw [ite_eq_left he] at hfm; cases hfm
          · rw [ite_eq_right he] at hfm; cases hfm; intro c hc; cases hc
        · rw [ite_eq_right hmp] at hcl; cases hcl
      · cases hcl
    · split at hco
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨dci, hdci, hco1⟩ := List.mem_flatMap.mp hco
        obtain ⟨p, _, hco2⟩ := List.mem_flatMap.mp hco1
        split at hco2
        · cases hco2
        · obtain ⟨sp', hsp', rfl⟩ := List.mem_map.mp hco2
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hct
          · rw [List.mem_range] at hdci; omega
          · exact ih hsp' c hct
      · cases hco
private theorem peel_step_verts_cover {maxFace maxVerts : ℕ} {P P' : PeelState}
    {h₀ : List ℕ} {rest : List (List ℕ)}
    (hph : P.holes = h₀ :: rest) (hge2 : 2 ≤ h₀.length)
    (hmem : P' ∈ staticPeelSuccs maxFace maxVerts P 0 0) :
    P.nv ≤ P'.nv ∧
    (∃ newFace subHoles,
      P'.finals = newFace :: P.finals ∧
      P'.holes = rest ++ subHoles ∧
      (∀ u ∈ newFace, u ∈ h₀ ∨ P.nv ≤ u) ∧
      (∀ sh ∈ subHoles, ∀ u ∈ sh, u ∈ h₀ ∨ P.nv ≤ u) ∧
      (∀ v ∈ h₀, v ∈ newFace ∨ ∃ sh ∈ subHoles, v ∈ sh)) := by
  unfold staticPeelSuccs at hmem
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hmem
  have hC : rotateList (P.holes.getD 0 []) 0 = h₀ := by
    rw [hph]; simp only [List.getD_cons_zero, rotateList]
    have hne0 : (h₀.length == 0) = false := by
      exact Bool.eq_false_iff.mpr fun hb => absurd (beq_iff_eq.mp hb) (by omega)
    simp [hne0]
  rw [hC] at hsp
  have hcs_lt : ∀ c ∈ sp.contacts, c.1 < h₀.length := validPeelSpecsAux_contacts_lt hsp
  unfold applyPeelSpec
  dsimp only
  rw [hC, hph, List.eraseIdx_zero]
  set res := applyContacts h₀ sp.contacts 1 P.nv [h₀.getD 0 0, h₀.getD 1 0] []
  have hc0 : h₀.getD 0 0 = h₀[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hc1 : h₀.getD 1 0 = h₀[1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hinit_f : ∀ u ∈ [h₀.getD 0 0, h₀.getD 1 0], u ∈ h₀ ∨ P.nv ≤ u := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Or.inl (hc0 ▸ List.getElem_mem (by omega))
    · exact Or.inl (hc1 ▸ List.getElem_mem (by omega))
  obtain ⟨hnv_le, hf_res, hh_res, hcov, hsub_f, hsub_h⟩ :=
    applyContacts_props_aux P.nv (lastCi := 1) (holesAcc := []) (le_refl P.nv) hinit_f (fun _ h =>
      nomatch h) hcs_lt
  refine ⟨Nat.le_trans hnv_le (Nat.le_add_right _ _), _, _, rfl, rfl, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hf_res u h1
    · exact Or.inr (le_trans hnv_le (freshRange_ge h2))
  · intro sh hsh u hu
    split at hsh
    · exact hh_res sh hsh u hu
    · rcases List.mem_append.mp hsh with hsh1 | hsh2
      · exact hh_res sh hsh1 u hu
      · rw [List.mem_singleton.mp hsh2] at hu
        rcases List.mem_append.mp hu with ha | hf
        · exact Or.inl (mem_arcSlice_sub ha)
        · exact Or.inr (le_trans hnv_le (freshRange_ge (List.mem_reverse.mp hf)))
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hk0 : k = 0
    · subst hk0; left; apply List.mem_append_left; apply hsub_f; rw [← hc0]; exact
      List.mem_cons_self
    · by_cases hk1 : k = 1
      · subst hk1; left; apply List.mem_append_left; apply hsub_f; rw [← hc1]; exact
        List.mem_cons_of_mem _ List.mem_cons_self
      · by_cases hkle : k ≤ res.1
        · rcases hcov k hk (by omega) hkle with hf | ⟨sh, hsh, hvsh⟩
          · exact Or.inl (List.mem_append_left _ hf)
          · right; refine ⟨sh, ?_, hvsh⟩
            split
            · exact hsh
            · exact List.mem_append_left _ hsh
        · have hne_skip : ¬(sp.pClose == 0 && h₀.length == res.1 + 1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; omega
          right
          refine ⟨arcSlice h₀ res.1 h₀.length ++ (freshRange res.2.1 sp.pClose).reverse, ?_, ?_⟩
          · simp [hne_skip]
          · exact List.mem_append_left _ (mem_arcSlice_of_range (by omega) (by omega) hk)
theorem hole_partition_of_embeds_aux
    {maxFace maxVerts : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hmaxV : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤
      maxVerts) :
    ∀ (rem : ℕ) (P : PeelState) (φ : ℕ → ℕ),
      Embeds P L hL φ →
      (listOfDarts L).length - (placedDarts P φ).length ≤ rem →
      ∃ H_faces : List (List (List ℕ)),
        H_faces.length = P.holes.length ∧
        (unplacedFaces P φ L).Perm H_faces.flatten ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
          ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
          H_faces[j]'hj' →
          ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) := by
  have hbase : ∀ (P : PeelState) (φ : ℕ → ℕ), Embeds P L hL φ → P.holes = [] →
      ∃ H_faces : List (List (List ℕ)),
        H_faces.length = P.holes.length ∧
        (unplacedFaces P φ L).Perm H_faces.flatten ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
          ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
          H_faces[j]'hj' →
          ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) := by
    intro P φ hemb hnil
    obtain ⟨_, hunp, _⟩ := holes_nil_all_placed hUniq hRest hemb hnil
    exact ⟨[], by simp [hnil], by simp [hunp], fun j hj => by simp [hnil] at hj, fun j hj => by simp
      [hnil] at hj⟩
  intro rem
  induction rem with
  | zero =>
    intro P φ hemb hrem0
    by_cases hnil : P.holes = []
    · exact hbase P φ hemb hnil
    · exfalso
      have hidx : 0 < P.holes.length := List.length_pos_of_ne_nil hnil
      obtain ⟨P', _, φ', _, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF hmaxV hidx 0
      have hle' : (placedDarts P' φ').length ≤ (listOfDarts L).length :=
        List.Subperm.length_le (List.subperm_of_subset hemb'.finals_darts_nodup (fun _ h =>
          placedDarts_subset_listOfDarts hemb' h))
      omega
  | succ rem ih =>
    intro P φ hemb hrem
    by_cases hnil : P.holes = []
    · exact hbase P φ hemb hnil
    · have hidx : 0 < P.holes.length := List.length_pos_of_ne_nil hnil
      obtain ⟨P', hP'_mem, φ', hφ_eq, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF
        hmaxV hidx 0
      have hle' : (placedDarts P' φ').length ≤ (listOfDarts L).length :=
        List.Subperm.length_le (List.subperm_of_subset hemb'.finals_darts_nodup (fun _ h =>
          placedDarts_subset_listOfDarts hemb' h))
      obtain ⟨H', hH'_len, hH'_perm, hH'_cov, hH'_own⟩ := ih P' φ' hemb' (by omega)
      cases hph : P.holes with
      | nil => exact absurd hph hnil
      | cons h₀ rest =>
        have hh₀_ge2 : 2 ≤ h₀.length := by
          have hv0 := hemb.holes_valid h₀ (by rw [hph]; exact List.mem_cons_self)
          have hge3 : 3 ≤ (h₀.map φ).length := hv0.1
          simp only [List.length_map] at hge3; omega
        obtain ⟨hnv_le, newFace, subHoles, hP'_fin, hP'_hol, hnf_v, hsh_v, hcov0⟩ :=
          peel_step_verts_cover hph hh₀_ge2 hP'_mem
        let F₀ := faceOfFinal P' L φ' newFace
        have hnf_in : newFace ∈ P'.finals := by rw [hP'_fin]; exact List.mem_cons_self
        let H_rest := H'.take rest.length
        let H_sub := H'.drop rest.length
        have hH'_split : H' = H_rest ++ H_sub := (List.take_append_drop rest.length H').symm
        have hH_rest_len : H_rest.length = rest.length := by
          rw [List.length_take, hH'_len, hP'_hol, List.length_append]; omega
        have hunp_perm : (unplacedFaces P φ L).Perm (F₀ :: unplacedFaces P' φ' L) := by
          have hp1 := perm_L_finals_unplaced hUniq hemb
          have hp2 := perm_L_finals_unplaced hUniq hemb'
          have hfin_eq : P'.finals.map (faceOfFinal P' L φ') = F₀ :: P.finals.map (faceOfFinal P L
            φ) := by
            rw [hP'_fin, List.map_cons]
            congr 1
            apply List.map_congr_left
            intro f hf
            have hmf : f.map φ' = f.map φ := List.map_congr_left fun u hu => hφ_eq u
              (hemb.finals_verts f hf u hu)
            obtain ⟨hFL1, hc1⟩ := faceOfFinal_spec hemb' (by
              rw [hP'_fin]
              exact List.mem_cons_of_mem _ hf)
            obtain ⟨hFL2, hc2⟩ := faceOfFinal_spec hemb hf
            rw [hmf] at hc1
            exact cong_eq_of_allUniq hL hUniq hFL1 hFL2 (cong_trans (cong_sym hc1) hc2)
          rw [hfin_eq, List.cons_append] at hp2
          have hp3 : (P.finals.map (faceOfFinal P L φ) ++ unplacedFaces P φ L).Perm
              (P.finals.map (faceOfFinal P L φ) ++ (F₀ :: unplacedFaces P' φ' L)) :=
            hp1.symm.trans (hp2.trans List.perm_middle.symm)
          exact (List.perm_append_left_iff _).mp hp3
        refine ⟨(F₀ :: H_sub.flatten) :: H_rest, ?_, ?_, ?_, ?_⟩
        · simp [hH_rest_len]
        · refine hunp_perm.trans ?_
          simp only [List.flatten_cons, List.cons_append]
          refine List.Perm.cons F₀ (hH'_perm.trans ?_)
          rw [hH'_split, List.flatten_append]
          exact List.perm_append_comm
        · intro j hj hj' v hv
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hv ⊢
            rcases hcov0 v hv with hvnf | ⟨sh, hsh, hvsh⟩
            · refine ⟨F₀, List.mem_cons_self, ?_⟩
              have hv_lt : v < P.nv := hemb.holes_verts h₀ (by rw [hph]; exact List.mem_cons_self) v
                hv
              rw [← hφ_eq v hv_lt]
              exact (mem_faceOfFinal_iff hemb' hnf_in (by omega)).mpr hvnf
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hsh
              have hk' : rest.length + k < P'.holes.length := by
                rw [hP'_hol, List.length_append]
                omega
              have hv_sh' : v ∈ P'.holes[rest.length + k]'hk' := by
                simpa [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)] using
                  hvsh
              obtain ⟨F, hFH', hFv⟩ := hH'_cov (rest.length + k) hk' (by omega) v hv_sh'
              have hv_lt : v < P.nv := hemb.holes_verts h₀ (by rw [hph]; exact List.mem_cons_self) v
                hv
              rw [hφ_eq v hv_lt] at hFv
              refine ⟨F, List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨H'[rest.length + k]'(by
                omega), ?_, hFH'⟩), hFv⟩
              have hk_sub : k < H_sub.length := by
                rw [List.length_drop, hH'_len, hP'_hol, List.length_append]
                omega
              have hget : H_sub[k]'hk_sub = H'[rest.length + k]'(by omega) := List.getElem_drop
              rw [← hget]; exact List.getElem_mem hk_sub
          | succ j' =>
            simp only [List.getElem_cons_succ] at hv ⊢
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
            have hv' : v ∈ P'.holes[j']'hj'_P' := by
              simpa [hP'_hol, List.getElem_append_left hj'_rest] using hv
            obtain ⟨F, hFH', hFv⟩ := hH'_cov j' hj'_P' (by omega) v hv'
            have hrest : rest[j']'hj'_rest ∈ P.holes := by
              rw [hph]
              exact List.mem_cons_of_mem _ (List.getElem_mem hj'_rest)
            have hv_lt : v < P.nv := hemb.holes_verts _ hrest v hv
            rw [hφ_eq v hv_lt] at hFv
            exact ⟨F, by simpa [H_rest, List.getElem_take] using hFH', hFv⟩
        · intro j hj hj' F hF v hv hFv
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hF ⊢
            rcases List.mem_cons.mp hF with rfl | hFsub
            · have hvnf : v ∈ newFace :=
                (mem_faceOfFinal_iff hemb' hnf_in (by omega)).mp (by rwa [hφ_eq v hv])
              rcases hnf_v v hvnf with hvh0 | hge
              · exact hvh0
              · omega
            · obtain ⟨L_sh, hL_sh, hFL_sh⟩ := List.mem_flatten.mp hFsub
              obtain ⟨k, hk_sub, rfl⟩ := List.mem_iff_getElem.mp hL_sh
              have hk_P' : rest.length + k < P'.holes.length := by
                rw [List.length_drop, hH'_len, hP'_hol, List.length_append] at hk_sub
                rw [hP'_hol, List.length_append]
                omega
              have hF_in' : F ∈ H'[rest.length + k]'(by omega) := by
                simpa [H_sub, List.getElem_drop] using hFL_sh
              have hv_sh := hH'_own (rest.length + k) hk_P' (by omega) F hF_in' v (by omega) (by rwa
                [hφ_eq v hv])
              have hsh_mem : P'.holes[rest.length + k]'hk_P' ∈ subHoles := by
                simp [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)]
              rcases hsh_v _ hsh_mem v hv_sh with hvh0 | hge
              · exact hvh0
              · omega
          | succ j' =>
            simp only [List.getElem_cons_succ] at hF ⊢
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
            have hF_in' : F ∈ H'[j']'(by omega) := by simpa [H_rest, List.getElem_take] using hF
            have hv_r := hH'_own j' hj'_P' (by omega) F hF_in' v (by omega) (by rwa [hφ_eq v hv])
            simpa [hP'_hol, List.getElem_append_left hj'_rest] using hv_r
theorem hole_partition_of_embeds
    {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht10 : tame10F L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    ∃ H_faces : List (List (List ℕ)),
      H_faces.length = P.holes.length ∧
      (unplacedFaces P φ L).Perm H_faces.flatten ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
        ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈
        H_faces[j]'hj' →
        ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) :=
  hole_partition_of_embeds_aux hUniq hGN hRest hmaxF (maxV_of_tame10 ht10)
    (listOfDarts L).length P φ hemb (Nat.sub_le _ _)

/-! ## §3 Exact `squanderVertexS7Exact = squanderVertexS7` & `minVertexWeightS7` Lower Bound -/
private theorem sqvS7_ne_zero_eq (t q r5 r6 : ℕ) :
    0 < r5 + r6 →
    squanderVertexS7Exact t q r5 r6 =
      (if Nat.blt (t + q + (r5 + r6)) 3 || Nat.blt 6 (t + q + (r5 + r6)) then 15410
       else if Nat.beq (t + q + (r5 + r6)) 6 then
         match t, q, r5, r6 with | 5, 0, 1, 0 => 12160 | 5, 0, 0, 1 => 13415 | _, _, _, _ => 15410
       else match t, q, r5, r6 with
         | 2, 0, 1, 0 => 6553 | 2, 0, 0, 1 => 8854 | 3, 1, 1, 0 => 8963 | 3, 1, 0, 1 => 10284
         | 2, 2, 1, 0 => 13466 | 2, 2, 0, 1 => 14787 | 2, 1, 2, 0 => 14392 | 2, 1, 1, 1 => 15410
         | 2, 1, 0, 2 => 15410 | 1, 3, 1, 0 => 15410 | 1, 3, 0, 1 => 15410 | 4, 0, 1, 0 => 5915
         | 4, 0, 0, 1 => 7655 | 3, 0, 2, 0 => 11819 | 2, 0, 2, 0 => 9916 | 2, 0, 3, 0 => 15410
         | 3, 0, 1, 1 => 12714 | 0, 3, 1, 0 => 11555 | _, _, _, _ => 2058 * q + 4819 * r5 + 7120 *
           r6) := by
  intro hcd
  cases r5 with
  | zero => cases r6 with | zero => omega | succ _ => rfl
  | succ _ => rfl
theorem squanderVertexS7Exact_eq (t q r5 r6 : ℕ) :
    squanderVertexS7Exact t q r5 r6 = squanderVertexS7 t q r5 r6 := by
  by_cases hr0 : r5 = 0 ∧ r6 = 0
  · rcases hr0 with ⟨rfl, rfl⟩
    simp only [squanderVertexS7Exact, squanderVertexS7, Nat.add_zero, Nat.beq_eq, ↓reduceIte]
    exact squanderVertexFast_eq t q
  · have hne : ∀ a b, a ≠ b → Nat.beq a b = false :=
      fun a b h => Bool.eq_false_iff.mpr fun hh => h (Nat.eq_of_beq_eq_true hh)
    rw [sqvS7_ne_zero_eq t q r5 r6 (by omega)]; unfold squanderVertexS7; dsimp only
    simp only [hne (r5 + r6) 0 (by omega), Bool.false_eq_true, ↓reduceIte, squanderTarget]
    by_cases hdeg : t + q + (r5 + r6) < 3 ∨ 6 < t + q + (r5 + r6)
    · have ht : (Nat.blt (t + q + (r5 + r6)) 3 || Nat.blt 6 (t + q + (r5 + r6))) = true := by rcases
      hdeg with h|h <;> simp [Nat.blt_eq, h]
      simp only [ht, ↓reduceIte]
    · have hf : (Nat.blt (t + q + (r5 + r6)) 3 || Nat.blt 6 (t + q + (r5 + r6))) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rcases Bool.or_eq_true_iff.mp h with h1 | h2
        · have := Nat.blt_eq.mp h1
          omega
        · have := Nat.blt_eq.mp h2
          omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hd6 : t + q + (r5 + r6) = 6
      · simp only [Nat.beq_eq.mpr hd6, Bool.true_and, ↓reduceIte]
        by_cases h1 : t=5∧q=0∧r5=1∧r6=0; · rcases h1 with ⟨rfl,rfl,rfl,rfl⟩; rfl
        by_cases h2 : t=5∧q=0∧r5=0∧r6=1; · rcases h2 with ⟨rfl,rfl,rfl,rfl⟩; rfl
        have hA : (Nat.beq t 5 && Nat.beq q 0 && Nat.beq (r5 + r6) 1) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          simp only [Bool.and_eq_true, Nat.beq_eq] at h
          omega
        rw [ite_eq_left (by simp [hA])]; split <;> first | rfl | (exfalso; simp_all)
      · simp only [hne _ _ hd6, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hcases :
          (t=2∧q=0∧r5=1∧r6=0)∨(t=2∧q=0∧r5=0∧r6=1)∨(t=3∧q=1∧r5=1∧r6=0)∨(t=3∧q=1∧r5=0∧r6=1)∨
            (t=2∧q=2∧r5=1∧r6=0)∨(t=2∧q=2∧r5=0∧r6=1)∨(t=2∧q=1∧r5=2∧r6=0)∨(t=2∧q=1∧r5=1∧r6=1)∨
            (t=2∧q=1∧r5=0∧r6=2)∨(t=1∧q=3∧r5=1∧r6=0)∨(t=1∧q=3∧r5=0∧r6=1)∨(t=4∧q=0∧r5=1∧r6=0)∨
            (t=4∧q=0∧r5=0∧r6=1)∨(t=3∧q=0∧r5=2∧r6=0)∨(t=2∧q=0∧r5=2∧r6=0)∨(t=2∧q=0∧r5=3∧r6=0)∨
            (t=3∧q=0∧r5=1∧r6=1)∨(t=0∧q=3∧r5=1∧r6=0) ∨ True := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr trivial)))))))))))))))))
        by_cases h18 :
          (t=2∧q=0∧r5=1∧r6=0)∨(t=2∧q=0∧r5=0∧r6=1)∨(t=3∧q=1∧r5=1∧r6=0)∨(t=3∧q=1∧r5=0∧r6=1)∨
            (t=2∧q=2∧r5=1∧r6=0)∨(t=2∧q=2∧r5=0∧r6=1)∨(t=2∧q=1∧r5=2∧r6=0)∨(t=2∧q=1∧r5=1∧r6=1)∨
            (t=2∧q=1∧r5=0∧r6=2)∨(t=1∧q=3∧r5=1∧r6=0)∨(t=1∧q=3∧r5=0∧r6=1)∨(t=4∧q=0∧r5=1∧r6=0)∨
            (t=4∧q=0∧r5=0∧r6=1)∨(t=3∧q=0∧r5=2∧r6=0)∨(t=2∧q=0∧r5=2∧r6=0)∨(t=2∧q=0∧r5=3∧r6=0)∨
            (t=3∧q=0∧r5=1∧r6=1)∨(t=0∧q=3∧r5=1∧r6=0)
        · rcases h18 with
          ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
          | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
          | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
          | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
          | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
          <;> rfl
        · clear hcases
          have hl : ∀ a b c d,
            ¬((a=2∧b=0∧c=1∧d=0)∨(a=2∧b=0∧c=0∧d=1)∨(a=3∧b=1∧c=1∧d=0)∨(a=3∧b=1∧c=0∧d=1)∨
              (a=2∧b=2∧c=1∧d=0)∨(a=2∧b=2∧c=0∧d=1)∨(a=2∧b=1∧c=2∧d=0)∨(a=2∧b=1∧c=1∧d=1)∨
              (a=2∧b=1∧c=0∧d=2)∨(a=1∧b=3∧c=1∧d=0)∨(a=1∧b=3∧c=0∧d=1)∨(a=4∧b=0∧c=1∧d=0)∨
              (a=4∧b=0∧c=0∧d=1)∨(a=3∧b=0∧c=2∧d=0)∨(a=2∧b=0∧c=2∧d=0)∨(a=2∧b=0∧c=3∧d=0)∨
              (a=3∧b=0∧c=1∧d=1)∨(a=0∧b=3∧c=1∧d=0)) →
              (match a, b, c, d with
                | 2,0,1,0 => 6553 | 2,0,0,1 => 8854 | 3,1,1,0 => 8963 | 3,1,0,1 => 10284
                | 2,2,1,0 => 13466 | 2,2,0,1 => 14787 | 2,1,2,0 => 14392 | 2,1,1,1 => 15410
                | 2,1,0,2 => 15410 | 1,3,1,0 => 15410 | 1,3,0,1 => 15410 | 4,0,1,0 => 5915
                | 4,0,0,1 => 7655 | 3,0,2,0 => 11819 | 2,0,2,0 => 9916 | 2,0,3,0 => 15410
                | 3,0,1,1 => 12714 | 0,3,1,0 => 11555 | _,_,_,_ => 2058*b+4819*c+7120*d) =
                  2058*b+4819*c+7120*d := by
            intro a b c d hn; split <;> first | rfl | (exfalso; apply hn; simp)
          rw [hl t q r5 r6 h18]; simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc]
          have h10' : ¬(t=1∧q=3∧r5+r6=1) := fun ⟨h1,h2,h3⟩ => h18 (by
            have : (r5=1∧r6=0)∨(r5=0∧r6=1) := by omega
            rcases this with ⟨h4,h5⟩ | ⟨h4,h5⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2,h4,h5⟩)))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2,h4,h5⟩)))))))))))
          have hn4 : ∀ a b c d, (t=a∧q=b∧r5=c∧r6=d) →
            ((a=2∧b=0∧c=1∧d=0) ∨ (a=2∧b=0∧c=0∧d=1) ∨ (a=3∧b=1∧c=1∧d=0) ∨ (a=3∧b=1∧c=0∧d=1) ∨
              (a=2∧b=2∧c=1∧d=0) ∨ (a=2∧b=2∧c=0∧d=1) ∨ (a=2∧b=1∧c=2∧d=0) ∨ (a=2∧b=1∧c=1∧d=1) ∨
              (a=2∧b=1∧c=0∧d=2) ∨ (a=1∧b=3∧c=1∧d=0) ∨ (a=1∧b=3∧c=0∧d=1) ∨ (a=4∧b=0∧c=1∧d=0) ∨
              (a=4∧b=0∧c=0∧d=1) ∨ (a=3∧b=0∧c=2∧d=0) ∨ (a=2∧b=0∧c=2∧d=0) ∨ (a=2∧b=0∧c=3∧d=0) ∨
              (a=3∧b=0∧c=1∧d=1) ∨ (a=0∧b=3∧c=1∧d=0))
            → False := fun _ _ _ _ ⟨e1,e2,e3,e4⟩ h => by subst e1 e2 e3 e4; exact h18 h
          have hc_eq : ∀ {a b c d : ℕ}, ¬(t=a∧q=b∧r5=c∧r6=d) → ∀ {x y : ℕ}, (if (t=a∧q=b∧r5=c∧r6=d)
            then x else y) = y := fun h => ite_eq_right h
          have h10' : ¬(t=1∧q=3∧r5+r6=1) := fun ⟨e1,e2,e3⟩ => by
            have : (r5=1∧r6=0)∨(r5=0∧r6=1) := by omega
            rcases this with ⟨e4,e5⟩|⟨e4,e5⟩ <;> exact hn4 1 3 _ _ ⟨e1,e2,e4,e5⟩ (by simp)
          have hf51 : ¬(t=5∧q=0∧r5=1∧r6=0) := fun ⟨a,b,c,d⟩ => hd6 (by rw [a,b,c,d])
          have hf52 : ¬(t=5∧q=0∧r5=0∧r6=1) := fun ⟨a,b,c,d⟩ => hd6 (by rw [a,b,c,d])
          rw [hc_eq (fun h => hn4 2 0 1 0 h (by simp)), hc_eq (fun h => hn4 2 0 0 1 h (by simp)),
            hc_eq (fun h => hn4 3 1 1 0 h (by simp)), hc_eq (fun h => hn4 3 1 0 1 h (by simp)),
            hc_eq (fun h => hn4 2 2 1 0 h (by simp)), hc_eq (fun h => hn4 2 2 0 1 h (by simp)),
            hc_eq (fun h => hn4 2 1 2 0 h (by simp)), hc_eq (fun h => hn4 2 1 1 1 h (by simp)),
            hc_eq (fun h => hn4 2 1 0 2 h (by simp)), ite_eq_right h10', hc_eq (fun h => hn4 4 0 1 0
            h (by simp)), hc_eq (fun h => hn4 4 0 0 1 h (by simp)), hc_eq (fun h => hn4 3 0 2 0 h
            (by simp)), hc_eq (fun h => hn4 2 0 2 0 h (by simp)), hc_eq (fun h => hn4 2 0 3 0 h (by
            simp)), hc_eq (fun h => hn4 3 0 1 1 h (by simp)), hc_eq (fun h => hn4 0 3 1 0 h (by
            simp)), ite_eq_right hf51, ite_eq_right hf52]
private theorem natMin_le_left (a b : ℕ) : natMin a b ≤ a := by
  unfold natMin
  by_cases h : a ≤ b
  · rw [ite_eq_left (Nat.ble_eq.mpr h)]
  · have hb : Nat.ble a b = false := by
      exact Bool.eq_false_iff.mpr fun h1 => h (Nat.ble_eq.mp h1)
    rw [ite_eq_right (by rw [hb]; simp)]; omega
private theorem natMin_le_right (a b : ℕ) : natMin a b ≤ b := by
  unfold natMin
  by_cases h : a ≤ b
  · rw [ite_eq_left (Nat.ble_eq.mpr h)]; exact h
  · have hb : Nat.ble a b = false := by
      exact Bool.eq_false_iff.mpr fun h1 => h (Nat.ble_eq.mp h1)
    rw [ite_eq_right (by rw [hb]; simp)]
private theorem minVWeightTQ_T_le_s7 (q' minDeg : ℕ) :
    ∀ (fuel t0 best : ℕ) (t' : ℕ),
      t0 ≤ t' → t' < t0 + fuel →
      3 ≤ t' + q' → t' + q' ≤ 7 → minDeg ≤ t' + q' →
      minVWeightTQT q' minDeg fuel t0 best ≤ squanderVertexFast t' q' := by
  have hmon : ∀ (fl a b : ℕ), minVWeightTQT q' minDeg fl a b ≤ b := by
    intro fl; induction fl with
    | zero => intro _ _; exact le_refl _
    | succ k ihk =>
      intro a b; simp only [minVWeightTQT]
      refine le_trans (ihk _ _) ?_
      split
      · exact natMin_le_left _ _
      · exact le_refl _
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h1 h2; omega
  | succ f ih =>
    intro t0 best t' hge hlt h3 h7 hmd
    simp only [minVWeightTQT]
    by_cases heq : t' = t0
    · subst heq
      have hc : (Nat.ble 3 (t' + q') && Nat.ble (t' + q') 7 && Nat.ble minDeg (t' + q')) = true :=
        by
        simp [Nat.ble_eq, h3, h7, hmd]
      rw [ite_eq_left hc]
      exact le_trans (hmon f (t' + 1) _) (natMin_le_right _ _)
    · exact ih (t0 + 1) _ t' (by omega) (by omega) h3 h7 hmd
private theorem minVWeightTQ_Q_le_s7 (t minDeg : ℕ) :
    ∀ (fuel q0 best : ℕ) (t' q' : ℕ),
      t ≤ t' → q0 ≤ q' → q' < q0 + fuel →
      3 ≤ t' + q' → t' + q' ≤ 7 → minDeg ≤ t' + q' →
      minVWeightTQQ t minDeg fuel q0 best ≤ squanderVertexFast t' q' := by
  have hmonT : ∀ (q1 fl a b : ℕ), minVWeightTQT q1 minDeg fl a b ≤ b := by
    intro q1 fl; induction fl with
    | zero => intro _ _; exact le_refl _
    | succ k ihk =>
      intro a b; simp only [minVWeightTQT]
      refine le_trans (ihk _ _) ?_
      split
      · exact natMin_le_left _ _
      · exact le_refl _
  have hmonQ : ∀ (fl a b : ℕ), minVWeightTQQ t minDeg fl a b ≤ b := by
    intro fl; induction fl with
    | zero => intro _ _; exact le_refl _
    | succ k ihk =>
      intro a b; simp only [minVWeightTQQ]
      refine le_trans (ihk _ _) ?_
      split
      · exact hmonT a _ t b
      · exact le_refl _
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h1 h2; omega
  | succ f ih =>
    intro q0 best t' q' ht hq hlt h3 h7 hmd
    simp only [minVWeightTQQ]
    by_cases heq : q' = q0
    · subst heq
      rw [ite_eq_left (Nat.ble_eq.mpr (by omega))]
      refine le_trans (hmonQ f (q' + 1) _) ?_
      exact minVWeightTQ_T_le_s7 q' minDeg (8 - (t + q')) t best t' ht (by omega) h3 h7 hmd
    · exact ih (q0 + 1) _ t' q' ht (by omega) (by omega) h3 h7 hmd
private theorem minVWeightS7_T_mon (q' r5' r6' minDeg : ℕ) :
    ∀ (fl a b : ℕ), minVWeightS7T q' r5' r6' minDeg fl a b ≤ b := by
  intro fl; induction fl with
  | zero => intro _ _; exact le_refl _
  | succ k ihk =>
    intro a b; simp only [minVWeightS7T]
    refine le_trans (ihk _ _) ?_
    split
    · exact natMin_le_left _ _
    · exact le_refl _
private theorem minVWeightS7_T_le (q' r5' r6' minDeg : ℕ) :
    ∀ (fuel t0 best : ℕ) (t' : ℕ),
      t0 ≤ t' → t' < t0 + fuel →
      3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤ t' + q' + r5' + r6' →
      minVWeightS7T q' r5' r6' minDeg fuel t0 best ≤ squanderVertexS7Exact t' q' r5' r6' := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h1 h2; omega
  | succ f ih =>
    intro t0 best t' hge hlt h3 h7 hmd
    simp only [minVWeightS7T]
    by_cases heq : t' = t0
    · subst heq
      have hc : (Nat.ble 3 (t' + q' + r5' + r6') && Nat.ble (t' + q' + r5' + r6') 7 && Nat.ble
        minDeg (t' + q' + r5' + r6')) = true := by
        simp [Nat.ble_eq, h3, h7, hmd]
      rw [ite_eq_left hc]
      exact le_trans (minVWeightS7_T_mon q' r5' r6' minDeg f (t' + 1) _) (natMin_le_right _ _)
    · exact ih (t0 + 1) _ t' (by omega) (by omega) h3 h7 hmd
private theorem minVWeightS7_Q_mon (t r5' r6' minDeg : ℕ) :
    ∀ (fl a b : ℕ), minVWeightS7Q t r5' r6' minDeg fl a b ≤ b := by
  intro fl; induction fl with
  | zero => intro _ _; exact le_refl _
  | succ k ihk =>
    intro a b; simp only [minVWeightS7Q]
    refine le_trans (ihk _ _) ?_
    split
    · exact minVWeightS7_T_mon a r5' r6' minDeg _ t b
    · exact le_refl _
private theorem minVWeightS7_Q_le (t r5' r6' minDeg : ℕ) :
    ∀ (fuel q0 best : ℕ) (t' q' : ℕ),
      t ≤ t' → q0 ≤ q' → q' < q0 + fuel →
      3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤ t' + q' + r5' + r6' →
      minVWeightS7Q t r5' r6' minDeg fuel q0 best ≤ squanderVertexS7Exact t' q' r5' r6' := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ h1 h2; omega
  | succ f ih =>
    intro q0 best t' q' ht hq hlt h3 h7 hmd
    simp only [minVWeightS7Q]
    by_cases heq : q' = q0
    · subst heq
      rw [ite_eq_left (Nat.ble_eq.mpr (by omega))]
      refine le_trans (minVWeightS7_Q_mon t r5' r6' minDeg f (q' + 1) _) ?_
      exact minVWeightS7_T_le q' r5' r6' minDeg (8 - (t + q' + r5' + r6')) t best t' ht (by omega)
        h3 h7 hmd
    · exact ih (q0 + 1) _ t' q' ht (by omega) (by omega) h3 h7 hmd
private theorem minVWeightS7_R5_mon (t q r6' minDeg qMax : ℕ) :
    ∀ (fl a b : ℕ), minVWeightS7R5 t q r6' minDeg qMax fl a b ≤ b := by
  intro fl; induction fl with
  | zero => intro _ _; exact le_refl _
  | succ k ihk =>
    intro a b; simp only [minVWeightS7R5]
    refine le_trans (ihk _ _) ?_
    split
    · exact minVWeightS7_Q_mon t a r6' minDeg _ q b
    · exact le_refl _
private theorem minVWeightS7_R5_le (t q r6' minDeg qMax : ℕ) :
    ∀ (fuel r50 best : ℕ) (t' q' r5' : ℕ),
      t ≤ t' → q ≤ q' → q' ≤ qMax → r50 ≤ r5' → r5' < r50 + fuel →
      3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤ t' + q' + r5' + r6' →
      minVWeightS7R5 t q r6' minDeg qMax fuel r50 best ≤ squanderVertexS7Exact t' q' r5' r6' := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h1 h2; omega
  | succ f ih =>
    intro r50 best t' q' r5' ht hq hqM hr5 hlt h3 h7 hmd
    simp only [minVWeightS7R5]
    by_cases heq : r5' = r50
    · subst heq
      have hc : (Nat.ble (t + q + r5' + r6') 7 && Nat.ble q qMax) = true := by
        simp [Nat.ble_eq]; omega
      rw [ite_eq_left hc]
      refine le_trans (minVWeightS7_R5_mon t q r6' minDeg qMax f (r5' + 1) _) ?_
      have hqfuel : q' < q + (natMin (7 - (t + q + r5' + r6')) (qMax - q) + 1) := by
        unfold natMin
        by_cases hm : 7 - (t + q + r5' + r6') ≤ qMax - q
        · rw [ite_eq_left (Nat.ble_eq.mpr hm)]; omega
        · have hb : Nat.ble (7 - (t + q + r5' + r6')) (qMax - q) = false := by
            exact Bool.eq_false_iff.mpr fun h1 => absurd (Nat.ble_eq.mp h1) hm
          rw [ite_eq_right (by rw [hb]; simp)]; omega
      exact minVWeightS7_Q_le t r5' r6' minDeg _ q best t' q' ht hq hqfuel h3 h7 hmd
    · exact ih (r50 + 1) _ t' q' r5' ht hq hqM (by omega) (by omega) h3 h7 hmd
private theorem minVWeightS7_R6_mon (t q r5 minDeg qMax r5Max : ℕ) :
    ∀ (fl a b : ℕ), minVWeightS7R6 t q r5 minDeg qMax r5Max fl a b ≤ b := by
  intro fl; induction fl with
  | zero => intro _ _; exact le_refl _
  | succ k ihk =>
    intro a b; simp only [minVWeightS7R6]
    refine le_trans (ihk _ _) ?_
    split
    · exact minVWeightS7_R5_mon t q a minDeg qMax _ r5 b
    · exact le_refl _
private theorem minVWeightS7_R6_le (t q r5 minDeg qMax r5Max : ℕ) :
    ∀ (fuel r60 best : ℕ) (t' q' r5' r6' : ℕ),
      t ≤ t' → q ≤ q' → q' ≤ qMax → r5 ≤ r5' → r5' ≤ r5Max → r60 ≤ r6' → r6' < r60 + fuel →
      3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤ t' + q' + r5' + r6' →
      minVWeightS7R6 t q r5 minDeg qMax r5Max fuel r60 best ≤ squanderVertexS7Exact t' q' r5' r6'
        := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2; omega
  | succ f ih =>
    intro r60 best t' q' r5' r6' ht hq hqM hr5 hr5M hr6 hlt h3 h7 hmd
    simp only [minVWeightS7R6]
    by_cases heq : r6' = r60
    · subst heq
      have hc : (Nat.ble (t + q + r5 + r6') 7 && Nat.ble r5 r5Max) = true := by
        simp [Nat.ble_eq]; omega
      rw [ite_eq_left hc]
      refine le_trans (minVWeightS7_R6_mon t q r5 minDeg qMax r5Max f (r6' + 1) _) ?_
      have hr5fuel : r5' < r5 + (natMin (7 - (t + q + r5 + r6')) (r5Max - r5) + 1) := by
        unfold natMin
        by_cases hm : 7 - (t + q + r5 + r6') ≤ r5Max - r5
        · rw [ite_eq_left (Nat.ble_eq.mpr hm)]; omega
        · have hb : Nat.ble (7 - (t + q + r5 + r6')) (r5Max - r5) = false := by
            exact Bool.eq_false_iff.mpr fun h1 => absurd (Nat.ble_eq.mp h1) hm
          rw [ite_eq_right (by rw [hb]; simp)]; omega
      exact minVWeightS7_R5_le t q r6' minDeg qMax _ r5 best t' q' r5' ht hq hqM hr5 hr5fuel h3 h7
        hmd
    · exact ih (r60 + 1) _ t' q' r5' r6' ht hq hqM hr5 hr5M (by omega) (by omega) h3 h7 hmd
theorem facesAtF_perm_split {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) :
    (facesAtF L (φ v)).Perm
      ((P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ) ++
       (unplacedFaces P φ L).filter fun F => F.contains (φ v)) := by
  have hp := (perm_L_finals_unplaced hUniq hemb).filter (fun F => F.contains (φ v))
  rw [List.filter_append] at hp
  refine hp.trans (List.Perm.append_right _ ?_)
  have hmf : (P.finals.map (faceOfFinal P L φ)).filter (fun F => F.contains (φ v)) =
      (P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ) := by
    rw [List.filter_map]; congr 1
    have hcongr : ∀ (l : List (List ℕ)), (∀ f ∈ l, f ∈ P.finals) →
        l.filter (fun x => (faceOfFinal P L φ x).contains (φ v)) =
        l.filter (fun f => decide (v ∈ f)) := by
      intro l hl; induction l with
      | nil => rfl
      | cons a rest ih =>
        have ha := hl a List.mem_cons_self
        have heq : (faceOfFinal P L φ a).contains (φ v) = decide (v ∈ a) := by
          apply Bool.eq_iff_iff.mpr
          simp [mem_faceOfFinal_iff hemb ha hv]
        simp only [List.filter_cons, heq, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact hcongr P.finals (fun _ h => h)
  rw [hmf]
theorem vCountHoles_le_unplaced {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht10 : tame10F L) {maxFace : ℕ} (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) :
    vCountHoles P v ≤ ((unplacedFaces P φ L).filter fun F => F.contains (φ v)).length ∧
    (vCountHoles P v = 0 → ((unplacedFaces P φ L).filter fun F => F.contains (φ v)) = []) := by
  obtain ⟨H_faces, hlen, hperm, hcov, hown⟩ := hole_partition_of_embeds hUniq hGN hRest ht10 hmaxF
    hemb
  rw [vCountHoles, vCountHolesAux_eq, Nat.zero_add]
  have hpf := (hperm.filter (fun F => F.contains (φ v))).length_eq
  rw [hpf]
  constructor
  · have hzip : ∀ (hs : List (List ℕ)) (H : List (List (List ℕ))),
        H.length = hs.length →
        (∀ (j : ℕ) (hj : j < hs.length) (hj' : j < H.length), v ∈ hs[j]'hj → ∃ F ∈ H[j]'hj', φ v ∈
          F) →
        (hs.filter fun h => decide (v ∈ h)).length ≤ (H.flatten.filter fun F => F.contains (φ
          v)).length := by
      intro hs; induction hs with
      | nil => intro H hH _; cases H <;> simp at hH ⊢
      | cons h0 rest ih =>
        intro H hH hcov'
        cases H with
        | nil => simp at hH
        | cons H0 Hrest =>
          simp only [List.flatten_cons, List.filter_append, List.length_append, List.filter_cons]
          have hih := ih Hrest (by simpa using hH) (fun j hj hj' hvj => hcov' (j + 1) (by simpa
            using hj) (by simpa using hj') hvj)
          by_cases hv0 : v ∈ h0
          · simp only [hv0, decide_true, ↓reduceIte, List.length_cons]
            obtain ⟨F, hFH0, hFv⟩ := hcov' 0 (by simp) (by simp) hv0
            have hpos : 1 ≤ (H0.filter fun F => F.contains (φ v)).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hFH0, by simp [hFv]⟩)
            omega
          · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    exact hzip P.holes H_faces hlen (fun j hj hj' hvj => hcov j hj hj' v hvj)
  · intro h0
    refine List.eq_nil_iff_forall_not_mem.mpr fun F hF => ?_
    obtain ⟨hFu, hFv_b⟩ := List.mem_filter.mp hF
    have hFv : φ v ∈ F := by simpa using hFv_b
    obtain ⟨L_j, hLj, hFLj⟩ := List.mem_flatten.mp (hperm.subset hFu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hLj
    have hj_P : j < P.holes.length := by omega
    have hv_in : v ∈ P.holes[j]'hj_P := hown j hj_P hj F hFLj v hv hFv
    have hmem_filt : P.holes[j]'hj_P ∈ P.holes.filter (fun h => decide (v ∈ h)) :=
      List.mem_filter.mpr ⟨List.getElem_mem hj_P, decide_eq_true hv_in⟩
    have hpos : 0 < (P.holes.filter (fun h => decide (v ∈ h))).length := List.length_pos_of_mem
      hmem_filt
    omega
private theorem list_len_eq_3456 (l : List (List ℕ)) (hl : ∀ F ∈ l, 3 ≤ F.length ∧ F.length ≤ 6) :
    l.length =
      (l.filter fun f => Nat.beq f.length 3).length +
      (l.filter fun f => Nat.beq f.length 4).length +
      (l.filter fun f => Nat.beq f.length 5).length +
      (l.filter fun f => Nat.beq f.length 6).length := by
  induction l with
  | nil => simp
  | cons F rest ih =>
    have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have ⟨h3, h6⟩ := hl F List.mem_cons_self
    have hcases : F.length = 3 ∨ F.length = 4 ∨ F.length = 5 ∨ F.length = 6 := by omega
    rcases hcases with h | h | h | h <;> simp [h] <;> omega
theorem exceptF_eq_pent_add_hex (L : fgraph ℕ) (ht9 : tame9aF L) (u : ℕ) :
    exceptF L u = pentF L u + hexF L u := by
  unfold exceptF pentF hexF
  have haux : ∀ (l : List (List ℕ)), (∀ F ∈ l, 3 ≤ F.length ∧ F.length ≤ 6) →
      (l.filter fun f => Nat.ble 5 f.length).length =
      (l.filter fun f => Nat.beq f.length 5).length + (l.filter fun f => Nat.beq f.length 6).length
        := by
    intro l hl; induction l with
    | nil => simp
    | cons F rest ih =>
      have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have ⟨h3, h6⟩ := hl F List.mem_cons_self
      have hcases : F.length = 3 ∨ F.length = 4 ∨ F.length = 5 ∨ F.length = 6 := by omega
      rcases hcases with h | h | h | h <;> simp [h] <;> omega
  exact haux (facesAtF L u) (fun F hF => ht9 F (List.mem_filter.mp hF).1)
private theorem count_len_le_of_w {L : fgraph ℕ} {w : List ℕ → ℕ}
    (hadm1 : admissible1F w L) (hw_lt : (L.map w).sum < squanderTarget) (u : ℕ) :
    pentF L u ≤ 3 ∧ hexF L u ≤ 2 := by
  have hsub_le : ∀ (p : List ℕ → Bool), ((L.filter p).map w).sum ≤ (L.map w).sum := by
    intro p
    have hp := (list_perm_filter_partition p L).map w
    rw [hp.sum_eq, List.map_append, List.sum_append]; omega
  have hconst : ∀ (l : List (List ℕ)) (c : ℕ), (∀ F ∈ l, c ≤ w F) → c * l.length ≤ (l.map w).sum :=
    by
    intro l c hc; induction l with
    | nil => simp
    | cons F rest ih =>
      have h1 := hc F List.mem_cons_self
      have h2 := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]; omega
  constructor
  · have hfilt : (facesAtF L u).filter (fun f => Nat.beq f.length 5) =
        L.filter (fun f => f.contains u && Nat.beq f.length 5) := by
      unfold facesAtF; rw [List.filter_filter]
      congr 1; ext f; exact Bool.and_comm _ _
    have h4819 : 4819 * pentF L u ≤ (((facesAtF L u).filter fun f => Nat.beq f.length 5).map w).sum
      := by
      refine hconst _ 4819 fun F hF => ?_
      have hF1 := List.mem_filter.mp hF
      have hFL : F ∈ L := (List.mem_filter.mp hF1.1).1
      have h5 : F.length = 5 := Nat.eq_of_beq_eq_true hF1.2
      have h := hadm1 F hFL; rw [h5] at h; simpa [squanderFace] using h
    have hle := hsub_le (fun f => f.contains u && Nat.beq f.length 5)
    rw [← hfilt] at hle; unfold squanderTarget at hw_lt; omega
  · have hfilt : (facesAtF L u).filter (fun f => Nat.beq f.length 6) =
        L.filter (fun f => f.contains u && Nat.beq f.length 6) := by
      unfold facesAtF; rw [List.filter_filter]
      congr 1; ext f; exact Bool.and_comm _ _
    have h7120 : 7120 * hexF L u ≤ (((facesAtF L u).filter fun f => Nat.beq f.length 6).map w).sum
      := by
      refine hconst _ 7120 fun F hF => ?_
      have hF1 := List.mem_filter.mp hF
      have hFL : F ∈ L := (List.mem_filter.mp hF1.1).1
      have h6 : F.length = 6 := Nat.eq_of_beq_eq_true hF1.2
      have h := hadm1 F hFL; rw [h6] at h; simpa [squanderFace] using h
    have hle := hsub_le (fun f => f.contains u && Nat.beq f.length 6)
    rw [← hfilt] at hle; unfold squanderTarget at hw_lt; omega
private theorem natMin_ge_of {a b M : ℕ} (ha : M ≤ a) (hb : M ≤ b) : M ≤ natMin a b := by
  unfold natMin; split <;> assumption
private theorem minVWeightTQ_T_ge (q' minDeg M : ℕ) :
    ∀ fuel t0 best, M ≤ best →
      (∀ t', t0 ≤ t' → t' < t0 + fuel → 3 ≤ t' + q' → t' + q' ≤ 7 → minDeg ≤ t' + q' → M ≤
        squanderVertexFast t' q') →
      M ≤ minVWeightTQT q' minDeg fuel t0 best := fun fuel => by
  induction fuel with
  | zero => intro _ _ hb _; exact hb
  | succ k ih =>
    intro t0 best hb hall; unfold minVWeightTQT
    refine ih _ _ ?_ (fun t' h1 h2 h3 h4 h5 => hall t' (by omega) (by omega) h3 h4 h5)
    split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      exact natMin_ge_of hb (hall t0 (le_refl _) (by omega) hc.1.1 hc.1.2 hc.2)
    · exact hb
private theorem minVWeightTQ_Q_ge (t minDeg M : ℕ) :
    ∀ fuel q0 best, M ≤ best →
      (∀ t' q', t ≤ t' → q0 ≤ q' → q' < q0 + fuel → 3 ≤ t' + q' → t' + q' ≤ 7 → minDeg ≤ t' + q' → M
        ≤ squanderVertexFast t' q') →
      M ≤ minVWeightTQQ t minDeg fuel q0 best := fun fuel => by
  induction fuel with
  | zero => intro _ _ hb _; exact hb
  | succ k ih =>
    intro q0 best hb hall; unfold minVWeightTQQ
    refine ih _ _ ?_ (fun t' q' h1 h2 h3 h4 h5 h6 => hall t' q' h1 (by omega) (by omega) h4 h5 h6)
    split
    · exact minVWeightTQ_T_ge q0 minDeg M _ t best hb fun t' h1 h2 h3 h4 h5 =>
        hall t' q0 h1 (le_refl _) (by omega) h3 h4 h5
    · exact hb
private theorem minVWeightS7_T_ge (q' r5' r6' minDeg M : ℕ) :
    ∀ fuel t0 best, M ≤ best →
      (∀ t', t0 ≤ t' → t' < t0 + fuel → 3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤
        t' + q' + r5' + r6' → M ≤ squanderVertexS7Exact t' q' r5' r6') →
      M ≤ minVWeightS7T q' r5' r6' minDeg fuel t0 best := fun fuel => by
  induction fuel with
  | zero => intro _ _ hb _; exact hb
  | succ k ih =>
    intro t0 best hb hall; unfold minVWeightS7T
    refine ih _ _ ?_ (fun t' h1 h2 h3 h4 h5 => hall t' (by omega) (by omega) h3 h4 h5)
    split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      exact natMin_ge_of hb (hall t0 (le_refl _) (by omega) hc.1.1 hc.1.2 hc.2)
    · exact hb
private theorem minVWeightS7_Q_ge (t r5' r6' minDeg M : ℕ) :
    ∀ fuel q0 best, M ≤ best →
      (∀ t' q', t ≤ t' → q0 ≤ q' → q' < q0 + fuel → 3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤
        7 → minDeg ≤ t' + q' + r5' + r6' → M ≤ squanderVertexS7Exact t' q' r5' r6') →
      M ≤ minVWeightS7Q t r5' r6' minDeg fuel q0 best := fun fuel => by
  induction fuel with
  | zero => intro _ _ hb _; exact hb
  | succ k ih =>
    intro q0 best hb hall; unfold minVWeightS7Q
    refine ih _ _ ?_ (fun t' q' h1 h2 h3 h4 h5 h6 => hall t' q' h1 (by omega) (by omega) h4 h5 h6)
    split
    · exact minVWeightS7_T_ge q0 r5' r6' minDeg M _ t best hb fun t' h1 h2 h3 h4 h5 =>
        hall t' q0 h1 (le_refl _) (by omega) h3 h4 h5
    · exact hb
private theorem minVWeightS7_R5_ge (t q r6' minDeg qMax M : ℕ) :
    ∀ fuel r50 best, M ≤ best →
      (∀ t' q' r5', t ≤ t' → q ≤ q' → q' ≤ qMax → r50 ≤ r5' → r5' < r50 + fuel → 3 ≤ t' + q' + r5' +
        r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤ t' + q' + r5' + r6' → M ≤ squanderVertexS7Exact t'
        q' r5' r6') →
      M ≤ minVWeightS7R5 t q r6' minDeg qMax fuel r50 best := fun fuel => by
  induction fuel with
  | zero => intro _ _ hb _; exact hb
  | succ k ih =>
    intro r50 best hb hall; unfold minVWeightS7R5
    refine ih _ _ ?_ (fun t' q' r5' h1 h2 h3 h4 h5 h6 h7 h8 => hall t' q' r5' h1 h2 h3 (by omega)
      (by omega) h6 h7 h8)
    split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      exact minVWeightS7_Q_ge t r50 r6' minDeg M _ q best hb fun t' q' h1 h2 h3 h4 h5 h6 =>
        hall t' q' r50 h1 h2 (by simp only [natMin, Nat.ble_eq] at h3; split at h3 <;> omega)
          (le_refl _) (by omega) h4 h5 h6
    · exact hb
private theorem minVWeightS7_R6_ge (t q r5 minDeg qMax r5Max M : ℕ) :
    ∀ fuel r60 best, M ≤ best →
      (∀ t' q' r5' r6', t ≤ t' → q ≤ q' → q' ≤ qMax → r5 ≤ r5' → r5' ≤ r5Max → r60 ≤ r6' → r6' < r60
        + fuel → 3 ≤ t' + q' + r5' + r6' → t' + q' + r5' + r6' ≤ 7 → minDeg ≤ t' + q' + r5' + r6' →
        M ≤ squanderVertexS7Exact t' q' r5' r6') →
      M ≤ minVWeightS7R6 t q r5 minDeg qMax r5Max fuel r60 best := fun fuel => by
  induction fuel with
  | zero => intro _ _ hb _; exact hb
  | succ k ih =>
    intro r60 best hb hall; unfold minVWeightS7R6
    refine ih _ _ ?_ (fun t' q' r5' r6' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => hall t' q' r5' r6' h1 h2
      h3 h4 h5 (by omega) (by omega) h8 h9 h10)
    split
    · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      exact minVWeightS7_R5_ge t q r60 minDeg qMax M _ r5 best hb fun t' q' r5' h1 h2 h3 h4 h5 h6 h7
        h8 =>
        hall t' q' r5' r60 h1 h2 h3 h4 (by simp only [natMin, Nat.ble_eq] at h5; split at h5 <;>
          omega) (le_refl _) (by omega) h6 h7 h8
    · exact hb
private theorem minVWeightS7Open_le15410 (eff t q r5 r6 d : ℕ) :
    minVWeightS7Open eff t q r5 r6 d ≤ 15410 := by
  have htq : ∀ q' d', minVWeightTQFast q' d' ≤ 15410 := fun q' d' => by
    match q' with
    | 0 | 1 | 2 | 3 =>
      simp only [minVWeightTQFast]
      repeat (first | omega | split)
    | _ + 4 => simp [minVWeightTQFast]
  match r5, r6 with
  | 0, 0 =>
    simp only [minVWeightS7Open]
    split
    · omega
    · exact htq q d
  | 1, 0 | 0, 1 =>
    match q with
    | 0 | 1 | 2 | 3 =>
      simp only [minVWeightS7Open]
      repeat (first | omega | split)
    | _ + 4 => simp [minVWeightS7Open]
  | 2, 0 =>
    match q with
    | 0 | 1 | 2 =>
      simp only [minVWeightS7Open]
      repeat (first | omega | split)
    | _ + 3 => simp [minVWeightS7Open]
  | 1, 1 =>
    match q with
    | 0 | 1 =>
      simp only [minVWeightS7Open]
      repeat (first | omega | split)
    | _ + 2 => simp [minVWeightS7Open]
  | 0, 2 | 3, 0 => simp only [minVWeightS7Open]; split <;> omega
  | 0, _ + 3 | 1, _ + 2 | 2, _ + 1 | 3, _ + 1 | _ + 4, _ => simp [minVWeightS7Open]
private theorem sqvS7_lb_d5 (a b c d : ℕ) (hcd : 0 < c + d) (hd3 : 3 ≤ a + b + c + d) (hd5 : a + b +
  c + d ≤ 5) :
    squanderVertexS7Exact a b c d = 15410 ∨ 2058 * b + 4819 * c + 7120 * d ≤ squanderVertexS7Exact a
      b c d := by
  rw [sqvS7_ne_zero_eq a b c d hcd]
  have hbl : (Nat.blt (a + b + (c + d)) 3 || Nat.blt 6 (a + b + (c + d))) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · have := Nat.blt_eq.mp h1
      omega
    · have := Nat.blt_eq.mp h2
      omega
  have h6f : Nat.beq (a + b + (c + d)) 6 = false := by
    exact Bool.eq_false_iff.mpr fun h => absurd (Nat.eq_of_beq_eq_true h) (by omega)
  simp only [hbl, h6f, Bool.false_eq_true, ↓reduceIte]
  split <;> first | exact Or.inl rfl | exact Or.inr (by omega)
private def vertexDegreeFiveBounds (t q r5 r6 : ℕ) : Prop :=
  (q=0∧r5=1∧r6=0∧5915≤squanderVertexS7Exact t q r5 r6) ∨
  (q=0∧r5=0∧r6=1∧7655≤squanderVertexS7Exact t q r5 r6) ∨
    (q=1∧r5=1∧r6=0∧8963≤squanderVertexS7Exact t q r5 r6) ∨
      (q=1∧r5=0∧r6=1∧10284≤squanderVertexS7Exact t q r5 r6) ∨
    (q=2∧r5=1∧r6=0∧13466≤squanderVertexS7Exact t q r5 r6) ∨
      (q=2∧r5=0∧r6=1∧14787≤squanderVertexS7Exact t q r5 r6) ∨
    (q=1∧r5=2∧r6=0∧14392≤squanderVertexS7Exact t q r5 r6) ∨
      (q=0∧r5=2∧r6=0∧11819≤squanderVertexS7Exact t q r5 r6) ∨
    (q=0∧r5=1∧r6=1∧12714≤squanderVertexS7Exact t q r5 r6) ∨
      (q=4∧r5=1∧r6=0∧13051≤squanderVertexS7Exact t q r5 r6) ∨
    (q=4∧r5=0∧r6=1∧15352≤squanderVertexS7Exact t q r5 r6) ∨
      (q=2∧r5=2∧r6=0∧13754≤squanderVertexS7Exact t q r5 r6) ∨
    (q=0∧r5=0∧r6=2∧14240≤squanderVertexS7Exact t q r5 r6) ∨ 15410 ≤
      squanderVertexS7Exact t q r5 r6

private theorem vertexDegreeFiveBounds_valid (t q r5 r6 : ℕ)
    (hd : t + q + r5 + r6 = 5) (hq : q ≤ 4) (h5 : r5 ≤ 3) (h6 : r6 ≤ 2)
    (hpos : 0 < r5 + r6) : vertexDegreeFiveBounds t q r5 r6 := by
  have check : ∀ (t : Fin 6) (q : Fin 5) (r5 : Fin 4) (r6 : Fin 3),
      t.val + q.val + r5.val + r6.val = 5 → 0 < r5.val + r6.val →
      vertexDegreeFiveBounds t.val q.val r5.val r6.val := by
    unfold vertexDegreeFiveBounds
    decide +kernel
  exact check ⟨t, by omega⟩ ⟨q, by omega⟩ ⟨r5, by omega⟩ ⟨r6, by omega⟩ hd hpos

private theorem sqvS7_degrees_of_finite_weight (t q r5 r6 : ℕ)
    (hpos : 0 < r5 + r6) (hfinite : squanderVertexS7Exact t q r5 r6 ≠ 15410) :
    (Nat.blt (t + q + (r5 + r6)) 3 || Nat.blt 6 (t + q + (r5 + r6))) = false ∧
      t + q + r5 + r6 ≤ 6 := by
  rw [sqvS7_ne_zero_eq t q r5 r6 hpos] at hfinite
  have hbl : (Nat.blt (t + q + (r5 + r6)) 3 || Nat.blt 6 (t + q + (r5 + r6))) = false :=
    Bool.eq_false_iff.mpr fun h => by simp [h] at hfinite
  refine ⟨hbl, ?_⟩
  by_contra hgt
  simp [Nat.blt_eq.mpr (show 6 < t + q + (r5 + r6) by omega)] at hbl

/-- The open vertex weight is at most the linear lower bound given by the known faces. -/
private theorem minVWeightS7Open_le_linear (eff t q r5 r6 minDeg q' r5' r6' : ℕ)
    (hq : q ≤ q') (hr5 : r5 ≤ r5') (hr6 : r6 ≤ r6') (hdeg_lt : t + q + r5 + r6 < minDeg)
    (hexc : 0 < r5 + r6 → minDeg ≤ 6) (hqM : eff ≤ 3 → q' = q) (hr5M : eff ≤ 4 → r5' = r5)
    (hr6M : eff ≤ 5 → r6' = r6) (hm4 : minDeg ≤ 4)
    (h200 : ¬(r5 = 2 ∧ r6 = 0 ∧ q = 0 ∧ minDeg = 4)) :
    minVWeightS7Open eff t q r5 r6 minDeg ≤
      2058 * q + 4819 * r5 + 7120 * r6 + if r5 = 0 ∧ r6 = 0 then 4819 else 0 := by
  match r5, r6, q with
  | 0,0,0 | 0,0,1 | 0,0,2 | 0,0,3 =>
    norm_num [minVWeightS7Open, minVWeightTQFast]
    repeat (first | omega | split)
  | 0,0,4|1,0,3|0,1,3|2,0,2 => exfalso; omega
  | 1,0,0|1,0,1|1,0,2|0,1,0|0,1,1|0,1,2|2,0,1|1,1,0|1,1,1|0,2,0|3,0,0 =>
    simp only [minVWeightS7Open, Nat.ble_eq, Nat.beq_eq, Bool.and_eq_true, true_and,
      and_true]
    repeat (first | omega | split)
  | 2,0,0 =>
    have h3 : minDeg ≤ 3 := by
      by_contra hgt
      exact h200 ⟨rfl,rfl,rfl,by omega⟩
    simp only [minVWeightS7Open, Nat.ble_eq.mpr h3, ↓reduceIte]
    omega
  | 0,_+3,_ => simp only [minVWeightS7Open]; omega
  | 0,0,_+5|1,0,_+4|0,1,_+4 => exfalso; omega
  | 2,0,_+3|1,1,_+2|0,2,_+1|3,0,_+1|_+4,_,_|2,_+1,_|3,_+1,_|1,_+2,_ =>
    simp [minVWeightS7Open]; omega

private theorem minVWeightS7Open_le_exact (eff t q r5 r6 minDeg t' q' r5' r6' : ℕ)
    (ht : t ≤ t') (hq : q ≤ q') (hr5 : r5 ≤ r5') (hr6 : r6 ≤ r6') (hr5b : r5' ≤ 3) (hr6b : r6' ≤ 2)
    (hdeg_lt : t + q + r5 + r6 < minDeg)
    (hd3 : 3 ≤ t' + q' + r5' + r6') (hd7 : t' + q' + r5' + r6' ≤ 7) (hdmin : minDeg ≤ t' + q' + r5'
      + r6')
    (hexc : 0 < r5 + r6 → minDeg ≤ 6) (hqM : eff ≤ 3 → q' = q) (hr5M : eff ≤ 4 → r5' = r5) (hr6M :
      eff ≤ 5 → r6' = r6) :
    minVWeightS7Open eff t q r5 r6 minDeg ≤ squanderVertexS7Exact t' q' r5' r6' := by
  by_cases h15 : squanderVertexS7Exact t' q' r5' r6' = 15410
  · rw [h15]; exact minVWeightS7Open_le15410 eff t q r5 r6 minDeg
  · by_cases hr'0 : r5' = 0 ∧ r6' = 0
    · rcases hr'0 with ⟨rfl, rfl⟩
      have hr50 : r5 = 0 := by omega
      have hr60 : r6 = 0 := by omega
      rw [hr50, hr60] at hdeg_lt ⊢
      have hqt :
        (t'=0∧q'=3)∨(t'=0∧q'=4)∨(t'=1∧q'=2)∨(t'=1∧q'=3)∨(t'=2∧q'=1)∨(t'=2∧q'=2)∨(t'=2∧q'=3)∨
          (t'=3∧q'=1) ∨ (t'=3∧q'=2) ∨ (t'=4∧q'=0) ∨ (t'=4∧q'=1) ∨ (t'=5∧q'=0) ∨ (t'=5∧q'=1) ∨
            (t'=6∧q'=0) ∨ (t'=7∧q'=0)
            := by
        simp only [squanderVertexS7Exact] at h15; unfold squanderVertexFast at h15; split at h15 <;>
          simp_all
      rcases hqt with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
          ⟨rfl,rfl⟩
      all_goals
        simp only [squanderVertexS7Exact, squanderVertexFast]
        match q with
        | 0 | 1 | 2 | 3 | 4 =>
          simp only [minVWeightS7Open, minVWeightTQFast, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
          repeat (first | omega | split)
        | _ + 5 => simp only [minVWeightS7Open]; omega
    · obtain ⟨hbl, hd'6⟩ := sqvS7_degrees_of_finite_weight t' q' r5' r6' (by omega) h15
      rw [sqvS7_ne_zero_eq t' q' r5' r6' (by omega)] at h15 ⊢
      simp only [hbl, Bool.false_eq_true, ↓reduceIte] at h15 ⊢
      by_cases h6 : t' + q' + r5' + r6' = 6
      · simp only [Nat.beq_eq.mpr (show t' + q' + (r5' + r6') = 6 by omega), ↓reduceIte] at h15 ⊢
        have hc : (t'=5∧q'=0∧r5'=1∧r6'=0) ∨ (t'=5∧q'=0∧r5'=0∧r6'=1) := by
          split at h15
          · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
          · exact Or.inr ⟨rfl,rfl,rfl,rfl⟩
          · exact absurd rfl h15
        rcases hc with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
        · have hq0 : q = 0 := by omega
          have hr60 : r6 = 0 := by omega
          rw [hq0, hr60]
          rcases (show r5 = 0 ∨ r5 = 1 by omega) with hr | hr <;> rw [hr]
          all_goals
            simp only [minVWeightS7Open, minVWeightTQFast, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
            repeat (first | omega | split)
        · have hq0 : q = 0 := by omega
          have hr50 : r5 = 0 := by omega
          rw [hq0, hr50]
          rcases (show r6 = 0 ∨ r6 = 1 by omega) with hr | hr <;> rw [hr]
          all_goals
            simp only [minVWeightS7Open, minVWeightTQFast, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
            repeat (first | omega | split)
      · have h6f : Nat.beq (t' + q' + (r5' + r6')) 6 = false :=
          Bool.eq_false_iff.mpr fun ht => h6 (by have := Nat.eq_of_beq_eq_true ht; omega)
        simp only [h6f, Bool.false_eq_true, ↓reduceIte] at h15 ⊢
        have hlb : 2058 * q' + 4819 * r5' + 7120 * r6' ≤ squanderVertexS7Exact t' q' r5' r6' := by
          rcases sqvS7_lb_d5 t' q' r5' r6' (by omega) hd3 (by omega) with he | hl
          · rw [sqvS7_ne_zero_eq t' q' r5' r6' (by omega), hbl, h6f] at he; simp only
            [Bool.false_eq_true, ↓reduceIte] at he; exact absurd he h15
          · exact hl
        rw [sqvS7_ne_zero_eq t' q' r5' r6' (by omega), hbl, h6f] at hlb; simp only
          [Bool.false_eq_true, ↓reduceIte] at hlb
        by_cases hm4 : minDeg ≤ 4
        · by_cases h200 : r5 = 2 ∧ r6 = 0 ∧ q = 0 ∧ minDeg = 4
          · rcases h200 with ⟨rfl,rfl,rfl,rfl⟩
            by_cases hx : q' = 0 ∧ r5' = 2 ∧ r6' = 0
            · rcases hx with ⟨rfl,rfl,rfl⟩; have : t' = 2 ∨ t' = 3 := (by omega); rcases this with
              rfl|rfl <;> (simp only [minVWeightS7Open, show Nat.ble 4 3 = false from rfl,
              Nat.beq_refl, Bool.false_eq_true, ↓reduceIte]; decide)
            · simp [minVWeightS7Open, show Nat.ble 4 3 = false from rfl]; omega
          · have hopen_lin : minVWeightS7Open eff t q r5 r6 minDeg ≤ 2058 * q + 4819 * r5 + 7120 *
            r6 + (if r5 = 0 ∧ r6 = 0 then 4819 else 0) := by
              exact minVWeightS7Open_le_linear eff t q r5 r6 minDeg q' r5' r6' hq hr5
                hr6 hdeg_lt hexc hqM hr5M hr6M hm4 h200
            have hgap : 2058 * q + 4819 * r5 + 7120 * r6 + (if r5 = 0 ∧ r6 = 0 then 4819 else 0) ≤
              2058 * q' + 4819 * r5' + 7120 * r6' := by by_cases h00 : r5 = 0 ∧ r6 = 0 <;> simp
              [h00] <;> omega
            exact le_trans hopen_lin (le_trans hgap hlb)
        · have hm5 : minDeg = 5 := (by omega); have hd5 : t' + q' + r5' + r6' = 5 := (by omega);
          subst hm5
          have hval5 := vertexDegreeFiveBounds_valid t' q' r5' r6' hd5 (by omega) (by omega)
            (by omega) (by omega)
          unfold vertexDegreeFiveBounds at hval5
          have h_sq := sqvS7_ne_zero_eq t' q' r5' r6' (by omega)
          rw [hbl, h6f] at h_sq
          simp only [Bool.false_eq_true, ↓reduceIte] at h_sq
          rw [← h_sq]
          have hlt15 := minVWeightS7Open_le15410 eff t q r5 r6 5
          rcases hval5 with
            ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ |
              ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ |
              ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ | ⟨rfl,rfl,rfl,hv⟩ |
              ⟨rfl,rfl,rfl,hv⟩ | hv
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=1∧r6=0∧q=0 by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
            <;> (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=1∧q=0 by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
            <;> (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=1∧r6=0∧q=0 ∨ r5=1∧r6=0∧q=1 by omega)
            with
            ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
              (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=0∧r6=1∧q=0 ∨ r5=0∧r6=1∧q=1 by omega)
            with
            ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
              (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=0∧r6=0∧q=2 ∨ r5=1∧r6=0∧q=0 ∨
            r5=1∧r6=0∧q=1 ∨ r5=1∧r6=0∧q=2 by omega) with
            ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
            (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
            split <;> omega
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=0∧r6=0∧q=2 ∨ r5=0∧r6=1∧q=0 ∨
            r5=0∧r6=1∧q=1 ∨ r5=0∧r6=1∧q=2 by omega) with
            ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
            (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=1∧r6=0∧q=0 ∨ r5=1∧r6=0∧q=1 ∨
            r5=2∧r6=0∧q=0 ∨ r5=2∧r6=0∧q=1 by omega) with
            ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
            (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
            split <;> omega
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=1∧r6=0∧q=0 ∨ r5=2∧r6=0∧q=0 by omega) with
            ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
              (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=1∧r6=0∧q=0 ∨ r5=0∧r6=1∧q=0 ∨ r5=1∧r6=1∧q=0 by omega)
            with
            ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
              (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · have ht0 : t = 0 := by omega
            subst ht0
            have hq4e : q < 4 → 4 ≤ eff := fun hq => by by_contra h; have := hqM (by omega); omega
            have hr5e : r5 = 0 → 5 ≤ eff := fun hr => by by_contra h; have := hr5M (by omega); omega
            refine le_trans ?_ hv
            rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=0∧r6=0∧q=2 ∨ r5=0∧r6=0∧q=3 ∨
              r5=0∧r6=0∧q=4 ∨ r5=1∧r6=0∧q=0 ∨ r5=1∧r6=0∧q=1 ∨ r5=1∧r6=0∧q=2 ∨ r5=1∧r6=0∧q=3 by
              omega) with
              ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
                ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, hr5e rfl]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open, hq4e (by omega)]
            · simp [minVWeightS7Open, hq4e (by omega)]
          · have ht0 : t = 0 := by omega
            subst ht0
            have hq4e : q < 4 → 4 ≤ eff := fun hq => by by_contra h; have := hqM (by omega); omega
            have hr6e : r6 = 0 → 5 ≤ eff := fun hr => by by_contra h; have := hr6M (by omega); omega
            refine le_trans ?_ hv
            rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=0∧r6=0∧q=2 ∨ r5=0∧r6=0∧q=3 ∨
              r5=0∧r6=0∧q=4 ∨ r5=0∧r6=1∧q=0 ∨ r5=0∧r6=1∧q=1 ∨ r5=0∧r6=1∧q=2 ∨ r5=0∧r6=1∧q=3 by
              omega) with
              ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
                ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, hr6e rfl]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open, hq4e (by omega)]
          · have hq2e : q < 2 → 4 ≤ eff := fun hq => by by_contra h; have := hqM (by omega); omega
            refine le_trans ?_ hv
            rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=0∧q=1 ∨ r5=0∧r6=0∧q=2 ∨ r5=1∧r6=0∧q=0 ∨
              r5=1∧r6=0∧q=1 ∨ r5=1∧r6=0∧q=2 ∨ r5=2∧r6=0∧q=0 ∨ r5=2∧r6=0∧q=1 ∨ r5=2∧r6=0∧q=2 by
              omega) with
              ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
                ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open, minVWeightTQFast]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open]; split <;> omega
            · simp [minVWeightS7Open]
            · simp [minVWeightS7Open, hq2e (by omega)]
            · simp [minVWeightS7Open]
          · rcases (show r5=0∧r6=0∧q=0 ∨ r5=0∧r6=1∧q=0 ∨ r5=0∧r6=2∧q=0 by omega) with
            ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
              (refine le_trans ?_ hv; simp [minVWeightS7Open, minVWeightTQFast])
          · exact le_trans hlt15 hv

local macro "w!" a:term "," b:term "," c:term "," d:term : tactic =>
  `(tactic| exact ⟨$a, $b, $c, $d, by omega, by omega, by omega, by omega, fun _ => by omega, fun _
    => by omega, fun _ => by omega, by omega, by omega, by omega, by omega, by omega, by simp_all
    [minVWeightS7Open, minVWeightTQFast, squanderVertexS7Exact, squanderVertexFast,
    Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]⟩)
private theorem minVWeightS7Open_witness (eff t q r5 r6 minDeg : ℕ)
    (hdeg_lt : t + q + r5 + r6 < minDeg) (hd7 : minDeg ≤ 7) (hexc : 0 < r5 + r6 → minDeg ≤ 6)
    (hw_lt : minVWeightS7Open eff t q r5 r6 minDeg < 15410) :
    ∃ t' q' r5' r6', t ≤ t' ∧ q ≤ q' ∧ r5 ≤ r5' ∧ r6 ≤ r6' ∧
      (eff ≤ 3 → q' = q) ∧ (eff ≤ 4 → r5' = r5) ∧ (eff ≤ 5 → r6' = r6) ∧
      r5' ≤ 3 ∧ r6' ≤ 2 ∧ 3 ≤ t' + q' + r5' + r6' ∧ t' + q' + r5' + r6' ≤ 7 ∧ minDeg ≤ t' + q' + r5'
        + r6' ∧
      squanderVertexS7Exact t' q' r5' r6' = minVWeightS7Open eff t q r5 r6 minDeg := by
  have h15 : ¬(minVWeightS7Open eff t q r5 r6 minDeg = 15410) := by omega
  have hne_f : ∀ a b, a ≠ b → Nat.beq a b = false := fun a b h => by
    exact Bool.eq_false_iff.mpr fun hh => h (Nat.eq_of_beq_eq_true hh)
  have hble_f : ∀ a b, b < a → Nat.ble a b = false := fun a b h => by
    exact Bool.eq_false_iff.mpr fun hh => absurd (Nat.ble_eq.mp hh) (by omega)
  match r5, r6, q with
  | 0,0,0 =>
    by_cases h5 : minDeg ≤ 5
    · w! 5,0,0,0
    by_cases h6 : minDeg = 6
    · w! 6,0,0,0
    w! 7,0,0,0
  | 0,0,1 =>
    by_cases h4 : minDeg ≤ 4
    · w! 3,1,0,0
    by_cases h5 : minDeg = 5
    · w! 4,1,0,0
    by_cases h6 : minDeg = 6
    · w! 5,1,0,0
    simp [minVWeightS7Open, minVWeightTQFast, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5,
      hne_f minDeg 6 h6] at h15
  | 0,0,2 =>
    by_cases h4 : minDeg ≤ 4
    · w! 2,2,0,0
    by_cases h5 : minDeg = 5
    · w! 3,2,0,0
    simp [minVWeightS7Open, minVWeightTQFast, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 0,0,3 =>
    by_cases h4 : minDeg ≤ 4
    · w! 1,3,0,0
    by_cases h5 : minDeg = 5
    · w! 2,3,0,0
    simp [minVWeightS7Open, minVWeightTQFast, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 0,0,4 =>
    by_cases hc : t = 0 ∧ minDeg = 5 ∧ 5 ≤ eff
    · rcases hc with ⟨rfl,rfl,h5⟩
      w! 0,4,1,0
    · simp only [minVWeightS7Open, minVWeightTQFast, Bool.and_eq_true, Nat.beq_eq,
        Nat.ble_eq] at h15
      split at h15 <;> simp_all
  | 1,0,0 =>
    by_cases h4 : minDeg ≤ 4
    · w! 3,0,1,0
    by_cases h5 : minDeg = 5
    · w! 4,0,1,0
    have := hexc (by omega)
    w! 5,0,1,0
  | 1,0,1 =>
    by_cases h4 : minDeg ≤ 4
    · by_cases h3 : minDeg ≤ 3
      · w! 1,1,1,0
      w! 2,1,1,0
    by_cases h5 : minDeg = 5
    · w! 3,1,1,0
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 1,0,2 =>
    by_cases h4 : minDeg ≤ 4
    · w! 1,2,1,0
    by_cases h5 : minDeg = 5
    · by_cases hc : t = 0 ∧ 4 ≤ eff
      · rcases hc with ⟨rfl,h4e⟩
        w! 0,4,1,0
      · w! 2,2,1,0
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 1,0,3 =>
    by_cases hc : minDeg = 5 ∧ 4 ≤ eff
    · rcases hc with ⟨rfl,h4e⟩
      w! 0,4,1,0
    · simp only [minVWeightS7Open, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h15
      split at h15 <;> simp_all
  | 0,1,0 =>
    by_cases h4 : minDeg ≤ 4
    · w! 3,0,0,1
    by_cases h5 : minDeg = 5
    · w! 4,0,0,1
    have := hexc (by omega)
    w! 5,0,0,1
  | 0,1,1 =>
    by_cases h4 : minDeg ≤ 4
    · by_cases h3 : minDeg ≤ 3
      · w! 1,1,0,1
      w! 2,1,0,1
    by_cases h5 : minDeg = 5
    · w! 3,1,0,1
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 0,1,2 =>
    by_cases h4 : minDeg ≤ 4
    · w! 1,2,0,1
    by_cases h5 : minDeg = 5
    · w! 2,2,0,1
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 0,1,3 =>
    by_cases hc : minDeg = 5 ∧ 4 ≤ eff
    · rcases hc with ⟨rfl,h4e⟩
      w! 0,4,0,1
    · simp only [minVWeightS7Open, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h15
      split at h15 <;> simp_all
  | 2,0,0 =>
    by_cases h3 : minDeg ≤ 3
    · w! 1,0,2,0
    by_cases h4 : minDeg = 4
    · w! 2,0,2,0
    by_cases h5 : minDeg = 5
    · w! 3,0,2,0
    simp [minVWeightS7Open, hble_f minDeg 3 (by omega), hne_f minDeg 4 h4, hne_f minDeg 5 h5] at h15
  | 2,0,1 =>
    by_cases h4 : minDeg ≤ 4
    · w! 1,1,2,0
    by_cases h5 : minDeg = 5
    · by_cases he4 : 4 ≤ eff
      · w! 1,2,2,0
      · w! 2,1,2,0
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 2,0,2 =>
    by_cases h5 : minDeg = 5
    · w! 1,2,2,0
    simp [minVWeightS7Open, hne_f minDeg 5 h5] at h15
  | 1,1,0 =>
    by_cases h4 : minDeg ≤ 4
    · by_cases h3 : minDeg ≤ 3
      · w! 1,0,1,1
      w! 2,0,1,1
    by_cases h5 : minDeg = 5
    · w! 3,0,1,1
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega), hne_f minDeg 5 h5] at h15
  | 1,1,1 =>
    by_cases h4 : minDeg ≤ 4
    · w! 1,1,1,1
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega)] at h15
  | 0,2,0 =>
    by_cases h5 : minDeg ≤ 5
    · by_cases h3 : minDeg ≤ 3
      · w! 1,0,0,2
      by_cases h4 : minDeg = 4
      · w! 2,0,0,2
      w! 3,0,0,2
    simp [minVWeightS7Open, hble_f minDeg 5 (by omega)] at h15
  | 3,0,0 =>
    by_cases h4 : minDeg ≤ 4
    · w! 1,0,3,0
    simp [minVWeightS7Open, hble_f minDeg 4 (by omega)] at h15
  | 0,0,_+5|1,0,_+4|0,1,_+4|2,0,_+3|1,1,_+2|0,2,_+1|3,0,_+1|0,_+3,_|1,_+2,_|2,_+1,_|3,_+1,_|_+4,_,_
    => simp [minVWeightS7Open, minVWeightTQFast] at h15
theorem minVertexWeightS7_eq_loop (eff : ℕ) (c : VCountP) (hOcc : ℕ) :
    minVertexWeightS7 eff c hOcc = minVertexWeightS7Loop eff c hOcc := by
  rcases c with ⟨t, q, r5, r6⟩; unfold minVertexWeightS7 minVertexWeightS7Loop; dsimp only
  by_cases hgt7 : 7 < t + q + r5 + r6 + hOcc
  · simp only [Nat.blt_eq.mpr hgt7, ↓reduceIte]
  · have hnb7 : Nat.blt 7 (t + q + r5 + r6 + hOcc) = false :=
      Bool.eq_false_iff.mpr fun hb => hgt7 (Nat.blt_eq.mp hb)
    simp only [hnb7, Bool.false_eq_true, ↓reduceIte]
    by_cases hexc_b : (Nat.blt 0 (r5 + r6) && Nat.blt 6 (t + q + r5 + r6 + hOcc)) = true
    · simp only [hexc_b, ↓reduceIte]
    · have hexcf : (Nat.blt 0 (r5 + r6) && Nat.blt 6 (t + q + r5 + r6 + hOcc)) = false :=
      Bool.eq_false_iff.mpr hexc_b
      simp only [hexcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hh0 : hOcc = 0
      · simp only [Nat.beq_eq.mpr hh0, ↓reduceIte]
      · have hhb : Nat.beq hOcc 0 = false := by
          exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.eq_of_beq_eq_true hb) hh0
        simp only [hhb, Bool.false_eq_true, ↓reduceIte]
        set d := t + q + r5 + r6 + hOcc
        have hexc : 0 < r5 + r6 → d ≤ 6 := by
          intro hr
          by_contra hgt
          exact hexc_b (by
            simp [Nat.blt_eq, hr]
            omega)
        have hopen_tgt : minVWeightS7Open eff t q r5 r6 d ≤ squanderTarget :=
          minVWeightS7Open_le15410 eff t q r5 r6 d
        have hmon_t := fun q' r5' r6' => minVWeightS7_T_mon q' r5' r6' d
        have hmon_q := fun r5' r6' => minVWeightS7_Q_mon t r5' r6' d
        have hmon_tq : ∀ fl a b, minVWeightTQQ t d fl a b ≤ b := by
          intro fl
          induction fl with
          | zero => intro _ _; exact le_refl _
          | succ k ih =>
            intro a b
            unfold minVWeightTQQ
            refine le_trans (ih _ _) ?_
            split
            · have hm : ∀ q1 fl1 a1 b1, minVWeightTQT q1 d fl1 a1 b1 ≤ b1 := by
                intro q1 fl1
                induction fl1 with
                | zero => intro _ _; exact le_refl _
                | succ j ihj =>
                  intro a1 b1
                  unfold minVWeightTQT
                  refine le_trans (ihj _ _) ?_
                  split
                  · exact natMin_le_left _ _
                  · exact le_refl _
              exact hm _ _ _ _
            · exact le_refl _
        have hmon_r5 := fun r6' qM => minVWeightS7_R5_mon t q r6' d qM
        have hmon_r6 := fun qM r5M => minVWeightS7_R6_mon t q r5 d qM r5M
        have hge_oob : 3 < r5 ∨ 2 < r6 → minVWeightS7Open eff t q r5 r6 d = squanderTarget := fun h
          => by
          rcases h with h3 | h2
          · obtain ⟨k, hk⟩ : ∃ k, r5 = k + 4 := ⟨r5 - 4, by omega⟩; rw [hk]; rfl
          · obtain ⟨k, hk⟩ : ∃ k, r6 = k + 3 := ⟨r6 - 3, by omega⟩
            rw [hk]
            match r5 with
            | 0 | 1 | 2 | 3 | _ + 4 => rfl
        have hsqv_oob_gen : ∀ a b c d1, 3 < c ∨ 2 < d1 → squanderTarget ≤ squanderVertexS7Exact a b
          c d1 := fun a b c d1 h => by
          unfold squanderTarget; rw [sqvS7_ne_zero_eq a b c d1 (by omega)]
          by_cases hbl : (Nat.blt (a + b + (c + d1)) 3 || Nat.blt 6 (a + b + (c + d1))) = true
          · rw [ite_eq_left hbl]
          · rw [ite_eq_right hbl]
            by_cases h6 : Nat.beq (a + b + (c + d1)) 6 = true
            · rw [ite_eq_left h6]; split <;> first | exact le_refl _ | (exfalso; omega)
            · rw [ite_eq_right h6]
              have hge : 15410 ≤ 2058 * b + 4819 * c + 7120 * d1 := by omega
              split <;> first | exact hge | exact le_refl _ | (exfalso; omega)
        have hsqv_oob' : ∀ t' q', 3 < r5 ∨ 2 < r6 → squanderTarget ≤ squanderVertexS7Exact t' q' r5
          r6 := fun t' q' h => hsqv_oob_gen t' q' r5 r6 h
        by_cases hoob0 : 3 < r5 ∨ 2 < r6
        · rw [hge_oob hoob0]
          split
          · exact le_antisymm (minVWeightS7_T_ge q r5 r6 d _ _ _ _ (le_refl _) fun t' _ _ _ _ _ =>
            hsqv_oob' t' q hoob0) (hmon_t _ _ _ _ _ _)
          · split
            · split
              · rename_i hrr; simp only [Bool.and_eq_true, Nat.beq_eq] at hrr; omega
              · exact le_antisymm (minVWeightS7_Q_ge t r5 r6 d _ _ _ _ (le_refl _) fun t' q' _ _ _ _
                _ _ => hsqv_oob' t' q' hoob0) (hmon_q _ _ _ _ _)
            · rename_i _ he4n
              have h5e : 5 ≤ eff := by simp only [Nat.ble_eq] at he4n; omega
              have h5t : Nat.ble 5 eff = true := Nat.ble_eq.mpr h5e
              by_cases hoob_b : (Nat.blt (if Nat.ble 6 eff then 2 else r6) r6 || Nat.blt (if Nat.ble
                5 eff then 3 else r5) r5) = true
              · rw [ite_eq_left hoob_b]
              · rw [ite_eq_right hoob_b]; exact le_antisymm (minVWeightS7_R6_ge t q r5 d 7 _ _ _ _ _
                (le_refl _) fun t' q' r5' r6' _ _ _ hr5l _ hr6l _ _ _ _ => hsqv_oob_gen t' q' r5'
                r6' (by omega)) (hmon_r6 _ _ _ _ _)
        · push Not at hoob0
          have hw_if := minVWeightS7Open_witness eff t q r5 r6 d (by omega) (by omega) hexc
          by_cases he3 : eff ≤ 3
          · rw [ite_eq_left (Nat.ble_eq.mpr he3)]
            refine le_antisymm (minVWeightS7_T_ge q r5 r6 d _ _ _ _ hopen_tgt fun t' h1 _ h3 h4 h5
              => minVWeightS7Open_le_exact eff t q r5 r6 d t' q r5 r6 h1 (le_refl _) (le_refl _)
              (le_refl _) hoob0.1 hoob0.2 (by omega) h3 h4 h5 hexc (fun _ => rfl) (fun _ => rfl)
              (fun _ => rfl)) ?_
            by_cases hlt : minVWeightS7Open eff t q r5 r6 d < 15410
            · obtain ⟨t', q', r5', r6', h1, _, _, _, hq', hr5', hr6', _, _, h3, h4, h5, heq⟩ :=
              hw_if hlt
              rw [hq' he3, hr5' (by omega), hr6' (by omega)] at h3 h4 h5 heq
              rw [← heq]; exact minVWeightS7_T_le q r5 r6 d _ t squanderTarget t' h1 (by omega) h3
                h4 h5
            · exact le_trans (hmon_t _ _ _ _ _ _) (by unfold squanderTarget; omega)
          · have he3f : Nat.ble eff 3 = false := by
              exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.ble_eq.mp hb) he3
            rw [ite_eq_right (by rw [he3f]; simp)]
            by_cases he4 : eff ≤ 4
            · rw [ite_eq_left (Nat.ble_eq.mpr he4)]
              by_cases hr0 : (Nat.beq r5 0 && Nat.beq r6 0) = true
              · rw [ite_eq_left hr0]; simp only [Bool.and_eq_true, Nat.beq_eq] at hr0; rcases hr0
                with ⟨rfl, rfl⟩
                refine le_antisymm (minVWeightTQ_Q_ge t d _ _ _ _ hopen_tgt fun t' q' h1 h2 _ h4 h5
                  h6 => by
                  simpa [squanderVertexS7Exact] using minVWeightS7Open_le_exact eff t q 0 0 d t' q'
                    0 0 h1 h2 (le_refl _) (le_refl _) (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) hexc (by omega) (fun _ => rfl) (fun _ => rfl)) ?_
                by_cases hlt : minVWeightS7Open eff t q 0 0 d < 15410
                · obtain ⟨t', q', r5', r6', h1, h2, _, _, _, hr5', hr6', _, _, h3, h4, h5, heq⟩ :=
                  hw_if hlt
                  rw [hr5' he4, hr6' (by omega)] at h3 h4 h5 heq
                  rw [← heq]; simpa [squanderVertexS7Exact] using minVWeightTQ_Q_le_s7 t d _ q
                    squanderTarget t' q' h1 h2 (by omega) (by omega) (by omega) (by omega)
                · exact le_trans (hmon_tq _ _ _) (by unfold squanderTarget; omega)
              · rw [ite_eq_right hr0]
                refine le_antisymm (minVWeightS7_Q_ge t r5 r6 d _ _ _ _ hopen_tgt fun t' q' h1 h2 _
                  h4 h5 h6 => minVWeightS7Open_le_exact eff t q r5 r6 d t' q' r5 r6 h1 h2 (le_refl
                  _) (le_refl _) hoob0.1 hoob0.2 (by omega) h4 h5 h6 hexc (by omega) (fun _ => rfl)
                  (fun _ => rfl)) ?_
                by_cases hlt : minVWeightS7Open eff t q r5 r6 d < 15410
                · obtain ⟨t', q', r5', r6', h1, h2, _, _, _, hr5', hr6', _, _, h3, h4, h5, heq⟩ :=
                  hw_if hlt
                  rw [hr5' he4, hr6' (by omega)] at h3 h4 h5 heq
                  rw [← heq]; exact minVWeightS7_Q_le t r5 r6 d _ q squanderTarget t' q' h1 h2 (by
                    omega) h3 h4 h5
                · exact le_trans (hmon_q _ _ _ _ _) (by unfold squanderTarget; omega)
            · have he4f : Nat.ble eff 4 = false := by
                exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.ble_eq.mp hb) he4
              rw [ite_eq_right (by rw [he4f]; simp)]
              set r5M := if Nat.ble 5 eff then 3 else r5
              set r6M := if Nat.ble 6 eff then 2 else r6
              have hoobf : (Nat.blt r6M r6 || Nat.blt r5M r5) = false := by
                apply Bool.eq_false_iff.mpr
                intro hb
                rcases Bool.or_eq_true_iff.mp hb with h1 | h2
                · have hlt := Nat.blt_eq.mp h1
                  dsimp only [r6M] at hlt
                  split at hlt <;> omega
                · have hlt := Nat.blt_eq.mp h2
                  dsimp only [r5M] at hlt
                  split at hlt <;> omega
              rw [ite_eq_right (by rw [hoobf]; simp)]
              refine le_antisymm (minVWeightS7_R6_ge t q r5 d 7 r5M _ _ _ _ hopen_tgt ?_) ?_
              · intro t' q' r5' r6' h1 h2 _ h4 h5 h6 h7 h8 h9 h10
                have h5b : r5' ≤ 3 := by
                  dsimp only [r5M] at h5
                  split at h5 <;> omega
                have h6b : r6' ≤ 2 := by
                  dsimp only [r6M] at h7
                  simp only [natMin, Nat.ble_eq] at h7
                  split at h7 <;> split at h7 <;> omega
                have h6eq : eff ≤ 5 → r6' = r6 := by
                  intro he5
                  have h6f : Nat.ble 6 eff = false :=
                    Bool.eq_false_iff.mpr fun hb => by have := Nat.ble_eq.mp hb; omega
                  dsimp only [r6M] at h7
                  rw [ite_eq_right (by rw [h6f]; simp)] at h7
                  have hnm0 : natMin (7 - (t + q + r5 + r6)) (r6 - r6) = 0 := by
                    unfold natMin
                    simp
                  rw [hnm0] at h7
                  omega
                have hdlt : t + q + r5 + r6 < d := Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hh0)
                exact minVWeightS7Open_le_exact eff t q r5 r6 d t' q' r5' r6' h1 h2 h4 h6
                  h5b h6b hdlt h8 h9 h10 hexc (by omega) (by omega) h6eq
              by_cases hlt : minVWeightS7Open eff t q r5 r6 d < 15410
              · obtain ⟨t', q', r5', r6', h1, h2, h3, h4, _, _, hr6', hr5b, hr6b, hd3', hd7', hdm',
                heq⟩ := hw_if hlt
                have hr5M_ge : r5' ≤ r5M := by
                  dsimp only [r5M]
                  rw [ite_eq_left (Nat.ble_eq.mpr (by omega))]
                  exact hr5b
                have hr6M_ge : r6' ≤ r6M := by
                  dsimp only [r6M]; by_cases h6 : 6 ≤ eff
                  · rw [ite_eq_left (Nat.ble_eq.mpr h6)]; exact hr6b
                  · have h6f : Nat.ble 6 eff = false :=
                      Bool.eq_false_iff.mpr fun hb => h6 (Nat.ble_eq.mp hb)
                    rw [ite_eq_right (by rw [h6f]; simp), hr6' (by omega)]
                have hr6fuel : r6' < r6 + (natMin (7 - (t + q + r5 + r6)) (r6M - r6) + 1) := by
                  unfold natMin; split <;> omega
                rw [← heq]; exact minVWeightS7_R6_le t q r5 d 7 r5M _ r6 squanderTarget t' q' r5'
                  r6' h1 h2 (by omega) h3 hr5M_ge h4 hr6fuel hd3' hd7' hdm'
              · exact le_trans (hmon_r6 _ _ _ _ _) (by unfold squanderTarget; omega)

/-- **Core `S7` Lower Bound (`minVertexWeightS7_le_facesAt`)**:
Works for ALL `maxFace ≤ 6` (`Tri`, `Quad`, `Pent`, `Hex`) using `admissibleTotS7F` +
`effSplitMaxFaceS7` + `tame12oF`! -/
theorem minVertexWeightS7_le_facesAt
    {maxFace : ℕ} {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7Fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {w : List ℕ → ℕ} (hadm : admissibleS7F w L) (hw_lt : (L.map w).sum < squanderTarget)
    {v : ℕ} (hv : v < P.nv) :
    minVertexWeightS7 (effSplitMaxFaceS7 maxFace (faceSqSum P.finals)) (vCountFinals P v)
      (vCountHoles P v) ≤
      ((facesAtF L (φ v)).map w).sum := by
  rw [minVertexWeightS7_eq_loop]
  set effMaxF := effSplitMaxFaceS7 maxFace (faceSqSum P.finals)
  set c := vCountFinals P v
  set hOcc := vCountHoles P v
  have hvv : φ v ∈ vertsF L := mem_vertsF_of_lt_nv hemb hv
  have hadmTot : squanderVertexS7 (triF L (φ v)) (quadF L (φ v)) (pentF L (φ v)) (hexF L (φ v)) ≤
      ((facesAtF L (φ v)).map w).sum := hadm.2.2.2.2.2 (φ v) hvv
  have hdeg_eq : degF L (φ v) = triF L (φ v) + quadF L (φ v) + pentF L (φ v) + hexF L (φ v) :=
    list_len_eq_3456 (facesAtF L (φ v)) (fun F hF => ht.1 F (List.mem_filter.mp hF).1)
  have hdeg3 : 3 ≤ triF L (φ v) + quadF L (φ v) + pentF L (φ v) + hexF L (φ v) :=
    hdeg_eq ▸ ht.2.2.1 (φ v) hvv
  have hdeg7 : triF L (φ v) + quadF L (φ v) + pentF L (φ v) + hexF L (φ v) ≤ 7 :=
    hdeg_eq ▸ ht.2.2.2.1 (φ v) hvv
  have hc_eq : c = ⟨(P.finals.filter fun f => decide (v ∈ f ∧ f.length = 3)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 4)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 5)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 6)).length⟩ := by
    simpa [c, vCountFinals] using vCountFinalsAux_eq v P.finals 0 0 0 0
  have hsplit := facesAtF_perm_split hUniq hemb hv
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
  set U := (unplacedFaces P φ L).filter fun F => F.contains (φ v)
  have htri_eq : triF L (φ v) = c.t + (U.filter fun F => Nat.beq F.length 3).length := by
    unfold triF; rw [(hsplit.filter _).length_eq, List.filter_append, List.length_append, hfilt_k 3,
      hc_eq]
  have hquad_eq : quadF L (φ v) = c.q + (U.filter fun F => Nat.beq F.length 4).length := by
    unfold quadF; rw [(hsplit.filter _).length_eq, List.filter_append, List.length_append, hfilt_k
      4, hc_eq]
  have hpent_eq : pentF L (φ v) = c.r5 + (U.filter fun F => Nat.beq F.length 5).length := by
    unfold pentF; rw [(hsplit.filter _).length_eq, List.filter_append, List.length_append, hfilt_k
      5, hc_eq]
  have hhex_eq : hexF L (φ v) = c.r6 + (U.filter fun F => Nat.beq F.length 6).length := by
    unfold hexF; rw [(hsplit.filter _).length_eq, List.filter_append, List.length_append, hfilt_k 6,
      hc_eq]
  have hU_len : U.length =
      (U.filter fun F => Nat.beq F.length 3).length +
      (U.filter fun F => Nat.beq F.length 4).length +
      (U.filter fun F => Nat.beq F.length 5).length +
      (U.filter fun F => Nat.beq F.length 6).length :=
    list_len_eq_3456 U (fun F hF => ht.1 F (mem_unplacedFaces_iff.mp (List.mem_filter.mp hF).1).1)
  have hU_eff : ∀ F ∈ U, F.length ≤ effMaxF := fun F hF =>
    unplaced_len_le_effSplitMaxFaceS7 hUniq hemb hadm.1 hw_lt hmaxF (List.mem_filter.mp hF).1
  obtain ⟨hh_le, hh_zero⟩ := vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv
  have hh_le_U : hOcc ≤ U.length := hh_le
  obtain ⟨hpent3, hhex2⟩ := count_len_le_of_w hadm.1 hw_lt (φ v)
  have hU_nil_gt : ∀ k, effMaxF < k → (U.filter fun F => Nat.beq F.length k) = [] := by
    intro k hk
    rw [List.filter_eq_nil_iff]
    intro F hFU hkb
    have hFk : F.length = k := Nat.eq_of_beq_eq_true hkb
    have hle := hU_eff F hFU; omega
  refine le_trans ?_ hadmTot
  rw [← squanderVertexS7Exact_eq]
  unfold minVertexWeightS7Loop
  dsimp only
  have hdeg0_le : c.t + c.q + c.r5 + c.r6 + hOcc ≤ 7 := by omega
  have hnot_gt7 : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + hOcc) = false := by
    exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.blt_eq.mp hb) (by omega)
  rw [ite_eq_right (by rw [hnot_gt7]; simp)]
  -- Also if `c.r5 + c.r6 > 0`, `exceptF L (φ v) ≠ 0`, so `tame12oF` gives `degF L (φ v) ≤ 6`!
  have hnot_exc6 : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (c.t + c.q + c.r5 + c.r6 + hOcc)) = false
    := by
    cases hb : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (c.t + c.q + c.r5 + c.r6 + hOcc))
    · rfl
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hb
      have hexc_ne : exceptF L (φ v) ≠ 0 := by
        rw [exceptF_eq_pent_add_hex L ht.1 (φ v)]; omega
      have hdeg6 := (ht.2.2.2.2.1 (φ v) hvv hexc_ne).1
      omega
  rw [ite_eq_right (by rw [hnot_exc6]; simp)]
  by_cases hh0 : hOcc = 0
  · rw [ite_eq_left (Nat.beq_eq.mpr hh0)]
    have hUnil : U = [] := hh_zero hh0
    have ht_eq : triF L (φ v) = c.t := by rw [htri_eq, hUnil]; simp
    have hq_eq : quadF L (φ v) = c.q := by rw [hquad_eq, hUnil]; simp
    have hr5_eq : pentF L (φ v) = c.r5 := by rw [hpent_eq, hUnil]; simp
    have hr6_eq : hexF L (φ v) = c.r6 := by rw [hhex_eq, hUnil]; simp
    rw [ht_eq, hq_eq, hr5_eq, hr6_eq]
  · have hhb : Nat.beq hOcc 0 = false := by
      exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.eq_of_beq_eq_true hb) hh0
    rw [ite_eq_right (by rw [hhb]; simp)]
    by_cases he3 : effMaxF ≤ 3
    · rw [ite_eq_left (Nat.ble_eq.mpr he3)]
      have hq_eq : quadF L (φ v) = c.q := by rw [hquad_eq, hU_nil_gt 4 (by omega)]; simp
      have hr5_eq : pentF L (φ v) = c.r5 := by rw [hpent_eq, hU_nil_gt 5 (by omega)]; simp
      have hr6_eq : hexF L (φ v) = c.r6 := by rw [hhex_eq, hU_nil_gt 6 (by omega)]; simp
      rw [hq_eq, hr5_eq, hr6_eq]
      exact minVWeightS7_T_le c.q c.r5 c.r6 (c.t + c.q + c.r5 + c.r6 + hOcc)
        (8 - (c.t + c.q + c.r5 + c.r6)) c.t squanderTarget (triF L (φ v))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · have he3f : Nat.ble effMaxF 3 = false := by
        exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.ble_eq.mp hb) he3
      rw [ite_eq_right (by rw [he3f]; simp)]
      by_cases he4 : effMaxF ≤ 4
      · rw [ite_eq_left (Nat.ble_eq.mpr he4)]
        have hr5_eq : pentF L (φ v) = c.r5 := by rw [hpent_eq, hU_nil_gt 5 (by omega)]; simp
        have hr6_eq : hexF L (φ v) = c.r6 := by rw [hhex_eq, hU_nil_gt 6 (by omega)]; simp
        rw [hr5_eq, hr6_eq]
        by_cases hr0 : (Nat.beq c.r5 0 && Nat.beq c.r6 0) = true
        · rw [ite_eq_left hr0]
          simp only [Bool.and_eq_true, Nat.beq_eq] at hr0
          rcases hr0 with ⟨hr50, hr60⟩
          rw [hr50, hr60]
          simp only [squanderVertexS7Exact, Nat.add_zero]
          exact minVWeightTQ_Q_le_s7 c.t (c.t + c.q + hOcc) (8 - (c.t + c.q)) c.q squanderTarget
            (triF L (φ v)) (quadF L (φ v)) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)
        · rw [ite_eq_right hr0]
          exact minVWeightS7_Q_le c.t c.r5 c.r6 (c.t + c.q + c.r5 + c.r6 + hOcc)
            (8 - (c.t + c.q + c.r5 + c.r6)) c.q squanderTarget (triF L (φ v)) (quadF L (φ v))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have he4f : Nat.ble effMaxF 4 = false := by
          exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.ble_eq.mp hb) he4
        rw [ite_eq_right (by rw [he4f]; simp)]
        have hr5Max_ge : pentF L (φ v) ≤ (if Nat.ble 5 effMaxF then 3 else c.r5) := by
          by_cases h5 : 5 ≤ effMaxF
          · rw [ite_eq_left (Nat.ble_eq.mpr h5)]; exact hpent3
          · omega
        have hr6Max_ge : hexF L (φ v) ≤ (if Nat.ble 6 effMaxF then 2 else c.r6) := by
          by_cases h6 : 6 ≤ effMaxF
          · rw [ite_eq_left (Nat.ble_eq.mpr h6)]; exact hhex2
          · have h6f : Nat.ble 6 effMaxF = false :=
              Bool.eq_false_iff.mpr fun hb => h6 (Nat.ble_eq.mp hb)
            rw [ite_eq_right (by rw [h6f]; simp), hhex_eq, hU_nil_gt 6 (by omega)]; simp
        have hnot_oob : (Nat.blt (if Nat.ble 6 effMaxF then 2 else c.r6) c.r6 ||
            Nat.blt (if Nat.ble 5 effMaxF then 3 else c.r5) c.r5) = false := by
          cases hb : (Nat.blt _ c.r6 || Nat.blt _ c.r5)
          · rfl
          · rcases Bool.or_eq_true_iff.mp hb with h1 | h2
            · have := Nat.blt_eq.mp h1; omega
            · have := Nat.blt_eq.mp h2; omega
        rw [ite_eq_right (by rw [hnot_oob]; simp)]
        have hr6fuel : hexF L (φ v) < c.r6 + (natMin (7 - (c.t + c.q + c.r5 + c.r6))
            ((if Nat.ble 6 effMaxF then 2 else c.r6) - c.r6) + 1) := by
          unfold natMin
          by_cases hm : 7 - (c.t + c.q + c.r5 + c.r6) ≤ (if Nat.ble 6 effMaxF then 2 else c.r6) -
            c.r6
          · rw [ite_eq_left (Nat.ble_eq.mpr hm)]; omega
          · have hb : Nat.ble (7 - (c.t + c.q + c.r5 + c.r6)) ((if Nat.ble 6 effMaxF then 2 else
            c.r6) - c.r6) = false := by
              exact Bool.eq_false_iff.mpr fun h1 => absurd (Nat.ble_eq.mp h1) hm
            rw [ite_eq_right (by rw [hb]; simp)]; omega
        exact minVWeightS7_R6_le c.t c.q c.r5 (c.t + c.q + c.r5 + c.r6 + hOcc) 7
          (if Nat.ble 5 effMaxF then 3 else c.r5) _ c.r6 squanderTarget
          (triF L (φ v)) (quadF L (φ v)) (pentF L (φ v)) (hexF L (φ v))
          (by omega) (by omega) (by omega) (by omega) hr5Max_ge (by omega) hr6fuel
          hdeg3 hdeg7 (by omega)
private theorem minVWeightS7Open_mono (eff t q r5 r6 d1 d2 : ℕ) (hd_gt : t + q + r5 + r6 < d1) (h :
  d1 ≤ d2) :
    minVWeightS7Open eff t q r5 r6 d1 ≤ minVWeightS7Open eff t q r5 r6 d2 := by
  have htq : ∀ q' d1' d2', d1' ≤ d2' → minVWeightTQFast q' d1' ≤ minVWeightTQFast q' d2' := fun q'
    d1' d2' hd => by
    match q' with
    | 0|1|2|3 => simp only [minVWeightTQFast, Nat.ble_eq, Nat.beq_eq]; repeat (first | omega |
      split)
    | _ + 4 => simp [minVWeightTQFast]
  match r5, r6 with
  | 0, 0 =>
    simp only [minVWeightS7Open, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
    by_cases hq4 : q = 4
    · subst hq4; simp only [minVWeightTQFast]
      by_cases c1 : (((True ∧ t = 0) ∧ d1 = 5) ∧ 5 ≤ eff)
      · by_cases c2 : (((True ∧ t = 0) ∧ d2 = 5) ∧ 5 ≤ eff)
        · rw [ite_eq_left c1, ite_eq_left c2]
        · rw [ite_eq_left c1, ite_eq_right c2]; simp
      · have c2 : ¬(((True ∧ t = 0) ∧ d2 = 5) ∧ 5 ≤ eff) := fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => c1 ⟨⟨⟨a,b⟩,by
        omega⟩,d⟩
        rw [ite_eq_right c1, ite_eq_right c2]
    · simp only [hq4, false_and, ↓reduceIte]; exact htq q d1 d2 h
  | 1, 0 | 0, 1 =>
    match q with
    | 0 | 1 | 2 | 3 =>
      simp only [minVWeightS7Open, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
      repeat (first | omega | split)
    | _ + 4 => simp [minVWeightS7Open]
  | 2, 0 =>
    match q with
    | 0 | 1 | 2 =>
      simp only [minVWeightS7Open, Nat.ble_eq, Nat.beq_eq]
      repeat (first | omega | split)
    | _ + 3 => simp [minVWeightS7Open]
  | 1, 1 =>
    match q with
    | 0 | 1 =>
      simp only [minVWeightS7Open, Nat.ble_eq, Nat.beq_eq]
      repeat (first | omega | split)
    | _ + 2 => simp [minVWeightS7Open]
  | 0, 2 | 3, 0 => simp only [minVWeightS7Open, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]; repeat
    (first | omega | split)
  | 0,_+3|1,_+2|2,_+1|3,_+1|_+4,_ => simp [minVWeightS7Open]
theorem minVertexWeightS7_mono_hOcc (effMaxF : ℕ) (c : VCountP) {h1 h2 : ℕ}
    (hpos : 1 ≤ h1) (hle : h1 ≤ h2) :
    minVertexWeightS7 effMaxF c h1 ≤ minVertexWeightS7 effMaxF c h2 := by
  have hle_tgt : minVertexWeightS7 effMaxF c h1 ≤ squanderTarget := by
    unfold minVertexWeightS7; dsimp only
    by_cases h7 : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + h1) = true
    · rw [ite_eq_left h7]
    · rw [ite_eq_right h7]
      by_cases he : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (c.t + c.q + c.r5 + c.r6 + h1)) = true
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        have h0 : Nat.beq h1 0 = false := by
          exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.eq_of_beq_eq_true hb) (by omega)
        rw [ite_eq_right (by simp [h0])]; exact minVWeightS7Open_le15410 _ _ _ _ _ _
  by_cases hgt7 : 7 < c.t + c.q + c.r5 + c.r6 + h2
  · have htgt : minVertexWeightS7 effMaxF c h2 = squanderTarget := by
      unfold minVertexWeightS7
      dsimp only
      rw [ite_eq_left (Nat.blt_eq.mpr hgt7)]
    rwa [htgt]
  · by_cases hexc : 0 < c.r5 + c.r6 ∧ 6 < c.t + c.q + c.r5 + c.r6 + h2
    · have h7f : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + h2) = false := by
        exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.blt_eq.mp hb) hgt7
      have htgt : minVertexWeightS7 effMaxF c h2 = squanderTarget := by
        unfold minVertexWeightS7
        dsimp only
        rw [ite_eq_right (by simp [h7f]), ite_eq_left (by simp [Nat.blt_eq, hexc.1, hexc.2])]
      rwa [htgt]
    · have h7_1 : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + h1) = false := by
        exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.blt_eq.mp hb) (by omega)
      have h7_2 : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + h2) = false := by
        exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.blt_eq.mp hb) hgt7
      have he_1 : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (c.t + c.q + c.r5 + c.r6 + h1)) =
          false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        simp only [Bool.and_eq_true, Nat.blt_eq] at hb
        exact absurd ⟨hb.1, by omega⟩ hexc
      have he_2 : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (c.t + c.q + c.r5 + c.r6 + h2)) =
          false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        simp only [Bool.and_eq_true, Nat.blt_eq] at hb
        exact hexc hb
      have hh1 : Nat.beq h1 0 = false := by
        exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.eq_of_beq_eq_true hb) (by omega)
      have hh2 : Nat.beq h2 0 = false := by
        exact Bool.eq_false_iff.mpr fun hb => absurd (Nat.eq_of_beq_eq_true hb) (by omega)
      unfold minVertexWeightS7; dsimp only; simp only [h7_1, h7_2, he_1, he_2, hh1, hh2,
        Bool.false_eq_true, ↓reduceIte]
      exact minVWeightS7Open_mono effMaxF c.t c.q c.r5 c.r6 _ _ (by omega) (by omega)

/-! ### GMP Farkas S7 Soundness (`pruneFarkasGmpS7_sound`) -/
/-- Sum all dual coefficients at the vertex for the triangular face column. -/
def sumDual3 (duals : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((duals.filter fun e => decide (e.2.1 = v)).map fun e => e.2.2).sum
/-- Sum dual coefficients other than the triangle-only kind for the quadrilateral face column. -/
def sumDual4 (duals : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((duals.filter fun e => decide (e.1 ≠ 1 ∧ e.2.1 = v)).map fun e => e.2.2).sum
/-- Sum coefficients of the dual constraints active on all face sizes. -/
def sumDualA (duals : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((duals.filter fun e => decide (e.1 = 0 ∧ e.2.1 = v)).map fun e => e.2.2).sum
theorem buildDualGmpS7_eq_pack (duals : List (ℕ × ℕ × ℕ)) (y3 y4 yA : ℕ)
    (hduals : ∀ e ∈ duals, e.2.1 < 16) :
    buildDualGmpS7 duals y3 y4 yA =
      (y3 + pack16Val (sumDual3 duals) 16,
       y4 + pack16Val (sumDual4 duals) 16,
       yA + pack16Val (sumDualA duals) 16) := by
  induction duals generalizing y3 y4 yA with
  | nil =>
    have hp0 : pack16Val (fun _ => 0) 16 = 0 := by decide
    have h3 : sumDual3 [] = fun _ => 0 := by funext _; simp [sumDual3]
    have h4 : sumDual4 [] = fun _ => 0 := by funext _; simp [sumDual4]
    have hA : sumDualA [] = fun _ => 0 := by funext _; simp [sumDualA]
    simp [buildDualGmpS7, h3, h4, hA, hp0]
  | cons e rest ih =>
    rcases e with ⟨kind, v, y⟩
    have hv16 : v < 16 := hduals (kind, v, y) List.mem_cons_self
    have hrest := fun x hx => hduals x (List.mem_cons_of_mem _ hx)
    have h3_cons : sumDual3 ((kind, v, y) :: rest) =
        fun w => if w = v then sumDual3 rest w + y else sumDual3 rest w := by
      funext w; unfold sumDual3
      by_cases hvw : w = v
      · subst hvw; simp; omega
      · have hne : v ≠ w := Ne.symm hvw; simp [hvw, hne]
    simp only [buildDualGmpS7]
    by_cases hk0 : Nat.beq kind 0 = true
    · have hk0' : kind = 0 := Nat.eq_of_beq_eq_true hk0
      rw [ite_eq_left hk0, ih _ _ _ hrest, pow16v_eq]
      have h4_cons : sumDual4 ((kind, v, y) :: rest) =
          fun w => if w = v then sumDual4 rest w + y else sumDual4 rest w := by
        funext w; unfold sumDual4
        by_cases hvw : w = v
        · subst hvw; simp [hk0']; omega
        · have hne : v ≠ w := Ne.symm hvw; simp [hk0', hvw, hne]
      have hA_cons : sumDualA ((kind, v, y) :: rest) =
          fun w => if w = v then sumDualA rest w + y else sumDualA rest w := by
        funext w; unfold sumDualA
        by_cases hvw : w = v
        · subst hvw; simp [hk0']; omega
        · have hne : v ≠ w := Ne.symm hvw; simp [hk0', hvw, hne]
      rw [h3_cons, h4_cons, hA_cons,
          pack16Val_add_single hv16, pack16Val_add_single hv16, pack16Val_add_single hv16]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · have hk0' : kind ≠ 0 := fun h => hk0 (by simp [h])
      rw [ite_eq_right hk0]
      have hA_same : sumDualA ((kind, v, y) :: rest) = sumDualA rest := by
        funext w; unfold sumDualA; simp [hk0']
      by_cases hk1 : Nat.beq kind 1 = true
      · have hk1' : kind = 1 := Nat.eq_of_beq_eq_true hk1
        rw [ite_eq_left hk1, ih _ _ _ hrest, pow16v_eq]
        have h4_same : sumDual4 ((kind, v, y) :: rest) = sumDual4 rest := by
          funext w; unfold sumDual4; simp [hk1']
        rw [h3_cons, h4_same, hA_same, pack16Val_add_single hv16]
        refine Prod.ext (by ring) (Prod.ext rfl rfl)
      · have hk1' : kind ≠ 1 := fun h => hk1 (by simp [h])
        rw [ite_eq_right hk1, ih _ _ _ hrest, pow16v_eq]
        have h4_cons : sumDual4 ((kind, v, y) :: rest) =
            fun w => if w = v then sumDual4 rest w + y else sumDual4 rest w := by
          funext w; unfold sumDual4
          by_cases hvw : w = v
          · subst hvw; simp [hk1']; omega
          · have hne : v ≠ w := Ne.symm hvw; simp [hk1', hvw, hne]
        rw [h3_cons, h4_cons, hA_same, pack16Val_add_single hv16, pack16Val_add_single hv16]
        refine Prod.ext (by ring) (Prod.ext (by ring) rfl)
theorem dualSumOnFaceS7_eq_sum_nodup {f : List ℕ} (hnd : f.Nodup) {flen : ℕ}
    (hflen : flen = 3 ∨ flen = 4 ∨ flen = 5 ∨ flen = 6)
    (duals : List (ℕ × ℕ × ℕ)) (acc : ℕ) :
    dualSumOnFaceS7 f flen duals acc =
      acc + (f.map fun w => if flen = 3 then sumDual3 duals w
                    else if flen = 4 then sumDual4 duals w
                    else sumDualA duals w).sum := by
  classical
  induction duals generalizing acc with
  | nil =>
    have h3 : ∀ w, sumDual3 [] w = 0 := fun _ => rfl
    have h4 : ∀ w, sumDual4 [] w = 0 := fun _ => rfl
    have hA : ∀ w, sumDualA [] w = 0 := fun _ => rfl
    simp [dualSumOnFaceS7, h3, h4, hA]
  | cons e rest ih =>
    rcases e with ⟨kind, v, y⟩
    simp only [dualSumOnFaceS7]
    set pred : ℕ → Prop := if flen = 3 then fun _ => True else if flen = 4 then fun k => k ≠ 1 else
      fun k => k = 0
    have hact_iff :
        (if Nat.beq kind 0 = true then true else if Nat.beq kind 1 = true then Nat.beq flen 3 else
          Nat.ble flen 4) = true ↔
        pred kind := by
      rcases hflen with rfl | rfl | rfl | rfl
      · dsimp only [pred]
        by_cases h0 : kind = 0 <;> by_cases h1 : kind = 1 <;> simp [Nat.beq_eq, Nat.ble_eq, h0, h1]
      · dsimp only [pred]
        by_cases h0 : kind = 0 <;> by_cases h1 : kind = 1 <;> simp [Nat.beq_eq, Nat.ble_eq, h0, h1]
      · dsimp only [pred]
        by_cases h0 : kind = 0 <;> by_cases h1 : kind = 1 <;> simp [Nat.beq_eq, Nat.ble_eq, h0, h1]
      · dsimp only [pred]
        by_cases h0 : kind = 0 <;> by_cases h1 : kind = 1 <;> simp [Nat.beq_eq, Nat.ble_eq, h0, h1]
    have hfn_cons :
        (fun w => if flen = 3 then sumDual3 ((kind, v, y) :: rest) w
         else if flen = 4 then sumDual4 ((kind, v, y) :: rest) w
         else sumDualA ((kind, v, y) :: rest) w) =
        fun w =>
          (if flen = 3 then sumDual3 rest w else if flen = 4 then sumDual4 rest w else sumDualA rest
            w) +
          (if pred kind ∧ v = w then y else 0) := by
      funext w
      rcases hflen with rfl | rfl | rfl | rfl
      · dsimp only [pred]; unfold sumDual3
        by_cases hvw : v = w <;> simp [hvw]; omega
      · dsimp only [pred]; unfold sumDual4
        by_cases hk1 : kind = 1 <;> by_cases hvw : v = w <;> simp [hk1, hvw]; omega
      · dsimp only [pred]; unfold sumDualA
        by_cases hk0 : kind = 0 <;> by_cases hvw : v = w <;> simp [hk0, hvw]; omega
      · dsimp only [pred]; unfold sumDualA
        by_cases hk0 : kind = 0 <;> by_cases hvw : v = w <;> simp [hk0, hvw]; omega
    have hmap_add : ∀ (l : List ℕ), l.Nodup →
        (l.map fun w =>
          (if flen = 3 then sumDual3 rest w else if flen = 4 then sumDual4 rest w else sumDualA rest
            w) +
          (if pred kind ∧ v = w then y else 0)).sum =
        (l.map fun w =>
          if flen = 3 then sumDual3 rest w else if flen = 4 then sumDual4 rest w else sumDualA rest
            w).sum +
        (if pred kind ∧ v ∈ l then y else 0) := by
      intro l hl; induction l with
      | nil => simp
      | cons a tl ihtl =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.sum_cons, ihtl hl.2, List.map_cons, List.sum_cons]
        by_cases hpk : pred kind
        · by_cases hva : v = a
          · subst hva
            have hmem : v ∈ v :: tl := List.mem_cons_self
            simp [hpk, hmem, hl.1]; omega
          · by_cases hvtl : v ∈ tl
            · have hmem : v ∈ a :: tl := List.mem_cons_of_mem _ hvtl
              simp [hpk, hva, hvtl, hmem]; omega
            · have hnc : v ∉ a :: tl := by
                intro h
                rcases List.mem_cons.mp h with rfl | h2
                · exact hva rfl
                · exact hvtl h2
              simp [hpk, hva, hvtl, hnc]
        · simp [hpk]
    have hsplit_cond :
        ((if Nat.beq kind 0 = true then true else if Nat.beq kind 1 = true then Nat.beq flen 3 else
          Nat.ble flen 4) &&
          natContains v f) = true ↔ pred kind ∧ v ∈ f := by
      rw [Bool.and_eq_true, hact_iff, natContains_eq]
    by_cases hc : pred kind ∧ v ∈ f
    · have ht : ((if Nat.beq kind 0 = true then true else if Nat.beq kind 1 = true then Nat.beq flen
      3 else Nat.ble flen 4) &&
          natContains v f) = true := hsplit_cond.mpr hc
      simp only [ht, ↓reduceIte]
      rw [ih, hfn_cons, hmap_add f hnd, ite_eq_left hc]; omega
    · have hcf : ((if Nat.beq kind 0 = true then true else if Nat.beq kind 1 = true then Nat.beq
      flen 3 else Nat.ble flen 4) &&
          natContains v f) = false := by
        exact Bool.eq_false_iff.mpr fun hb => hc (hsplit_cond.mp hb)
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [ih, hfn_cons, hmap_add f hnd, ite_eq_right hc]; omega
theorem unpackMaskDualsS7_bounds (v0 fuel mask : ℕ) :
    (unpackMaskDualsS7 v0 fuel mask).length ≤ fuel ∧
    ∀ e ∈ unpackMaskDualsS7 v0 fuel mask, v0 ≤ e.2.1 ∧ e.2.1 < v0 + fuel ∧ e.2.2 = 1 := by
  induction fuel generalizing v0 mask with
  | zero => simp [unpackMaskDualsS7]
  | succ k ih =>
    simp only [unpackMaskDualsS7]
    split
    · simp
    · split
      · obtain ⟨hl, hall⟩ := ih (v0 + 1) (Nat.div mask 2)
        refine ⟨by simp; omega, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hr
        · exact ⟨le_refl _, by dsimp; omega, rfl⟩
        · have := hall e hr; exact ⟨by omega, by omega, this.2.2⟩
      · obtain ⟨hl, hall⟩ := ih (v0 + 1) (Nat.div mask 2)
        exact ⟨by omega, fun e he => by have := hall e he; exact ⟨by omega, by omega, this.2.2⟩⟩
theorem unpackSmallDualsS7_bounds (fuel code : ℕ) :
    (unpackSmallDualsS7 fuel code).length ≤ fuel ∧
    ∀ e ∈ unpackSmallDualsS7 fuel code, e.2.1 < 16 ∧ e.2.2 < 256 := by
  induction fuel generalizing code with
  | zero => simp [unpackSmallDualsS7]
  | succ k ih =>
    simp only [unpackSmallDualsS7]
    split
    · simp
    · obtain ⟨hl, hall⟩ := ih (Nat.div code 16384)
      refine ⟨by simp; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hr
      · constructor
        · change ((code % 16384) % 64) % 16 < 16; omega
        · change (code % 16384) / 64 < 256; omega
      · exact hall e hr
theorem sum_filter_s7_le {duals : List (ℕ × ℕ × ℕ)} {B : ℕ}
    (hb : ∀ e ∈ duals, e.2.2 ≤ B) (p : (ℕ × ℕ × ℕ) → Bool) :
    ((duals.filter p).map fun e => e.2.2).sum ≤ duals.length * B := by
  induction duals with
  | nil => simp
  | cons e rest ih =>
    have hre := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have he := hb e List.mem_cons_self
    simp only [List.filter_cons, List.length_cons]
    split <;> simp <;> nlinarith
theorem tag1_tuple_norm {α : Type*}
    (b4 b5 b6 : Bool)
    (a4 b4' c4 d4 a5 b5' c5 d5 a6 b6' c6 d6 : Bool)
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → α) :
    (let p4 := if b4 = true then (a4, b4', c4, d4) else (false, false, false, false)
     let p5 := if b5 = true then (a5, b5', c5, d5) else (false, false, false, false)
     let p6 := if b6 = true then (a6, b6', c6, d6) else (false, false, false, false)
     f p4.1 p4.2.1 p4.2.2.1 p4.2.2.2 p5.1 p5.2.1 p5.2.2.1 p5.2.2.2 p6.1 p6.2.1 p6.2.2.1 p6.2.2.2) =
    f (if b4 = true then a4 else false) (if b4 = true then b4' else false)
      (if b4 = true then c4 else false) (if b4 = true then d4 else false)
      (if b5 = true then a5 else false) (if b5 = true then b5' else false)
      (if b5 = true then c5 else false) (if b5 = true then d5 else false)
      (if b6 = true then a6 else false) (if b6 = true then b6' else false)
      (if b6 = true then c6 else false) (if b6 = true then d6 else false) := by
  cases b4 <;> cases b5 <;> cases b6 <;> rfl

end Kepler.Graphs.StaticCert
