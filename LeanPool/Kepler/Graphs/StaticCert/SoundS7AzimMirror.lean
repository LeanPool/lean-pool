/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimTau
public import LeanPool.Kepler.Graphs.StaticCert.SoundMirror

/-!
# Sound S7Azim Mirror

Mirror-Reversal Transport for `AzimTauWitness`
  (`Kepler.Graphs.StaticCert.SoundS7AzimMirror`).

  Constructs `AzimTauWitness (L.map List.reverse)` from `AzimTauWitness L` so that
  `tag = 6` (`checkPeelIsoBits` with `mir = true`) preserves `CertifiedS7Azim`!
  ZERO imports of `FAN`, `Text.Local`, or `ArchiveData`.
  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

private theorem getElem_eq_of_idx {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (he : i = j) : l[i]'hi = l[j]'hj := by
  subst he; rfl

private theorem rev_tri_idx {F : List ℕ} (hne : F ≠ []) {j : ℕ} (hj : j < F.reverse.length) :
    F.length - 1 - j < F.length ∧
    F[F.length - 1 - j]'(by simp at hj; omega) = F.reverse[j]'hj ∧
    F[(F.length - 1 - j + 1) % F.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr hne)) =
      F.reverse[(j + F.length - 1) % F.length]'(by
        rw [List.length_reverse]
        exact Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr hne)) ∧
    F[(F.length - 1 - j + F.length - 1) % F.length]'(Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr
      hne)) =
      F.reverse[(j + 1) % F.length]'(by
        rw [List.length_reverse]
        exact Nat.mod_lt _ (List.length_pos_iff_ne_nil.mpr hne)) := by
  have hk : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
  have hj_lt : j < F.length := by simpa using hj
  have hjF : F.length - 1 - j < F.length := by omega
  have h1 : F[F.length - 1 - j]'hjF = F.reverse[j]'hj := by rw [List.getElem_reverse]
  have h2 : F[(F.length - 1 - j + 1) % F.length]'(Nat.mod_lt _ hk) =
      F.reverse[(j + F.length - 1) % F.length]'(by rw [List.length_reverse]; exact Nat.mod_lt _ hk)
        := by
    rw [List.getElem_reverse]
    refine getElem_eq_of_idx F _ _ ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [show F.length - 1 - 0 + 1 = F.length by omega, Nat.mod_self,
          show 0 + F.length - 1 = F.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show F.length - 1 - j + 1 = F.length - j by omega, Nat.mod_eq_of_lt (by omega),
          show j + F.length - 1 = (j - 1) + F.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : F[(F.length - 1 - j + F.length - 1) % F.length]'(Nat.mod_lt _ hk) =
      F.reverse[(j + 1) % F.length]'(by rw [List.length_reverse]; exact Nat.mod_lt _ hk) := by
    rw [List.getElem_reverse]
    refine getElem_eq_of_idx F _ _ ?_
    by_cases hjL : j + 1 = F.length
    · rw [hjL, Nat.mod_self, show F.length - 1 - j = 0 by omega,
          show 0 + F.length - 1 = F.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : j + 1 < F.length),
          show F.length - 1 - j + F.length - 1 = (F.length - 2 - j) + F.length by omega,
            Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨hjF, h1, h2, h3⟩

private theorem faceMap_rev_dart {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    {F : List ℕ} (hFL : F ∈ L) {j : ℕ} (hj : j < F.reverse.length) :
    let k := F.length
    have hk : 0 < k := by simp at hj; omega
    let v := F.reverse[j]'hj
    let vn := F.reverse[(j + 1) % F.reverse.length]'(Nat.mod_lt _ (by simp; omega))
    let vp := F.reverse[(j + F.reverse.length - 1) % F.reverse.length]'(Nat.mod_lt _ (by
      simp
      omega))
    (HL L hL).faceMap (vn, v) = (v, vp) := by
  intro k hk v vn vp
  have hne : F ≠ [] := hL.2.1 F hFL
  have hlenR : F.reverse.length = k := List.length_reverse
  have hj_lt : j < k := by simpa [k] using hj
  set jF := k - 1 - j
  have hjF : jF < k := by omega
  obtain ⟨hjF, h1, h2, h3⟩ := rev_tri_idx hne hj
  set jp := (jF + k - 1) % k
  have hjp : jp < k := Nat.mod_lt _ hk
  have hnxt : (jp + 1) % k = jF := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show jF + k - 1 + 1 = jF + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjF]
  have hp := pow_faceMap_of_face hL hFL (hUniq F hFL) hne jp 1 hjp
  simp only [pow_one] at hp
  have hv_eq : F[(jp + 1) % k]'(Nat.mod_lt _ hk) = v :=
    (getElem_eq_of_idx F _ hjF hnxt).trans h1
  have hvn_eq : F[jp]'hjp = vn :=
    h3.trans (getElem_eq_of_idx F.reverse _ _ (by rw [hlenR]))
  have hvp_eq : F[(jp + 1 + 1) % k]'(Nat.mod_lt _ hk) = vp := by
    have hidx : (jp + 1 + 1) % k = (jF + 1) % k := by rw [Nat.add_mod (jp + 1) 1 k, hnxt,
      Nat.add_mod jF 1 k, Nat.mod_eq_of_lt hjF]
    exact (getElem_eq_of_idx F _ (Nat.mod_lt _ hk) hidx).trans
      (h2.trans (getElem_eq_of_idx F.reverse _ _ (by rw [hlenR])))
  rw [hvn_eq, hv_eq, hvp_eq] at hp; exact hp

private theorem faceMap_swap_fst {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    {F : List ℕ} (hFL : F ∈ L) {d : ℕ × ℕ} (hd : d ∈ listPairs F.reverse) :
    (HL L hL).faceMap (d.2, d.1) ∈ listPairs F ∧ ((HL L hL).faceMap (d.2, d.1)).1 = d.1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  have hjR : j < F.reverse.length := by rw [← listPairs_length]; exact hj
  have hge := listPairs_getElem hjR
  set d0 := (listPairs F.reverse)[j]'hj
  have h1 : d0.1 = F.reverse[j]'hjR := congrArg Prod.fst hge
  have h2 : d0.2 = F.reverse[(j + 1) % F.reverse.length]'(Nat.mod_lt _ (by omega)) := congrArg
    Prod.snd hge
  have hfm := faceMap_rev_dart hL hUniq hFL hjR
  dsimp only at hfm
  rw [← h1, ← h2] at hfm
  have hne : F ≠ [] := hL.2.1 F hFL
  have hlenR : F.reverse.length = F.length := List.length_reverse
  have hk : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
  obtain ⟨hjF, ha, hb, _⟩ := rev_tri_idx hne hjR
  set jF := F.length - 1 - j
  have hjF : jF < F.length := by omega
  have hmem : (F.reverse[j]'hjR, F.reverse[(j + F.reverse.length - 1) %
    F.reverse.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F := by
    have heq : (listPairs F)[jF]'(by rw [listPairs_length]; exact hjF) =
        (F.reverse[j]'hjR, F.reverse[(j + F.reverse.length - 1) % F.reverse.length]'(Nat.mod_lt _
          (by omega))) := by
      rw [listPairs_getElem hjF]
      exact Prod.ext ha (hb.trans (getElem_eq_of_idx F.reverse _ _ (by rw [hlenR])))
    rw [← heq]; exact List.getElem_mem _
  rw [hfm]; exact ⟨by simpa [h1] using hmem, by simp [h1]⟩

private theorem faceMap_swap_inj {L : fgraph ℕ} (hL : GoodList L) :
    Function.Injective (fun d : ℕ × ℕ => (HL L hL).faceMap (d.2, d.1)) := by
  intro a b hab
  have hsw := (HL L hL).faceMap.injective hab
  exact Prod.ext (congrArg Prod.snd hsw) (congrArg Prod.fst hsw)

private theorem vertsF_rev_mem {L : fgraph ℕ} {v : ℕ} :
    v ∈ vertsF (L.map List.reverse) ↔ v ∈ vertsF L := by
  simp only [vertsF, List.mem_eraseDups, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩; exact ⟨f, hf, List.mem_reverse.mp hv⟩
  · rintro ⟨f, hf, hv⟩; exact ⟨f.reverse, ⟨f, hf, rfl⟩, List.mem_reverse.mpr hv⟩

private theorem admissibleS7F_rev {L : fgraph ℕ} {w : List ℕ → ℕ} (hadm : admissibleS7F w L) :
    admissibleS7F (fun F => w F.reverse) (L.map List.reverse) := by
  have hfacesAt : ∀ v, facesAtF (L.map List.reverse) v = (facesAtF L v).map List.reverse := fun v =>
    by
    unfold facesAtF; rw [List.filter_map]; congr 1
    apply List.filter_congr; intro f _; apply Bool.eq_iff_iff.mpr; simp [Function.comp,
      List.mem_reverse]
  have hfilt_len : ∀ v (p : ℕ → Bool),
      ((facesAtF (L.map List.reverse) v).filter fun f => p f.length).length =
        ((facesAtF L v).filter fun f => p f.length).length := fun v p => by
    rw [hfacesAt, List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro f _; simp [Function.comp]
  have hfilt_sum : ∀ v (p : ℕ → Bool),
      (((facesAtF (L.map List.reverse) v).filter fun f => p f.length).map (fun f => w
        f.reverse)).sum =
        (((facesAtF L v).filter fun f => p f.length).map w).sum := fun v p => by
    rw [hfacesAt, List.filter_map, List.map_map]
    have h1 : (facesAtF L v).filter ((fun f : List ℕ => p f.length) ∘ List.reverse) =
        (facesAtF L v).filter (fun f => p f.length) := by congr 1; ext f; simp [Function.comp]
    rw [h1]; congr 1; ext f; simp [Function.comp]
  have hmap_w : ∀ v, ((facesAtF L v).map ((fun f => w f.reverse) ∘ List.reverse)) = (facesAtF L
    v).map w := fun v => by
    congr 1; ext f; simp [Function.comp]
  have htri : ∀ v, triF (L.map List.reverse) v = triF L v := fun v => hfilt_len v (fun n => Nat.beq
    n 3)
  have hquad : ∀ v, quadF (L.map List.reverse) v = quadF L v := fun v => hfilt_len v (fun n =>
    Nat.beq n 4)
  have hpent : ∀ v, pentF (L.map List.reverse) v = pentF L v := fun v => hfilt_len v (fun n =>
    Nat.beq n 5)
  have hhex : ∀ v, hexF (L.map List.reverse) v = hexF L v := fun v => hfilt_len v (fun n => Nat.beq
    n 6)
  have hexc : ∀ v, exceptF (L.map List.reverse) v = exceptF L v := fun v => hfilt_len v (fun n =>
    Nat.ble 5 n)
  have hvtype : ∀ v, vertextypeF (L.map List.reverse) v = vertextypeF L v := fun v => by
    simp [vertextypeF, htri, hquad, hexc]
  obtain ⟨hA1, hA2, hA3, ⟨hT1, hT2⟩, ⟨hQ1, hQ2, hQ3⟩, hTot⟩ := hadm
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f hf; obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf; simpa using hA1 f0 hf0
  · intro v hv he0; rw [hexc] at he0; rw [htri, hquad, hfacesAt, List.map_map, hmap_w]
    exact hA2 v (vertsF_rev_mem.mp hv) he0
  · intro v hv hty
    rw [hvtype] at hty
    exact (hfilt_sum v (fun n => Nat.beq n 3)) ▸ hA3 v (vertsF_rev_mem.mp hv) hty
  · intro v hv hty
    rw [hvtype] at hty
    exact (hfilt_sum v (fun n => Nat.beq n 3)) ▸ hT1 v (vertsF_rev_mem.mp hv) hty
  · intro v hv hty
    rw [hvtype] at hty
    exact (hfilt_sum v (fun n => Nat.beq n 3)) ▸ hT2 v (vertsF_rev_mem.mp hv) hty
  · intro v hv hty
    rw [hvtype] at hty
    exact (hfilt_sum v (fun n => Nat.ble n 4)) ▸ hQ1 v (vertsF_rev_mem.mp hv) hty
  · intro v hv hty
    rw [hvtype] at hty
    exact (hfilt_sum v (fun n => Nat.ble n 4)) ▸ hQ2 v (vertsF_rev_mem.mp hv) hty
  · intro v hv hty
    rw [hvtype] at hty
    exact (hfilt_sum v (fun n => Nat.ble n 4)) ▸ hQ3 v (vertsF_rev_mem.mp hv) hty
  · intro v hv; rw [htri, hquad, hpent, hhex, hfacesAt, List.map_map, hmap_w]
    exact hTot v (vertsF_rev_mem.mp hv)

/-- Reversing every face of a `GoodList` `AllUniq` `fgraph ℕ` preserves `AzimTauWitness`
via the dart bijection `d ↦ (HL L hL).faceMap (d.2, d.1)`. -/
theorem azimTauWitness_reverse {L : fgraph ℕ} (hL : GoodList L) (hUniq : AllUniq L)
    (W : AzimTauWitness L) : Nonempty (AzimTauWitness (L.map List.reverse)) := by
  let φ : ℕ × ℕ → ℕ × ℕ := fun d => (HL L hL).faceMap (d.2, d.1)
  have hmem_F : ∀ {G : List ℕ} (_ : G ∈ L.map List.reverse) {d : ℕ × ℕ},
      d ∈ listPairs G → G.reverse ∈ L ∧ φ d ∈ listPairs G.reverse ∧ (φ d).1 = d.1 := by
    intro G hG d hd
    obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
    rw [List.reverse_reverse]
    exact ⟨hFL, faceMap_swap_fst hL hUniq hFL hd⟩
  have hsum_face : ∀ (g : ℕ × ℕ → ℝ) (F : List ℕ), F ∈ L →
      ((listPairs F.reverse).map (g ∘ φ)).sum = ((listPairs F).map g).sum := by
    intro g F hFL
    have hndF : (listPairs F).Nodup := flatten_nodup_mem hL.1 (List.mem_map.mpr ⟨F, hFL, rfl⟩)
    have hndR : (listPairs F.reverse).Nodup := listPairs_reverse_nodup hndF
    rw [← List.sum_toFinset _ hndR, ← List.sum_toFinset _ hndF]
    refine Finset.sum_bij (fun d _ => φ d) ?_ ?_ ?_ ?_
    · intro d hd; exact List.mem_toFinset.mpr (faceMap_swap_fst hL hUniq hFL (List.mem_toFinset.mp
      hd)).1
    · intro a _ b _ hab; exact faceMap_swap_inj hL hab
    · intro e he
      have heF := List.mem_toFinset.mp he
      set p := (HL L hL).faceMap.symm e
      have hpF : p ∈ listPairs F := by
        have hfp : (HL L hL).faceMap p = e := Equiv.apply_symm_apply _ _
        have heL : e ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, heF⟩
        have hpL : p ∈ listOfDarts L := by
          by_contra hnot
          have hnp : p ∉ (HL L hL).darts := fun h => hnot ((mem_darts_HL_iff hL).mp h)
          have := (HL L hL).faceMap_permutes p hnp
          rw [hfp] at this; exact hnp (this ▸ (mem_darts_HL_iff hL).mpr heL)
        obtain ⟨F', hF', hpF'⟩ := rxMemListDarts.mp hpL
        have hfm : e ∈ listPairs F' := by
          rw [← hfp, faceMap_HL_of_mem_face hL hF' hpF']; exact nextEl_mem_of_mem hpF'
        have hFeq : F' = F := by
          obtain ⟨i, hi, heq1⟩ := List.mem_iff_getElem.mp hF'
          obtain ⟨j, hj, heq2⟩ := List.mem_iff_getElem.mp hFL
          have hpw := (List.nodup_flatten.mp hL.1).2
          have hij : i = j := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hpw i j (by simpa using hi) (by simpa using hj) hlt
                (by simpa [heq1] using hfm) (by simpa [heq2] using heF)
            · exact List.pairwise_iff_getElem.mp hpw j i (by simpa using hj) (by simpa using hi) hgt
                (by simpa [heq2] using heF) (by simpa [heq1] using hfm)
          rw [← heq1, ← heq2]; subst hij; rfl
        exact hFeq ▸ hpF'
      refine ⟨(p.2, p.1), List.mem_toFinset.mpr (listPairs_reverse_mem.mpr hpF), ?_⟩
      change (HL L hL).faceMap (p.1, p.2) = e; exact Equiv.apply_symm_apply _ _
    · intro d _; rfl
  have hsum_vert : ∀ (g : ℕ × ℕ → ℝ) (v : ℕ),
      ((((L.map List.reverse).flatMap listPairs).filter (fun d => Nat.beq d.1 v)).map (g ∘ φ)).sum =
      (((L.flatMap listPairs).filter (fun d => Nat.beq d.1 v)).map g).sum := by
    intro g v
    have hndR : ((L.map List.reverse).flatMap listPairs).Nodup := (goodList_reverse hL).1
    have hndL : (L.flatMap listPairs).Nodup := hL.1
    rw [← List.sum_toFinset _ (hndR.filter _), ← List.sum_toFinset _ (hndL.filter _)]
    refine Finset.sum_bij (fun d _ => φ d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdR, hd1⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
      obtain ⟨G, hG, hdG⟩ := List.mem_flatMap.mp hdR
      obtain ⟨hFL, hφG, hfst⟩ := hmem_F hG hdG
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨G.reverse, hFL, hφG⟩, by rw [hfst]; exact hd1⟩)
    · intro a _ b _ hab; exact faceMap_swap_inj hL hab
    · intro e he
      obtain ⟨heL, he1⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
      obtain ⟨F, hFL, heF⟩ := List.mem_flatMap.mp heL
      set p := (HL L hL).faceMap.symm e
      have hfp : (HL L hL).faceMap p = e := Equiv.apply_symm_apply _ _
      have hpL : p ∈ listOfDarts L := by
        by_contra hnot
        have hnp : p ∉ (HL L hL).darts := fun h => hnot ((mem_darts_HL_iff hL).mp h)
        have := (HL L hL).faceMap_permutes p hnp
        rw [hfp] at this; exact hnp (this ▸ (mem_darts_HL_iff hL).mpr heL)
      obtain ⟨F', hF', hpF'⟩ := rxMemListDarts.mp hpL
      have hp_rev : (p.2, p.1) ∈ listPairs F'.reverse := listPairs_reverse_mem.mpr hpF'
      have hfst : p.2 = e.1 := by
        have h := (faceMap_swap_fst hL hUniq hF' hp_rev).2
        dsimp only at h
        rw [← h]; exact congrArg Prod.fst hfp
      refine ⟨(p.2, p.1), List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨F'.reverse, List.mem_map_of_mem hF', hp_rev⟩, by
          dsimp only
          rw [hfst]
          exact he1⟩), hfp⟩
    · intro d _; rfl
  exact ⟨{
    a := W.a ∘ φ
    r := W.r ∘ φ
    τ := fun G => W.τ G.reverse
    y := W.y
    e := W.e
    s0 := W.s0
    w := fun G => W.w G.reverse
    hs0_lo := W.hs0_lo
    hs0_hi := W.hs0_hi
    hw_adm := admissibleS7F_rev W.hw_adm
    hw_lt := by rw [List.map_map]; simpa [Function.comp_def] using W.hw_lt
    hw_le := fun G hG => by obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG; simpa using W.hw_le F hFL
    hτ_nn := fun G hG => by obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG; simpa using W.hτ_nn F hFL
    hτ_quad := fun G hG h4 => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      simpa using W.hτ_quad F hFL (by simpa using h4)
    hτ_pent := fun G hG h5 => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      simpa using W.hτ_pent F hFL (by simpa using h5)
    hτ_hex := fun G hG h6 => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      simpa using W.hτ_hex F hFL (by simpa using h6)
    hsum_τ_lt := by rw [List.map_map]; simpa [Function.comp_def] using W.hsum_τ_lt
    hy_bounds := fun v hv => W.hy_bounds v (vertsF_rev_mem.mp hv)
    he_sym := W.he_sym
    he_bounds := fun G hG d hd => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      have hdF := listPairs_reverse_mem.mp hd
      rw [show d = (d.1, d.2) from rfl, W.he_sym]
      exact W.he_bounds F hFL (d.2, d.1) hdF
    ha_tri := fun G hG h3 d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.ha_tri G.reverse hFL (by simpa using h3) (φ d) hφF
    ha_nontri := fun G hG hgt d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.ha_nontri G.reverse hFL (by simpa using hgt) (φ d) hφF
    hr_eq := fun G hG d hd => by
      obtain ⟨hFL, hφF, hfst⟩ := hmem_F hG hd
      have := W.hr_eq G.reverse hFL (φ d) hφF
      simpa [Function.comp_apply, hfst] using this
    hτ_eq := fun G hG => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      rw [List.reverse_reverse, hsum_face W.r F hFL, List.length_reverse]
      exact W.hτ_eq F hFL
    hsum_a := fun v hv => by rw [hsum_vert W.a v]; exact W.hsum_a v (vertsF_rev_mem.mp hv)
    hsum_r := fun v hv => by rw [hsum_vert W.r v]; exact W.hsum_r v (vertsF_rev_mem.mp hv)
    htri_p1 := fun G hG h3 d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.htri_p1 G.reverse hFL (by simpa using h3) (φ d) hφF
    htri_p2 := fun G hG h3 d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.htri_p2 G.reverse hFL (by simpa using h3) (φ d) hφF
    htri_p3 := fun G hG h3 d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.htri_p3 G.reverse hFL (by simpa using h3) (φ d) hφF
    htri_112 := fun G hG h3 j hj => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      have hne : F ≠ [] := hL.2.1 F hFL
      have hlenR : F.reverse.length = F.length := List.length_reverse
      obtain ⟨hjF, h1, h2, h3'⟩ := rev_tri_idx hne hj
      have h := W.htri_112 F hFL (by simpa using h3) (F.length - 1 - j) hjF
      dsimp only at h ⊢
      rw [h1, h2, h3'] at h
      simp only [List.reverse_reverse, hlenR]; linarith
    htri_107 := fun G hG h3 j hj => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      have hne : F ≠ [] := hL.2.1 F hFL
      have hlenR : F.reverse.length = F.length := List.length_reverse
      obtain ⟨hjF, h1, h2, h3'⟩ := rev_tri_idx hne hj
      have hfm := faceMap_rev_dart hL hUniq hFL hj
      have h := W.htri_107 F hFL (by simpa using h3) (F.length - 1 - j) hjF
      dsimp only at h hfm ⊢
      rw [h1, h2, h3'] at h
      have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
      have hnext : (j + 1) % F.length < F.reverse.length := hlenR.symm ▸ Nat.mod_lt _ hpos
      have hprev : (j + F.length - 1) % F.length < F.reverse.length :=
        hlenR.symm ▸ Nat.mod_lt _ hpos
      have hfm' : (HL L hL).faceMap (F.reverse[(j + 1) % F.length]'hnext, F.reverse[j]'hj) =
          (F.reverse[j]'hj, F.reverse[(j + F.length - 1) % F.length]'hprev) := by
        simpa only [hlenR] using hfm
      simp only [Function.comp_apply, hlenR] at h ⊢
      dsimp only [φ]; rw [hfm']; linarith
    hquad_q3 := fun G hG h4 d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.hquad_q3 G.reverse hFL (by simpa using h4) (φ d) hφF
    hquad_q4 := fun G hG h4 d hd => by
      obtain ⟨hFL, hφF, _⟩ := hmem_F hG hd
      exact W.hquad_q4 G.reverse hFL (by simpa using h4) (φ d) hφF
    hnontri_106 := fun G hG hgt j hj => by
      obtain ⟨F, hFL, rfl⟩ := List.mem_map.mp hG
      have hne : F ≠ [] := hL.2.1 F hFL
      have hlenR : F.reverse.length = F.length := List.length_reverse
      obtain ⟨hjF, h1, h2, h3'⟩ := rev_tri_idx hne hj
      have hfm := faceMap_rev_dart hL hUniq hFL hj
      have h := W.hnontri_106 F hFL (by simpa using hgt) (F.length - 1 - j) hjF
      dsimp only at h hfm ⊢
      rw [h1, h2, h3'] at h
      have hpos : 0 < F.length := List.length_pos_iff_ne_nil.mpr hne
      have hnext : (j + 1) % F.length < F.reverse.length := hlenR.symm ▸ Nat.mod_lt _ hpos
      have hprev : (j + F.length - 1) % F.length < F.reverse.length :=
        hlenR.symm ▸ Nat.mod_lt _ hpos
      have hfm' : (HL L hL).faceMap (F.reverse[(j + 1) % F.length]'hnext, F.reverse[j]'hj) =
          (F.reverse[j]'hj, F.reverse[(j + F.length - 1) % F.length]'hprev) := by
        simpa only [hlenR] using hfm
      simp only [Function.comp_apply, hlenR] at h ⊢
      dsimp only [φ]; rw [hfm']; linarith }⟩

end Kepler.Graphs.StaticCert
