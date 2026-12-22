/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Hypermap.Moebius

/-! # Hypermap loops, atoms, and quotients -/

@[expose] public section

/-! ### Section: `Loops` (Part 2: Hypermap Loop & Atom Theory) -/
section
namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α]

theorem first_last_step_exclusive (H : Hypermap α) (L : Loop α) (p : ℕ → α) (k : ℕ)
    (hloop : Loop.IsLoopOf H L) (hinj : H.isInjContour p k) (hk : 2 ≤ k)
    (hp0 : p 0 ∈ L.darts) (hpk : p k ∈ L.darts)
    (hmid : ∀ i : ℕ, 0 < i → i < k → p i ∉ L.darts)
    (hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m) :
    (p 1 = H.nodeMap.symm (p 0) → p k ≠ H.faceMap (p (k - 1))) ∧
    (p 1 = H.faceMap (p 0) → p k ≠ H.nodeMap.symm (p (k - 1))) := by
  have hpw := ((H.isInjContour_iff p k).mp hinj).2
  constructor
  · intro h10 hkn
    have hG10 : p 0 = H.nodeMap (p 1) := (H.nodeMap_inverse_representation _ _).mpr h10
    have hG15 : L.pathOf (p k) 0 = p k := by simp [Loop.pathOf]
    have hG4 := (L.mem_darts_iff_mem_pathSupport hpk (p 0)).mp hp0
    have hG6 : ∀ i, 0 < i → i < k → p i ∉ Loop.pathSupport (L.pathOf (p k)) L.preCard :=
      fun i h1 h2 hm => hmid i h1 h2 ((L.mem_darts_iff_mem_pathSupport hpk _).mpr hm)
    obtain ⟨hG16, hclose⟩ := Loop.isInjContour_pathOf hloop hpk
    rw [hG15] at hclose
    rcases hclose with hA | hB
    · exact hG6 (k - 1) (by omega) (by omega)
        (H.faceMap.injective (hA.symm.trans hkn) ▸ Loop.mem_pathSupport.mpr ⟨L.preCard, le_rfl,
          rfl⟩)
    · have hG17 := (H.nodeMap_inverse_representation _ _).mpr hB
      have hG18 := H.isInjContour_shiftPath hinj 1 (by omega)
      have hG20 : shiftPath p 1 (k - 1) = L.pathOf (p k) 0 := by
        rw [hG15]
        change p (1 + (k - 1)) = p k
        rw [show 1 + (k - 1) = k by omega]
      have hdisj : ∀ j, 0 < j → j ≤ L.preCard → ∀ i ≤ k - 1, L.pathOf (p k) j ≠ shiftPath p 1 i :=
        by
        intro j hj0 hjn i hik heq
        rcases eq_or_lt_of_le hik with rfl | hilt
        · exact ((H.isInjContour_iff _ _).mp hG16).2 j 0 hjn hj0 (heq.trans hG20).symm
        · exact hG6 (i + 1) (by omega) (by omega)
            (Loop.mem_pathSupport.mpr ⟨j, hjn, heq.trans (by
              change p (1 + i) = p (i + 1)
              rw [Nat.add_comm 1 i])⟩)
      obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ := H.concatenate_two_contours hG18 hG16 hG20 hdisj
      obtain ⟨j, hjn, hjeq⟩ := Loop.mem_pathSupport.mp hG4
      have hG30 : j < L.preCard := lt_of_le_of_ne hjn fun h => by
        subst h
        exact hpw k 1 le_rfl (by omega) (H.nodeMap.injective ((hjeq.symm.trans hG17).symm.trans
          hG10)).symm
      exact hmoeb g (k - 1 + L.preCard)
        ⟨hginj, k - 1, k - 1 + j, by omega, Nat.le_add_right _ _, Nat.add_lt_add_left hG30 _,
          by rw [hg2 j hjn, hjeq, hG10]; exact congrArg H.nodeMap hg0.symm,
          by rw [hgm, hG17, hg1 (k - 1) le_rfl, hG20, hG15]⟩
  · intro h10 hkn
    have hG12 : p (k - 1) = H.nodeMap (p k) := hkn ▸ (Equiv.apply_symm_apply _ _).symm
    have hTP := L.map_mem hp0
    obtain ⟨hG16, hclose⟩ := Loop.isInjContour_pathOf hloop hTP
    have hF4 : L.pathOf (L.map (p 0)) L.preCard = p 0 := by
      have e1 : (L.map ^ (L.preCard + 1)) (p 0) = p 0 := by
        rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
      rwa [pow_succ, Equiv.Perm.mul_apply] at e1
    have hG5 := (L.mem_darts_iff_mem_pathSupport hTP (p k)).mp hpk
    have hG6 : ∀ i, 0 < i → i < k → p i ∉ Loop.pathSupport (L.pathOf (L.map (p 0))) L.preCard :=
      fun i h1 h2 hm => hmid i h1 h2 ((L.mem_darts_iff_mem_pathSupport hTP _).mpr hm)
    rw [hF4] at hclose
    rcases hclose with hA | hB
    · exact hG6 1 (by omega) (by omega) (Loop.mem_pathSupport.mpr ⟨0, Nat.zero_le _, hA.trans
      h10.symm⟩)
    · have hG17 := (H.nodeMap_inverse_representation _ _).mpr hB
      have hdisj : ∀ j, 0 < j → j ≤ k - 1 → ∀ i ≤ L.preCard, p j ≠ L.pathOf (L.map (p 0)) i :=
        fun j hj0 hjk i hi heq => hG6 j hj0 (by omega) (Loop.mem_pathSupport.mpr ⟨i, hi, heq.symm⟩)
      obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ :=
        H.concatenate_two_contours hG16 (H.isInjContour_mono hinj (by omega)) hF4 hdisj
      obtain ⟨j, hjn, hjeq⟩ := Loop.mem_pathSupport.mp hG5
      have hG29 : 0 < j := Nat.pos_of_ne_zero fun h => by
        subst h; exact hpw (k - 1) 0 (by omega) (by omega) ((hjeq ▸ hG12).trans hG17.symm).symm
      exact hmoeb g (L.preCard + (k - 1))
        ⟨hginj, j, L.preCard, hG29, hjn, Nat.lt_add_of_pos_right (by omega),
          by rw [hg1 _ le_rfl, hF4, hG17, hg0],
          by rw [hgm, hg1 j hjn, hjeq, hG12]⟩

/-! ## Face/Node Loop Lemmas and `lemmaICJHAOQ` (`hypermap.hl`:7465–7757) -/

theorem pow_card_face_apply_self (H : Hypermap α) (x : α) :
    (H.faceMap ^ (H.face x).ncard) x = x :=
  H.faceMap_permutes.pow_ncard_orbitMap_apply_self x

theorem isInjContour_nodeContour_of_injOrbit (H : Hypermap α) (x : α) {k : ℕ}
    (h : injOrbit H.nodeMap.symm x k) : H.isInjContour (H.nodeContour x) k := by
  rw [H.isInjContour_iff]; rw [injOrbit_iff] at h
  exact ⟨H.isContour_nodeContour x k, fun i j hi hj => (h i j hi hj).symm⟩

theorem isInjContour_nodeContour (H : Hypermap α) (x : α) {k : ℕ}
    (hk : k < (H.node x).ncard) : H.isInjContour (H.nodeContour x) k :=
  H.isInjContour_nodeContour_of_injOrbit x
    (H.nodeMap_permutes.symm.injOrbit_of_lt_ncard (PermutesOn.orbitMap_symm H.nodeMap_permutes x ▸
      hk))

theorem pow_card_node_apply_self (H : Hypermap α) (x : α) :
    (H.nodeMap ^ (H.node x).ncard) x = x :=
  H.nodeMap_permutes.pow_ncard_orbitMap_apply_self x

theorem nodeContour_connection (H : Hypermap α) {x y : α} (hy : y ∈ H.node x) :
    ∃ k : ℕ, k < (H.node x).ncard ∧ H.nodeContour x 0 = x ∧ H.nodeContour x k = y ∧
      H.isInjContour (H.nodeContour x) k := by
  have horb : orbitMap H.nodeMap.symm x = H.node x := PermutesOn.orbitMap_symm H.nodeMap_permutes x
  obtain ⟨k, hk, hkeq⟩ := H.nodeMap_permutes.symm.exists_lt_ncard_pow_apply (horb.symm ▸ hy)
  have hk' : k < (H.node x).ncard := horb ▸ hk
  exact ⟨k, hk', H.nodeContour_zero x, hkeq.symm, H.isInjContour_nodeContour x hk'⟩

theorem not_exists_face_step_contour_meeting_node (H : Hypermap α) (L : Loop α)
    (hloop : Loop.IsLoopOf H L)
    (hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m) :
    ¬ ∃ (p : ℕ → α) (k : ℕ), 1 ≤ k ∧ H.isContour p k ∧ p 0 ∈ L.darts ∧
      (∀ i : ℕ, 0 < i → i ≤ k → p i ∉ L.darts) ∧
      p 1 = H.faceMap (p 0) ∧ H.node (p 0) ≠ H.node (p k) ∧
      ∃ y : α, y ∈ H.node (p k) ∧ y ∈ L.darts := by
  classical
  rintro ⟨p, k, hk1, hcont, hp0, hmid, h1f, hne, y, hy1, hy2⟩
  have hex : ∃ s : ℕ, s ≤ k ∧ p s ∈ H.node (p k) := ⟨k, le_rfl, mem_orbitMap_self _ _⟩
  set s := Nat.find hex
  obtain ⟨hsk, hps⟩ := Nat.find_spec hex
  have hmin : ∀ m < s, ¬ (m ≤ k ∧ p m ∈ H.node (p k)) := fun _ hm => Nat.find_min hex hm
  have hnodes : H.node (p k) = H.node (p s) := H.node_eq_of_mem hps
  have h0s : p 0 ≠ p s := fun hc => hne (hc ▸ hnodes.symm)
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => h0s (by rw [h])
  have hpsL : p s ∉ L.darts := hmid s hs0 hsk
  have hex2 : ∃ u : ℕ, u < (H.node (p s)).ncard ∧ H.nodeContour (p s) u ∈ L.darts := by
    obtain ⟨u, hu1, -, hu3, -⟩ := H.nodeContour_connection (hnodes ▸ hy1)
    exact ⟨u, hu1, hu3.symm ▸ hy2⟩
  set t := Nat.find hex2
  obtain ⟨ht1, ht2⟩ := Nat.find_spec hex2
  have hmin2 : ∀ m < t, ¬ (m < (H.node (p s)).ncard ∧ H.nodeContour (p s) m ∈ L.darts) :=
    fun _ hm => Nat.find_min hex2 hm
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => hpsL (by
    have ht2' : H.nodeContour (p s) t ∈ L.darts := ht2
    rwa [h, H.nodeContour_zero] at ht2')
  obtain ⟨w, d, hds, hw0, hwd, hwinj, hseg⟩ := H.exists_injContour_of_isContour (H.isContour_mono
    hcont hsk)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => h0s (hw0 ▸ (h ▸ hwd))
  have hw0L : w 0 ∈ L.darts := hw0.symm ▸ hp0
  have hF27 : ∀ i, 0 < i → i ≤ d → w i ∉ L.darts := fun i hi0 hid hmem => by
    rcases eq_or_lt_of_le hid with rfl | h
    · exact hpsL (hwd ▸ hmem)
    · obtain ⟨j, hij, hjs, hwi, -⟩ := hseg i h
      exact hmid j (by omega) (by omega) (hwi ▸ hmem)
  have hF28 : w 1 = H.faceMap (w 0) := by
    have hstep1 := (H.isContour_iff w d).mp ((H.isInjContour_iff w d).mp hwinj).1 0 hd0
    rcases hloop (w 0) hw0L with hA | hB
    · have hp1 : p 1 = L.map (w 0) := by rw [h1f, ← hw0, hA]
      exact absurd (hp1 ▸ L.map_mem hw0L) (hmid 1 (by omega) hk1)
    · exact hstep1.resolve_right fun h1 => hF27 1 (by omega) (by omega) ((h1.trans hB.symm) ▸
      L.map_mem hw0L)
  have hF29 : H.isInjContour (H.nodeContour (w d)) t := H.isInjContour_nodeContour _ (hwd.symm ▸
    ht1)
  have hF30 : H.nodeContour (w d) 0 = w d := H.nodeContour_zero _
  have hdisj : ∀ j, 0 < j → j ≤ t → ∀ i ≤ d, H.nodeContour (w d) j ≠ w i := fun j hj0 hjt i hid heq
    => by
    rcases eq_or_lt_of_le hid with rfl | h
    · exact ((H.isInjContour_iff _ _).mp hF29).2 j 0 hjt hj0 (heq.trans hF30.symm).symm
    · obtain ⟨u, hiu, hus, hwi, -⟩ := hseg i h
      have hmem : p u ∈ H.node (p k) := by
        rw [← hwi, ← heq, hnodes, ← hwd]
        have h1 : H.nodeContour (w d) j ∈ orbitMap H.nodeMap.symm (w d) := pow_apply_mem_orbitMap _
          _ _
        rwa [PermutesOn.orbitMap_symm H.nodeMap_permutes] at h1
      exact hmin u (by omega) ⟨by omega, hmem⟩
  obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ := H.concatenate_two_contours hwinj hF29 hF30.symm hdisj
  have hM6 : ∀ i, 0 < i → i < d + t → g i ∉ L.darts := fun i hi0 hidt hmem => by
    rcases le_or_gt i d with hid | hid
    · exact hF27 i hi0 hid (hg1 i hid ▸ hmem)
    · obtain ⟨l, rfl⟩ : ∃ l, i = d + (l + 1) := ⟨i - d - 1, by omega⟩
      exact hmin2 (l + 1) (by omega) ⟨by omega, hwd ▸ (hg2 (l + 1) (by omega) ▸ hmem)⟩
  have hgdt : g (d + t) = H.nodeMap.symm (g (d + t - 1)) := by
    rw [hgm, show d + t - 1 = d + (t - 1) by omega, hg2 (t - 1) (by omega)]
    change (H.nodeMap.symm ^ t) (w d) = H.nodeMap.symm ((H.nodeMap.symm ^ (t - 1)) (w d))
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ', Equiv.Perm.mul_apply]
  exact (H.first_last_step_exclusive L g (d + t) hloop hginj (by omega)
    (hg0.symm ▸ hw0L) (hgm.symm ▸ (hwd.symm ▸ ht2)) hM6 hmoeb).2
    (by rw [hg1 1 (by omega), hF28, hg0]) hgdt

/-! ## Atoms: Partitioning Loops (`hypermap.hl`:7758–8118) -/

variable {H : Hypermap α} {x y z : α} {β : Type*} [DecidableEq β] {γ : Type*} [DecidableEq γ]

/-- A loop segment agrees at every intermediate step with the inverse node permutation. -/
def IsNodeGoing (H : Hypermap α) (L : Loop α) (x y : α) : Prop :=
  ∃ k : ℕ, y = (L.map ^ k) x ∧ ∀ i ≤ k, (L.map ^ i) x = (H.nodeMap.symm ^ i) x

theorem IsNodeGoing.trans {L : Loop α} (h1 : H.IsNodeGoing L x y)
    (h2 : H.IsNodeGoing L y z) : H.IsNodeGoing L x z := by
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  refine ⟨k + m, by rw [pow_add, Equiv.Perm.mul_apply, ← hm1, hk1], fun i hi => ?_⟩
  rcases le_or_gt i m with him | him
  · exact hm2 i him
  · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
    rw [Nat.add_comm m j, pow_add, Equiv.Perm.mul_apply, ← hm1, hk2 j (by omega),
      hm1, hm2 m le_rfl, ← Equiv.Perm.mul_apply, ← pow_add]

/-! ## Normal Loop Families and Quotient Preliminaries (`hypermap.hl`:8120–8383) -/

end Hypermap

end Kepler.Text
end

section
/-!
# Quotient Hypermaps and Hypermap Isomorphism

Quotient hypermap construction by normal loop families and hypermap isomorphisms
ported from Flyspeck `hypermap/hypermap.hl`.
-/

namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α]
variable {H : Hypermap α} {x y z : α} {β : Type*} [DecidableEq β] {γ : Type*} [DecidableEq γ]

/-! ## Atom Head and Tail (`hypermap.hl`:8385–8543) -/

/-! ## Margin Lemmas (`hypermap.hl`:8544–8759) -/

/-! ## Consistency Starting from Atom Tails (`hypermap.hl`:8761–8981) -/

/-! ## Quotient Maps `fQuotient` and `nQuotient` (`hypermap.hl`:9031–9326) -/

/-! ## Quotient Hypermap Construction (`hypermap.hl`:9330–9456) -/

/-! ## Evaluating Quotient Maps via `atomChoice` (`hypermap.hl`:9459–9514) -/

/-! ## Faces of the Quotient Hypermap (`hypermap.hl`:9685–9825) -/

/-! ## Nodes of the Quotient Hypermap (`hypermap.hl`:9827–10000) -/

/-- `hypermap.hl`:9839/9842 `lemma_in_node`/`lemma_in_node2`. -/
theorem mem_node_iff (H : Hypermap α) (x y : α) :
    y ∈ H.node x ↔ ∃ n : ℕ, y = (H.nodeMap ^ n) x :=
  ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

/-- `hypermap.hl`:10005 `lemma_in_face`. -/
theorem pow_faceMap_mem_face (H : Hypermap α) (x : α) (n : ℕ) :
    (H.faceMap ^ n) x ∈ H.face x := pow_apply_mem_orbitMap _ _ _

/-! ## Hypermap Isomorphism (`hypermap.hl`:9612–9684) -/

/-- `hypermap.hl`:9614 `iso`. -/
def Iso (H : Hypermap α) (G : Hypermap β) : Prop :=
  ∃ f : α → β, Set.BijOn f ↑H.darts ↑G.darts ∧
    ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) ∧
      G.nodeMap (f x) = f (H.nodeMap x) ∧ G.faceMap (f x) = f (H.faceMap x)

/-- `hypermap.hl`:9612 `I_BIJ`. -/
theorem Iso.refl (H : Hypermap α) : H.Iso H :=
  ⟨id, ⟨Set.mapsTo_id _, Set.injOn_id _, Set.surjOn_id _⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- `hypermap.hl`:9617 `iso_sym`. -/
theorem Iso.symm {H : Hypermap α} {G : Hypermap β} [Nonempty α] (h : H.Iso G) : G.Iso H := by
  classical
  obtain ⟨f, hbij, hmaps⟩ := h
  refine ⟨bijOnInvFun hbij, bijOnInvFun_bijOn hbij, fun y hy => ?_⟩
  have hgy := (bijOnInvFun_spec hbij hy).1
  have hfg := (bijOnInvFun_spec hbij hy).2
  obtain ⟨he, hn, hf⟩ := hmaps _ hgy
  rw [hfg] at he hn hf
  exact ⟨by rw [he, bijOnInvFun_apply hbij (H.edgeMap_permutes.apply_mem hgy)],
    by rw [hn, bijOnInvFun_apply hbij (H.nodeMap_permutes.apply_mem hgy)],
    by rw [hf, bijOnInvFun_apply hbij (H.faceMap_permutes.apply_mem hgy)]⟩

/-- `hypermap.hl`:9660 `iso_trans`. -/
theorem Iso.trans {H : Hypermap α} {G : Hypermap β} {W : Hypermap γ}
    (h1 : H.Iso G) (h2 : G.Iso W) : H.Iso W := by
  obtain ⟨f, hf, hmaps1⟩ := h1; obtain ⟨g, hg, hmaps2⟩ := h2
  refine ⟨g ∘ f, hg.comp hf, fun x hx => ?_⟩
  obtain ⟨he1, hn1, hf1⟩ := hmaps1 x hx
  obtain ⟨he2, hn2, hf2⟩ := hmaps2 (f x) (hf.mapsTo hx)
  exact ⟨by simp [he2, he1], by simp [hn2, hn1], by simp [hf2, hf1]⟩

omit [DecidableEq α] in
/-- `hypermap.hl`:10233–10252 helper. -/
theorem symm_pow_mem_orbitMap' {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) {x y : α} (hy : y ∈ orbitMap p x) (n : ℕ) :
    (p.symm ^ n) y ∈ orbitMap p x := by
  classical
  have h3 : (p.symm ^ n) y ∈ orbitMap p.symm y := pow_apply_mem_orbitMap _ _ _
  rwa [hp.orbitMap_symm y, orbitMap_eq_of_mem hp hy] at h3

/-- `hypermap.hl`:10233 `lemma_inverse_in_face`. -/
theorem faceMap_symm_mem_face (H : Hypermap α) {x y : α} (hy : y ∈ H.face x) :
    H.faceMap.symm y ∈ H.face x := by
  have h := symm_pow_mem_orbitMap' H.faceMap_permutes hy 1; rwa [pow_one] at h

end Hypermap

end Kepler.Text
end
