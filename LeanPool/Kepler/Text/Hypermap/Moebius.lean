/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Hypermap.Planarity

/-!
# Convolution, Möbius Contours, and Combinatorial Jordan Curve Theorem

Möbius contour elimination and the combinatorial Jordan curve theorem for planar
hypermaps ported from Flyspeck `hypermap/hypermap.hl`.
-/

@[expose] public section

section
namespace Kepler.Text

/-! ## Convolution (`hypermap.hl`:4793–4935) -/

/-- `hypermap.hl`:4793 `convolution_rep`. -/
theorem mul_self_eq_one_iff_eq_inv {α : Type*} (p : Equiv.Perm α) :
    p * p = 1 ↔ p = p⁻¹ :=
  ⟨eq_inv_of_mul_eq_one_left, fun h => by nth_rewrite 1 [h]; exact inv_mul_cancel p⟩

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- `hypermap.hl`:4843 `edge_map_convolution`. -/
theorem plain_iff_edgeMap_eq (H : Hypermap α) :
    H.Plain ↔ H.edgeMap = H.nodeMap * H.faceMap := by
  rw [Plain, mul_self_eq_one_iff_eq_inv, H.inverse_hypermap_maps.1]

/-- `hypermap.hl`:4915 `lemma_node_exception`. -/
theorem node_eq_singleton_of_not_mem (H : Hypermap α) (hx : x ∉ H.darts) :
    H.node x = {x} := (orbitMap_singleton_iff H.nodeMap x).mpr (H.nodeMap_permutes x hx)

/-- `hypermap.hl`:4921 `lemma_face_exception`. -/
theorem face_eq_singleton_of_not_mem (H : Hypermap α) (hx : x ∉ H.darts) :
    H.face x = {x} := (orbitMap_singleton_iff H.faceMap x).mpr (H.faceMap_permutes x hx)

/-- `hypermap.hl`:4927 `lemma_simple_hypermap`. -/
theorem Simple.apply (H : Hypermap α) (hs : H.Simple) (x : α) :
    H.node x ∩ H.face x = {x} := by
  by_cases hx : x ∈ H.darts
  · exact hs x hx
  · rw [H.node_eq_singleton_of_not_mem hx, H.face_eq_singleton_of_not_mem hx, Set.inter_self]

/-! ## Möbius Contours (`hypermap.hl`:4939–5058) -/

/-- `hypermap.hl`:4941 `is_Moebius_contour`. -/
def IsMoebiusContour (H : Hypermap α) (p : ℕ → α) (k : ℕ) : Prop :=
  H.isInjContour p k ∧
    ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ j < k ∧ p j = H.nodeMap (p 0) ∧ p k = H.nodeMap (p i)

/-- `hypermap.hl`:4943 `lemma_contour_in_dart`. -/
theorem contour_mem_darts (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp0 : p 0 ∈ H.darts) (hp : H.isContour p n) : p n ∈ H.darts := by
  induction n with
  | zero => exact hp0
  | succ k ih =>
    rw [H.isContour_succ] at hp
    rcases hp.2 with h | h <;> rw [h]
    · exact H.faceMap_apply_mem (ih hp.1)
    · exact H.nodeMap_symm_apply_mem (ih hp.1)

/-- `hypermap.hl`:4964 `lemma_darts_in_contour`. -/
theorem contour_support_subset_darts (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp0 : p 0 ∈ H.darts) (hp : H.isContour p n) :
    (fun i => p i) '' ↑(Finset.range (n + 1)) ⊆ ↑H.darts := by
  rintro y ⟨i, hi, rfl⟩
  exact H.contour_mem_darts hp0 (H.isContour_mono hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- `hypermap.hl`:4975 `lemma_first_dart_on_inj_contour`. -/
theorem first_dart_mem_of_injContour (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hn : 0 < n) (hp : H.isInjContour p n) : p 0 ∈ H.darts := by
  by_contra h0
  have ⟨hc, hinj⟩ := (H.isInjContour_iff p n).mp hp
  have key : ∀ m ≤ n, p m = p 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkn
      have hk := ih (by omega)
      rcases (H.isContour_iff p n).mp hc k (by omega) with h | h
      · rw [h, hk, H.faceMap_permutes _ h0]
      · rw [h, hk, H.nodeMap_permutes.symm _ h0]
  exact hinj n 0 le_rfl hn (key n le_rfl).symm

/-- Pairwise injectivity of `isInjContour`. -/
theorem isInjContour_pairwise (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isInjContour p n) : ∀ i j : ℕ, i ≤ n → j ≤ n → p i = p j → i = j := by
  have hinj := ((H.isInjContour_iff p n).mp hp).2
  intro i j hi hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hinj j i hj hlt)
  · rfl
  · exact absurd heq.symm (hinj i j hi hgt)

/-- `hypermap.hl`:5006 `lemma_darts_on_Moebius_contour`. -/
theorem darts_on_Moebius_contour (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) :
    2 ≤ k ∧ p 0 ∈ H.darts ∧ k + 1 ≤ H.darts.card := by
  obtain ⟨hinj, i, j, hi0, hij, hjk, -, -⟩ := hp
  have hp0 := H.first_dart_mem_of_injContour (by omega) hinj
  have hinjOn : Set.InjOn p ↑(Finset.range (k + 1)) := fun a ha b hb hab =>
    H.isInjContour_pairwise hinj a b (by simpa [Nat.lt_succ_iff] using ha)
      (by simpa [Nat.lt_succ_iff] using hb) hab
  have hle := Set.ncard_le_ncard
    (H.contour_support_subset_darts hp0 (H.isContour_of_isInjContour hinj)) H.darts.finite_toSet
  rw [hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range, Set.ncard_coe_finset] at hle
  exact ⟨by omega, hp0, hle⟩

/-- `hypermap.hl`:5029 `lemma_Moebius_contour_points_subset_darts`. -/
theorem Moebius_contour_points_subset_darts (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) :
    (fun i => p i) '' ↑(Finset.range (k + 1)) ⊆ ↑H.darts ∧
      ((fun i => p i) '' ↑(Finset.range (k + 1))).ncard = k + 1 := by
  obtain ⟨-, hp0, -⟩ := H.darts_on_Moebius_contour hp
  have hinjOn : Set.InjOn p ↑(Finset.range (k + 1)) := fun a ha b hb hab =>
    H.isInjContour_pairwise hp.1 a b (by simpa [Nat.lt_succ_iff] using ha)
      (by simpa [Nat.lt_succ_iff] using hb) hab
  exact ⟨H.contour_support_subset_darts hp0 (H.isContour_of_isInjContour hp.1),
    by rw [hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]⟩

/-- `hypermap.hl`:5045 `lemma_darts_is_Moebius_contour`. -/
theorem darts_eq_of_Moebius_contour (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) (hcard : k + 1 = H.darts.card) :
    ↑H.darts = (fun i => p i) '' ↑(Finset.range (k + 1)) := by
  obtain ⟨hsub, hncard⟩ := H.Moebius_contour_points_subset_darts hp
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, hcard, Set.ncard_coe_finset])
    H.darts.finite_toSet).symm

/-- `hypermap.hl`:5053 `lemma_point_in_support_of_sequence`. -/
theorem mem_support_iff {α : Type*} {p : ℕ → α} {k : ℕ} {x : α} :
    x ∈ (fun i => p i) '' ↑(Finset.range (k + 1)) ↔ ∃ j ≤ k, x = p j := by
  simp [eq_comm]

/-- `hypermap.hl`:5055 `lemma_point_not_in_support_of_sequence`. -/
theorem not_mem_support_iff {α : Type*} {p : ℕ → α} {k : ℕ} {x : α} :
    x ∉ (fun i => p i) '' ↑(Finset.range (k + 1)) ↔ ∀ j ≤ k, x ≠ p j := by
  simp [eq_comm]

/-- `hypermap.hl`:5174 `shift_path`. -/
def shiftPath {α : Type*} (p : ℕ → α) (l : ℕ) : ℕ → α := fun i => p (l + i)

/-- `hypermap.hl`:5178 `lemma_shift_contour`. -/
theorem isContour_shiftPath (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isContour p n) (l : ℕ) (hl : l ≤ n) : H.isContour (shiftPath p l) (n - l) := by
  rw [H.isContour_iff] at hp ⊢
  intro i hi
  simpa [shiftPath, Nat.add_assoc] using hp (l + i) (by omega)

/-- `hypermap.hl`:5191 `lemma_shift_inj_contour`. -/
theorem isInjContour_shiftPath (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isInjContour p n) (l : ℕ) (hl : l ≤ n) :
    H.isInjContour (shiftPath p l) (n - l) := by
  rw [H.isInjContour_iff] at hp ⊢
  exact ⟨H.isContour_shiftPath hp.1 l hl, fun i j hi hj => hp.2 (l + i) (l + j) (by omega) (by
    omega)⟩

/-- `hypermap.hl`:690 `join` (disjoint concatenation of two paths). -/
def joinPaths {α : Type*} (p q : ℕ → α) (n : ℕ) : ℕ → α :=
  fun i => if i ≤ n then p i else q (i - n - 1)

/-- `hypermap.hl`:693 `first_join_evaluation`. -/
theorem joinPaths_apply_le {α : Type*} {p q : ℕ → α} {n i : ℕ} (h : i ≤ n) :
    joinPaths p q n i = p i := ite_eq_left_iff.mpr fun h' => absurd h h'

/-- `hypermap.hl`:697 `second_join_evaluation`. -/
theorem joinPaths_apply_add {α : Type*} {p q : ℕ → α} {n : ℕ} (i : ℕ) :
    joinPaths p q n (n + (i + 1)) = q i := by
  simp [joinPaths, show ¬n + (i + 1) ≤ n by omega]

/-- `hypermap.hl`:5204 `lemma_join_contours`. -/
theorem isContour_joinPaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isContour p n) (hq : H.isContour q m) (h : H.oneStepContour (p n) (q 0)) :
    H.isContour (joinPaths p q n) (n + m + 1) := by
  rw [H.isContour_iff] at hp hq ⊢
  intro i hi
  by_cases hin : i < n
  · rw [joinPaths_apply_le hin.le, joinPaths_apply_le (by omega)]; exact hp i hin
  · by_cases hie : i = n
    · rw [hie, joinPaths_apply_le le_rfl, show n + 1 = n + (0 + 1) from rfl, joinPaths_apply_add]
      exact h
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + (j + 1) := ⟨i - (n + 1), by omega⟩
      rw [joinPaths_apply_add, show n + (j + 1) + 1 = n + ((j + 1) + 1) by omega,
        joinPaths_apply_add]
      exact hq j (by omega)

/-- `hypermap.hl`:5237 `lemma_join_inj_contours`. -/
theorem isInjContour_joinPaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m)
    (h : H.oneStepContour (p n) (q 0))
    (hdisj : ∀ i ≤ n, ∀ j ≤ m, p i ≠ q j) :
    H.isInjContour (joinPaths p q n) (n + m + 1) := by
  rw [H.isInjContour_iff] at hp hq ⊢
  refine ⟨H.isContour_joinPaths hp.1 hq.1 h, fun i j hi hj => ?_⟩
  by_cases hi1 : i ≤ n
  · rw [joinPaths_apply_le hi1, joinPaths_apply_le (by omega)]; exact hp.2 i j hi1 hj
  · obtain ⟨i', rfl⟩ : ∃ i', i = n + (i' + 1) := ⟨i - (n + 1), by omega⟩
    rw [joinPaths_apply_add]
    by_cases hj1 : j ≤ n
    · rw [joinPaths_apply_le hj1]; exact hdisj j hj1 i' (by omega)
    · obtain ⟨j', rfl⟩ : ∃ j', j = n + (j' + 1) := ⟨j - (n + 1), by omega⟩
      rw [joinPaths_apply_add]; exact hq.2 i' j' (by omega) (by omega)

/-- `is_glueing` (`hypermap.hl`:653). -/
def IsGlueing {α : Type*} (p q : ℕ → α) (n m : ℕ) : Prop :=
  p n = q 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → q j ∉ (fun i => p i) '' ↑(Finset.range (n + 1))

/-- `hypermap.hl`:5249 `lemma_glue_inj_contours`. -/
theorem isInjContour_gluePaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m) (hg : IsGlueing p q n m) :
    H.isInjContour (gluePaths p q n) (n + m) := by
  obtain ⟨hg0, hgdisj⟩ := hg
  rw [H.isInjContour_iff] at hp hq ⊢
  refine ⟨H.isContour_gluePaths hp.1 hq.1 hg0, fun i j hi hj => ?_⟩
  by_cases hi1 : i ≤ n
  · rw [gluePaths_apply_le hi1, gluePaths_apply_le (by omega)]; exact hp.2 i j hi1 hj
  · obtain ⟨i', rfl⟩ : ∃ i', i = n + i' := ⟨i - n, by omega⟩
    rw [gluePaths_apply_add hg0]
    by_cases hj1 : j ≤ n
    · rw [gluePaths_apply_le hj1]
      exact fun hcon => hgdisj i' (by omega) (by omega) (mem_support_iff.mpr ⟨j, hj1, hcon.symm⟩)
    · obtain ⟨j', rfl⟩ : ∃ j', j = n + j' := ⟨j - n, by omega⟩
      rw [gluePaths_apply_add hg0]; exact hq.2 i' j' (by omega) (by omega)

/-- `hypermap.hl`:5257 `concatenate_two_contours`. -/
theorem concatenate_two_contours (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m) (h : p n = q 0)
    (hdisj : ∀ j : ℕ, 0 < j → j ≤ m → ∀ i ≤ n, q j ≠ p i) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m) = q m ∧ H.isInjContour g (n + m) ∧
      (∀ i ≤ n, g i = p i) ∧ (∀ i ≤ m, g (n + i) = q i) :=
  ⟨gluePaths p q n, gluePaths_apply_le (Nat.zero_le n), gluePaths_apply_add h m,
    H.isInjContour_gluePaths hp hq
      ⟨h, fun j hj1 hjm => not_mem_support_iff.mpr fun i hi => hdisj j (by omega) hjm i hi⟩,
    fun _ hi => gluePaths_apply_le hi, fun i _ => gluePaths_apply_add h i⟩

/-- `hypermap.hl`:5266 `concatenate_two_disjoint_contours`. -/
theorem concatenate_two_disjoint_contours (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m)
    (h : H.oneStepContour (p n) (q 0))
    (hdisj : ∀ i ≤ n, ∀ j ≤ m, q j ≠ p i) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m + 1) = q m ∧ H.isInjContour g (n + m + 1) ∧
      (∀ i ≤ n, g i = p i) ∧ (∀ i ≤ m, g (n + i + 1) = q i) :=
  ⟨joinPaths p q n, joinPaths_apply_le (Nat.zero_le n),
    by rw [show n + m + 1 = n + (m + 1) by omega, joinPaths_apply_add],
    H.isInjContour_joinPaths hp hq h fun i hi j hj => (hdisj i hi j hj).symm,
    fun _ hi => joinPaths_apply_le hi, fun i _ => joinPaths_apply_add i⟩

/-- `hypermap.hl`:5360 `lemma_only_one_orbit`. -/
theorem PermutesOn.setOfOrbits_eq_singleton {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    {x : α} (hp : PermutesOn p s) (h : orbitMap p x = ↑s) :
    setOfOrbits s p = {orbitMap p x} := by
  have hx : x ∈ s := Finset.mem_coe.mp (h ▸ mem_orbitMap_self p x)
  ext u; simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hne : (orbitMap p y ∩ orbitMap p x).Nonempty :=
      ⟨y, mem_orbitMap_self p y, h.symm ▸ orbitMap_subset_of_permutesOn hp hy (mem_orbitMap_self p
        y)⟩
    exact (orbitMap_disjoint_or_eq hp y x).elim
      (fun hdis => absurd hne (hdis.symm ▸ Set.not_nonempty_empty)) id
  · rintro rfl; exact ⟨x, hx, rfl⟩

/-- `hypermap.hl`:5383 `lemma_only_one_component`. -/
theorem setOfComponents_eq_singleton (H : Hypermap α) {x : α}
    (h : H.combComponent x = ↑H.darts) : H.setOfComponents = {H.combComponent x} := by
  have hx : x ∈ H.darts := Finset.mem_coe.mp (h ▸ H.mem_combComponent_self x)
  ext u; simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hne : (H.combComponent y ∩ H.combComponent x).Nonempty :=
      ⟨y, H.mem_combComponent_self y, h.symm ▸ Finset.mem_coe.mpr hy⟩
    exact (H.partition_components y x).elim id
      (fun hdis => absurd hne (hdis.symm ▸ Set.not_nonempty_empty))
  · rintro rfl; exact ⟨x, hx, rfl⟩

/-- `hypermap.hl`:5061 `lemma_eliminate_dart_ouside_Moebius_contour`. -/
theorem isMoebiusContour_edgeWalkup_of_not_mem_support (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) {x : α}
    (hx : x ∉ (fun i => p i) '' ↑(Finset.range (k + 1))) :
    (H.edgeWalkup x).IsMoebiusContour p k := by
  have hni : ∀ i ≤ k, p i ≠ x := fun i hi hcon => (not_mem_support_iff.mp hx i hi) hcon.symm
  obtain ⟨hinj, i, j, hi0, hij, hjk, h1, h2⟩ := hp
  have keyN : ∀ a ≤ k, ∀ b ≤ k, H.nodeMap (p a) = p b →
      (H.edgeWalkup x).nodeMap (p a) = p b := fun a ha b hb hab =>
    ((H.nodeMap_walkup x (p a)).2.2 ⟨hni a ha, fun hcon =>
      hni b hb (by rw [← hab, hcon, Equiv.apply_symm_apply])⟩).trans hab
  have keyF : ∀ a ≤ k, ∀ b ≤ k, H.faceMap (p a) = p b →
      (H.edgeWalkup x).faceMap (p a) = p b := fun a ha b hb hab =>
    ((H.faceMap_walkup x (p a)).2.2 ⟨hni a ha, fun hcon =>
      hni b hb (by rw [← hab, hcon, Equiv.apply_symm_apply])⟩).trans hab
  have hcont : (H.edgeWalkup x).isInjContour p k := by
    rw [H.isInjContour_iff p k] at hinj
    rw [(H.edgeWalkup x).isInjContour_iff p k]
    refine ⟨((H.edgeWalkup x).isContour_iff p k).mpr fun a ha => ?_, hinj.2⟩
    rcases (H.isContour_iff p k).mp hinj.1 a ha with hst | hst
    · exact Or.inl (keyF a (by omega) (a + 1) (by omega) hst.symm).symm
    · have hna : H.nodeMap (p (a + 1)) = p a := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      exact Or.inr ((Equiv.symm_apply_eq (H.edgeWalkup x).nodeMap).mpr
        (keyN (a + 1) (by omega) a (by omega) hna).symm).symm
  exact ⟨hcont, i, j, hi0, hij, hjk,
    (keyN 0 (by omega) j (by omega) h1.symm).symm, (keyN i (by omega) k (by omega) h2.symm).symm⟩

/-- `hypermap.hl`:5279 `lemmaQZTPGJV`. -/
theorem exists_injContour_of_isContour (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isContour p n) :
    ∃ q : ℕ → α, ∃ m : ℕ, m ≤ n ∧ q 0 = p 0 ∧ q m = p n ∧ H.isInjContour q m ∧
      (∀ i < m, ∃ j : ℕ, i ≤ j ∧ j < n ∧ q i = p j ∧ q (i + 1) = p (j + 1)) := by
  induction n with
  | zero => exact ⟨p, 0, le_rfl, rfl, rfl, trivial, fun _ hi => by omega⟩
  | succ n ihn =>
    rw [H.isContour_succ] at hp
    obtain ⟨q, m, hmn, hq0, hqm, hq, hseg⟩ := ihn hp.1
    by_cases hk : ∃ k ≤ m, q k = p (n + 1)
    · obtain ⟨k, hkm, hkeq⟩ := hk
      refine ⟨q, k, by omega, hq0, hkeq, H.isInjContour_mono hq hkm, fun i hi => ?_⟩
      obtain ⟨j, hij, hjn, h1, h2⟩ := hseg i (by omega)
      exact ⟨j, hij, by omega, h1, h2⟩
    · obtain ⟨g, hg0, hgm, hgpath, hg1, hg2⟩ := H.concatenate_two_disjoint_contours hq
        (by trivial : H.isInjContour (fun _ => p (n + 1)) 0) (by simpa [hqm] using hp.2)
        (fun i hi _ _ hcon => hk ⟨i, hi, hcon.symm⟩)
      refine ⟨g, m + 1, by omega, hg0.trans hq0, hgm, hgpath, fun i hi => ?_⟩
      by_cases him : i < m
      · obtain ⟨j, hij, hjn, h1, h2⟩ := hseg i him
        exact ⟨j, hij, by omega, (hg1 i (by omega)).trans h1, (hg1 (i + 1) (by omega)).trans h2⟩
      · rw [show i = m by omega]
        exact ⟨n, by omega, by omega, (hg1 m le_rfl).trans hqm, hg2 0 le_rfl⟩

/-- `hypermap.hl`:5641 `face_map_face_walkup`. -/
theorem faceMap_faceWalkup (H : Hypermap α) (x y : α) :
    (H.faceWalkup x).faceMap x = x ∧
    (H.edgeMap x ≠ x ∧ H.faceMap x ≠ x →
      (H.faceWalkup x).faceMap (H.edgeMap x) = H.faceMap x) ∧
    (H.nodeMap⁻¹ x ≠ x ∧ H.faceMap⁻¹ x ≠ x →
      (H.faceWalkup x).faceMap (H.faceMap⁻¹ x) = H.nodeMap⁻¹ x) ∧
    (y ≠ x ∧ y ≠ H.faceMap⁻¹ x ∧ y ≠ H.edgeMap x →
      (H.faceWalkup x).faceMap y = H.faceMap y) :=
  (H.shift.shift).edgeMap_walkup x y

/-- `hypermap.hl`:5652 `node_map_face_walkup`. -/
theorem nodeMap_faceWalkup (H : Hypermap α) (x y : α) :
    (H.faceWalkup x).nodeMap x = x ∧
    (H.faceWalkup x).nodeMap (H.nodeMap.symm x) = H.nodeMap x ∧
    (y ≠ x ∧ y ≠ H.nodeMap.symm x → (H.faceWalkup x).nodeMap y = H.nodeMap y) :=
  (H.shift.shift).faceMap_walkup x y

/-- `hypermap.hl`:5675 `node_map_node_walkup`. -/
theorem nodeMap_nodeWalkup (H : Hypermap α) (x y : α) :
    (H.nodeWalkup x).nodeMap x = x ∧
    (H.faceMap x ≠ x ∧ H.nodeMap x ≠ x →
      (H.nodeWalkup x).nodeMap (H.faceMap x) = H.nodeMap x) ∧
    (H.edgeMap⁻¹ x ≠ x ∧ H.nodeMap⁻¹ x ≠ x →
      (H.nodeWalkup x).nodeMap (H.nodeMap⁻¹ x) = H.edgeMap⁻¹ x) ∧
    (y ≠ x ∧ y ≠ H.nodeMap⁻¹ x ∧ y ≠ H.faceMap x →
      (H.nodeWalkup x).nodeMap y = H.nodeMap y) :=
  (H.shift).edgeMap_walkup x y

/-- `hypermap.hl`:5683 `face_map_node_walkup`. -/
theorem faceMap_nodeWalkup (H : Hypermap α) (x y : α) :
    (H.nodeWalkup x).faceMap x = x ∧
    (H.nodeWalkup x).faceMap (H.faceMap.symm x) = H.faceMap x ∧
    (y ≠ x ∧ y ≠ H.faceMap.symm x → (H.nodeWalkup x).faceMap y = H.faceMap y) :=
  (H.shift).nodeMap_walkup x y

/-- Distinct indices give distinct points along an injective sequence. -/
theorem ne_of_pairwise {α : Type*} {p : ℕ → α} {k : ℕ}
    (hinj : ∀ i j : ℕ, i ≤ k → j ≤ k → p i = p j → i = j) {a b : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) (hab : a ≠ b) : p a ≠ p b :=
  fun hcon => hab (hinj a b ha hb hcon)

private theorem oneStep_faceWalkup (H : Hypermap α) {p : ℕ → α} {k m : ℕ} (a : ℕ)
    (hinj : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j)
    (hm : m < k) (hstep : H.nodeMap (p (m + 1)) = p m)
    (ha : a < k) (ham : a ≠ m) (ha1m : a + 1 ≠ m) (ha1m1 : a + 1 ≠ m + 1)
    (hst : H.oneStepContour (p a) (p (a + 1))) :
    (H.faceWalkup (p m)).oneStepContour (p a) (p (a + 1)) := by
  rcases hst with hst | hst
  · refine Or.inl (hst.trans ((H.faceMap_faceWalkup (p m) _).2.2.2
      ⟨ne_of_pairwise hinj (by omega) (by omega) ham, fun hcon => ?_, fun hcon => ?_⟩).symm)
    · exact ha1m (hinj (a + 1) m (by omega) (by omega) (by simp [hst, hcon]))
    · have h1 : H.nodeMap (p (a + 1)) = p m := by rw [hst, hcon]; exact H.nfe_apply (p m)
      exact ha1m1 (hinj (a + 1) (m + 1) (by omega) (by omega) (H.nodeMap.injective (h1.trans
        hstep.symm)))
  · have h4 : H.nodeMap (p (a + 1)) = p a := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
    have h5 : (H.faceWalkup (p m)).nodeMap (p (a + 1)) = p a :=
      ((H.nodeMap_faceWalkup (p m) _).2.2 ⟨ne_of_pairwise hinj (by omega) (by omega) ha1m,
        fun hcon => ha1m1 (hinj (a + 1) (m + 1) (by omega) (by omega)
          (H.nodeMap.injective (by rw [hcon, Equiv.apply_symm_apply, hstep])))⟩).trans h4
    exact Or.inr ((Equiv.symm_apply_eq (H.faceWalkup (p m)).nodeMap).mpr h5.symm).symm

private theorem oneStep_nodeWalkup (H : Hypermap α) {p : ℕ → α} {k m : ℕ} (a : ℕ)
    (hinj : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j)
    (hm : m < k) (hstep : p (m + 1) = H.faceMap (p m))
    (ha : a < k) (ham : a ≠ m) (ha1m : a + 1 ≠ m) (ha1m1 : a + 1 ≠ m + 1)
    (hst : H.oneStepContour (p a) (p (a + 1))) :
    (H.nodeWalkup (p m)).oneStepContour (p a) (p (a + 1)) := by
  rcases hst with hst | hst
  · refine Or.inl (hst.trans ((H.faceMap_nodeWalkup (p m) _).2.2
      ⟨ne_of_pairwise hinj (by omega) (by omega) ham, fun hcon => ?_⟩).symm)
    exact ha1m (hinj (a + 1) m (by omega) (by omega) (by rw [hst, hcon, Equiv.apply_symm_apply]))
  · have h4 : H.nodeMap (p (a + 1)) = p a := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
    have h5 : (H.nodeWalkup (p m)).nodeMap (p (a + 1)) = p a :=
      ((H.nodeMap_nodeWalkup (p m) _).2.2.2 ⟨ne_of_pairwise hinj (by omega) (by omega) ha1m,
        fun hcon => ham (hinj a m (by omega) (by omega) (by simp [← h4, hcon])),
        by rw [← hstep]; exact ne_of_pairwise hinj (by omega) (by omega) ha1m1⟩).trans h4
    exact Or.inr ((Equiv.symm_apply_eq (H.nodeWalkup (p m)).nodeMap).mpr h5.symm).symm

/-- `hypermap.hl`:5691 `lemma_face_walkup_second_segment_contour`. -/
theorem isInjContour_faceWalkup_shift (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm : m < k) (hstep : H.nodeMap (p (m + 1)) = p m) :
    (H.faceWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  rw [(H.faceWalkup (p m)).isInjContour_iff, (H.faceWalkup (p m)).isContour_iff]
  refine ⟨fun i hi => ?_, fun i j hi hj hcon =>
    absurd (hinj (m + 1 + j) (m + 1 + i) (by omega) (by omega) hcon) (by omega)⟩
  simpa [shiftPath, Nat.add_assoc] using oneStep_faceWalkup H (m + 1 + i) hinj hm hstep (by omega)
    (by omega) (by omega) (by omega) ((H.isContour_iff p k).mp (H.isContour_of_isInjContour hp) _
      (by omega))

/-- `hypermap.hl`:5774 `lemma_face_walkup_eliminate_dart_on_Moebius_contour`. -/
theorem isInjContour_faceWalkup_eliminate (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm0 : 0 < m) (hm : m < k)
    (hstep : H.nodeMap (p (m + 1)) = p m) :
    (H.faceWalkup (p m)).isInjContour p (m - 1) ∧
      (H.faceWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - m - 1) ∧
      (H.faceWalkup (p m)).oneStepContour (p (m - 1)) (p (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  have hcont := H.isContour_of_isInjContour hp
  refine ⟨?_, H.isInjContour_faceWalkup_shift hp hm hstep, ?_⟩
  · rw [(H.faceWalkup (p m)).isInjContour_iff, (H.faceWalkup (p m)).isContour_iff]
    exact ⟨fun i hi => oneStep_faceWalkup H i hinj hm hstep (by omega) (by omega) (by omega)
      (by omega) ((H.isContour_iff p k).mp hcont i (by omega)),
      fun i j hi hj hcon => absurd (hinj i j (by omega) (by omega) hcon.symm) (by omega)⟩
  · have hst := (H.isContour_iff p k).mp hcont (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hst
    have hns : H.nodeMap.symm (p m) = p (m + 1) := (Equiv.symm_apply_eq H.nodeMap).mpr hstep.symm
    rcases hst with hst | hst
    · have hL : p (m - 1) = H.faceMap.symm (p m) := by rw [hst, Equiv.symm_apply_apply]
      have h1 : (H.faceWalkup (p m)).faceMap (p (m - 1)) = H.nodeMap⁻¹ (p m) := by
        rw [hL]
        exact (H.faceMap_faceWalkup (p m) (p m)).2.2.1
          ⟨by
            change H.nodeMap.symm (p m) ≠ p m
            rw [hns]
            exact ne_of_pairwise hinj (by omega) (by omega) (by omega),
          by
            change H.faceMap.symm (p m) ≠ p m
            rw [← hL]
            exact ne_of_pairwise hinj (by omega) (by omega) (by omega)⟩
      exact Or.inl (h1.trans hns).symm
    · have hL : H.nodeMap (p m) = p (m - 1) := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      have h1 : (H.faceWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
        rw [← hns]; exact (H.nodeMap_faceWalkup (p m) (p m)).2.1
      exact Or.inr ((Equiv.symm_apply_eq (H.faceWalkup (p m)).nodeMap).mpr (h1.trans hL).symm).symm

/-- `hypermap.hl`:5888 `lemma_node_walkup_second_segment_contour`. -/
theorem isInjContour_nodeWalkup_shift (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm : m < k) (hstep : p (m + 1) = H.faceMap (p m)) :
    (H.nodeWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  rw [(H.nodeWalkup (p m)).isInjContour_iff, (H.nodeWalkup (p m)).isContour_iff]
  refine ⟨fun i hi => ?_, fun i j hi hj hcon =>
    absurd (hinj (m + 1 + j) (m + 1 + i) (by omega) (by omega) hcon) (by omega)⟩
  simpa [shiftPath, Nat.add_assoc] using oneStep_nodeWalkup H (m + 1 + i) hinj hm hstep (by omega)
    (by omega) (by omega) (by omega) ((H.isContour_iff p k).mp (H.isContour_of_isInjContour hp) _
      (by omega))

/-- `hypermap.hl`:5969 `lemma_node_walkup_eliminate_dart_on_Moebius_contour`. -/
theorem isInjContour_nodeWalkup_eliminate (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm0 : 0 < m) (hm : m < k)
    (hstep : p (m + 1) = H.faceMap (p m)) :
    (H.nodeWalkup (p m)).isInjContour p (m - 1) ∧
      (H.nodeWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - m - 1) ∧
      (H.nodeWalkup (p m)).oneStepContour (p (m - 1)) (p (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  have hcont := H.isContour_of_isInjContour hp
  refine ⟨?_, H.isInjContour_nodeWalkup_shift hp hm hstep, ?_⟩
  · rw [(H.nodeWalkup (p m)).isInjContour_iff, (H.nodeWalkup (p m)).isContour_iff]
    exact ⟨fun i hi => oneStep_nodeWalkup H i hinj hm hstep (by omega) (by omega) (by omega)
      (by omega) ((H.isContour_iff p k).mp hcont i (by omega)),
      fun i j hi hj hcon => absurd (hinj i j (by omega) (by omega) hcon.symm) (by omega)⟩
  · have hst := (H.isContour_iff p k).mp hcont (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hst
    rcases hst with hst | hst
    · have hL : p (m - 1) = H.faceMap.symm (p m) := by rw [hst, Equiv.symm_apply_apply]
      have h1 : (H.nodeWalkup (p m)).faceMap (p (m - 1)) = H.faceMap (p m) := by
        rw [hL]; exact (H.faceMap_nodeWalkup (p m) (p m)).2.1
      exact Or.inl (h1.trans hstep.symm).symm
    · have hL : H.nodeMap (p m) = p (m - 1) := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      have h1 : (H.nodeWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
        rw [hstep]
        exact (H.nodeMap_nodeWalkup (p m) (p m)).2.1
          ⟨by rw [← hstep]; exact ne_of_pairwise hinj (by omega) (by omega) (by omega),
           by rw [hL]; exact ne_of_pairwise hinj (by omega) (by omega) (by omega)⟩
      exact Or.inr ((Equiv.symm_apply_eq (H.nodeWalkup (p m)).nodeMap).mpr (h1.trans hL).symm).symm

end Hypermap

/-- `hypermap.hl`:5406 `lemma_minimum_Moebius_hypermap`. -/
theorem not_planar_of_Moebius_contour_card_three {α : Type*} [DecidableEq α]
    (H : Hypermap α) (hcard : H.darts.card = 3)
    (hmoe : ∃ p : ℕ → α, ∃ k : ℕ, H.IsMoebiusContour p k) : ¬ H.Planar := by
  obtain ⟨p, k, hp⟩ := hmoe
  obtain ⟨h2k, hp0, hks⟩ := H.darts_on_Moebius_contour hp
  have hk : k = 2 := by omega
  subst hk
  have hsup := H.darts_eq_of_Moebius_contour hp (by omega)
  obtain ⟨hinj, i, j, hi0, hij, hjk, h1, h2⟩ := hp
  have hi1 : i = 1 := by omega
  have hj1 : j = 1 := by omega
  subst hi1 hj1
  have hinjp := H.isInjContour_pairwise hinj
  have h10 : p 1 ≠ p 0 := Hypermap.ne_of_pairwise hinjp (by omega) (by omega) (by omega)
  have h21 : p 2 ≠ p 1 := Hypermap.ne_of_pairwise hinjp (by omega) (by omega) (by omega)
  have h20 : p 2 ≠ p 0 := Hypermap.ne_of_pairwise hinjp (by omega) (by omega) (by omega)
  have hcont := H.isContour_of_isInjContour hinj
  have hF12 : p 1 = H.faceMap (p 0) :=
    ((H.isContour_iff p 2).mp hcont 0 (by omega)).resolve_right fun hst =>
      h20 (h2.trans ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm)
  have hF14 : p 2 = H.faceMap (p 1) :=
    ((H.isContour_iff p 2).mp hcont 1 (by omega)).resolve_right fun hst =>
      h20 (H.nodeMap.injective (((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm.trans h1))
  have hmem : ∀ a ≤ 2, p a ∈ H.darts := fun a ha =>
    Finset.mem_coe.mp (hsup.symm ▸ Hypermap.mem_support_iff.mpr ⟨a, ha, rfl⟩)
  have hF17 : H.faceMap (p 2) = p 0 := by
    obtain ⟨a, ha, haeq⟩ := Hypermap.mem_support_iff.mp (hsup ▸ Finset.mem_coe.mpr
      (H.faceMap_apply_mem (hmem 2 le_rfl)))
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact haeq
    · exact absurd (H.faceMap.injective (haeq.trans hF12)) h20
    · exact absurd (H.faceMap.injective (haeq.trans hF14)) h21
  have hE1 : H.edgeMap (p 1) = p 2 := by simpa [hF17, ← h1] using H.enf_apply (p 2)
  have hE2 : H.edgeMap (p 2) = p 0 := by simpa [← hF12, ← h2] using H.enf_apply (p 0)
  have h3orb : ∀ (f : Equiv.Perm α) (x0 x1 x2 : α),
      PermutesOn f H.darts → x0 ∈ H.darts → f x0 = x1 → f x1 = x2 →
      (∀ a ≤ 2, p a = x0 ∨ p a = x1 ∨ p a = x2) → orbitMap f x0 = ↑H.darts := by
    intro f x0 x1 x2 hf hx0 h01 h12 hcov
    refine Set.Subset.antisymm (orbitMap_subset_of_permutesOn hf hx0) fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Hypermap.mem_support_iff.mp (hsup ▸ hy)
    rcases hcov a ha with h | h | h <;> rw [h]
    · exact mem_orbitMap_self _ _
    · exact h01 ▸ apply_mem_orbitMap _ _
    · exact ⟨2, by rw [pow_two, Equiv.Perm.mul_apply, h01, h12]⟩
  have hF20 : orbitMap H.faceMap (p 0) = ↑H.darts :=
    h3orb _ _ (p 1) (p 2) H.faceMap_permutes hp0 hF12.symm hF14.symm fun a ha => by
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp
  have hF21 : orbitMap H.nodeMap (p 0) = ↑H.darts :=
    h3orb _ _ (p 1) (p 2) H.nodeMap_permutes hp0 h1.symm h2.symm fun a ha => by
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp
  have hF22 : orbitMap H.edgeMap (p 1) = ↑H.darts :=
    h3orb _ _ (p 2) (p 0) H.edgeMap_permutes (hmem 1 (by omega)) hE1 hE2 fun a ha => by
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp
  have hF23 : H.combComponent (p 0) = ↑H.darts :=
    Set.Subset.antisymm (H.combComponent_subset_darts hp0) (hF21 ▸ H.node_subset_component (p 0))
  have hC : H.numberOfComponents = 1 := by
    change H.setOfComponents.ncard = 1
    rw [H.setOfComponents_eq_singleton hF23, Set.ncard_singleton]
  have hN : H.numberOfNodes = 1 := by
    change (setOfOrbits H.darts H.nodeMap).ncard = 1
    rw [Hypermap.PermutesOn.setOfOrbits_eq_singleton H.nodeMap_permutes hF21, Set.ncard_singleton]
  have hE : H.numberOfEdges = 1 := by
    change (setOfOrbits H.darts H.edgeMap).ncard = 1
    rw [Hypermap.PermutesOn.setOfOrbits_eq_singleton H.edgeMap_permutes hF22, Set.ncard_singleton]
  have hF : H.numberOfFaces = 1 := by
    change (setOfOrbits H.darts H.faceMap).ncard = 1
    rw [Hypermap.PermutesOn.setOfOrbits_eq_singleton H.faceMap_permutes hF20, Set.ncard_singleton]
  intro hplanar
  unfold Hypermap.Planar at hplanar
  rw [hN, hE, hF, hC, hcard] at hplanar; omega

namespace Hypermap

variable {α : Type*} [DecidableEq α]

private theorem nodeMap_nodeWalkup_eq (H : Hypermap α) {p : ℕ → α} {k m a b : ℕ}
    (hinjp : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j)
    (hm : m < k) (ha : a ≤ k) (hb : b ≤ k)
    (hstep : p (m + 1) = H.faceMap (p m)) (hnb : p b = H.nodeMap (p a))
    (ham : a ≠ m) (hbm : b ≠ m) (ham1 : a ≠ m + 1) :
    (H.nodeWalkup (p m)).nodeMap (p a) = H.nodeMap (p a) :=
  (H.nodeMap_nodeWalkup (p m) _).2.2.2
    ⟨ne_of_pairwise hinjp ha (by omega) ham,
     fun hcon => hbm (hinjp b m hb (by omega) (by simp [hnb, hcon])),
     by rw [← hstep]; exact ne_of_pairwise hinjp ha (by omega) ham1⟩

private theorem nodeMap_faceWalkup_eq (H : Hypermap α) {p : ℕ → α} {k m a b : ℕ}
    (hinjp : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j)
    (hm : m ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (hnb : p b = H.nodeMap (p a)) (ham : a ≠ m) (hbm : b ≠ m) :
    (H.faceWalkup (p m)).nodeMap (p a) = H.nodeMap (p a) :=
  (H.nodeMap_faceWalkup (p m) _).2.2
    ⟨ne_of_pairwise hinjp ha hm ham,
     fun hcon => hbm (hinjp b m hb hm (by rw [hnb, hcon, Equiv.apply_symm_apply]))⟩

omit [DecidableEq α] in
private theorem shift_disjoint {p : ℕ → α} {k m : ℕ}
    (hinjp : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j) (hm : m < k) :
    ∀ i ≤ m - 1, ∀ j ≤ k - m - 1, shiftPath p (m + 1) j ≠ p i := fun i hi j hj hcon =>
  by have := hinjp (m + 1 + j) i (by omega) (by omega) hcon; omega

/-- LIPYTUI branch (b): `m < t` and step `m` is an `f`-step. -/
theorem isMoebiusContour_nodeWalkup_branch (H : Hypermap α) {p : ℕ → α} {k m t : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 0 < m) (_hmt : m ≤ t) (htk : t < k)
    (hpt : p t = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m)) (hlt : m < t)
    (hst : p (m + 1) = H.faceMap (p m)) :
    ∃ g : ℕ → α, (H.nodeWalkup (p m)).IsMoebiusContour g (k - 1) := by
  have hinjp := H.isInjContour_pairwise hp.1
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_nodeWalkup_eliminate hp.1 hm (by omega) hst
  obtain ⟨g, hg0, -, hgpath, -, hg2⟩ :=
    (H.nodeWalkup (p m)).concatenate_two_disjoint_contours h4 h5 h6 (shift_disjoint hinjp (by
      omega))
  have hgt : g (t - 1) = p t := by simpa [shiftPath, show m - 1 + (t - m - 1) + 1 = t - 1 by omega,
    show m + 1 + (t - m - 1) = t by omega] using hg2 (t - m - 1) (by omega)
  have hgm' : g m = p (m + 1) := by
    simpa [shiftPath, show m - 1 + 0 + 1 = m by omega] using hg2 0 (by omega)
  have hgk : g (k - 1) = p k := by simpa [shiftPath, show m - 1 + (k - m - 1) + 1 = k - 1 by omega,
    show m + 1 + (k - m - 1) = k by omega] using hg2 (k - m - 1) (by omega)
  refine ⟨g, by rwa [show m - 1 + (k - m - 1) + 1 = k - 1 by omega] at hgpath,
    m, t - 1, hm, by omega, by omega, ?_, ?_⟩
  · rw [hgt, hg0, nodeMap_nodeWalkup_eq H hinjp (by omega) (by omega) (by omega) hst hpt (by omega)
    (by omega) (by omega), hpt]
  · have hNk : (H.nodeWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
      rw [hst]; exact (H.nodeMap_nodeWalkup (p m) (p m)).2.1
        ⟨by rw [← hst]; exact ne_of_pairwise hinjp (by omega) (by omega) (by omega),
         by rw [← hpk]; exact ne_of_pairwise hinjp (by omega) (by omega) (by omega)⟩
    rw [hgk, hgm', hNk, hpk]

/-- LIPYTUI branch (c): `m < t` and step `m` is an `n⁻¹`-step. -/
theorem isMoebiusContour_faceWalkup_branch (H : Hypermap α) {p : ℕ → α} {k m t : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 0 < m) (_hmt : m ≤ t) (htk : t < k)
    (hpt : p t = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m)) (hlt : m < t)
    (hst : p (m + 1) = H.nodeMap.symm (p m)) :
    ∃ g : ℕ → α, (H.faceWalkup (p m)).IsMoebiusContour g (k - 1) := by
  have hinjp := H.isInjContour_pairwise hp.1
  have hst' : H.nodeMap (p (m + 1)) = p m := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_faceWalkup_eliminate hp.1 hm (by omega) hst'
  obtain ⟨g, hg0, -, hgpath, -, hg2⟩ :=
    (H.faceWalkup (p m)).concatenate_two_disjoint_contours h4 h5 h6 (shift_disjoint hinjp (by
      omega))
  have hgt : g (t - 1) = p t := by simpa [shiftPath, show m - 1 + (t - m - 1) + 1 = t - 1 by omega,
    show m + 1 + (t - m - 1) = t by omega] using hg2 (t - m - 1) (by omega)
  have hgm' : g m = p (m + 1) := by
    simpa [shiftPath, show m - 1 + 0 + 1 = m by omega] using hg2 0 (by omega)
  have hgk : g (k - 1) = p k := by simpa [shiftPath, show m - 1 + (k - m - 1) + 1 = k - 1 by omega,
    show m + 1 + (k - m - 1) = k by omega] using hg2 (k - m - 1) (by omega)
  refine ⟨g, by rwa [show m - 1 + (k - m - 1) + 1 = k - 1 by omega] at hgpath,
    m, t - 1, hm, by omega, by omega, ?_, ?_⟩
  · rw [hgt, hg0, nodeMap_faceWalkup_eq H hinjp (by omega) (by omega) (by omega) hpt (by omega) (by
    omega), hpt]
  · rw [hgk, hgm', hst, (H.nodeMap_faceWalkup (p m) (p m)).2.1, hpk]

/-- LIPYTUI branch (d1): `m = t > 1` and step `0` is an `f`-step. -/
theorem isMoebiusContour_nodeWalkup_branch_eq_f (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 1 < m) (hmk : m < k)
    (hpm : p m = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m))
    (hst : p 1 = H.faceMap (p 0)) :
    ∃ g : ℕ → α, (H.nodeWalkup (p 0)).IsMoebiusContour g (k - 1) := by
  have hinjp := H.isInjContour_pairwise hp.1
  have h5 := H.isInjContour_nodeWalkup_shift hp.1 (by omega) hst
  refine ⟨shiftPath p 1, by simpa using h5, m - 1, m - 1, by omega, le_rfl, by omega, ?_, ?_⟩
  · have hN : (H.nodeWalkup (p 0)).nodeMap (p 1) = H.nodeMap (p 0) := by
      rw [hst]; exact (H.nodeMap_nodeWalkup (p 0) (p 0)).2.1
        ⟨by rw [← hst]; exact ne_of_pairwise hinjp (by omega) (by omega) (by omega),
         by rw [← hpm]; exact ne_of_pairwise hinjp (by omega) (by omega) (by omega)⟩
    simpa [shiftPath, show 1 + (m - 1) = m by omega, hN] using hpm
  · have hN := nodeMap_nodeWalkup_eq H hinjp (by omega) (by omega) le_rfl hst hpk (by omega) (by
    omega) (by omega)
    simpa [shiftPath, show 1 + (k - 1) = k by omega, show 1 + (m - 1) = m by omega, hN] using hpk

/-- LIPYTUI branch (d2): `m = t > 1` and step `0` is an `n⁻¹`-step. -/
theorem isMoebiusContour_faceWalkup_branch_eq_n (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 1 < m) (hmk : m < k)
    (hpm : p m = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m))
    (hst : p 1 = H.nodeMap.symm (p 0)) :
    ∃ g : ℕ → α, (H.faceWalkup (p 0)).IsMoebiusContour g (k - 1) := by
  have hinjp := H.isInjContour_pairwise hp.1
  have hst' : H.nodeMap (p 1) = p 0 := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
  have h5 := H.isInjContour_faceWalkup_shift hp.1 (by omega) hst'
  refine ⟨shiftPath p 1, by simpa using h5, m - 1, m - 1, by omega, le_rfl, by omega, ?_, ?_⟩
  · have hN : (H.faceWalkup (p 0)).nodeMap (p 1) = H.nodeMap (p 0) := by
      rw [hst]; exact (H.nodeMap_faceWalkup (p 0) (p 0)).2.1
    simpa [shiftPath, show 1 + (m - 1) = m by omega, hN] using hpm
  · have hN :=
      nodeMap_faceWalkup_eq H (m := 0) hinjp (by omega) (by omega) le_rfl hpk (by omega) (by omega)
    simpa [shiftPath, show 1 + (k - 1) = k by omega, show 1 + (m - 1) = m by omega, hN] using hpk

/-- LIPYTUI branch (e1): `m = t = 1`, `2 < k`, and step `k - 1` is an `f`-step. -/
theorem isMoebiusContour_nodeWalkup_branch_one_f (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) (hk : 2 < k)
    (hp1 : p 1 = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p 1))
    (hst : p k = H.faceMap (p (k - 1))) :
    ∃ g : ℕ → α, (H.nodeWalkup (p (k - 1))).IsMoebiusContour g (k - 1) := by
  have hinjp := H.isInjContour_pairwise hp.1
  have hst' : p ((k - 1) + 1) = H.faceMap (p (k - 1)) := by rwa [show k - 1 + 1 = k by omega]
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_nodeWalkup_eliminate hp.1 (by omega) (by omega) hst'
  obtain ⟨g, hg0, -, hgpath, hg1, hg2⟩ :=
    (H.nodeWalkup (p (k - 1))).concatenate_two_disjoint_contours h4 h5 h6 (shift_disjoint hinjp (by
      omega))
  have hgk : g (k - 1) = p k := by
    simpa [shiftPath, show k - 1 - 1 + 0 + 1 = k - 1 by omega, show k - 1 + 1 + 0 = k by omega]
      using hg2 0 (by omega)
  refine ⟨g, by rwa [show k - 1 - 1 + (k - (k - 1) - 1) + 1 = k - 1 by omega] at hgpath,
    1, 1, by omega, le_rfl, by omega, ?_, ?_⟩
  · rw [hg1 1 (by omega), hg0,
      nodeMap_nodeWalkup_eq H hinjp (by omega) (by omega) (by omega) hst' hp1 (by omega) (by omega)
        (by omega), hp1]
  · rw [hgk, hg1 1 (by omega),
      nodeMap_nodeWalkup_eq H hinjp (by omega) (by omega) le_rfl hst' hpk (by omega) (by omega) (by
        omega), hpk]

/-- LIPYTUI branch (e2): `m = t = 1`, `2 < k`, and step `k - 1` is an `n⁻¹`-step. -/
theorem isMoebiusContour_faceWalkup_branch_one_n (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) (hk : 2 < k)
    (hp1 : p 1 = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p 1))
    (hst : p k = H.nodeMap.symm (p (k - 1))) :
    ∃ g : ℕ → α, (H.faceWalkup (p (k - 1))).IsMoebiusContour g (k - 1) := by
  have hinjp := H.isInjContour_pairwise hp.1
  have hst' : H.nodeMap (p ((k - 1) + 1)) = p (k - 1) := by
    rw [show k - 1 + 1 = k by omega]
    exact ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_faceWalkup_eliminate hp.1 (by omega) (by omega) hst'
  obtain ⟨g, hg0, -, hgpath, hg1, hg2⟩ :=
    (H.faceWalkup (p (k - 1))).concatenate_two_disjoint_contours h4 h5 h6 (shift_disjoint hinjp (by
      omega))
  have hgk : g (k - 1) = p k := by
    simpa [shiftPath, show k - 1 - 1 + 0 + 1 = k - 1 by omega, show k - 1 + 1 + 0 = k by omega]
      using hg2 0 (by omega)
  refine ⟨g, by rwa [show k - 1 - 1 + (k - (k - 1) - 1) + 1 = k - 1 by omega] at hgpath,
    1, 1, by omega, le_rfl, by omega, ?_, ?_⟩
  · rw [hg1 1 (by omega), hg0,
      nodeMap_faceWalkup_eq H hinjp (by omega) (by omega) (by omega) hp1 (by omega) (by omega), hp1]
  · rw [hgk, hg1 1 (by omega),
      nodeMap_faceWalkup_eq H hinjp (by omega) (by omega) le_rfl hpk (by omega) (by omega), hpk]

/-- `hypermap.hl`:6080 `lemmaLIPYTUI` (combinatorial Jordan curve theorem). -/
theorem not_exists_isMoebiusContour_of_planar {α : Type*} [DecidableEq α]
    (H : Hypermap α) (hplanar : H.Planar) :
    ¬ ∃ p : ℕ → α, ∃ k : ℕ, H.IsMoebiusContour p k := by
  suffices ∀ n : ℕ, ∀ H : Hypermap α, H.darts.card ≤ n → H.Planar →
      ¬ ∃ p : ℕ → α, ∃ k : ℕ, H.IsMoebiusContour p k from this H.darts.card H le_rfl hplanar
  intro n; induction n with
  | zero =>
    rintro H hcard _ ⟨p, k, hp⟩
    have := H.darts_on_Moebius_contour hp; omega
  | succ n ihn =>
    rintro H hcard hplanar ⟨p, k, hp⟩
    obtain ⟨hsub, hncard⟩ := H.Moebius_contour_points_subset_darts hp
    have hcard_erase : ∀ a ∈ H.darts, (H.darts.erase a).card ≤ n := fun a ha => by
      rw [Finset.card_erase_of_mem ha]; omega
    by_cases hfull : (fun i => p i) '' ↑(Finset.range (k + 1)) = ↑H.darts
    · obtain ⟨hinj, m, t, hm0, hmt, htk, hpt, hpk⟩ := hp
      have hcont := H.isContour_of_isInjContour hinj
      have hp_mem : ∀ a ≤ k, p a ∈ H.darts := fun a ha =>
        Finset.mem_coe.mp (hsub (mem_support_iff.mpr ⟨a, ha, rfl⟩))
      by_cases hlt : m < t
      · rcases (H.isContour_iff p k).mp hcont m (by omega) with hst | hst
        · obtain ⟨g, hg⟩ := H.isMoebiusContour_nodeWalkup_branch
            ⟨hinj, m, t, hm0, hmt, htk, hpt, hpk⟩ hm0 hmt htk hpt hpk hlt hst
          exact ihn _ (hcard_erase _ (hp_mem m (by omega))) (H.planar_walkup (hp_mem m (by omega))
            hplanar).2.1 ⟨g, k - 1, hg⟩
        · obtain ⟨g, hg⟩ := H.isMoebiusContour_faceWalkup_branch
            ⟨hinj, m, t, hm0, hmt, htk, hpt, hpk⟩ hm0 hmt htk hpt hpk hlt hst
          exact ihn _ (hcard_erase _ (hp_mem m (by omega))) (H.planar_walkup (hp_mem m (by omega))
            hplanar).2.2 ⟨g, k - 1, hg⟩
      · have rfl_tm : t = m := by omega
        subst rfl_tm
        by_cases hm1 : 1 < t
        · rcases (H.isContour_iff p k).mp hcont 0 (by omega) with hst | hst
          · obtain ⟨g, hg⟩ := H.isMoebiusContour_nodeWalkup_branch_eq_f
              ⟨hinj, t, t, hm0, le_rfl, htk, hpt, hpk⟩ hm1 htk hpt hpk hst
            exact ihn _ (hcard_erase _ (hp_mem 0 (by omega))) (H.planar_walkup (hp_mem 0 (by omega))
              hplanar).2.1 ⟨g, k - 1, hg⟩
          · obtain ⟨g, hg⟩ := H.isMoebiusContour_faceWalkup_branch_eq_n
              ⟨hinj, t, t, hm0, le_rfl, htk, hpt, hpk⟩ hm1 htk hpt hpk hst
            exact ihn _ (hcard_erase _ (hp_mem 0 (by omega))) (H.planar_walkup (hp_mem 0 (by omega))
              hplanar).2.2 ⟨g, k - 1, hg⟩
        · have rfl_t : t = 1 := by omega
          subst rfl_t
          by_cases hk2 : 2 < k
          · have hst := (H.isContour_iff p k).mp hcont (k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hst
            rcases hst with hst | hst
            · obtain ⟨g, hg⟩ := H.isMoebiusContour_nodeWalkup_branch_one_f
                ⟨hinj, 1, 1, hm0, le_rfl, htk, hpt, hpk⟩ hk2 hpt hpk hst
              exact ihn _ (hcard_erase _ (hp_mem (k - 1) (by omega))) (H.planar_walkup (hp_mem (k -
                1) (by omega)) hplanar).2.1 ⟨g, k - 1, hg⟩
            · obtain ⟨g, hg⟩ := H.isMoebiusContour_faceWalkup_branch_one_n
                ⟨hinj, 1, 1, hm0, le_rfl, htk, hpt, hpk⟩ hk2 hpt hpk hst
              exact ihn _ (hcard_erase _ (hp_mem (k - 1) (by omega))) (H.planar_walkup (hp_mem (k -
                1) (by omega)) hplanar).2.2 ⟨g, k - 1, hg⟩
          · have rfl_k : k = 2 := by omega
            subst rfl_k
            have h3 : H.darts.card = 3 := by rw [← Set.ncard_coe_finset, ← hfull, hncard]
            exact not_planar_of_Moebius_contour_card_three H h3
              ⟨p, 2, hinj, 1, 1, hm0, le_rfl, htk, hpt, hpk⟩ hplanar
    · have ⟨a, haD, haout⟩ : ∃ a ∈ H.darts, a ∉ (fun i => p i) '' ↑(Finset.range (k + 1)) := by
        by_contra hc; apply hfull
        exact Set.Subset.antisymm hsub fun x hx => by_contra fun hxout => hc ⟨x, Finset.mem_coe.mp
          hx, hxout⟩
      exact ihn (H.edgeWalkup a) (hcard_erase a haD) (H.planar_walkup haD hplanar).1
        ⟨p, k, H.isMoebiusContour_edgeWalkup_of_not_mem_support hp haout⟩

end Hypermap
end Kepler.Text
end

/-! ### Section: `Loops` (Part 1: Combinatorial Loop Theory) -/
section
namespace Kepler.Text

/-! ## Combinatorial Loop Theory (`hypermap.hl`:6699–6964) -/

/-- A nonempty finite dart set together with a permutation acting as one cycle on it. -/
structure Loop (α : Type*) [DecidableEq α] where
  /-- The finite set of darts visited by the cyclic permutation. -/
  darts : Finset α
  /-- The permutation taking each loop dart to its successor. -/
  map : Equiv.Perm α
  map_permutes : PermutesOn map darts
  cyclic : ∃ x ∈ darts, orbitMap map x = ↑darts

namespace Loop

variable {α : Type*} [DecidableEq α] {L : Loop α} {x y : α}

/-- The number of darts in the loop. -/
def card (L : Loop α) : ℕ := L.darts.card
/-- The last index when enumerating the loop from index zero. -/
def preCard (L : Loop α) : ℕ := L.darts.card - 1

/-- Each loop step follows a permitted contour step in the given hypermap. -/
def IsLoopOf (H : Hypermap α) (L : Loop α) : Prop :=
  ∀ x ∈ L.darts, H.oneStepContour x (L.map x)

/-- Follow the loop permutation for the requested number of steps from a starting dart. -/
def pathOf (L : Loop α) (x : α) (k : ℕ) : α := (L.map ^ k) x

theorem eq_orbitMap_of_mem (L : Loop α) (hx : x ∈ L.darts) :
    ↑L.darts = orbitMap L.map x := by
  obtain ⟨y, -, hyorb⟩ := L.cyclic
  rw [← hyorb]
  exact (orbitMap_eq_of_mem L.map_permutes (hyorb.symm ▸ Finset.mem_coe.mpr hx)).symm

theorem card_pos (L : Loop α) :
    L.darts ≠ ∅ ∧ 0 < L.card ∧ L.card = L.preCard + 1 := by
  obtain ⟨y, hy, -⟩ := L.cyclic
  have hc : 0 < L.darts.card := Finset.card_pos.mpr ⟨y, hy⟩
  refine ⟨Finset.ne_empty_iff_nonempty.mpr ⟨y, hy⟩, hc, ?_⟩
  change L.darts.card = L.darts.card - 1 + 1
  omega

theorem pow_card_eq_one (L : Loop α) : L.map ^ L.card = 1 := by
  ext x; rw [Equiv.Perm.one_apply]
  by_cases hx : x ∈ L.darts
  · have h2 := L.map_permutes.pow_ncard_orbitMap_apply_self x
    rw [← L.eq_orbitMap_of_mem hx, Set.ncard_coe_finset] at h2
    exact h2
  · exact L.map_permutes.pow L.card x hx

theorem pow_map_mem (L : Loop α) (hx : x ∈ L.darts) (k : ℕ) :
    (L.map ^ k) x ∈ L.darts := L.map_permutes.pow_apply_mem k hx

theorem map_mem (L : Loop α) (hx : x ∈ L.darts) : L.map x ∈ L.darts := by
  simpa using L.pow_map_mem hx 1

theorem isContour_pathOf {H : Hypermap α} {L : Loop α} (hloop : IsLoopOf H L)
    (hx : x ∈ L.darts) (n : ℕ) : H.isContour (L.pathOf x) n := by
  rw [H.isContour_iff]
  intro i _
  change H.oneStepContour ((L.map ^ i) x) ((L.map ^ (i + 1)) x)
  rw [pow_succ', Equiv.Perm.mul_apply]
  exact hloop _ (L.pow_map_mem hx i)

/-! ## Samsara: Constructing Loops from Paths (`hypermap.hl`:6964–7232) -/

theorem injOrbit_iff_le_preCard (L : Loop α) (hx : x ∈ L.darts) (n : ℕ) :
    n ≤ L.preCard ↔ injOrbit L.map x n := by
  have hnc : (orbitMap L.map x).ncard = L.darts.card := by
    rw [← L.eq_orbitMap_of_mem hx, Set.ncard_coe_finset]
  have hc : 0 < L.darts.card := L.card_pos.2.1
  constructor
  · intro hn
    apply L.map_permutes.injOrbit_of_lt_ncard
    rw [hnc]
    change n ≤ L.darts.card - 1 at hn
    omega
  · intro hinj
    by_contra hn
    rw [injOrbit_iff] at hinj
    have hnl : L.card ≤ n := by change ¬ n ≤ L.darts.card - 1 at hn; change L.darts.card ≤ n; omega
    have hne := hinj L.card 0 hnl hc
    rw [L.pow_card_eq_one, pow_zero] at hne
    exact hne rfl

theorem isInjContour_pathOf {H : Hypermap α} {L : Loop α} (hloop : IsLoopOf H L)
    (hx : x ∈ L.darts) :
    H.isInjContour (L.pathOf x) L.preCard ∧
    H.oneStepContour (L.pathOf x L.preCard) (L.pathOf x 0) := by
  have hinj := (L.injOrbit_iff_le_preCard hx L.preCard).mp le_rfl
  rw [injOrbit_iff] at hinj
  refine ⟨(H.isInjContour_iff _ _).mpr ⟨isContour_pathOf hloop hx L.preCard,
    fun i j hi hj => (hinj i j hi hj).symm⟩, ?_⟩
  have hstep := hloop _ (L.pow_map_mem hx L.preCard)
  have hfix : L.map ((L.map ^ L.preCard) x) = x := by
    have h1 : (L.map ^ (L.preCard + 1)) x = x := by
      rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
    rwa [pow_succ', Equiv.Perm.mul_apply] at h1
  simpa [pathOf, hfix] using hstep

/-- The path takes distinct values at the indices from zero through the given endpoint. -/
def IsInjList (p : ℕ → α) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ n → j ≤ n → p i = p j → i = j

/-- The finite image of the path from index zero through the given endpoint. -/
def pathSupport (p : ℕ → α) (n : ℕ) : Finset α := (Finset.range (n + 1)).image p

theorem mem_pathSupport {p : ℕ → α} {n : ℕ} {y : α} :
    y ∈ pathSupport p n ↔ ∃ j ≤ n, p j = y := by
  simp [pathSupport]

/-- Move each listed path element one step forward cyclically, fixing other elements. -/
def samsara (p : ℕ → α) (n : ℕ) (y : α) : α :=
  if h : y ∈ pathSupport p n then p ((Nat.find (mem_pathSupport.mp h) + 1) % (n + 1)) else y

/-- Move each listed path element one step backward cyclically, fixing other elements. -/
def samsaraInv (p : ℕ → α) (n : ℕ) (y : α) : α :=
  if h : y ∈ pathSupport p n then p ((Nat.find (mem_pathSupport.mp h) + n) % (n + 1)) else y

theorem samsara_apply (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) {j : ℕ} (hj : j ≤ n) :
    samsara p n (p j) = p ((j + 1) % (n + 1)) := by
  have h : p j ∈ pathSupport p n := mem_pathSupport.mpr ⟨j, hj, rfl⟩
  simp only [samsara, h, ↓reduceDIte]
  have hspec := Nat.find_spec (mem_pathSupport.mp h)
  rw [hinj _ _ hspec.1 hj hspec.2]

theorem samsaraInv_apply (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) {j : ℕ} (hj : j ≤ n) :
    samsaraInv p n (p j) = p ((j + n) % (n + 1)) := by
  have h : p j ∈ pathSupport p n := mem_pathSupport.mpr ⟨j, hj, rfl⟩
  simp only [samsaraInv, h, ↓reduceDIte]
  have hspec := Nat.find_spec (mem_pathSupport.mp h)
  rw [hinj _ _ hspec.1 hj hspec.2]

theorem samsara_apply_last (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) :
    samsara p n (p n) = p 0 := by
  rw [samsara_apply p n hinj le_rfl, Nat.mod_self]

theorem samsara_apply_of_lt (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) {j : ℕ}
    (hj : j < n) : samsara p n (p j) = p (j + 1) := by
  rw [samsara_apply p n hinj hj.le, Nat.mod_eq_of_lt (by omega : j + 1 < n + 1)]

theorem from_index {n j : ℕ} (hj : j ≤ n) : ((j + n) % (n + 1) + 1) % (n + 1) = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · rw [show j + n = (j - 1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j - 1 < n + 1), show j - 1 + 1 = j by omega,
      Nat.mod_eq_of_lt (by omega : j < n + 1)]

theorem from_index' {n j : ℕ} (hj : j ≤ n) : ((j + 1) % (n + 1) + n) % (n + 1) = j := by
  rcases eq_or_lt_of_le hj with h | hlt
  · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < n + 1), show j + 1 + n = j + (n + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j < n + 1)]

/-- The cycle permutation induced by a finite injective path. -/
noncomputable def samsaraPerm {p : ℕ → α} {n : ℕ} (hinj : IsInjList p n) : Equiv.Perm α where
  toFun := samsara p n
  invFun := samsaraInv p n
  left_inv y := by
    by_cases h : y ∈ pathSupport p n
    · obtain ⟨i, hi, rfl⟩ := mem_pathSupport.mp h
      rw [samsara_apply p n hinj hi,
        samsaraInv_apply p n hinj (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))), from_index'
          hi]
    · simp [samsara, samsaraInv, h]
  right_inv y := by
    by_cases h : y ∈ pathSupport p n
    · obtain ⟨i, hi, rfl⟩ := mem_pathSupport.mp h
      rw [samsaraInv_apply p n hinj hi,
        samsara_apply p n hinj (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))), from_index hi]
    · simp [samsara, samsaraInv, h]

theorem samsaraPerm_permutes {p : ℕ → α} {n : ℕ} (hinj : IsInjList p n) :
    PermutesOn (samsaraPerm hinj) (pathSupport p n) := fun _ hy => by
  change samsara p n _ = _
  simp [samsara, hy]

theorem samsaraPerm_pow_apply (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) :
    ((samsaraPerm hinj) ^ (n + 1)) (p 0) = p 0 ∧
    ∀ j ≤ n, ((samsaraPerm hinj) ^ j) (p 0) = p j := by
  have key : ∀ j ≤ n, ((samsaraPerm hinj) ^ j) (p 0) = p j := fun j => by
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      exact samsara_apply_of_lt p n hinj (by omega)
  exact ⟨by rw [pow_succ', Equiv.Perm.mul_apply, key n le_rfl]; exact samsara_apply_last p n hinj,
    key⟩

/-- Construct a loop on the support of a finite injective path. -/
noncomputable def ofPath (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) : Loop α where
  darts := pathSupport p n
  map := samsaraPerm hinj
  map_permutes := samsaraPerm_permutes hinj
  cyclic := ⟨p 0, mem_pathSupport.mpr ⟨0, Nat.zero_le _, rfl⟩, by
    rw [orbit_cyclic _ (Nat.succ_ne_zero n) (samsaraPerm_pow_apply p n hinj).1,
      pathSupport, Finset.coe_image]
    exact Set.image_congr fun k hk =>
      (samsaraPerm_pow_apply p n hinj).2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩

theorem isLoopOf_ofPath {H : Hypermap α} {p : ℕ → α} {n : ℕ}
    (hinj : H.isInjContour p n) (hclose : H.oneStepContour (p n) (p 0)) :
    IsLoopOf H (ofPath p n (H.isInjContour_pairwise hinj)) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_pathSupport.mp hy
  have hpw := H.isInjContour_pairwise hinj
  change H.oneStepContour (p j) (samsara p n (p j))
  rcases eq_or_lt_of_le hj with h | hlt
  · rwa [h, samsara_apply_last p n hpw]
  · rw [samsara_apply_of_lt p n hpw hlt]
    exact (H.isContour_iff p n).mp ((H.isInjContour_iff p n).mp hinj).1 j hlt

theorem darts_eq_pathSupport_pathOf (L : Loop α) (hx : x ∈ L.darts) :
    L.darts = pathSupport (L.pathOf x) L.preCard := by
  have hfix : (L.map ^ (L.preCard + 1)) x = x := by
    rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
  apply Finset.coe_inj.mp
  rw [L.eq_orbitMap_of_mem hx, orbit_cyclic L.map (Nat.succ_ne_zero L.preCard) hfix,
    pathSupport, Finset.coe_image]
  exact Set.image_congr fun _ _ => rfl

theorem mem_darts_iff_mem_pathSupport (L : Loop α) (hx : x ∈ L.darts) (y : α) :
    y ∈ L.darts ↔ y ∈ pathSupport (L.pathOf x) L.preCard := by
  rw [L.darts_eq_pathSupport_pathOf hx]

end Loop

theorem PermutesOn.orbitMap_symm {α : Type*} {f : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn f s) (x : α) : orbitMap f.symm x = orbitMap f x := by
  ext y
  exact ⟨fun ⟨n, hn⟩ => orbitMap_sym hp ⟨n, ((pow_apply_iff_inv_pow_apply f n y x).mpr
    hn.symm).symm⟩,
    fun ⟨n, hn⟩ => orbitMap_sym hp.symm ⟨n, ((pow_apply_iff_inv_pow_apply f n x y).mp
      hn.symm).symm⟩⟩

/-- Choose the inverse value on the target of a restricted bijection and a default elsewhere. -/
noncomputable def bijOnInvFun {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) : β → α :=
  open Classical in
  fun y => if hy : y ∈ t then Classical.choose (hf.surjOn hy) else Classical.arbitrary α

theorem bijOnInvFun_spec {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) {y : β} (hy : y ∈ t) :
    bijOnInvFun hf y ∈ s ∧ f (bijOnInvFun hf y) = y := by
  simpa [bijOnInvFun, hy] using Classical.choose_spec (hf.surjOn hy)

theorem bijOnInvFun_apply {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) {x : α} (hx : x ∈ s) :
    bijOnInvFun hf (f x) = x :=
  have h2 := bijOnInvFun_spec hf (hf.mapsTo hx)
  hf.injOn h2.1 hx h2.2

theorem bijOnInvFun_bijOn {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) :
    Set.BijOn (bijOnInvFun hf) t s :=
  ⟨fun _ hy => (bijOnInvFun_spec hf hy).1,
   fun _ hy1 _ hy2 h => by rw [← (bijOnInvFun_spec hf hy1).2, ← (bijOnInvFun_spec hf hy2).2, h],
   fun x hx => ⟨f x, hf.mapsTo hx, bijOnInvFun_apply hf hx⟩⟩

end Kepler.Text
end
