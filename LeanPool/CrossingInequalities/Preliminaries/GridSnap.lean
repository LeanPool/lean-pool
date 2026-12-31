/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.GraphMinor.GridForcing.PlanarGridSnap
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.Contraction
public import LeanPool.CrossingInequalities.Preliminaries.Grid
public import LeanPool.CrossingInequalities.Preliminaries.PlaneDrawing

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-!
# From disjoint plane arcs to a minor of a rectangular grid

Trim each arc outside small vertex squares, then discretize in the supremum metric.
The squares and chains of nearby grid points define disjoint connected branch sets.
-/

@[expose] public section

namespace SimpleGraph

open Complex Set

section PlanarGridSnap

private def cDist (z w : ℂ) : ℝ :=
  max |z.re - w.re| |z.im - w.im|

private lemma cDist_nonneg (z w : ℂ) : 0 ≤ cDist z w :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private lemma cDist_comm (z w : ℂ) : cDist z w = cDist w z := by
  simp only [cDist, abs_sub_comm]

private lemma cDist_triangle (x y z : ℂ) : cDist x z ≤ cDist x y + cDist y z := by
  simp only [cDist, max_le_iff]
  refine ⟨?_, ?_⟩
  · calc |x.re - z.re| ≤ |x.re - y.re| + |y.re - z.re| := abs_sub_le _ _ _
      _ ≤ max |x.re - y.re| |x.im - y.im| + max |y.re - z.re| |y.im - z.im| :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |x.im - z.im| ≤ |x.im - y.im| + |y.im - z.im| := abs_sub_le _ _ _
      _ ≤ max |x.re - y.re| |x.im - y.im| + max |y.re - z.re| |y.im - z.im| :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma cDist_eq_zero_iff {z w : ℂ} : cDist z w = 0 ↔ z = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [cDist]⟩
  have h1 : |z.re - w.re| ≤ 0 := h ▸ le_max_left _ _
  have h2 : |z.im - w.im| ≤ 0 := h ▸ le_max_right _ _
  have hr : z.re = w.re := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have hi : z.im = w.im := sub_eq_zero.mp (abs_nonpos_iff.mp h2)
  exact Complex.ext hr hi

private lemma cDist_pos_of_ne {z w : ℂ} (h : z ≠ w) : 0 < cDist z w :=
  lt_of_le_of_ne (cDist_nonneg z w) (fun heq ↦ h (cDist_eq_zero_iff.mp heq.symm))

private lemma continuous_cDist : Continuous (fun p : ℂ × ℂ ↦ cDist p.1 p.2) := by
  unfold cDist
  exact ((Complex.continuous_re.comp continuous_fst).sub
      (Complex.continuous_re.comp continuous_snd)).abs.max
    ((Complex.continuous_im.comp continuous_fst).sub
      (Complex.continuous_im.comp continuous_snd)).abs

private lemma exists_pos_le_cDist_of_disjoint_compact {K L : Set ℂ}
    (hK : IsCompact K) (hL : IsCompact L) (hdisj : Disjoint K L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ w ∈ L, δ ≤ cDist z w := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨1, one_pos, fun _ _ _ h ↦ h.elim⟩
  obtain ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, hmin⟩ :=
    (hK.prod hL).exists_isMinOn (hKne.prod hLne) continuous_cDist.continuousOn
  have hne : z₀ ≠ w₀ := fun h ↦ Set.disjoint_left.mp hdisj hz₀ (h ▸ hw₀)
  refine ⟨cDist z₀ w₀, cDist_pos_of_ne hne, fun z hz w hw ↦ ?_⟩
  exact hmin (Set.mk_mem_prod hz hw)

private lemma exists_bound_of_compact {K : Set ℂ} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, |z.re| ≤ M ∧ |z.im| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  have hcont : Continuous (fun z : ℂ ↦ cDist z 0) :=
    continuous_cDist.comp (continuous_id.prodMk continuous_const)
  obtain ⟨z₀, -, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  refine ⟨cDist z₀ 0, cDist_nonneg z₀ 0, fun z hz ↦ ?_⟩
  have hle : cDist z 0 ≤ cDist z₀ 0 := hmax hz
  have h1 : |z.re| ≤ cDist z₀ 0 := by
    simpa [cDist] using le_trans (le_max_left |z.re - (0 : ℂ).re| |z.im - (0 : ℂ).im|) hle
  have h2 : |z.im| ≤ cDist z₀ 0 := by
    simpa [cDist] using le_trans (le_max_right |z.re - (0 : ℂ).re| |z.im - (0 : ℂ).im|) hle
  exact ⟨h1, h2⟩

/-! ### Grid rectangle and L-shape 4-connectivity -/

private lemma rectGrid_step_fst {R : ℕ} {a b j : Fin R} (h : a.val + 1 = b.val) :
    (Combinatorics.Grid.rectGridGraph R R).Adj (a, j) (b, j) := by
  rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]
  dsimp only
  omega

private lemma rectGrid_step_snd {R : ℕ} {i a b : Fin R} (h : a.val + 1 = b.val) :
    (Combinatorics.Grid.rectGridGraph R R).Adj (i, a) (i, b) := by
  rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]
  dsimp only
  omega

private lemma rectGrid_walk_fst_le {R : ℕ} {S : Set (Fin R × Fin R)} {j : Fin R}
    {a b : Fin R} (hab : a.val ≤ b.val)
    (hmem : ∀ k : Fin R, a.val ≤ k.val → k.val ≤ b.val → (k, j) ∈ S) :
    ((Combinatorics.Grid.rectGridGraph R R).induce S).Reachable
      ⟨(a, j), hmem a le_rfl hab⟩ ⟨(b, j), hmem b hab le_rfl⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact Reachable.refl _
  | succ d ih =>
    let a' : Fin R := ⟨a.val + 1, by omega⟩
    have ha' : a'.val ≤ b.val := by dsimp [a']; omega
    have hstep : ((Combinatorics.Grid.rectGridGraph R R).induce S).Adj
        ⟨(a, j), hmem a le_rfl hab⟩ ⟨(a', j), hmem a' (by dsimp [a']; omega) ha'⟩ :=
      rectGrid_step_fst (by dsimp [a'])
    have hrest := ih ha'
      (fun k h1 h2 ↦ hmem k (by dsimp [a'] at h1; omega) h2) (by dsimp [a']; omega)
    exact hstep.reachable.trans hrest

private lemma rectGrid_walk_snd_le {R : ℕ} {S : Set (Fin R × Fin R)} {i : Fin R}
    {a b : Fin R} (hab : a.val ≤ b.val)
    (hmem : ∀ k : Fin R, a.val ≤ k.val → k.val ≤ b.val → (i, k) ∈ S) :
    ((Combinatorics.Grid.rectGridGraph R R).induce S).Reachable
      ⟨(i, a), hmem a le_rfl hab⟩ ⟨(i, b), hmem b hab le_rfl⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact Reachable.refl _
  | succ d ih =>
    let a' : Fin R := ⟨a.val + 1, by omega⟩
    have ha' : a'.val ≤ b.val := by dsimp [a']; omega
    have hstep : ((Combinatorics.Grid.rectGridGraph R R).induce S).Adj
        ⟨(i, a), hmem a le_rfl hab⟩ ⟨(i, a'), hmem a' (by dsimp [a']; omega) ha'⟩ :=
      rectGrid_step_snd (by dsimp [a'])
    have hrest := ih ha'
      (fun k h1 h2 ↦ hmem k (by dsimp [a'] at h1; omega) h2) (by dsimp [a']; omega)
    exact hstep.reachable.trans hrest

private lemma rectGrid_walk_fst {R : ℕ} {S : Set (Fin R × Fin R)} {j : Fin R}
    {a b : Fin R} (ha : (a, j) ∈ S) (hb : (b, j) ∈ S)
    (hmem : ∀ k : Fin R, min a.val b.val ≤ k.val →
      k.val ≤ max a.val b.val → (k, j) ∈ S) :
    ((Combinatorics.Grid.rectGridGraph R R).induce S).Reachable
      ⟨(a, j), ha⟩ ⟨(b, j), hb⟩ := by
  rcases le_total a.val b.val with hab | hba
  · exact rectGrid_walk_fst_le hab (fun k h1 h2 ↦
      hmem k (by rwa [min_eq_left hab]) (by rwa [max_eq_right hab]))
  · exact (rectGrid_walk_fst_le hba (fun k h1 h2 ↦
      hmem k (by rwa [min_eq_right hba]) (by rwa [max_eq_left hba]))).symm

private lemma rectGrid_walk_snd {R : ℕ} {S : Set (Fin R × Fin R)} {i : Fin R}
    {a b : Fin R} (ha : (i, a) ∈ S) (hb : (i, b) ∈ S)
    (hmem : ∀ k : Fin R, min a.val b.val ≤ k.val →
      k.val ≤ max a.val b.val → (i, k) ∈ S) :
    ((Combinatorics.Grid.rectGridGraph R R).induce S).Reachable
      ⟨(i, a), ha⟩ ⟨(i, b), hb⟩ := by
  rcases le_total a.val b.val with hab | hba
  · exact rectGrid_walk_snd_le hab (fun k h1 h2 ↦
      hmem k (by rwa [min_eq_left hab]) (by rwa [max_eq_right hab]))
  · exact (rectGrid_walk_snd_le hba (fun k h1 h2 ↦
      hmem k (by rwa [min_eq_right hba]) (by rwa [max_eq_left hba]))).symm

private def IsIntervalFin {R : ℕ} (I : Set (Fin R)) : Prop :=
  ∀ a b k : Fin R, a ∈ I → b ∈ I → a.val ≤ k.val → k.val ≤ b.val → k ∈ I

private lemma isIntervalFin_real_Ioo {R : ℕ} (x₀ η a b : ℝ) (hη : 0 < η) :
    IsIntervalFin {i : Fin R |
      a < x₀ + (i.val : ℝ) * η ∧ x₀ + (i.val : ℝ) * η < b} := by
  intro i₁ i₂ k h₁ h₂ hk1 hk2
  have hk1' : (i₁.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk1
  have hk2' : (k.val : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast hk2
  exact ⟨h₁.1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hk1' hη.le) x₀),
    (add_le_add_right (mul_le_mul_of_nonneg_right hk2' hη.le) x₀).trans_lt h₂.2⟩

private lemma preconnected_rect {R : ℕ} {Ix Iy : Set (Fin R)}
    (hIx : IsIntervalFin Ix) (hIy : IsIntervalFin Iy) :
    ((Combinatorics.Grid.rectGridGraph R R).induce (Ix ×ˢ Iy)).Preconnected := by
  intro ⟨⟨i₁, j₁⟩, hi₁, hj₁⟩ ⟨⟨i₂, j₂⟩, hi₂, hj₂⟩
  have h1mem : (i₁, j₁) ∈ Ix ×ˢ Iy := ⟨hi₁, hj₁⟩
  have h2mem : (i₂, j₂) ∈ Ix ×ˢ Iy := ⟨hi₂, hj₂⟩
  have hmid : (i₂, j₁) ∈ Ix ×ˢ Iy := ⟨hi₂, hj₁⟩
  have h1 : ((Combinatorics.Grid.rectGridGraph R R).induce (Ix ×ˢ Iy)).Reachable
      ⟨(i₁, j₁), h1mem⟩ ⟨(i₂, j₁), hmid⟩ :=
    rectGrid_walk_fst h1mem hmid fun k hk1 hk2 ↦ by
      rcases le_total i₁.val i₂.val with h | h
      · rw [min_eq_left h] at hk1; rw [max_eq_right h] at hk2
        exact ⟨hIx i₁ i₂ k hi₁ hi₂ hk1 hk2, hj₁⟩
      · rw [min_eq_right h] at hk1; rw [max_eq_left h] at hk2
        exact ⟨hIx i₂ i₁ k hi₂ hi₁ hk1 hk2, hj₁⟩
  have h2 : ((Combinatorics.Grid.rectGridGraph R R).induce (Ix ×ˢ Iy)).Reachable
      ⟨(i₂, j₁), hmid⟩ ⟨(i₂, j₂), h2mem⟩ :=
    rectGrid_walk_snd hmid h2mem fun k hk1 hk2 ↦ by
      rcases le_total j₁.val j₂.val with h | h
      · rw [min_eq_left h] at hk1; rw [max_eq_right h] at hk2
        exact ⟨hi₂, hIy j₁ j₂ k hj₁ hj₂ hk1 hk2⟩
      · rw [min_eq_right h] at hk1; rw [max_eq_left h] at hk2
        exact ⟨hi₂, hIy j₂ j₁ k hj₂ hj₁ hk1 hk2⟩
  exact h1.trans h2

private lemma preconnected_rect_sdiff_wide_rect {R : ℕ} {Ix Iy Jx Jy : Set (Fin R)}
    (hIx : IsIntervalFin Ix) (hIy : IsIntervalFin Iy)
    (hJx : IsIntervalFin (Ix \ Jx)) (hJy : IsIntervalFin (Iy \ Jy)) :
    ((Combinatorics.Grid.rectGridGraph R R).induce ((Ix ×ˢ Iy) \ (Jx ×ˢ Jy))).Preconnected := by
  set S := (Ix ×ˢ Iy) \ (Jx ×ˢ Jy)
  have hS_iff : ∀ p : Fin R × Fin R,
      p ∈ S ↔ p.1 ∈ Ix ∧ p.2 ∈ Iy ∧ (p.1 ∉ Jx ∨ p.2 ∉ Jy) := by
    intro p
    simp only [S, Set.mem_sdiff, Set.mem_prod, not_and_or]
    tauto
  have hrect_reach : ∀ {A B : Set (Fin R)},
      IsIntervalFin A → IsIntervalFin B → ∀ (hsub : A ×ˢ B ⊆ S),
      ∀ {p q : Fin R × Fin R} (hp : p ∈ A ×ˢ B) (hq : q ∈ A ×ˢ B),
        ((Combinatorics.Grid.rectGridGraph R R).induce S).Reachable
          ⟨p, hsub hp⟩ ⟨q, hsub hq⟩ := by
    intro A B hA hB hsub p q hp hq
    obtain ⟨w⟩ := preconnected_rect hA hB ⟨p, hp⟩ ⟨q, hq⟩
    let φ : (Combinatorics.Grid.rectGridGraph R R).induce (A ×ˢ B) →g
        (Combinatorics.Grid.rectGridGraph R R).induce S :=
      { toFun := fun x ↦ ⟨x.val, hsub x.property⟩, map_rel' := fun h ↦ h }
    exact ⟨w.map φ⟩
  have hsub1 : (Ix \ Jx) ×ˢ Iy ⊆ S :=
    fun p hp ↦ (hS_iff p).mpr ⟨hp.1.1, hp.2, Or.inl hp.1.2⟩
  have hsub2 : Ix ×ˢ (Iy \ Jy) ⊆ S :=
    fun p hp ↦ (hS_iff p).mpr ⟨hp.1, hp.2.1, Or.inr hp.2.2⟩
  intro ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨hp1, hp2, hp3⟩ := (hS_iff p).mp hp
  obtain ⟨hq1, hq2, hq3⟩ := (hS_iff q).mp hq
  rcases hp3 with hpx | hpy <;> rcases hq3 with hqx | hqy
  · exact hrect_reach hJx hIy hsub1 ⟨⟨hp1, hpx⟩, hp2⟩ ⟨⟨hq1, hqx⟩, hq2⟩
  · have hmid : (p.1, q.2) ∈ (Ix \ Jx) ×ˢ Iy := ⟨⟨hp1, hpx⟩, hq2⟩
    have hmid2 : (p.1, q.2) ∈ Ix ×ˢ (Iy \ Jy) := ⟨hp1, ⟨hq2, hqy⟩⟩
    exact (hrect_reach hJx hIy hsub1 ⟨⟨hp1, hpx⟩, hp2⟩ hmid).trans
      (hrect_reach hIx hJy hsub2 hmid2 ⟨hq1, ⟨hq2, hqy⟩⟩)
  · have hmid : (q.1, p.2) ∈ Ix ×ˢ (Iy \ Jy) := ⟨hq1, ⟨hp2, hpy⟩⟩
    have hmid2 : (q.1, p.2) ∈ (Ix \ Jx) ×ˢ Iy := ⟨⟨hq1, hqx⟩, hp2⟩
    exact (hrect_reach hIx hJy hsub2 ⟨hp1, ⟨hp2, hpy⟩⟩ hmid).trans
      (hrect_reach hJx hIy hsub1 hmid2 ⟨⟨hq1, hqx⟩, hq2⟩)
  · exact hrect_reach hIx hJy hsub2 ⟨hp1, ⟨hp2, hpy⟩⟩ ⟨hq1, ⟨hq2, hqy⟩⟩

private lemma isIntervalFin_sdiff_of_wider {R : ℕ} {x₀ η a₁ b₁ a₂ b₂ : ℝ}
    (hη : 0 < η) (hwider : b₁ - a₁ ≤ b₂ - a₂) :
    IsIntervalFin
      ({i : Fin R | a₁ < x₀ + (i.val : ℝ) * η ∧ x₀ + (i.val : ℝ) * η < b₁} \
       {i : Fin R | a₂ < x₀ + (i.val : ℝ) * η ∧ x₀ + (i.val : ℝ) * η < b₂}) := by
  intro i₁ i₂ k h₁ h₂ hk1 hk2
  have hmem :=
    isIntervalFin_real_Ioo (R := R) x₀ η a₁ b₁ hη i₁ i₂ k h₁.1 h₂.1 hk1 hk2
  refine ⟨hmem, fun hkJ ↦ ?_⟩
  have hk1' : (i₁.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk1
  have hk2' : (k.val : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast hk2
  have h1le : x₀ + (i₁.val : ℝ) * η ≤ x₀ + (k.val : ℝ) * η :=
    add_le_add_right (mul_le_mul_of_nonneg_right hk1' hη.le) x₀
  have h2le : x₀ + (k.val : ℝ) * η ≤ x₀ + (i₂.val : ℝ) * η :=
    add_le_add_right (mul_le_mul_of_nonneg_right hk2' hη.le) x₀
  have h1not :
      ¬ (a₂ < x₀ + (i₁.val : ℝ) * η ∧ x₀ + (i₁.val : ℝ) * η < b₂) := h₁.2
  have h2not :
      ¬ (a₂ < x₀ + (i₂.val : ℝ) * η ∧ x₀ + (i₂.val : ℝ) * η < b₂) := h₂.2
  have h1a : x₀ + (i₁.val : ℝ) * η ≤ a₂ := by
    by_contra hgt; push Not at hgt
    exact h1not ⟨hgt, lt_of_le_of_lt h1le hkJ.2⟩
  have h2b : b₂ ≤ x₀ + (i₂.val : ℝ) * η := by
    by_contra hlt; push Not at hlt
    exact h2not ⟨lt_of_lt_of_le hkJ.1 h2le, hlt⟩
  linarith [h₁.1.1, h₂.1.2]

private lemma exists_grid_idx_in_Ioo {R : ℕ} {x₀ η a b : ℝ} (hη : 0 < η)
    (ha : x₀ ≤ a) (hb : b ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η) (hgap : η < b - a) :
    ∃ i : Fin R, a < x₀ + (i.val : ℝ) * η ∧ x₀ + (i.val : ℝ) * η < b := by
  have hRpos : 0 < R := by
    by_contra hR
    have hR0 : R = 0 := by omega
    subst hR0
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero] at hb
    linarith
  let n : ℕ := Nat.floor ((a - x₀) / η) + 1
  have ha0 : 0 ≤ (a - x₀) / η := div_nonneg (by linarith) hη.le
  have hlt1 : (a - x₀) / η < (n : ℝ) := by
    dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
  have hle2 : (n : ℝ) ≤ (a - x₀) / η + 1 := by
    dsimp [n]; push_cast
    linarith [Nat.floor_le ha0]
  have hlow : a < x₀ + (n : ℝ) * η := by
    have := (div_lt_iff₀ hη).mp hlt1
    linarith
  have hhigh : x₀ + (n : ℝ) * η < b := by
    have h1 : (n : ℝ) * η ≤ a - x₀ + η := by
      have := mul_le_mul_of_nonneg_right hle2 hη.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hη.ne'] at this
      exact this
    linarith
  have hn_lt : n < R := by
    by_contra hge
    have hge' : R - 1 ≤ n := by omega
    have hgeR : ((R - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge'
    have := add_le_add_right (mul_le_mul_of_nonneg_right hgeR hη.le) x₀
    linarith
  exact ⟨⟨n, hn_lt⟩, hlow, hhigh⟩

private lemma exists_grid_idx_le_and_succ_ge {R : ℕ} {x₀ η c : ℝ} (hη : 0 < η)
    (hlow : x₀ < c) (hhigh : c ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η) :
    ∃ i : Fin R, ∃ _ : i.val + 1 < R,
      c - η ≤ x₀ + (i.val : ℝ) * η ∧ x₀ + (i.val : ℝ) * η < c ∧
      c ≤ x₀ + ((i.val + 1 : ℕ) : ℝ) * η := by
  have hRpos : 0 < R := by
    by_contra hR
    have hR0 : R = 0 := by omega
    subst hR0
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero] at hhigh
    linarith
  let t : ℝ := (c - x₀) / η
  have htpos : 0 < t := div_pos (by linarith) hη
  let k : ℕ := Nat.ceil t - 1
  have hceil_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    linarith)
  have hk_add : k + 1 = Nat.ceil t := Nat.sub_add_cancel hceil_pos
  have hk_lt_t : (k : ℝ) < t := by
    have h1 : (k : ℝ) + 1 = (Nat.ceil t : ℝ) := by exact_mod_cast hk_add
    have h2 : (Nat.ceil t : ℝ) < t + 1 := Nat.ceil_lt_add_one htpos.le
    linarith
  have ht_le_succ : t ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [hk_add]; exact Nat.le_ceil t
  have hk_ge : t - 1 ≤ (k : ℝ) := by
    have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    linarith
  have hsucc_lt : k + 1 < R := by
    have htle : t ≤ ((R - 1 : ℕ) : ℝ) := by
      dsimp [t]; rw [div_le_iff₀ hη]; linarith
    have hcl : Nat.ceil t ≤ R - 1 := Nat.ceil_le.mpr htle
    omega
  refine ⟨⟨k, by omega⟩, hsucc_lt, ?_, ?_, ?_⟩
  · have h1 : (t - 1) * η ≤ (k : ℝ) * η := mul_le_mul_of_nonneg_right hk_ge hη.le
    have h2 : t * η = c - x₀ := div_mul_cancel₀ _ hη.ne'
    linarith only [h1, h2]
  · have h1 : (k : ℝ) * η < t * η := mul_lt_mul_of_pos_right hk_lt_t hη
    have h2 : t * η = c - x₀ := div_mul_cancel₀ _ hη.ne'
    linarith
  · have h1 : t * η ≤ ((k + 1 : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_right ht_le_succ hη.le
    have h2 : t * η = c - x₀ := div_mul_cancel₀ _ hη.ne'
    linarith

private lemma exists_grid_idx_gt_and_pred_le {R : ℕ} {x₀ η c : ℝ} (hη : 0 < η)
    (hlow : x₀ ≤ c) (hhigh : c < x₀ + ((R - 1 : ℕ) : ℝ) * η) :
    ∃ i : Fin R, ∃ _ : i.val + 1 < R,
      x₀ + (i.val : ℝ) * η ≤ c ∧
      c < x₀ + ((i.val + 1 : ℕ) : ℝ) * η ∧
      x₀ + ((i.val + 1 : ℕ) : ℝ) * η ≤ c + η := by
  have hRpos : 0 < R := by
    by_contra hR
    have hR0 : R = 0 := by omega
    subst hR0
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero] at hhigh
    linarith
  let t : ℝ := (c - x₀) / η
  have htnn : 0 ≤ t := div_nonneg (by linarith) hη.le
  let k : ℕ := Nat.floor t
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le htnn
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hsucc_lt : k + 1 < R := by
    have htlt : t < ((R - 1 : ℕ) : ℝ) := by
      dsimp [t]; rw [div_lt_iff₀ hη]; linarith
    have hfl : k < R - 1 := by
      by_contra hge
      have hge' : ((R - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show R - 1 ≤ k by omega)
      linarith
    omega
  refine ⟨⟨k, by omega⟩, hsucc_lt, ?_, ?_, ?_⟩
  · have h1 : (k : ℝ) * η ≤ t * η := mul_le_mul_of_nonneg_right hk_le hη.le
    have h2 : t * η = c - x₀ := div_mul_cancel₀ _ hη.ne'
    linarith
  · have h1 : t * η < ((k : ℝ) + 1) * η := mul_lt_mul_of_pos_right ht_lt hη
    have h2 : t * η = c - x₀ := div_mul_cancel₀ _ hη.ne'
    have h3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [h3]; linarith only [h1, h2]
  · have h1 : (k : ℝ) * η ≤ t * η := mul_le_mul_of_nonneg_right hk_le hη.le
    have h2 : t * η = c - x₀ := div_mul_cancel₀ _ hη.ne'
    have h3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [h3]; linarith only [h1, h2]

/-! ### Trimmed edge arcs outside open vertex squares -/

private lemma exists_trimmed_arc {u v : ℂ} (γ : _root_.Path u v) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (huv : 2 * r₀ < cDist u v) :
    ∃ (t₁ t₂ : unitInterval),
      t₁ < t₂ ∧ (0 : unitInterval) < t₁ ∧ t₂ < (1 : unitInterval) ∧
      cDist (γ t₁) u = r₀ ∧ cDist (γ t₂) v = r₀ ∧
      (∀ t ∈ Set.Icc t₁ t₂, r₀ ≤ cDist (γ t) u ∧ r₀ ≤ cDist (γ t) v) := by
  have hcont_u : Continuous (fun t : unitInterval ↦ cDist (γ t) u) :=
    continuous_cDist.comp (γ.continuous.prodMk continuous_const)
  have hcont_v : Continuous (fun t : unitInterval ↦ cDist (γ t) v) :=
    continuous_cDist.comp (γ.continuous.prodMk continuous_const)
  let S₁ : Set unitInterval := {t | cDist (γ t) u ≤ r₀}
  have hS₁_closed : IsClosed S₁ := isClosed_le hcont_u continuous_const
  have h0S₁ : (0 : unitInterval) ∈ S₁ := by simp [S₁, cDist, hr₀.le]
  have h1notS₁ : (1 : unitInterval) ∉ S₁ := by
    intro h; simp only [S₁, Set.mem_ofPred_eq, γ.target] at h
    rw [cDist_comm] at h; linarith
  have hS₁_ne : S₁.Nonempty := ⟨0, h0S₁⟩
  obtain ⟨t₁, ht₁S₁, ht₁max⟩ :=
    hS₁_closed.isCompact.exists_isMaxOn hS₁_ne continuous_id.continuousOn
  have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne t₁.property.2 (fun h ↦ h1notS₁ (h ▸ ht₁S₁))
  have ht₁_gt : ∀ t : unitInterval, t₁ < t → r₀ < cDist (γ t) u := by
    intro t ht
    by_contra hle; push Not at hle
    exact not_le_of_gt ht (ht₁max hle)
  have ht₁_eq : cDist (γ t₁) u = r₀ := by
    apply le_antisymm ht₁S₁
    by_contra hlt; push Not at hlt
    have hopen : IsOpen {t : unitInterval | cDist (γ t) u < r₀} :=
      isOpen_lt hcont_u continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen t₁ hlt
    let δ : ℝ := min (ε / 2) ((1 - (t₁ : ℝ)) / 2)
    have ht1_lt1R : (t₁ : ℝ) < 1 := ht₁_lt1
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    let t' : unitInterval := ⟨(t₁ : ℝ) + δ, by linarith [t₁.property.1],
      by have : δ ≤ (1 - (t₁ : ℝ)) / 2 := min_le_right _ _; linarith⟩
    have ht'_gt : t₁ < t' := by
      change (t₁ : ℝ) < (t₁ : ℝ) + δ; linarith
    have ht'_ball : t' ∈ Metric.ball t₁ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : δ ≤ ε / 2 := min_le_left _ _
      simp only [t', add_sub_cancel_left, abs_of_pos hδpos]
      linarith
    have hlt' : cDist (γ t') u < r₀ := hball ht'_ball
    exact not_lt_of_gt (ht₁_gt t' ht'_gt) hlt'
  have h0_lt_t₁ : (0 : unitInterval) < t₁ := by
    apply lt_of_le_of_ne t₁.property.1
    intro h0
    have h0' : (0 : unitInterval) = t₁ := Subtype.ext h0
    have h1 : γ t₁ = u := by rw [← h0', γ.source]
    rw [h1] at ht₁_eq
    simp [cDist] at ht₁_eq
    linarith
  let S₂ : Set unitInterval := {t | t₁ ≤ t ∧ cDist (γ t) v ≤ r₀}
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hcont_v continuous_const)
  have h1S₂ : (1 : unitInterval) ∈ S₂ := ⟨t₁.property.2, by simp [cDist, hr₀.le]⟩
  have ht₁notS₂ : t₁ ∉ S₂ := by
    intro h
    have htri := cDist_triangle u (γ t₁) v
    rw [cDist_comm u (γ t₁), ht₁_eq] at htri
    linarith [h.2]
  obtain ⟨t₂, ht₂S₂, ht₂min⟩ :=
    hS₂_closed.isCompact.exists_isMinOn ⟨1, h1S₂⟩ continuous_id.continuousOn
  have ht₁_lt_t₂ : t₁ < t₂ :=
    lt_of_le_of_ne ht₂S₂.1 (fun h ↦ ht₁notS₂ (h ▸ ht₂S₂))
  have ht₂_lt : ∀ t : unitInterval, t₁ ≤ t → t < t₂ → r₀ < cDist (γ t) v := by
    intro t ht1 ht2
    by_contra hle; push Not at hle
    exact not_le_of_gt ht2 (ht₂min ⟨ht1, hle⟩)
  have ht₂_eq : cDist (γ t₂) v = r₀ := by
    apply le_antisymm ht₂S₂.2
    by_contra hlt; push Not at hlt
    have hopen : IsOpen {t : unitInterval | cDist (γ t) v < r₀} :=
      isOpen_lt hcont_v continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen t₂ hlt
    let δ : ℝ := min (ε / 2) (((t₂ : ℝ) - (t₁ : ℝ)) / 2)
    have ht12R : (t₁ : ℝ) < (t₂ : ℝ) := ht₁_lt_t₂
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    let t' : unitInterval := ⟨(t₂ : ℝ) - δ,
      by have : δ ≤ ((t₂ : ℝ) - (t₁ : ℝ)) / 2 := min_le_right _ _; linarith [t₁.property.1],
      by linarith [t₂.property.2]⟩
    have ht'_lt : t' < t₂ := by change (t₂ : ℝ) - δ < (t₂ : ℝ); linarith
    have ht1_le_t' : t₁ ≤ t' := by
      change (t₁ : ℝ) ≤ (t₂ : ℝ) - δ
      have : δ ≤ ((t₂ : ℝ) - (t₁ : ℝ)) / 2 := min_le_right _ _; linarith
    have ht'_ball : t' ∈ Metric.ball t₂ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : δ ≤ ε / 2 := min_le_left _ _
      simp only [t', sub_sub_cancel_left, abs_neg, abs_of_pos hδpos]
      linarith
    have hlt' : cDist (γ t') v < r₀ := hball ht'_ball
    exact not_lt_of_gt (ht₂_lt t' ht1_le_t' ht'_lt) hlt'
  have ht₂_lt1 : t₂ < (1 : unitInterval) := by
    apply lt_of_le_of_ne t₂.property.2
    intro h1
    have h1' : t₂ = (1 : unitInterval) := Subtype.ext h1
    have h2 : γ t₂ = v := by rw [h1', γ.target]
    rw [h2] at ht₂_eq
    simp [cDist] at ht₂_eq
    linarith
  refine ⟨t₁, t₂, ht₁_lt_t₂, h0_lt_t₁, ht₂_lt1, ht₁_eq, ht₂_eq,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact ht₁_eq.ge
    · exact (ht₁_gt t hlt).le
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ht₂_eq.ge
    · exact (ht₂_lt t ht.1 hlt).le

/-! ### Geometric grid-snapping helpers -/

private def gridPt {R : ℕ} (x₀ η : ℝ) (g : Fin R × Fin R) : ℂ :=
  ⟨x₀ + (g.1.val : ℝ) * η, x₀ + (g.2.val : ℝ) * η⟩

private lemma snap_localCluster_nonempty {n R : ℕ} {ν : Fin n → ℂ} {x₀ η r₀ M : ℝ}
    (hη_pos : 0 < η) (h10η : 10 * η ≤ r₀)
    (hx₀ : x₀ = -(M + 10 * η)) (hR_bound : M + 10 * η ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η)
    (hr₀_pair : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ → 3 * r₀ ≤ cDist (ν w₁) (ν w₂))
    {z : ℂ} (hzre : |z.re| ≤ M) (hzim : |z.im| ≤ M)
    (hz_out : ∀ w : Fin n, r₀ ≤ cDist z (ν w)) :
    ∃ g : Fin R × Fin R,
      (∀ w : Fin n, ¬ cDist (gridPt x₀ η g) (ν w) < r₀) ∧
      cDist (gridPt x₀ η g) z < 2 * η := by
  have hzre1 : -M ≤ z.re := (abs_le.mp hzre).1
  have hzre2 : z.re ≤ M := (abs_le.mp hzre).2
  have hzim1 : -M ≤ z.im := (abs_le.mp hzim).1
  have hzim2 : z.im ≤ M := (abs_le.mp hzim).2
  by_cases hnear : ∃ w : Fin n, cDist z (ν w) < r₀ + 2 * η
  · obtain ⟨w₀, hw₀⟩ := hnear
    have hout : r₀ ≤ cDist z (ν w₀) := hz_out w₀
    have hother : ∀ w : Fin n, w ≠ w₀ →
        ∀ g : Fin R × Fin R, cDist (gridPt x₀ η g) z < 2 * η →
          ¬ cDist (gridPt x₀ η g) (ν w) < r₀ := by
      intro w hne g hgz hgB
      have h1 := cDist_triangle (ν w) (gridPt x₀ η g) z
      have h2 := cDist_triangle (ν w) z (ν w₀)
      rw [cDist_comm (ν w) (gridPt x₀ η g)] at h1
      have h3 := hr₀_pair w w₀ hne
      linarith
    rcases le_max_iff.mp hout with hre_out | him_out
    · obtain ⟨j, hj1, hj2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
        (a := z.im - 2 * η) (b := z.im + 2 * η) (by linarith) (by linarith) (by linarith)
      rcases le_abs.mp hre_out with hpos | hneg
      · obtain ⟨i, hi1, hi2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
          (a := z.re) (b := z.re + 2 * η) (by linarith) (by linarith) (by linarith)
        have hd : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
          simp only [cDist, gridPt, max_lt_iff, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        refine ⟨(i, j), fun w hgB ↦ ?_, hd⟩
        by_cases hw : w = w₀
        · subst hw
          have hreB : |(x₀ + (i.val : ℝ) * η) - (ν w).re| < r₀ :=
            lt_of_le_of_lt (le_max_left _ _) hgB
          linarith [(abs_lt.mp hreB).2]
        · exact hother w hw (i, j) hd hgB
      · obtain ⟨i, hi1, hi2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
          (a := z.re - 2 * η) (b := z.re) (by linarith) (by linarith) (by linarith)
        have hd : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
          simp only [cDist, gridPt, max_lt_iff, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        refine ⟨(i, j), fun w hgB ↦ ?_, hd⟩
        by_cases hw : w = w₀
        · subst hw
          have hreB : |(x₀ + (i.val : ℝ) * η) - (ν w).re| < r₀ :=
            lt_of_le_of_lt (le_max_left _ _) hgB
          linarith [(abs_lt.mp hreB).1]
        · exact hother w hw (i, j) hd hgB
    · obtain ⟨i, hi1, hi2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
        (a := z.re - 2 * η) (b := z.re + 2 * η) (by linarith) (by linarith) (by linarith)
      rcases le_abs.mp him_out with hpos | hneg
      · obtain ⟨j, hj1, hj2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
          (a := z.im) (b := z.im + 2 * η) (by linarith) (by linarith) (by linarith)
        have hd : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
          simp only [cDist, gridPt, max_lt_iff, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        refine ⟨(i, j), fun w hgB ↦ ?_, hd⟩
        by_cases hw : w = w₀
        · subst hw
          have himB : |(x₀ + (j.val : ℝ) * η) - (ν w).im| < r₀ :=
            lt_of_le_of_lt (le_max_right _ _) hgB
          linarith [(abs_lt.mp himB).2]
        · exact hother w hw (i, j) hd hgB
      · obtain ⟨j, hj1, hj2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
          (a := z.im - 2 * η) (b := z.im) (by linarith) (by linarith) (by linarith)
        have hd : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
          simp only [cDist, gridPt, max_lt_iff, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        refine ⟨(i, j), fun w hgB ↦ ?_, hd⟩
        by_cases hw : w = w₀
        · subst hw
          have himB : |(x₀ + (j.val : ℝ) * η) - (ν w).im| < r₀ :=
            lt_of_le_of_lt (le_max_right _ _) hgB
          linarith [(abs_lt.mp himB).1]
        · exact hother w hw (i, j) hd hgB
  · push Not at hnear
    obtain ⟨i, hi1, hi2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
      (a := z.re - 2 * η) (b := z.re + 2 * η) (by linarith) (by linarith) (by linarith)
    obtain ⟨j, hj1, hj2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
      (a := z.im - 2 * η) (b := z.im + 2 * η) (by linarith) (by linarith) (by linarith)
    have hd : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
      simp only [cDist, gridPt, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨(i, j), fun w hgB ↦ ?_, hd⟩
    have htri := cDist_triangle z (gridPt x₀ η (i, j)) (ν w)
    rw [cDist_comm z (gridPt x₀ η (i, j))] at htri
    linarith [hnear w]

private lemma snap_localCluster_preconnected {n R : ℕ} {ν : Fin n → ℂ} {x₀ η r₀ : ℝ}
    (hη_pos : 0 < η) (h10η : 10 * η ≤ r₀)
    (hr₀_pair : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ → 3 * r₀ ≤ cDist (ν w₁) (ν w₂))
    (z : ℂ) :
    ((Combinatorics.Grid.rectGridGraph R R).induce
      {g : Fin R × Fin R |
        (∀ w : Fin n, ¬ cDist (gridPt x₀ η g) (ν w) < r₀) ∧
        cDist (gridPt x₀ η g) z < 2 * η}).Preconnected := by
  let Ix : Set (Fin R) :=
    {i | z.re - 2 * η < x₀ + (i.val : ℝ) * η ∧ x₀ + (i.val : ℝ) * η < z.re + 2 * η}
  let Iy : Set (Fin R) :=
    {j | z.im - 2 * η < x₀ + (j.val : ℝ) * η ∧ x₀ + (j.val : ℝ) * η < z.im + 2 * η}
  have hSz : {g : Fin R × Fin R | cDist (gridPt x₀ η g) z < 2 * η} = Ix ×ˢ Iy := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, cDist, gridPt, max_lt_iff, abs_lt, Set.mem_prod, Ix, Iy]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  by_cases hhit :
      ∃ w : Fin n, ∃ g : Fin R × Fin R,
        cDist (gridPt x₀ η g) z < 2 * η ∧ cDist (gridPt x₀ η g) (ν w) < r₀
  · obtain ⟨w₀, g₀, hg₀z, hg₀B⟩ := hhit
    have huniq : ∀ w : Fin n, w ≠ w₀ →
        ∀ g : Fin R × Fin R, cDist (gridPt x₀ η g) z < 2 * η →
          ¬ cDist (gridPt x₀ η g) (ν w) < r₀ := by
      intro w hne g hgz hgB
      have h1 := cDist_triangle (ν w) (gridPt x₀ η g) (ν w₀)
      have h2 := cDist_triangle (gridPt x₀ η g) z (gridPt x₀ η g₀)
      have h3 := cDist_triangle (gridPt x₀ η g) (gridPt x₀ η g₀) (ν w₀)
      rw [cDist_comm (ν w) (gridPt x₀ η g)] at h1
      rw [cDist_comm z (gridPt x₀ η g₀)] at h2
      have hp := hr₀_pair w w₀ hne
      linarith
    have hB_eq : {g : Fin R × Fin R | cDist (gridPt x₀ η g) (ν w₀) < r₀} =
        {i : Fin R | (ν w₀).re - r₀ < x₀ + (i.val : ℝ) * η ∧
          x₀ + (i.val : ℝ) * η < (ν w₀).re + r₀} ×ˢ
        {j : Fin R | (ν w₀).im - r₀ < x₀ + (j.val : ℝ) * η ∧
          x₀ + (j.val : ℝ) * η < (ν w₀).im + r₀} := by
      ext ⟨i, j⟩
      simp only [Set.mem_ofPred_eq, cDist, gridPt, max_lt_iff, abs_lt, Set.mem_prod]
      constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    have hset : {g : Fin R × Fin R |
          (∀ w : Fin n, ¬ cDist (gridPt x₀ η g) (ν w) < r₀) ∧
          cDist (gridPt x₀ η g) z < 2 * η} =
        (Ix ×ˢ Iy) \
        ({i : Fin R | (ν w₀).re - r₀ < x₀ + (i.val : ℝ) * η ∧
          x₀ + (i.val : ℝ) * η < (ν w₀).re + r₀} ×ˢ
         {j : Fin R | (ν w₀).im - r₀ < x₀ + (j.val : ℝ) * η ∧
          x₀ + (j.val : ℝ) * η < (ν w₀).im + r₀}) := by
      ext g
      rw [← hB_eq, Set.mem_sdiff, ← hSz]
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1 w₀⟩,
        fun ⟨h2, h1⟩ ↦ ⟨fun w ↦ ?_, h2⟩⟩
      by_cases hw : w = w₀
      · exact hw ▸ h1
      · exact huniq w hw g h2
    rw [hset]
    exact preconnected_rect_sdiff_wide_rect
      (isIntervalFin_real_Ioo x₀ η _ _ hη_pos)
      (isIntervalFin_real_Ioo x₀ η _ _ hη_pos)
      (isIntervalFin_sdiff_of_wider hη_pos (by linarith))
      (isIntervalFin_sdiff_of_wider hη_pos (by linarith))
  · push Not at hhit
    have hset : {g : Fin R × Fin R |
          (∀ w : Fin n, ¬ cDist (gridPt x₀ η g) (ν w) < r₀) ∧
          cDist (gridPt x₀ η g) z < 2 * η} = Ix ×ˢ Iy := by
      ext g; rw [← hSz]; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun w ↦ not_lt.mpr (hhit w g h), h⟩⟩
    rw [hset]
    exact preconnected_rect (isIntervalFin_real_Ioo x₀ η _ _ hη_pos)
      (isIntervalFin_real_Ioo x₀ η _ _ hη_pos)

private lemma snap_boundary_adj {n R : ℕ} {ν : Fin n → ℂ} {x₀ η r₀ M : ℝ}
    (hη_pos : 0 < η) (h10η : 10 * η ≤ r₀)
    (hx₀ : x₀ = -(M + 10 * η)) (hR_bound : M + 10 * η ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η)
    (hr₀_pair : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ → 3 * r₀ ≤ cDist (ν w₁) (ν w₂))
    (w : Fin n) {z : ℂ} (hzre : |z.re| ≤ M) (hzim : |z.im| ≤ M)
    (hzd : cDist z (ν w) = r₀) :
    ∃ g_in : Fin R × Fin R, cDist (gridPt x₀ η g_in) (ν w) < r₀ ∧
      ∃ g_out : Fin R × Fin R,
        (∀ w' : Fin n, ¬ cDist (gridPt x₀ η g_out) (ν w') < r₀) ∧
        cDist (gridPt x₀ η g_out) z < 2 * η ∧
        (Combinatorics.Grid.rectGridGraph R R).Adj g_in g_out := by
  have hzre1 : -M ≤ z.re := (abs_le.mp hzre).1
  have hzre2 : z.re ≤ M := (abs_le.mp hzre).2
  have hzim1 : -M ≤ z.im := (abs_le.mp hzim).1
  have hzim2 : z.im ≤ M := (abs_le.mp hzim).2
  have hother : ∀ w' : Fin n, w' ≠ w →
      ∀ g : Fin R × Fin R, cDist (gridPt x₀ η g) z < 2 * η →
        ¬ cDist (gridPt x₀ η g) (ν w') < r₀ := by
    intro w' hne g hgz hgB
    have h1 := cDist_triangle (ν w') (gridPt x₀ η g) z
    have h2 := cDist_triangle (ν w') z (ν w)
    rw [cDist_comm (ν w') (gridPt x₀ η g)] at h1
    have hp := hr₀_pair w' w hne
    linarith
  have hre_le : |z.re - (ν w).re| ≤ r₀ := hzd ▸ le_max_left _ _
  have him_le : |z.im - (ν w).im| ≤ r₀ := hzd ▸ le_max_right _ _
  have hcoord_in : ∀ (a c : ℝ), -M ≤ a → a ≤ M → |a - c| ≤ r₀ →
      ∃ k : Fin R, |(x₀ + (k.val : ℝ) * η) - a| < 2 * η ∧
        |(x₀ + (k.val : ℝ) * η) - c| < r₀ := by
    intro a c ha1 ha2 hac
    have hac1 : c - r₀ ≤ a := by linarith [(abs_le.mp hac).1]
    have hac2 : a ≤ c + r₀ := by linarith [(abs_le.mp hac).2]
    by_cases hside : c ≤ a
    · obtain ⟨k, hk1, hk2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
        (a := a - 2 * η) (b := a) (by linarith) (by linarith) (by linarith)
      exact ⟨k, abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_grid_idx_in_Ioo (R := R) (x₀ := x₀) hη_pos
        (a := a) (b := a + 2 * η) (by linarith) (by linarith) (by linarith)
      exact ⟨k, abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rcases max_choice |z.re - (ν w).re| |z.im - (ν w).im| with hmax | hmax
  · have hre_eq : |z.re - (ν w).re| = r₀ := by rw [← hmax]; exact hzd
    obtain ⟨j, hjz, hjc⟩ := hcoord_in z.im (ν w).im hzim1 hzim2 him_le
    rcases eq_or_eq_neg_of_abs_eq hre_eq with hpos | hneg
    · obtain ⟨i, hi_lt, hi1, hi2, hi3⟩ :=
        exists_grid_idx_le_and_succ_ge (R := R) (x₀ := x₀) (η := η)
          (c := z.re) hη_pos (by linarith) (by linarith)
      let i' : Fin R := ⟨i.val + 1, hi_lt⟩
      have hgin : cDist (gridPt x₀ η (i, j)) (ν w) < r₀ := by
        simp only [cDist, gridPt, max_lt_iff]
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hjc⟩
      have hgout_d : cDist (gridPt x₀ η (i', j)) z < 2 * η := by
        simp only [cDist, gridPt, i', max_lt_iff]
        simp only [Nat.cast_add, Nat.cast_one] at hi3 ⊢
        exact ⟨abs_lt.mpr ⟨by linarith only [hi3, hη_pos],
          by linarith only [hi2, hη_pos]⟩, hjz⟩
      have hgout_notB : ∀ w' : Fin n, ¬ cDist (gridPt x₀ η (i', j)) (ν w') < r₀ := by
        intro w' hw'
        by_cases hww : w' = w
        · subst hww
          have hreB : |(x₀ + ((i.val + 1 : ℕ) : ℝ) * η) - (ν w').re| < r₀ :=
            lt_of_le_of_lt (le_max_left _ _) hw'
          linarith [(abs_lt.mp hreB).2]
        · exact hother w' hww (i', j) hgout_d hw'
      exact ⟨(i, j), hgin, (i', j), hgout_notB, hgout_d, rectGrid_step_fst rfl⟩
    · obtain ⟨i, hi_lt, hi1, hi2, hi3⟩ :=
        exists_grid_idx_gt_and_pred_le (R := R) (x₀ := x₀) (η := η)
          (c := z.re) hη_pos (by linarith) (by linarith)
      let i' : Fin R := ⟨i.val + 1, hi_lt⟩
      have hgin : cDist (gridPt x₀ η (i', j)) (ν w) < r₀ := by
        simp only [cDist, gridPt, i', max_lt_iff]
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hjc⟩
      have hgout_d : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
        simp only [cDist, gridPt, max_lt_iff]
        simp only [Nat.cast_add, Nat.cast_one] at hi2 ⊢
        exact ⟨abs_lt.mpr ⟨by linarith only [hi2, hη_pos],
          by linarith only [hi1, hη_pos]⟩, hjz⟩
      have hgout_notB : ∀ w' : Fin n, ¬ cDist (gridPt x₀ η (i, j)) (ν w') < r₀ := by
        intro w' hw'
        by_cases hww : w' = w
        · subst hww
          have hreB : |(x₀ + (i.val : ℝ) * η) - (ν w').re| < r₀ :=
            lt_of_le_of_lt (le_max_left _ _) hw'
          linarith [(abs_lt.mp hreB).1]
        · exact hother w' hww (i, j) hgout_d hw'
      exact ⟨(i', j), hgin, (i, j), hgout_notB, hgout_d, (rectGrid_step_fst rfl).symm⟩
  · have him_eq : |z.im - (ν w).im| = r₀ := by rw [← hmax]; exact hzd
    obtain ⟨i, hiz, hic⟩ := hcoord_in z.re (ν w).re hzre1 hzre2 hre_le
    rcases eq_or_eq_neg_of_abs_eq him_eq with hpos | hneg
    · obtain ⟨j, hj_lt, hj1, hj2, hj3⟩ :=
        exists_grid_idx_le_and_succ_ge (R := R) (x₀ := x₀) (η := η)
          (c := z.im) hη_pos (by linarith) (by linarith)
      let j' : Fin R := ⟨j.val + 1, hj_lt⟩
      have hgin : cDist (gridPt x₀ η (i, j)) (ν w) < r₀ := by
        simp only [cDist, gridPt, max_lt_iff]
        exact ⟨hic, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      have hgout_d : cDist (gridPt x₀ η (i, j')) z < 2 * η := by
        simp only [cDist, gridPt, j', max_lt_iff]
        simp only [Nat.cast_add, Nat.cast_one] at hj3 ⊢
        exact ⟨hiz, abs_lt.mpr ⟨by linarith only [hj3, hη_pos],
          by linarith only [hj2, hη_pos]⟩⟩
      have hgout_notB : ∀ w' : Fin n, ¬ cDist (gridPt x₀ η (i, j')) (ν w') < r₀ := by
        intro w' hw'
        by_cases hww : w' = w
        · subst hww
          have himB : |(x₀ + ((j.val + 1 : ℕ) : ℝ) * η) - (ν w').im| < r₀ :=
            lt_of_le_of_lt (le_max_right _ _) hw'
          linarith [(abs_lt.mp himB).2]
        · exact hother w' hww (i, j') hgout_d hw'
      exact ⟨(i, j), hgin, (i, j'), hgout_notB, hgout_d, rectGrid_step_snd rfl⟩
    · obtain ⟨j, hj_lt, hj1, hj2, hj3⟩ :=
        exists_grid_idx_gt_and_pred_le (R := R) (x₀ := x₀) (η := η)
          (c := z.im) hη_pos (by linarith) (by linarith)
      let j' : Fin R := ⟨j.val + 1, hj_lt⟩
      have hgin : cDist (gridPt x₀ η (i, j')) (ν w) < r₀ := by
        simp only [cDist, gridPt, j', max_lt_iff]
        exact ⟨hic, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      have hgout_d : cDist (gridPt x₀ η (i, j)) z < 2 * η := by
        simp only [cDist, gridPt, max_lt_iff]
        simp only [Nat.cast_add, Nat.cast_one] at hj2 ⊢
        exact ⟨hiz, abs_lt.mpr ⟨by linarith only [hj2, hη_pos],
          by linarith only [hj1, hη_pos]⟩⟩
      have hgout_notB : ∀ w' : Fin n, ¬ cDist (gridPt x₀ η (i, j)) (ν w') < r₀ := by
        intro w' hw'
        by_cases hww : w' = w
        · subst hww
          have himB : |(x₀ + (j.val : ℝ) * η) - (ν w').im| < r₀ :=
            lt_of_le_of_lt (le_max_right _ _) hw'
          linarith [(abs_lt.mp himB).1]
        · exact hother w' hww (i, j) hgout_d hw'
      exact ⟨(i, j'), hgin, (i, j), hgout_notB, hgout_d, (rectGrid_step_snd rfl).symm⟩

/-- The grid neighbourhood of a preconnected set is connected if the local clusters are
nonempty and connected. The reachability classes induce a relatively open separation. -/
private lemma gridNeighbourhood_connected {R n : ℕ} {η : ℝ}
    {p : Fin R × Fin R → ℂ} {B : Fin n → Set (Fin R × Fin R)} {A : Set ℂ}
    (N : Set (Fin R × Fin R))
    (hN : N = {g | (∀ w, g ∉ B w) ∧ ∃ z ∈ A, cDist (p g) z < 2 * η})
    (hne : A.Nonempty) (hA : IsPreconnected A)
    (hL_nonempty : ∀ z ∈ A, ∃ g, (∀ w, g ∉ B w) ∧ cDist (p g) z < 2 * η)
    (hL_preconn : ∀ z ∈ A, ((Combinatorics.Grid.rectGridGraph R R).induce
      {g | (∀ w, g ∉ B w) ∧ cDist (p g) z < 2 * η}).Preconnected) :
    ((Combinatorics.Grid.rectGridGraph R R).induce N).Connected := by
  subst N
  let N : Set (Fin R × Fin R) :=
    {g | (∀ w, g ∉ B w) ∧ ∃ z ∈ A, cDist (p g) z < 2 * η}
  change ((Combinatorics.Grid.rectGridGraph R R).induce N).Connected
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨g₀, hg₀⟩ := hL_nonempty z₀ hz₀
  have hg₀N : g₀ ∈ N := ⟨hg₀.1, z₀, hz₀, hg₀.2⟩
  rw [connected_iff]
  refine ⟨?_, ⟨⟨g₀, hg₀N⟩⟩⟩
  intro x y
  let U : Set ℂ :=
    ⋃ (q : N) (_ : ((Combinatorics.Grid.rectGridGraph R R).induce N).Reachable x q),
      {z : ℂ | cDist (p q.val) z < 2 * η}
  let V : Set ℂ :=
    ⋃ (q : N) (_ : ¬ ((Combinatorics.Grid.rectGridGraph R R).induce N).Reachable x q),
      {z : ℂ | cDist (p q.val) z < 2 * η}
  have hUopen : IsOpen U := isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦
    isOpen_lt (continuous_cDist.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hVopen : IsOpen V := isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦
    isOpen_lt (continuous_cDist.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hcov : A ⊆ U ∪ V := by
    intro z hz
    obtain ⟨q, hqB, hqdist⟩ := hL_nonempty z hz
    have hqN : q ∈ N := ⟨hqB, z, hz, hqdist⟩
    by_cases hr : ((Combinatorics.Grid.rectGridGraph R R).induce N).Reachable x ⟨q, hqN⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨q, hqN⟩, hr, hqdist⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨q, hqN⟩, hr, hqdist⟩)
  have hdisj : Disjoint (A ∩ U) (A ∩ V) := by
    refine Set.disjoint_left.mpr fun z ⟨hzα, hzU⟩ ⟨_, hzV⟩ ↦ ?_
    obtain ⟨q₁, hq₁r, hq₁d⟩ := Set.mem_iUnion₂.mp hzU
    obtain ⟨q₂, hq₂nr, hq₂d⟩ := Set.mem_iUnion₂.mp hzV
    have hq₁L : q₁.val ∈ {g | (∀ w : Fin n, g ∉ B w) ∧ cDist (p g) z < 2 * η} :=
      ⟨q₁.property.1, hq₁d⟩
    have hq₂L : q₂.val ∈ {g | (∀ w : Fin n, g ∉ B w) ∧ cDist (p g) z < 2 * η} :=
      ⟨q₂.property.1, hq₂d⟩
    obtain ⟨w⟩ := hL_preconn z hzα ⟨q₁.val, hq₁L⟩ ⟨q₂.val, hq₂L⟩
    let φ : (Combinatorics.Grid.rectGridGraph R R).induce
          {g | (∀ w : Fin n, g ∉ B w) ∧ cDist (p g) z < 2 * η} →g
        (Combinatorics.Grid.rectGridGraph R R).induce N :=
      { toFun := fun g ↦ ⟨g.val, g.property.1, z, hzα, g.property.2⟩, map_rel' := fun h ↦ h }
    have hreach12 : ((Combinatorics.Grid.rectGridGraph R R).induce N).Reachable q₁ q₂ :=
      ⟨w.map φ⟩
    exact hq₂nr (hq₁r.trans hreach12)
  obtain ⟨zx, hzxα, hzxd⟩ := x.property.2
  obtain ⟨zy, hzyα, hzyd⟩ := y.property.2
  have hU_ne : (A ∩ U).Nonempty :=
    ⟨zx, hzxα, Set.mem_iUnion₂.mpr ⟨x, Reachable.refl x, hzxd⟩⟩
  by_contra hnr
  have hV_ne : (A ∩ V).Nonempty :=
    ⟨zy, hzyα, Set.mem_iUnion₂.mpr ⟨y, hnr, hzyd⟩⟩
  obtain ⟨z, hzα, hzU, hzV⟩ := hA U V hUopen hVopen hcov hU_ne hV_ne
  exact Set.disjoint_left.mp hdisj ⟨hzα, hzU⟩ ⟨hzα, hzV⟩

private abbrev IncreasingEdge {n : ℕ} (H : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // H.Adj p.1 p.2 ∧ p.1 < p.2}

/-- Separated connected arcs outside disjoint vertex squares give a grid minor by choosing a
mesh finer than their separation and assigning each edge neighbourhood to one endpoint. -/
private lemma exists_grid_minor_of_separated_arcs {n : ℕ} {H : SimpleGraph (Fin n)}
    (ν : Fin n → ℂ) (α : IncreasingEdge H → Set ℂ) {r₀ δ : ℝ}
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_le_r₀ : δ ≤ r₀)
    (hr₀_pair : ∀ w₁ w₂, w₁ ≠ w₂ → 3 * r₀ ≤ cDist (ν w₁) (ν w₂))
    (hα_compact : ∀ e, IsCompact (α e)) (hα_preconn : ∀ e, IsPreconnected (α e))
    (hα_out : ∀ e w z, z ∈ α e → r₀ ≤ cDist z (ν w))
    (hδ_arcs : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ z ∈ α e₁, ∀ w ∈ α e₂, δ ≤ cDist z w)
    (hstart : ∀ e, ∃ z ∈ α e, cDist z (ν e.val.1) = r₀)
    (hend : ∀ e, ∃ z ∈ α e, cDist z (ν e.val.2) = r₀) :
    ∃ R : ℕ, IsMinor H (Combinatorics.Grid.rectGridGraph R R) := by
  classical
  let E := IncreasingEdge H
  let η : ℝ := δ / 10
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h10η : 10 * η ≤ r₀ := by dsimp [η]; linarith
  let K : Set ℂ :=
    (⋃ w : Fin n, {z : ℂ | cDist z (ν w) ≤ r₀}) ∪ (⋃ e : E, α e)
  have hK_compact : IsCompact K := by
    refine (isCompact_iUnion fun w ↦ ?_).union (isCompact_iUnion hα_compact)
    have hsub : {z : ℂ | cDist z (ν w) ≤ r₀} ⊆ Metric.closedBall (ν w) (2 * r₀) := by
      intro z hz
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hre : |(z - ν w).re| ≤ r₀ := le_trans (le_max_left _ _) hz
      have him : |(z - ν w).im| ≤ r₀ := le_trans (le_max_right _ _) hz
      calc ‖z - ν w‖ ≤ |(z - ν w).re| + |(z - ν w).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ r₀ + r₀ := add_le_add hre him
        _ = 2 * r₀ := by ring
    exact (isCompact_closedBall (ν w) (2 * r₀)).of_isClosed_subset
      (isClosed_le (continuous_cDist.comp (continuous_id.prodMk continuous_const)) continuous_const)
      hsub
  obtain ⟨M, hM_nn, hM_bound⟩ := exists_bound_of_compact hK_compact
  let x₀ : ℝ := -(M + 10 * η)
  let R : ℕ := Nat.ceil ((2 * M + 20 * η) / η) + 2
  have hR_bound : M + 10 * η ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η := by
    have h1 : (2 * M + 20 * η) / η ≤ (Nat.ceil ((2 * M + 20 * η) / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 * M + 20 * η) / η) : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
      dsimp [R]; exact_mod_cast Nat.le_succ _
    have h3 : 2 * M + 20 * η ≤ ((R - 1 : ℕ) : ℝ) * η := by
      have := (div_le_iff₀ hη_pos).mp (h1.trans h2); linarith
    dsimp [x₀]; linarith
  let p : Fin R × Fin R → ℂ := gridPt x₀ η
  let B : Fin n → Set (Fin R × Fin R) := fun w ↦ {g | cDist (p g) (ν w) < r₀}
  let N : E → Set (Fin R × Fin R) :=
    fun e ↦ {g | (∀ w : Fin n, g ∉ B w) ∧ ∃ z ∈ α e, cDist (p g) z < 2 * η}
  have hB_eq : ∀ w : Fin n, B w =
      {i : Fin R | (ν w).re - r₀ < x₀ + (i.val : ℝ) * η ∧
        x₀ + (i.val : ℝ) * η < (ν w).re + r₀} ×ˢ
      {j : Fin R | (ν w).im - r₀ < x₀ + (j.val : ℝ) * η ∧
        x₀ + (j.val : ℝ) * η < (ν w).im + r₀} := by
    intro w; ext ⟨i, j⟩
    simp only [B, Set.mem_ofPred_eq, cDist, p, gridPt, max_lt_iff, abs_lt, Set.mem_prod]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hB_nonempty : ∀ w : Fin n, (B w).Nonempty := by
    intro w
    have hlow_x : x₀ ≤ (ν w).re - r₀ := by
      have : ν w - (r₀ : ℂ) ∈ K := Or.inl (Set.mem_iUnion.mpr ⟨w, by
        simp [cDist, abs_of_pos hr₀_pos, hr₀_pos.le]⟩)
      have hb := (abs_le.mp (hM_bound _ this).1).1
      simp only [Complex.sub_re, Complex.ofReal_re] at hb
      dsimp [x₀]; linarith
    have hhigh_x : (ν w).re + r₀ ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η := by
      have : ν w + (r₀ : ℂ) ∈ K := Or.inl (Set.mem_iUnion.mpr ⟨w, by
        simp [cDist, abs_of_pos hr₀_pos, hr₀_pos.le]⟩)
      have hb := (abs_le.mp (hM_bound _ this).1).2
      simp only [Complex.add_re, Complex.ofReal_re] at hb
      linarith
    have hlow_y : x₀ ≤ (ν w).im - r₀ := by
      have : ν w - (r₀ : ℂ) * Complex.I ∈ K := Or.inl (Set.mem_iUnion.mpr ⟨w, by
        simp [cDist, abs_of_pos hr₀_pos, hr₀_pos.le]⟩)
      have hb := (abs_le.mp (hM_bound _ this).2).1
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at hb
      dsimp [x₀]; linarith
    have hhigh_y : (ν w).im + r₀ ≤ x₀ + ((R - 1 : ℕ) : ℝ) * η := by
      have : ν w + (r₀ : ℂ) * Complex.I ∈ K := Or.inl (Set.mem_iUnion.mpr ⟨w, by
        simp [cDist, abs_of_pos hr₀_pos, hr₀_pos.le]⟩)
      have hb := (abs_le.mp (hM_bound _ this).2).2
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at hb
      linarith
    obtain ⟨i, hi⟩ := exists_grid_idx_in_Ioo hη_pos hlow_x hhigh_x (by linarith)
    obtain ⟨j, hj⟩ := exists_grid_idx_in_Ioo hη_pos hlow_y hhigh_y (by linarith)
    exact ⟨(i, j), by rw [hB_eq]; exact ⟨hi, hj⟩⟩
  have hB_conn : ∀ w : Fin n,
      ((Combinatorics.Grid.rectGridGraph R R).induce (B w)).Connected := by
    intro w
    rw [connected_iff]
    refine ⟨?_, let ⟨g, hg⟩ := hB_nonempty w; ⟨⟨g, hg⟩⟩⟩
    rw [hB_eq w]
    exact preconnected_rect (isIntervalFin_real_Ioo x₀ η _ _ hη_pos)
      (isIntervalFin_real_Ioo x₀ η _ _ hη_pos)
  have hB_disj : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂) := by
    intro w₁ w₂ hne
    refine Set.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
    have hg1' : cDist (p g) (ν w₁) < r₀ := hg1
    have hg2' : cDist (p g) (ν w₂) < r₀ := hg2
    have htri := cDist_triangle (ν w₁) (p g) (ν w₂)
    rw [cDist_comm (ν w₁) (p g)] at htri
    linarith [hr₀_pair w₁ w₂ hne]
  have hN_disj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (N e₁) (N e₂) := by
    intro e₁ e₂ hne
    refine Set.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
    obtain ⟨-, z₁, hz₁, hd1⟩ := hg1
    obtain ⟨-, z₂, hz₂, hd2⟩ := hg2
    have htri := cDist_triangle z₁ (p g) z₂
    rw [cDist_comm z₁ (p g)] at htri
    have hsep := hδ_arcs e₁ e₂ hne z₁ hz₁ z₂ hz₂
    dsimp [η] at hd1 hd2
    linarith
  have hL_nonempty : ∀ (e : E) (z : ℂ), z ∈ α e →
      ∃ g : Fin R × Fin R, (∀ w : Fin n, g ∉ B w) ∧ cDist (p g) z < 2 * η := by
    intro e z hz
    have hb := hM_bound z (Or.inr (Set.mem_iUnion.mpr ⟨e, hz⟩))
    exact snap_localCluster_nonempty hη_pos h10η rfl hR_bound hr₀_pair hb.1 hb.2
      (fun w ↦ hα_out e w z hz)
  have hL_preconn : ∀ (e : E) (z : ℂ), z ∈ α e →
      ((Combinatorics.Grid.rectGridGraph R R).induce
        {g | (∀ w : Fin n, g ∉ B w) ∧ cDist (p g) z < 2 * η}).Preconnected :=
    fun _ z _ ↦ snap_localCluster_preconnected hη_pos h10η hr₀_pair z
  have hN_conn : ∀ e : E, ((Combinatorics.Grid.rectGridGraph R R).induce (N e)).Connected :=
    fun e ↦ gridNeighbourhood_connected (N e) rfl
      (let ⟨z, hz, _⟩ := hstart e; ⟨z, hz⟩) (hα_preconn e) (hL_nonempty e) (hL_preconn e)
  have hAdj_boundary : ∀ (e : E) (w : Fin n) (z : ℂ), z ∈ α e → cDist z (ν w) = r₀ →
      ∃ g_in ∈ B w, ∃ g_out ∈ N e,
        (Combinatorics.Grid.rectGridGraph R R).Adj g_in g_out := by
    intro e w z hzα hzd
    have hb := hM_bound z (Or.inr (Set.mem_iUnion.mpr ⟨e, hzα⟩))
    obtain ⟨g_in, hgin, g_out, hgout_notB, hgout_d, hadj⟩ :=
      snap_boundary_adj hη_pos h10η rfl hR_bound hr₀_pair w hb.1 hb.2 hzd
    exact ⟨g_in, hgin, g_out, ⟨hgout_notB, z, hzα, hgout_d⟩, hadj⟩
  -- Assign the grid neighbourhood of each edge to its lower endpoint.
  let M_branch : Fin n → Set (Fin R × Fin R) :=
    fun w ↦ B w ∪ ⋃ (e : E) (_ : e.val.1 = w), N e
  refine ⟨R, M_branch, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨g, hg⟩ := hB_nonempty w
    exact ⟨g, Or.inl hg⟩
  · intro w
    obtain ⟨g₀, hg₀⟩ := hB_nonempty w
    rw [connected_iff]
    refine ⟨?_, ⟨⟨g₀, Or.inl hg₀⟩⟩⟩
    have hB_to_g₀ : ∀ g (hg : g ∈ B w),
        ((Combinatorics.Grid.rectGridGraph R R).induce (M_branch w)).Reachable
          ⟨g, Or.inl hg⟩ ⟨g₀, Or.inl hg₀⟩ := by
      intro g hg
      obtain ⟨wk⟩ := (hB_conn w).preconnected ⟨g, hg⟩ ⟨g₀, hg₀⟩
      let φ : (Combinatorics.Grid.rectGridGraph R R).induce (B w) →g
          (Combinatorics.Grid.rectGridGraph R R).induce (M_branch w) :=
        { toFun := fun x ↦ ⟨x.val, Or.inl x.property⟩, map_rel' := fun h ↦ h }
      exact ⟨wk.map φ⟩
    have hall_to_g₀ : ∀ x : M_branch w,
        ((Combinatorics.Grid.rectGridGraph R R).induce (M_branch w)).Reachable
          x ⟨g₀, Or.inl hg₀⟩ := by
      intro ⟨g, hg⟩
      rcases hg with hgB | hgN
      · exact hB_to_g₀ g hgB
      · obtain ⟨e, hew, hgNe⟩ := Set.mem_iUnion₂.mp hgN
        obtain ⟨z, hz, hd⟩ := hstart e
        obtain ⟨g_in, hginB, g_out, hgoutN, hadj⟩ := hAdj_boundary e w z hz (hew ▸ hd)
        obtain ⟨wk⟩ := (hN_conn e).preconnected ⟨g, hgNe⟩ ⟨g_out, hgoutN⟩
        let φ : (Combinatorics.Grid.rectGridGraph R R).induce (N e) →g
            (Combinatorics.Grid.rectGridGraph R R).induce (M_branch w) :=
          { toFun := fun x ↦ ⟨x.val, Or.inr (Set.mem_iUnion₂.mpr ⟨e, hew, x.property⟩)⟩
            map_rel' := fun h ↦ h }
        have h1 : ((Combinatorics.Grid.rectGridGraph R R).induce (M_branch w)).Reachable
            ⟨g, Or.inr (Set.mem_iUnion₂.mpr ⟨e, hew, hgNe⟩)⟩
            ⟨g_out, Or.inr (Set.mem_iUnion₂.mpr ⟨e, hew, hgoutN⟩)⟩ := ⟨wk.map φ⟩
        have h2 : ((Combinatorics.Grid.rectGridGraph R R).induce (M_branch w)).Adj
            ⟨g_out, Or.inr (Set.mem_iUnion₂.mpr ⟨e, hew, hgoutN⟩)⟩
            ⟨g_in, Or.inl hginB⟩ := hadj.symm
        exact h1.trans (h2.reachable.trans (hB_to_g₀ g_in hginB))
    intro x y
    exact (hall_to_g₀ x).trans (hall_to_g₀ y).symm
  · intro w₁ w₂ hne
    refine Set.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
    rcases hg1 with hB1 | hN1 <;> rcases hg2 with hB2 | hN2
    · exact Set.disjoint_left.mp (hB_disj w₁ w₂ hne) hB1 hB2
    · obtain ⟨e, -, hgNe⟩ := Set.mem_iUnion₂.mp hN2
      exact hgNe.1 w₁ hB1
    · obtain ⟨e, -, hgNe⟩ := Set.mem_iUnion₂.mp hN1
      exact hgNe.1 w₂ hB2
    · obtain ⟨e₁, he₁, hg1⟩ := Set.mem_iUnion₂.mp hN1
      obtain ⟨e₂, he₂, hg2⟩ := Set.mem_iUnion₂.mp hN2
      have hene : e₁ ≠ e₂ := fun h ↦
        hne (he₁.symm.trans ((congrArg (fun e : E ↦ e.val.1) h).trans he₂))
      exact Set.disjoint_left.mp (hN_disj e₁ e₂ hene) hg1 hg2
  · intro u v hadj
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · let e : E := ⟨(u, v), hadj, hlt⟩
      obtain ⟨z, hz, hd⟩ := hend e
      obtain ⟨g_in, hginB, g_out, hgoutN, hgrid⟩ := hAdj_boundary e v z hz hd
      exact ⟨g_out, Or.inr (Set.mem_iUnion₂.mpr ⟨e, rfl, hgoutN⟩),
        g_in, Or.inl hginB, hgrid.symm⟩
    · let e : E := ⟨(v, u), hadj.symm, hgt⟩
      obtain ⟨z, hz, hd⟩ := hend e
      obtain ⟨g_in, hginB, g_out, hgoutN, hgrid⟩ := hAdj_boundary e u z hz hd
      exact ⟨g_in, Or.inl hginB, g_out,
        Or.inr (Set.mem_iUnion₂.mpr ⟨e, rfl, hgoutN⟩), hgrid⟩

/-! ### Main discretization theorem on `Fin n` -/

private lemma exists_isMinor_rectGridGraph_fin {n : ℕ} {H : SimpleGraph (Fin n)}
    (hP : H.IsTopologicallyPlanar) :
    ∃ R : ℕ, IsMinor H (Combinatorics.Grid.rectGridGraph R R) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨0, ⟨fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u,
      fun u ↦ Fin.elim0 u, fun {u} ↦ Fin.elim0 u⟩⟩
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hP
  -- Oriented edge type `u < v`
  let E := IncreasingEdge H
  -- Step 1: Choose r₀ > 0 separating vertices and non-incident edges
  have hpair : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ → 0 < cDist (ν w₁) (ν w₂) :=
    fun w₁ w₂ h ↦ cDist_pos_of_ne (hD.injective_vertex.ne h)
  have hedge_v : ∀ (e : E) (w : Fin n), w ≠ e.val.1 → w ≠ e.val.2 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : unitInterval, ε ≤ cDist (ν w) (γ e.property.1 t) := by
    intro e w hw1 hw2
    have hdisj : Disjoint ({ν w} : Set ℂ) (range (γ e.property.1)) :=
      Set.disjoint_singleton_left.mpr (hD.vertex_notMem_range e.property.1 hw1 hw2)
    obtain ⟨ε, hε, hdist⟩ := exists_pos_le_cDist_of_disjoint_compact
      isCompact_singleton (isCompact_range (γ e.property.1).continuous) hdisj
    exact ⟨ε, hε, fun t ↦ hdist (ν w) rfl (γ e.property.1 t) ⟨t, rfl⟩⟩
  let r_list : Finset ℝ :=
    {1} ∪
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2)).image
      (fun p ↦ cDist (ν p.1) (ν p.2) / 3) ∪
    ((Finset.univ : Finset (E × Fin n)).filter
      (fun p ↦ p.2 ≠ p.1.val.1 ∧ p.2 ≠ p.1.val.2)).image
      (fun p ↦ if h : p.2 ≠ p.1.val.1 ∧ p.2 ≠ p.1.val.2 then
        (hedge_v p.1 p.2 h.1 h.2).choose / 2 else 1)
  have hr_ne : r_list.Nonempty := ⟨1, by simp [r_list]⟩
  let r₀ : ℝ := r_list.min' hr_ne
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [r_list, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with (rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact one_pos
    · exact div_pos (hpair p.1 p.2 hp) (by norm_num)
    · rw [dite_eq_left hp]
      exact div_pos (hedge_v p.1 p.2 hp.1 hp.2).choose_spec.1 (by norm_num)
  have hr₀_pair : ∀ w₁ w₂ : Fin n, w₁ ≠ w₂ →
      3 * r₀ ≤ cDist (ν w₁) (ν w₂) := by
    intro w₁ w₂ hne
    have hmem : cDist (ν w₁) (ν w₂) / 3 ∈ r_list := by
      simp only [r_list, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(w₁, w₂), hne, rfl⟩)
    have hle := Finset.min'_le r_list _ hmem
    linarith
  have hr₀_edge : ∀ (e : E) (w : Fin n), w ≠ e.val.1 → w ≠ e.val.2 →
      ∀ t : unitInterval, 2 * r₀ ≤ cDist (ν w) (γ e.property.1 t) := by
    intro e w hw1 hw2 t
    have hmem : (hedge_v e w hw1 hw2).choose / 2 ∈ r_list := by
      simp only [r_list, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨(e, w), ⟨hw1, hw2⟩, by rw [dite_eq_left ⟨hw1, hw2⟩]⟩
    have hle := Finset.min'_le r_list _ hmem
    have hspec := (hedge_v e w hw1 hw2).choose_spec.2 t
    linarith
  -- Step 2: Trim each edge arc outside open vertex squares
  have htrim : ∀ e : E, ∃ (t₁ t₂ : unitInterval),
      t₁ < t₂ ∧ (0 : unitInterval) < t₁ ∧ t₂ < (1 : unitInterval) ∧
      cDist (γ e.property.1 t₁) (ν e.val.1) = r₀ ∧ cDist (γ e.property.1 t₂) (ν e.val.2) = r₀ ∧
      (∀ t ∈ Set.Icc t₁ t₂,
        r₀ ≤ cDist (γ e.property.1 t) (ν e.val.1) ∧ r₀ ≤ cDist (γ e.property.1 t) (ν e.val.2)) :=
    fun e ↦ exists_trimmed_arc (γ e.property.1) hr₀_pos (by
      have := hr₀_pair e.val.1 e.val.2 e.property.2.ne
      linarith)
  let t₁ : E → unitInterval := fun e ↦ (htrim e).choose
  let t₂ : E → unitInterval := fun e ↦ (htrim e).choose_spec.choose
  have htrim_spec : ∀ e : E,
      t₁ e < t₂ e ∧ (0 : unitInterval) < t₁ e ∧ t₂ e < (1 : unitInterval) ∧
      cDist (γ e.property.1 (t₁ e)) (ν e.val.1) = r₀ ∧
      cDist (γ e.property.1 (t₂ e)) (ν e.val.2) = r₀ ∧
      (∀ t ∈ Set.Icc (t₁ e) (t₂ e),
        r₀ ≤ cDist (γ e.property.1 t) (ν e.val.1) ∧ r₀ ≤ cDist (γ e.property.1 t) (ν e.val.2)) :=
    fun e ↦ (htrim e).choose_spec.choose_spec
  let α : E → Set ℂ := fun e ↦ γ e.property.1 '' Set.Icc (t₁ e) (t₂ e)
  have hα_compact : ∀ e : E, IsCompact (α e) :=
    fun e ↦ isCompact_Icc.image (γ e.property.1).continuous
  have hα_preconn : ∀ e : E, IsPreconnected (α e) :=
    fun e ↦ isPreconnected_Icc.image _ (γ e.property.1).continuous.continuousOn
  have hα_sub_Ioo : ∀ e : E, α e ⊆ γ e.property.1 '' Ioo (0 : unitInterval) 1 := by
    intro e z hz
    rcases hz with ⟨t, ht, rfl⟩
    have hs := htrim_spec e
    exact ⟨t, ⟨lt_of_lt_of_le hs.2.1 ht.1, lt_of_le_of_lt ht.2 hs.2.2.1⟩, rfl⟩
  have hα_disj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (α e₁) (α e₂) := by
    intro e₁ e₂ hne
    have hsne : s(e₁.val.1, e₁.val.2) ≠ s(e₂.val.1, e₂.val.2) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Subtype.ext (Prod.ext h1 h2))
      · exact not_lt.mpr (h2 ▸ e₂.property.2.le) (h1 ▸ e₁.property.2)
    exact (hD.disjoint_image_Ioo e₁.property.1 e₂.property.1 hsne).mono (hα_sub_Ioo e₁)
        (hα_sub_Ioo e₂)
  have hα_out : ∀ (e : E) (w : Fin n) (z : ℂ), z ∈ α e → r₀ ≤ cDist z (ν w) := by
    rintro e w _ ⟨t, ht, rfl⟩
    by_cases h1 : w = e.val.1
    · subst h1; exact ((htrim_spec e).2.2.2.2.2 t ht).1
    · by_cases h2 : w = e.val.2
      · subst h2; exact ((htrim_spec e).2.2.2.2.2 t ht).2
      · rw [cDist_comm]; linarith [hr₀_edge e w h1 h2 t]
  -- Step 3: Choose δ > 0 separating distinct trimmed arcs (and ≤ r₀)
  have harc_sep : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ α e₁, ∀ w ∈ α e₂, d ≤ cDist z w :=
    fun e₁ e₂ hne ↦ exists_pos_le_cDist_of_disjoint_compact
      (hα_compact e₁) (hα_compact e₂) (hα_disj e₁ e₂ hne)
  let d_list : Finset ℝ :=
    {r₀} ∪
    ((Finset.univ : Finset (E × E)).filter (fun p ↦ p.1 ≠ p.2)).image
      (fun p ↦ if h : p.1 ≠ p.2 then (harc_sep p.1 p.2 h).choose else r₀)
  have hd_ne : d_list.Nonempty := ⟨r₀, by simp [d_list]⟩
  let δ : ℝ := d_list.min' hd_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [d_list, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨p, hp, rfl⟩
    · exact hr₀_pos
    · rw [dite_eq_left hp]; exact (harc_sep p.1 p.2 hp).choose_spec.1
  have hδ_le_r₀ : δ ≤ r₀ := Finset.min'_le d_list r₀ (by simp [d_list])
  have hδ_arcs : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ∀ z ∈ α e₁, ∀ w ∈ α e₂, δ ≤ cDist z w := by
    intro e₁ e₂ hne z hz w hw
    have hmem : (harc_sep e₁ e₂ hne).choose ∈ d_list := by
      simp only [d_list, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨(e₁, e₂), hne, by rw [dite_eq_left hne]⟩
    exact (Finset.min'_le d_list _ hmem).trans ((harc_sep e₁ e₂ hne).choose_spec.2 z hz w hw)
  refine exists_grid_minor_of_separated_arcs ν α hr₀_pos hδ_pos hδ_le_r₀ hr₀_pair
    hα_compact hα_preconn hα_out hδ_arcs ?_ ?_
  · intro e
    exact ⟨_, ⟨t₁ e, ⟨le_rfl, (htrim_spec e).1.le⟩, rfl⟩, (htrim_spec e).2.2.2.1⟩
  · intro e
    exact ⟨_, ⟨t₂ e, ⟨(htrim_spec e).1.le, le_rfl⟩, rfl⟩, (htrim_spec e).2.2.2.2.1⟩

/-- Every finite topologically planar simple graph is a graph minor of a sufficiently large finite
square rectangular grid graph `Combinatorics.Grid.rectGridGraph R R`. -/
theorem IsTopologicallyPlanar.exists_isMinor_rectGridGraph {W : Type*} [Finite W]
    {H : SimpleGraph W} (hP : H.IsTopologicallyPlanar) :
    ∃ R : ℕ, IsMinor H (Combinatorics.Grid.rectGridGraph R R) := by
  let eqv : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let H₀ : SimpleGraph (Fin (Nat.card W)) := H.comap eqv.symm
  let e : H₀ ≃g H := Iso.comap eqv.symm H
  obtain ⟨R, hR⟩ := exists_isMinor_rectGridGraph_fin (e.isTopologicallyPlanar_iff.mpr hP)
  exact ⟨R, e.isMinor_congr_left.mp hR⟩

end PlanarGridSnap

end SimpleGraph
