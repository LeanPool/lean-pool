/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.RibbonGraph.RotationMap.Planarity
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.Grid
public import LeanPool.CrossingInequalities.Preliminaries.RotationFaces
public import LeanPool.CrossingInequalities.Preliminaries.PlaneDrawing

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import LeanPool.CrossingInequalities.Preliminaries.GridSnap

/-!
# Genus zero for plane drawings

Use the explicit genus-zero rotation of a rectangular grid, the grid minor
construction for plane drawings and monotonicity of genus under minors.

## References

* Wouter Cames van Batenburg, *Domination-packing ratio for planar and unit disk graphs*,
  arXiv:2607.13424 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Rectangular Grid Genus -/

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

section RectGridGenus

private def rectGridDartEquiv (m n : ℕ) :
    (rectGridGraph m n).Dart ≃
      ((Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))) ⊕
        ((Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))) where
  toFun d :=
    if h0 : IsDownStep d.fst d.snd then
      Sum.inl (Sum.inl (⟨d.fst.1.val, by simp only [isDownStep_iff] at h0; omega⟩, d.fst.2))
    else if h1 : IsRightStep d.fst d.snd then
      Sum.inl (Sum.inr (d.fst.1, ⟨d.fst.2.val, by simp only [isRightStep_iff] at h1; omega⟩))
    else if h2 : IsUpStep d.fst d.snd then
      Sum.inr (Sum.inl (⟨d.snd.1.val, by simp only [isUpStep_iff] at h2; omega⟩, d.fst.2))
    else
      Sum.inr (Sum.inr (d.fst.1, ⟨d.snd.2.val, by
        have h := rectGridGraph_adj_iff_step.mp d.adj
        simp only [isUpStep_iff, isDownStep_iff, isLeftStep_iff, isRightStep_iff] at h h0 h1 h2
        omega⟩))
  invFun
    | Sum.inl (Sum.inl (i, j)) =>
      ⟨((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j)), IsDownStep.adj ⟨rfl, rfl⟩⟩
    | Sum.inl (Sum.inr (i, j)) =>
      ⟨((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩)), IsRightStep.adj ⟨rfl, rfl⟩⟩
    | Sum.inr (Sum.inl (i, j)) =>
      ⟨((⟨i.val + 1, by omega⟩, j), (⟨i.val, by omega⟩, j)), IsUpStep.adj ⟨rfl, rfl⟩⟩
    | Sum.inr (Sum.inr (i, j)) =>
      ⟨((i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val, by omega⟩)), IsLeftStep.adj ⟨rfl, rfl⟩⟩
  left_inv d := by
    dsimp only
    rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
    · have h0 := hu.not_isDownStep; have h1 := hu.not_isRightStep
      split_ifs
      rw [isUpStep_iff] at hu
      exact Dart.ext _ _ (Prod.ext (Prod.ext (Fin.ext hu.1) rfl) (Prod.ext rfl hu.2.symm))
    · split_ifs
      rw [isDownStep_iff] at hd
      exact Dart.ext _ _ (Prod.ext rfl (Prod.ext (Fin.ext hd.1) hd.2.symm))
    · have h0 := hl.not_isDownStep; have h1 := hl.not_isRightStep; have h2 := hl.not_isUpStep
      split_ifs
      rw [isLeftStep_iff] at hl
      exact Dart.ext _ _ (Prod.ext (Prod.ext rfl (Fin.ext hl.2)) (Prod.ext hl.1.symm rfl))
    · have h0 := hr.not_isDownStep
      split_ifs
      rw [isRightStep_iff] at hr
      exact Dart.ext _ _ (Prod.ext rfl (Prod.ext hr.1.symm (Fin.ext hr.2)))
  right_inv
    | Sum.inl (Sum.inl (i, j)) => by
      dsimp only
      have hd : IsDownStep ((⟨i.val, by omega⟩ : Fin m), j) ((⟨i.val + 1, by omega⟩ : Fin m), j) :=
        ⟨rfl, rfl⟩
      split_ifs; rfl
    | Sum.inl (Sum.inr (i, j)) => by
      dsimp only
      have hr : IsRightStep (i, (⟨j.val, by omega⟩ : Fin n)) (i, (⟨j.val + 1, by omega⟩ : Fin n)) :=
        ⟨rfl, rfl⟩
      have h0 := hr.not_isDownStep
      split_ifs; rfl
    | Sum.inr (Sum.inl (i, j)) => by
      dsimp only
      have hu : IsUpStep ((⟨i.val + 1, by omega⟩ : Fin m), j) ((⟨i.val, by omega⟩ : Fin m), j) :=
        ⟨rfl, rfl⟩
      have h0 := hu.not_isDownStep; have h1 := hu.not_isRightStep
      split_ifs; rfl
    | Sum.inr (Sum.inr (i, j)) => by
      dsimp only
      have hl : IsLeftStep (i, (⟨j.val + 1, by omega⟩ : Fin n)) (i, (⟨j.val, by omega⟩ : Fin n)) :=
        ⟨rfl, rfl⟩
      have h0 := hl.not_isDownStep; have h1 := hl.not_isRightStep; have h2 := hl.not_isUpStep
      split_ifs; rfl

private lemma card_edgeFinset_rectGridGraph (m n : ℕ) :
    (rectGridGraph m n).edgeFinset.card = (m - 1) * n + m * (n - 1) := by
  have hd : Fintype.card (rectGridGraph m n).Dart = 2 * ((m - 1) * n + m * (n - 1)) := by
    rw [Fintype.card_congr (rectGridDartEquiv m n)]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have he := (rectGridGraph m n).dart_card_eq_twice_card_edges
  omega

private abbrev DirMask := Bool × Bool × Bool × Bool

private def maskBit (b : DirMask) (k : Fin 4) : Bool :=
  match k with
  | 0 => b.1
  | 1 => b.2.1
  | 2 => b.2.2.1
  | 3 => b.2.2.2

private def nextDir (b : DirMask) (k : Fin 4) : Fin 4 :=
  if maskBit b (k + 1) then k + 1
  else if maskBit b (k + 2) then k + 2
  else if maskBit b (k + 3) then k + 3
  else k

private def prevDir (b : DirMask) (k : Fin 4) : Fin 4 :=
  if maskBit b (k + 3) then k + 3
  else if maskBit b (k + 2) then k + 2
  else if maskBit b (k + 1) then k + 1
  else k

private lemma maskBit_nextDir :
    ∀ (b : DirMask) (k : Fin 4), maskBit b k = true → maskBit b (nextDir b k) = true := by
  decide

private lemma maskBit_prevDir :
    ∀ (b : DirMask) (k : Fin 4), maskBit b k = true → maskBit b (prevDir b k) = true := by
  decide

private lemma prevDir_nextDir :
    ∀ (b : DirMask) (k : Fin 4), maskBit b k = true → prevDir b (nextDir b k) = k := by
  decide

private lemma nextDir_prevDir :
    ∀ (b : DirMask) (k : Fin 4), maskBit b k = true → nextDir b (prevDir b k) = k := by
  decide

private lemma nextDir_orbit_all : ∀ (b : DirMask) (k : Fin 4), maskBit b k = true →
    (maskBit b (k + 1) = true → nextDir b k = k + 1 ∨ nextDir b (nextDir b k) = k + 1 ∨
      nextDir b (nextDir b (nextDir b k)) = k + 1) ∧
    (maskBit b (k + 2) = true → nextDir b k = k + 2 ∨ nextDir b (nextDir b k) = k + 2 ∨
      nextDir b (nextDir b (nextDir b k)) = k + 2) ∧
    (maskBit b (k + 3) = true → nextDir b k = k + 3 ∨ nextDir b (nextDir b k) = k + 3 ∨
      nextDir b (nextDir b (nextDir b k)) = k + 3) := by
  decide

private lemma nextDir_reach {b : DirMask} {k₁ k₂ : Fin 4}
    (h₁ : maskBit b k₁ = true) (h₂ : maskBit b k₂ = true) :
    k₂ = k₁ ∨ k₂ = nextDir b k₁ ∨ k₂ = nextDir b (nextDir b k₁) ∨
      k₂ = nextDir b (nextDir b (nextDir b k₁)) := by
  have hsub : ∃ c : Fin 4, k₁ + c = k₂ := ⟨k₂ - k₁, add_sub_cancel k₁ k₂⟩
  obtain ⟨c, rfl⟩ := hsub
  fin_cases c
  · exact Or.inl (by simp)
  · rcases (nextDir_orbit_all b k₁ h₁).1 h₂ with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rcases (nextDir_orbit_all b k₁ h₁).2.1 h₂ with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rcases (nextDir_orbit_all b k₁ h₁).2.2 h₂ with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))

private lemma prevDir_face_0 : ∀ b0 b3 : Bool, prevDir (b0, true, true, b3) 2 = 1 := by decide

private lemma prevDir_face_1 : ∀ b0 b1 : Bool, prevDir (b0, b1, true, true) 3 = 2 := by decide

private lemma prevDir_face_2 : ∀ b1 b2 : Bool, prevDir (true, b1, b2, true) 0 = 3 := by decide

private lemma prevDir_face_3 : ∀ b2 b3 : Bool, prevDir (true, true, b2, b3) 1 = 0 := by decide

private def gridAvail {m n : ℕ} (u : Fin m × Fin n) : DirMask :=
  (decide (u.1.val + 1 < m), decide (u.2.val + 1 < n), decide (0 < u.1.val), decide (0 < u.2.val))

private def gridDartDir {m n : ℕ} (d : (rectGridGraph m n).Dart) : Fin 4 :=
  if IsDownStep d.fst d.snd then 0
  else if IsRightStep d.fst d.snd then 1
  else if IsUpStep d.fst d.snd then 2
  else 3

private lemma gridDartDir_eq_zero {m n : ℕ} {d : (rectGridGraph m n).Dart}
    (hd : IsDownStep d.fst d.snd) : gridDartDir d = 0 := by
  rw [gridDartDir]; split_ifs; rfl

private lemma gridDartDir_eq_one {m n : ℕ} {d : (rectGridGraph m n).Dart}
    (hr : IsRightStep d.fst d.snd) : gridDartDir d = 1 := by
  have h0 := hr.not_isDownStep
  rw [gridDartDir]; split_ifs; rfl

private lemma gridDartDir_eq_two {m n : ℕ} {d : (rectGridGraph m n).Dart}
    (hu : IsUpStep d.fst d.snd) : gridDartDir d = 2 := by
  have h0 := hu.not_isDownStep; have h1 := hu.not_isRightStep
  rw [gridDartDir]; split_ifs; rfl

private lemma gridDartDir_eq_three {m n : ℕ} {d : (rectGridGraph m n).Dart}
    (hl : IsLeftStep d.fst d.snd) : gridDartDir d = 3 := by
  have h0 := hl.not_isDownStep; have h1 := hl.not_isRightStep; have h2 := hl.not_isUpStep
  rw [gridDartDir]; split_ifs; rfl

private lemma maskBit_gridAvail_gridDartDir {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    maskBit (gridAvail d.fst) (gridDartDir d) = true := by
  rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
  · rw [gridDartDir_eq_two hu]
    simp only [gridAvail, maskBit, decide_eq_true_eq]
    rw [isUpStep_iff] at hu; omega
  · rw [gridDartDir_eq_zero hd]
    simp only [gridAvail, maskBit, decide_eq_true_eq]
    rw [isDownStep_iff] at hd; omega
  · rw [gridDartDir_eq_three hl]
    simp only [gridAvail, maskBit, decide_eq_true_eq]
    rw [isLeftStep_iff] at hl; omega
  · rw [gridDartDir_eq_one hr]
    simp only [gridAvail, maskBit, decide_eq_true_eq]
    rw [isRightStep_iff] at hr; omega

private lemma gridDartDir_symm {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    gridDartDir d.symm = gridDartDir d + 2 := by
  rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
  · rw [gridDartDir_eq_two hu, gridDartDir_eq_zero (isUpStep_symm_iff.mp hu)]; rfl
  · rw [gridDartDir_eq_zero hd, gridDartDir_eq_two (isUpStep_symm_iff.mpr hd)]; rfl
  · rw [gridDartDir_eq_three hl, gridDartDir_eq_one (isLeftStep_symm_iff.mp hl)]; rfl
  · rw [gridDartDir_eq_one hr, gridDartDir_eq_three (isLeftStep_symm_iff.mpr hr)]; rfl

private def mkGridDart {m n : ℕ} (u : Fin m × Fin n) (k : Fin 4)
    (hk : maskBit (gridAvail u) k = true) : (rectGridGraph m n).Dart :=
  match k with
  | 0 => ⟨(u, (⟨u.1.val + 1, by simpa [gridAvail, maskBit] using hk⟩, u.2)),
      IsDownStep.adj ⟨rfl, rfl⟩⟩
  | 1 => ⟨(u, (u.1, ⟨u.2.val + 1, by simpa [gridAvail, maskBit] using hk⟩)),
      IsRightStep.adj ⟨rfl, rfl⟩⟩
  | 2 => ⟨(u, (⟨u.1.val - 1, by
        have h : 0 < u.1.val := by simpa [gridAvail, maskBit] using hk
        omega⟩, u.2)),
      IsUpStep.adj ⟨by
        have h : 0 < u.1.val := by simpa [gridAvail, maskBit] using hk
        simp only; omega, rfl⟩⟩
  | 3 => ⟨(u, (u.1, ⟨u.2.val - 1, by
        have h : 0 < u.2.val := by simpa [gridAvail, maskBit] using hk
        omega⟩)),
      IsLeftStep.adj ⟨rfl, by
        have h : 0 < u.2.val := by simpa [gridAvail, maskBit] using hk
        simp only; omega⟩⟩

private lemma mkGridDart_fst {m n : ℕ} (u : Fin m × Fin n) (k : Fin 4)
    (hk : maskBit (gridAvail u) k = true) : (mkGridDart u k hk).fst = u := by
  fin_cases k <;> rfl

private lemma gridDartDir_mkGridDart {m n : ℕ} (u : Fin m × Fin n) (k : Fin 4)
    (hk : maskBit (gridAvail u) k = true) : gridDartDir (mkGridDart u k hk) = k := by
  fin_cases k
  · exact gridDartDir_eq_zero ⟨rfl, rfl⟩
  · exact gridDartDir_eq_one ⟨rfl, rfl⟩
  · have h : 0 < u.1.val := by simpa [gridAvail, maskBit] using hk
    refine gridDartDir_eq_two ?_
    rw [isUpStep_iff]
    exact ⟨by change (u.1.val - 1) + 1 = u.1.val; omega, rfl⟩
  · have h : 0 < u.2.val := by simpa [gridAvail, maskBit] using hk
    refine gridDartDir_eq_three ?_
    rw [isLeftStep_iff]
    exact ⟨rfl, by change (u.2.val - 1) + 1 = u.2.val; omega⟩

private lemma mkGridDart_congr {m n : ℕ} {u₁ u₂ : Fin m × Fin n} (hu : u₁ = u₂)
    {k₁ k₂ : Fin 4} (hk : k₁ = k₂)
    (h₁ : maskBit (gridAvail u₁) k₁ = true) (h₂ : maskBit (gridAvail u₂) k₂ = true) :
    mkGridDart u₁ k₁ h₁ = mkGridDart u₂ k₂ h₂ := by
  subst hu hk; rfl

private lemma mkGridDart_eta {m n : ℕ} (d : (rectGridGraph m n).Dart) :
    mkGridDart d.fst (gridDartDir d) (maskBit_gridAvail_gridDartDir d) = d := by
  rcases rectGridGraph_adj_iff_step.mp d.adj with hu | hd | hl | hr
  · have hdir : gridDartDir d = 2 := gridDartDir_eq_two hu
    rw [mkGridDart_congr rfl hdir _ (by rw [← hdir]; exact maskBit_gridAvail_gridDartDir d)]
    rw [isUpStep_iff] at hu
    refine Dart.ext _ _ (Prod.ext rfl (Prod.ext (Fin.ext ?_) hu.2.symm))
    simp only [mkGridDart]; omega
  · have hdir : gridDartDir d = 0 := gridDartDir_eq_zero hd
    rw [mkGridDart_congr rfl hdir _ (by rw [← hdir]; exact maskBit_gridAvail_gridDartDir d)]
    rw [isDownStep_iff] at hd
    refine Dart.ext _ _ (Prod.ext rfl (Prod.ext (Fin.ext ?_) hd.2.symm))
    simp only [mkGridDart]; omega
  · have hdir : gridDartDir d = 3 := gridDartDir_eq_three hl
    rw [mkGridDart_congr rfl hdir _ (by rw [← hdir]; exact maskBit_gridAvail_gridDartDir d)]
    rw [isLeftStep_iff] at hl
    refine Dart.ext _ _ (Prod.ext rfl (Prod.ext hl.1.symm (Fin.ext ?_)))
    simp only [mkGridDart]; omega
  · have hdir : gridDartDir d = 1 := gridDartDir_eq_one hr
    rw [mkGridDart_congr rfl hdir _ (by rw [← hdir]; exact maskBit_gridAvail_gridDartDir d)]
    rw [isRightStep_iff] at hr
    refine Dart.ext _ _ (Prod.ext rfl (Prod.ext hr.1.symm (Fin.ext ?_)))
    simp only [mkGridDart]; omega

private def gridRot (m n : ℕ) : Perm (rectGridGraph m n).Dart where
  toFun d := mkGridDart d.fst (nextDir (gridAvail d.fst) (gridDartDir d))
    (maskBit_nextDir _ _ (maskBit_gridAvail_gridDartDir d))
  invFun d := mkGridDart d.fst (prevDir (gridAvail d.fst) (gridDartDir d))
    (maskBit_prevDir _ _ (maskBit_gridAvail_gridDartDir d))
  left_inv d := by
    dsimp only
    rw [mkGridDart_congr (mkGridDart_fst _ _ _) (by
      rw [mkGridDart_fst, gridDartDir_mkGridDart,
        prevDir_nextDir _ _ (maskBit_gridAvail_gridDartDir d)])]
    exact mkGridDart_eta d
  right_inv d := by
    dsimp only
    rw [mkGridDart_congr (mkGridDart_fst _ _ _) (by
      rw [mkGridDart_fst, gridDartDir_mkGridDart,
        nextDir_prevDir _ _ (maskBit_gridAvail_gridDartDir d)])]
    exact mkGridDart_eta d

private lemma gridRot_pow_eq {m n : ℕ} (t : ℕ) (d : (rectGridGraph m n).Dart) :
    ((gridRot m n ^ t) d).fst = d.fst ∧
      gridDartDir ((gridRot m n ^ t) d) = (nextDir (gridAvail d.fst))^[t] (gridDartDir d) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    change (mkGridDart ((gridRot m n ^ k) d).fst
        (nextDir (gridAvail ((gridRot m n ^ k) d).fst) (gridDartDir ((gridRot m n ^ k) d)))
        _).fst = d.fst ∧
      gridDartDir (mkGridDart ((gridRot m n ^ k) d).fst
        (nextDir (gridAvail ((gridRot m n ^ k) d).fst) (gridDartDir ((gridRot m n ^ k) d)))
        _) = _
    refine ⟨(mkGridDart_fst _ _ _).trans ih.1, ?_⟩
    rw [gridDartDir_mkGridDart, ih.1, ih.2, Function.iterate_succ_apply']

private lemma isGraphRotation_gridRot (m n : ℕ) :
    IsGraphRotation (rectGridGraph m n) (gridRot m n) := by
  rw [isGraphRotation_iff]
  intro d₁ d₂
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hfst ↦ ?_⟩
  · have hfst_step : ∀ d : (rectGridGraph m n).Dart, (gridRot m n d).fst = d.fst := fun d ↦
      mkGridDart_fst _ _ _
    have hinv_step : ∀ d : (rectGridGraph m n).Dart, ((gridRot m n)⁻¹ d).fst = d.fst := fun d ↦ by
      have := hfst_step ((gridRot m n)⁻¹ d); simpa using this.symm
    have hpow : ∀ k : ℤ, ((gridRot m n ^ k) d₁).fst = d₁.fst := fun k ↦
      Int.induction_on k rfl
        (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hfst_step, ih])
        (fun _ ih ↦ by
          rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply,
            hinv_step, ih])
    exact (hpow z).symm.trans (congrArg (fun d : (rectGridGraph m n).Dart ↦ d.fst) hz)
  · have h1 := maskBit_gridAvail_gridDartDir d₁
    have h2 : maskBit (gridAvail d₁.fst) (gridDartDir d₂) = true :=
      hfst ▸ maskBit_gridAvail_gridDartDir d₂
    have hfin : ∀ t : ℕ, (nextDir (gridAvail d₁.fst))^[t] (gridDartDir d₁) = gridDartDir d₂ →
        (gridRot m n).SameCycle d₁ d₂ := fun t ht ↦ ⟨(t : ℤ), by
      rw [zpow_natCast]
      have hpow := gridRot_pow_eq t d₁
      rw [← mkGridDart_eta ((gridRot m n ^ t) d₁),
        mkGridDart_congr hpow.1 (hpow.2.trans ht) _ (hfst ▸ maskBit_gridAvail_gridDartDir d₂),
        mkGridDart_congr hfst rfl _ (maskBit_gridAvail_gridDartDir d₂)]
      exact mkGridDart_eta d₂⟩
    rcases nextDir_reach h1 h2 with h | h | h | h
    · exact hfin 0 h.symm
    · exact hfin 1 h.symm
    · exact hfin 2 h.symm
    · exact hfin 3 h.symm

private def sqDart0 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    (rectGridGraph m n).Dart :=
  mkGridDart (⟨i.val, by omega⟩, ⟨j.val, by omega⟩) 0 (by simp [gridAvail, maskBit]; omega)

private def sqDart1 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    (rectGridGraph m n).Dart :=
  mkGridDart (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) 1 (by simp [gridAvail, maskBit]; omega)

private def sqDart2 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    (rectGridGraph m n).Dart :=
  mkGridDart (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) 2 (by simp [gridAvail, maskBit])

private def sqDart3 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    (rectGridGraph m n).Dart :=
  mkGridDart (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) 3 (by simp [gridAvail, maskBit])

private lemma gridDartDir_sqDart0 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    gridDartDir (sqDart0 i j) = 0 := gridDartDir_mkGridDart _ _ _

private lemma gridDartDir_sqDart1 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    gridDartDir (sqDart1 i j) = 1 := gridDartDir_mkGridDart _ _ _

private lemma gridDartDir_sqDart2 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    gridDartDir (sqDart2 i j) = 2 := gridDartDir_mkGridDart _ _ _

private lemma gridDartDir_sqDart3 {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    gridDartDir (sqDart3 i j) = 3 := gridDartDir_mkGridDart _ _ _

private lemma rotationFacePerm_sqDarts {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) :
    let φ := rotationFacePerm (rectGridGraph m n) (gridRot m n)
    φ (sqDart0 i j) = sqDart1 i j ∧
    φ (sqDart1 i j) = sqDart2 i j ∧
    φ (sqDart2 i j) = sqDart3 i j ∧
    φ (sqDart3 i j) = sqDart0 i j := by
  intro φ
  have h0 : φ (sqDart0 i j) = sqDart1 i j := by
    rw [rotationFacePerm_apply]
    change mkGridDart (sqDart0 i j).symm.fst
      (prevDir (gridAvail (sqDart0 i j).symm.fst) (gridDartDir (sqDart0 i j).symm)) _ =
      sqDart1 i j
    have hfst : (sqDart0 i j).symm.fst = (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩) := rfl
    have hprev : prevDir (gridAvail (sqDart0 i j).symm.fst) (gridDartDir (sqDart0 i j).symm) =
        1 := by
      rw [gridDartDir_symm, gridDartDir_sqDart0, hfst]
      have h1 : decide (j.val + 1 < n) = true := by simp; omega
      have h2 : decide (0 < i.val + 1) = true := by simp
      dsimp only [gridAvail]
      rw [h1, h2]
      exact prevDir_face_0 _ _
    exact mkGridDart_congr hfst hprev _ _
  have h1 : φ (sqDart1 i j) = sqDart2 i j := by
    rw [rotationFacePerm_apply]
    change mkGridDart (sqDart1 i j).symm.fst
      (prevDir (gridAvail (sqDart1 i j).symm.fst) (gridDartDir (sqDart1 i j).symm)) _ =
      sqDart2 i j
    have hfst : (sqDart1 i j).symm.fst = (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) := rfl
    have hprev : prevDir (gridAvail (sqDart1 i j).symm.fst) (gridDartDir (sqDart1 i j).symm) =
        2 := by
      rw [gridDartDir_symm, gridDartDir_sqDart1, hfst]
      have h2 : decide (0 < i.val + 1) = true := by simp
      have h3 : decide (0 < j.val + 1) = true := by simp
      dsimp only [gridAvail]
      rw [h2, h3]
      exact prevDir_face_1 _ _
    exact mkGridDart_congr hfst hprev _ _
  have h2 : φ (sqDart2 i j) = sqDart3 i j := by
    rw [rotationFacePerm_apply]
    change mkGridDart (sqDart2 i j).symm.fst
      (prevDir (gridAvail (sqDart2 i j).symm.fst) (gridDartDir (sqDart2 i j).symm)) _ =
      sqDart3 i j
    have hfst : (sqDart2 i j).symm.fst = (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) := by
      simp [sqDart2, mkGridDart]
    have hprev : prevDir (gridAvail (sqDart2 i j).symm.fst) (gridDartDir (sqDart2 i j).symm) =
        3 := by
      rw [gridDartDir_symm, gridDartDir_sqDart2, hfst]
      have h0' : decide (i.val + 1 < m) = true := by simp; omega
      have h3 : decide (0 < j.val + 1) = true := by simp
      dsimp only [gridAvail]
      rw [h0', h3]
      exact prevDir_face_2 _ _
    exact mkGridDart_congr hfst hprev _ _
  have h3 : φ (sqDart3 i j) = sqDart0 i j := by
    rw [rotationFacePerm_apply]
    change mkGridDart (sqDart3 i j).symm.fst
      (prevDir (gridAvail (sqDart3 i j).symm.fst) (gridDartDir (sqDart3 i j).symm)) _ =
      sqDart0 i j
    have hfst : (sqDart3 i j).symm.fst = (⟨i.val, by omega⟩, ⟨j.val, by omega⟩) := by
      simp [sqDart3, mkGridDart]
    have hprev : prevDir (gridAvail (sqDart3 i j).symm.fst) (gridDartDir (sqDart3 i j).symm) =
        0 := by
      rw [gridDartDir_symm, gridDartDir_sqDart3, hfst]
      have h0' : decide (i.val + 1 < m) = true := by simp; omega
      have h1' : decide (j.val + 1 < n) = true := by simp; omega
      dsimp only [gridAvail]
      rw [h0', h1']
      exact prevDir_face_3 _ _
    exact mkGridDart_congr hfst hprev _ _
  exact ⟨h0, h1, h2, h3⟩

private lemma mem_sqOrbit_of_rotationFaceOf_eq {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1))
    {d : (rectGridGraph m n).Dart}
    (hd : rotationFaceOf (rectGridGraph m n) (gridRot m n) d =
      rotationFaceOf (rectGridGraph m n) (gridRot m n) (sqDart0 i j)) :
    d = sqDart0 i j ∨ d = sqDart1 i j ∨ d = sqDart2 i j ∨ d = sqDart3 i j := by
  let φ := rotationFacePerm (rectGridGraph m n) (gridRot m n)
  obtain ⟨h0, h1, h2, h3⟩ := rotationFacePerm_sqDarts i j
  have hi0 : φ⁻¹ (sqDart0 i j) = sqDart3 i j := φ.symm_apply_eq.mpr h3.symm
  have hi1 : φ⁻¹ (sqDart1 i j) = sqDart0 i j := φ.symm_apply_eq.mpr h0.symm
  have hi2 : φ⁻¹ (sqDart2 i j) = sqDart1 i j := φ.symm_apply_eq.mpr h1.symm
  have hi3 : φ⁻¹ (sqDart3 i j) = sqDart2 i j := φ.symm_apply_eq.mpr h2.symm
  obtain ⟨z, hz⟩ := ((rotationFaceOf_eq_iff (rectGridGraph m n) (gridRot m n)).mp hd).symm
  have hmem : ∀ k : ℤ, (φ ^ k) (sqDart0 i j) = sqDart0 i j ∨
      (φ ^ k) (sqDart0 i j) = sqDart1 i j ∨ (φ ^ k) (sqDart0 i j) = sqDart2 i j ∨
      (φ ^ k) (sqDart0 i j) = sqDart3 i j := fun k ↦ by
    refine Int.induction_on k (Or.inl rfl) ?_ ?_
    · intro a ih
      rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with ha | ha | ha | ha <;> rw [ha]
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
      · exact Or.inl h3
    · intro a ih
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
      rcases ih with ha | ha | ha | ha <;> rw [ha]
      · exact Or.inr (Or.inr (Or.inr hi0))
      · exact Or.inl hi1
      · exact Or.inr (Or.inl hi2)
      · exact Or.inr (Or.inr (Or.inl hi3))
  exact hz ▸ hmem z

private lemma graphGenus_rectGridGraph_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (rectGridGraph m n).graphGenus = 0 := by
  let G := rectGridGraph m n
  let ρ := gridRot m n
  let outDart : G.Dart :=
    mkGridDart (⟨1, by omega⟩, ⟨0, by omega⟩) 2 (by simp [gridAvail, maskBit])
  let embedFace : Option (Fin (m - 1) × Fin (n - 1)) → RotationFace G ρ
    | none => rotationFaceOf G ρ outDart
    | some (i, j) => rotationFaceOf G ρ (sqDart0 i j)
  have hinj : Function.Injective embedFace := by
    intro x₁ x₂ heq
    rcases x₁ with _ | ⟨i₁, j₁⟩ <;> rcases x₂ with _ | ⟨i₂, j₂⟩
    · rfl
    · rcases mem_sqOrbit_of_rotationFaceOf_eq i₂ j₂ heq with h | h | h | h
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_mkGridDart, gridDartDir_sqDart0] at hdir
        cases hdir
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_mkGridDart, gridDartDir_sqDart1] at hdir
        cases hdir
      · have hfst := congrArg (fun d : G.Dart ↦ d.fst.2.val) h
        simp only [outDart, sqDart2, mkGridDart_fst] at hfst
        omega
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_mkGridDart, gridDartDir_sqDart3] at hdir
        cases hdir
    · rcases mem_sqOrbit_of_rotationFaceOf_eq i₁ j₁ heq.symm with h | h | h | h
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_mkGridDart, gridDartDir_sqDart0] at hdir
        cases hdir
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_mkGridDart, gridDartDir_sqDart1] at hdir
        cases hdir
      · have hfst := congrArg (fun d : G.Dart ↦ d.fst.2.val) h
        simp only [outDart, sqDart2, mkGridDart_fst] at hfst
        omega
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_mkGridDart, gridDartDir_sqDart3] at hdir
        cases hdir
    · rcases mem_sqOrbit_of_rotationFaceOf_eq i₂ j₂ heq with h | h | h | h
      · have hfst := congrArg (fun d : G.Dart ↦ d.fst) h
        have hi : i₁ = i₂ := Fin.ext (by simpa [sqDart0, mkGridDart] using congrArg Prod.fst hfst)
        have hj : j₁ = j₂ := Fin.ext (by simpa [sqDart0, mkGridDart] using congrArg Prod.snd hfst)
        rw [hi, hj]
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_sqDart0, gridDartDir_sqDart1] at hdir
        cases hdir
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_sqDart0, gridDartDir_sqDart2] at hdir
        cases hdir
      · have hdir := congrArg gridDartDir h
        rw [gridDartDir_sqDart0, gridDartDir_sqDart3] at hdir
        cases hdir
  have hF : (m - 1) * (n - 1) + 1 ≤ Fintype.card (RotationFace G ρ) := by
    have hle := Fintype.card_le_of_injective embedFace hinj
    simpa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using hle
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have heul := euler_formula_of_isGraphRotation (connected_rectGridGraph (m := m) (n := n))
    ⟨outDart⟩ (isGraphRotation_gridRot m n)
  have hV : Fintype.card (Fin m × Fin n) = m * n := by simp
  have hE := card_edgeFinset_rectGridGraph m n
  have hV_z : (Fintype.card (Fin m × Fin n) : ℤ) = (m : ℤ) * (n : ℤ) := by
    exact_mod_cast hV
  have hE_z : (G.edgeFinset.card : ℤ) =
      ((m : ℤ) - 1) * (n : ℤ) + (m : ℤ) * ((n : ℤ) - 1) := by
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    have hE' : (G.edgeFinset.card : ℤ) = (((m - 1) * n + m * (n - 1) : ℕ) : ℤ) := by
      exact_mod_cast hE
    push_cast [hm1, hn1] at hE'
    exact hE'
  have hF_z : ((m : ℤ) - 1) * ((n : ℤ) - 1) + 1 ≤ (Fintype.card (RotationFace G ρ) : ℤ) := by
    have hm1 : 1 ≤ m := by omega
    have hn1 : 1 ≤ n := by omega
    have hF' : (((m - 1) * (n - 1) + 1 : ℕ) : ℤ) ≤ (Fintype.card (RotationFace G ρ) : ℤ) := by
      exact_mod_cast hF
    push_cast [hm1, hn1] at hF'
    exact hF'
  have hrot0 : rotationGenus G ρ = 0 := by
    have halg : (m : ℤ) * n - ((m - 1) * n + m * (n - 1)) + ((m - 1) * (n - 1) + 1) = 2 := by
      ring
    change (Fintype.card (Fin m × Fin n) : ℤ) - G.edgeFinset.card +
        Fintype.card (RotationFace G ρ) = 2 - 2 * (rotationGenus G ρ : ℤ) at heul
    omega
  exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus (isGraphRotation_gridRot m n)).trans
    hrot0.le)

/-- Every finite rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` has orientable
combinatorial genus `0`. -/
theorem graphGenus_rectGridGraph (m n : ℕ) : (rectGridGraph m n).graphGenus = 0 := by
  let f : Fin m × Fin n → Fin (max m 2) × Fin (max n 2) := fun u ↦
    (Fin.castLE (le_max_left m 2) u.1, Fin.castLE (le_max_left n 2) u.2)
  have hfinj : Function.Injective f := fun u v huv ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj huv
    exact Prod.ext (Fin.castLE_injective (le_max_left m 2) h1)
      (Fin.castLE_injective (le_max_left n 2) h2)
  have hfadj : ∀ ⦃u v : Fin m × Fin n⦄,
      (rectGridGraph m n).Adj u v → (rectGridGraph (max m 2) (max n 2)).Adj (f u) (f v) := by
    intro u v huv
    rw [rectGridGraph_adj, rectGridDist_def] at huv ⊢
    exact huv
  have hmin : IsMinor (rectGridGraph m n) (rectGridGraph (max m 2) (max n 2)) :=
    IsMinor.of_injective_of_adj hfinj hfadj
  have hle := hmin.graphGenus_le
  rw [graphGenus_rectGridGraph_of_two_le (le_max_right m 2) (le_max_right n 2)] at hle
  exact Nat.eq_zero_of_le_zero hle

end RectGridGenus

end Combinatorics.Grid

namespace SimpleGraph

/-! ### A genus-zero rotation for each plane graph -/

section TopologicalPlanarityAndGenus

/-- Every finite topologically planar simple graph has orientable combinatorial genus `0`. -/
theorem IsTopologicallyPlanar.graphGenus_eq_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.graphGenus = 0 := by
  obtain ⟨R, hR⟩ := hG.exists_isMinor_rectGridGraph
  have hle := hR.graphGenus_le
  rw [Combinatorics.Grid.graphGenus_rectGridGraph R R] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Every finite topologically planar simple graph admits a graph rotation system of rotation
genus `0`. -/
theorem IsTopologicallyPlanar.exists_isGraphRotation_rotationGenus_eq_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    ∃ ρ : Equiv.Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = 0 := by
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  exact ⟨ρ, hρ, hgen.trans hG.graphGenus_eq_zero⟩

end TopologicalPlanarityAndGenus

end SimpleGraph
