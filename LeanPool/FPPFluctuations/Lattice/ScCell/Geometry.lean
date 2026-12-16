/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic geometry for scale cells

Each center is shifted backward by its depth's longitudinal scale.
The rounded edges retain a positive longitudinal component and have a
bounded physical rounding residual.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance Filter Set
open scoped Topology

/-- Dyadic cell scale obtained by halving `a` at each level. -/
noncomputable def scCellScale (a : ℝ) (k : ℕ) : ℝ := a * (1 / 2 : ℝ) ^ k

theorem scCellScale_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < scCellScale a k := by
  unfold scCellScale
  positivity

theorem scCellScale_succ (a : ℝ) (k : ℕ) :
    scCellScale a (k + 1) = scCellScale a k / 2 := by
  unfold scCellScale
  rw [pow_succ]
  ring

theorem scCellScale_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : scCellScale a k ≤ a := by
  unfold scCellScale
  exact mul_le_of_le_one_right ha (pow_le_one₀ (by norm_num) (by norm_num))

theorem scCellScale_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (scCellScale a) :=
  antitone_nat_of_succ_le fun k => by
    rw [scCellScale_succ]
    exact div_le_self (mul_nonneg ha (by positivity)) (by norm_num)

/-- Sign corresponding to a binary branch choice. -/
def scCellSign (b : Bool) : ℝ := if b then 1 else -1

theorem scCellSign_abs (b : Bool) : |scCellSign b| = 1 := by cases b <;> norm_num [scCellSign]

/-- Pair of binary choices determining a subdivision step. -/
abbrev ScCellBranch := Bool × Bool

/-- Cell center reached by following the branch sequence from the initial center. -/
noncomputable def scCellCenter (a θ : ℝ) (z : ℝ × ℝ) :
    (k : ℕ) → (Fin k → ScCellBranch) → ℝ × ℝ
  | 0, _ => z
  | k + 1, p =>
    let q := scCellCenter a θ z k (Fin.init p)
    let e := p (Fin.last k)
    (q.1 + scCellSign e.1 * (θ * scCellScale a k / 4),
      q.2 + scCellSign e.2 * (θ * scCellScale a k / 4))

theorem scCellCenter_succ (a θ : ℝ) (z : ℝ × ℝ) (k : ℕ)
    (p : Fin (k + 1) → ScCellBranch) :
    scCellCenter a θ z (k + 1) p =
      ((scCellCenter a θ z k (Fin.init p)).1 +
          scCellSign (p (Fin.last k)).1 * (θ * scCellScale a k / 4),
        (scCellCenter a θ z k (Fin.init p)).2 +
          scCellSign (p (Fin.last k)).2 * (θ * scCellScale a k / 4)) := by
  rfl

theorem scCell_choose_sign (x q s : ℝ) (_hs : 0 ≤ s)
    (hx : |x - q| ≤ s / 2) :
    ∃ b : Bool, |x - (q + scCellSign b * (s / 4))| ≤ s / 4 := by
  rw [abs_le] at hx
  by_cases h : q ≤ x
  · refine ⟨true, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [scCellSign, ite_true, one_mul] <;> linarith
  · refine ⟨false, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [scCellSign, Bool.false_eq_true, ite_false,
      neg_mul, one_mul] <;> linarith

theorem scCellCenter_cover {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (z w : ℝ × ℝ) (h₁ : |w.1 - z.1| ≤ θ * a / 2) (h₂ : |w.2 - z.2| ≤ θ * a / 2)
    (k : ℕ) :
    ∃ p : Fin k → ScCellBranch,
      |w.1 - (scCellCenter a θ z k p).1| ≤ θ * scCellScale a k / 2 ∧
      |w.2 - (scCellCenter a θ z k p).2| ≤ θ * scCellScale a k / 2 := by
  induction k with
  | zero =>
    exact ⟨fun _ => (false, false), by simpa [scCellCenter, scCellScale] using h₁,
      by simpa [scCellCenter, scCellScale] using h₂⟩
  | succ k ih =>
    obtain ⟨p, hp₁, hp₂⟩ := ih
    obtain ⟨e, he⟩ := scCell_choose_sign _ _ _ (mul_nonneg hθ (scCellScale_pos ha k).le) hp₁
    obtain ⟨f, hf⟩ := scCell_choose_sign _ _ _ (mul_nonneg hθ (scCellScale_pos ha k).le) hp₂
    refine ⟨Fin.snoc p (e, f), ?_⟩
    rw [scCellCenter_succ, Fin.init_snoc, Fin.snoc_last, scCellScale_succ]
    exact ⟨by linarith only [he], by linarith only [hf]⟩

/-- Node of the subdivided cell corresponding to the given branch sequence. -/
noncomputable def scCellNode (a θ : ℝ) (j : ℕ) (p : Fin j → ScCellBranch) : ℝ × ℝ :=
  let c := scCellCenter a (2 * θ) (a, 0) j p
  (c.1 - scCellScale a j, c.2)

/-- Round the physical coordinates of a point in the cell chart. -/
noncomputable def scCellRound (n t w : ℝ) (z : ℝ × ℝ) : Vertex 1 :=
  vtx (round (n * z.1)) (round (t * (n * z.1) + w * z.2))

theorem scCell_vtx_self (z : Vertex 1) : vtx z.1 (z.2 0) = z := by
  refine Prod.ext (show (vtx z.1 (z.2 0)).1 = z.1 from rfl) ?_
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem scCell_round_node_zero (n t w a θ : ℝ) (p : Fin 0 → ScCellBranch) :
    scCellRound n t w (scCellNode a θ 0 p) = 0 := by
  simp [scCellNode, scCellCenter, scCellScale, scCellRound, vtx, Pi.zero_def]

private theorem scCell_round_errors (n t w : ℝ) (z : ℝ × ℝ) :
    |((scCellRound n t w z).1 : ℝ) - n * z.1| ≤ 1 / 2 ∧
    |((scCellRound n t w z).2 0 : ℝ) - (t * (n * z.1) + w * z.2)| ≤ 1 / 2 := by
  exact ⟨(abs_sub_comm _ _).trans_le (abs_sub_round _),
    (abs_sub_comm _ _).trans_le (abs_sub_round _)⟩

private theorem scCell_ideal_edge {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 8)
    (j : ℕ) (p : Fin (j + 1) → ScCellBranch) :
    let z := scCellNode a θ j (Fin.init p)
    let z' := scCellNode a θ (j + 1) p
    scCellScale a j / 3 ≤ z'.1 - z.1 ∧ z'.1 - z.1 ≤ 2 * scCellScale a j / 3 ∧
      |z'.2 - z.2| ≤ θ * scCellScale a j / 2 := by
  have hd := (scCellScale_pos ha j).le
  have hbound := mul_le_mul_of_nonneg_right hθ₁ hd
  have hh (b : Bool) : |scCellSign b * (2 * θ * scCellScale a j / 4)| ≤
      θ * scCellScale a j / 2 := by
    rw [abs_mul, scCellSign_abs, one_mul, abs_of_nonneg (by positivity)]
    ring_nf
    rfl
  have h₁ := abs_le.mp (hh (p (Fin.last j)).1)
  have h₂ := hh (p (Fin.last j)).2
  dsimp only [scCellNode]
  rw [scCellCenter_succ, scCellScale_succ]
  dsimp only
  refine ⟨by linarith only [h₁.1, hbound, hd], by linarith only [h₁.2, hbound, hd], ?_⟩
  rwa [add_sub_cancel_left]

private theorem scCell_round_chord (n t w : ℝ) (z z' : ℝ × ℝ) :
    let q := scCellRound n t w z' - scCellRound n t w z
    |(q.1 : ℝ) - n * (z'.1 - z.1)| ≤ 1 ∧
      |(q.2 0 : ℝ) - (t * (n * (z'.1 - z.1)) + w * (z'.2 - z.2))| ≤ 1 := by
  have h := scCell_round_errors n t w z
  have h' := scCell_round_errors n t w z'
  dsimp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  simp only [Int.cast_sub]
  constructor
  · rw [show ((scCellRound n t w z').1 : ℝ) - (scCellRound n t w z).1 -
        n * (z'.1 - z.1) =
      (((scCellRound n t w z').1 : ℝ) - n * z'.1) -
        (((scCellRound n t w z).1 : ℝ) - n * z.1) by ring]
    exact (abs_sub _ _).trans (by linarith only [h.1, h'.1])
  · rw [show ((scCellRound n t w z').2 0 : ℝ) - (scCellRound n t w z).2 0 -
        (t * (n * (z'.1 - z.1)) + w * (z'.2 - z.2)) =
      (((scCellRound n t w z').2 0 : ℝ) - (t * (n * z'.1) + w * z'.2)) -
        (((scCellRound n t w z).2 0 : ℝ) - (t * (n * z.1) + w * z.2)) by ring]
    exact (abs_sub _ _).trans (by linarith only [h.2, h'.2])

private theorem scCell_physical_edge {n t w δ θ X y : ℝ} (ht : |t| ≤ 2) (hw : 0 < w)
    (hwn : w ≤ n) (hδ : 0 < δ) (hθ₁ : θ ≤ 1 / 8) (hj : 32 ≤ n * δ)
    (d : Vertex 1) (hlo : n * δ / 3 ≤ X) (hhi : X ≤ 3 * n * δ / 2)
    (hy : |y| ≤ θ * δ) (hx : |(d.1 : ℝ) - X| ≤ 1)
    (hk : |(d.2 0 : ℝ) - (t * X + w * y)| ≤ 1) :
    n * δ / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * δ ∧
      |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧ |(d.2 0 : ℝ)| ≤ 3 * d.1 := by
  have hn : 0 ≤ n := hw.le.trans hwn
  have hs : n * δ / 4 ≤ (d.1 : ℝ) := by linarith only [(abs_le.mp hx).1, hlo, hj]
  have hs' : (d.1 : ℝ) ≤ 2 * n * δ := by linarith only [(abs_le.mp hx).2, hhi, hj]
  have hs₀ : 0 ≤ (d.1 : ℝ) := by linarith only [hs, hj]
  have hround : |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 := calc
    _ = |((d.2 0 : ℝ) - (t * X + w * y)) - t * ((d.1 : ℝ) - X)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by
      rw [abs_mul]
      linarith only [hk, mul_le_mul ht hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)])
  have hwy : w * |y| ≤ n * δ / 8 := by
    calc
      _ ≤ n * (θ * δ) := mul_le_mul hwn hy (abs_nonneg _) hn
      _ ≤ _ := by
        have hθd := mul_le_mul_of_nonneg_right hθ₁ hδ.le
        linarith only [mul_le_mul_of_nonneg_left hθd hn]
  refine ⟨hs, hs', hround, ?_⟩
  calc
    |(d.2 0 : ℝ)| = |((d.2 0 : ℝ) - t * d.1 - w * y) + (t * d.1 + w * y)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le ..).trans (by
      have hh := abs_add_le (t * (d.1 : ℝ)) (w * y)
      rw [abs_mul, abs_mul, abs_of_nonneg hs₀, abs_of_pos hw] at hh
      linarith only [hh, hround, hwy, hs, hj, mul_le_mul_of_nonneg_right ht hs₀])

theorem scCell_rounded_edge {n t w a θ : ℝ} (hn : 0 < n) (ht : |t| ≤ 2) (hw : 0 < w)
    (hwn : w ≤ n) (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 8)
    (j : ℕ) (hj : 32 ≤ n * scCellScale a j) (p : Fin (j + 1) → ScCellBranch) :
    let z := scCellNode a θ j (Fin.init p)
    let z' := scCellNode a θ (j + 1) p
    let d := scCellRound n t w z' - scCellRound n t w z
    let y := z'.2 - z.2
    n * scCellScale a j / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * scCellScale a j ∧
      |y| ≤ θ * scCellScale a j ∧ |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧
      |(d.2 0 : ℝ)| ≤ 3 * d.1 := by
  dsimp only
  let z := scCellNode a θ j (Fin.init p)
  let z' := scCellNode a θ (j + 1) p
  let d := scCellRound n t w z' - scCellRound n t w z
  let X := n * (z'.1 - z.1)
  let y := z'.2 - z.2
  obtain ⟨hlo, hhi, hy⟩ := scCell_ideal_edge ha hθ hθ₁ j p
  obtain ⟨hx, hk⟩ := scCell_round_chord n t w z z'
  have hlo' := mul_le_mul_of_nonneg_left hlo hn.le
  have hhi' := mul_le_mul_of_nonneg_left hhi hn.le
  have hδ := scCellScale_pos ha j
  have hy' : |y| ≤ θ * scCellScale a j := hy.trans (by
    linarith only [mul_nonneg hθ hδ.le])
  obtain ⟨hs, hs', hr, hk'⟩ := scCell_physical_edge ht hw hwn hδ hθ₁ hj d
    (X := X) (y := y) (by dsimp only [X, z, z']; linarith only [hlo'])
    (by dsimp only [X, z, z']; linarith only [hhi', hj]) hy' hx hk
  exact ⟨hs, hs', hy', hr, hk'⟩

theorem scCell_terminal_edge {n t w a θ : ℝ} (hn : 0 < n) (ht : |t| ≤ 2) (hw : 0 < w)
    (hwn : w ≤ n) (ha : 0 < a) (hθ₁ : θ ≤ 1 / 8) (J : ℕ)
    (hJ : 32 ≤ n * scCellScale a J) (hJ' : n * scCellScale a J < 64)
    (p : Fin J → ScCellBranch) (q : Vertex 1)
    (h₁ : |scCoordR n q - (scCellCenter a (2 * θ) (a, 0) J p).1| ≤ θ * scCellScale a J)
    (h₂ : |scCoordY t w q - (scCellCenter a (2 * θ) (a, 0) J p).2| ≤ θ * scCellScale a J) :
    let z := scCellNode a θ J p
    let d := q - scCellRound n t w z
    let y := scCoordY t w q - z.2
    n * scCellScale a J / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * scCellScale a J ∧
      |y| ≤ θ * scCellScale a J ∧ |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧
      |(d.2 0 : ℝ)| ≤ 3 * d.1 ∧ |(d.1 : ℝ)| ≤ 400 ∧ |(d.2 0 : ℝ)| ≤ 400 := by
  dsimp only
  let z := scCellNode a θ J p
  let z' := (scCoordR n q, scCoordY t w q)
  let d := q - scCellRound n t w z
  let X := n * (z'.1 - z.1)
  let y := z'.2 - z.2
  have hq : scCellRound n t w z' = q := by
    have hu : n * ((q.1 : ℝ) / n) = q.1 := by field_simp
    have hv : t * (q.1 : ℝ) + w * (((q.2 0 : ℝ) - t * q.1) / w) = q.2 0 := by field_simp; ring
    dsimp only [z', scCellRound, scCoordR, scCoordY]
    rw [hu, hv, round_intCast, round_intCast, scCell_vtx_self]
  obtain ⟨hx, hk⟩ := scCell_round_chord n t w z z'
  rw [hq] at hx hk
  have hδ := scCellScale_pos ha J
  have hθδ := mul_le_mul_of_nonneg_right hθ₁ hδ.le
  have hl : scCellScale a J / 3 ≤ z'.1 - z.1 := by
    dsimp only [z, z', scCellNode]
    linarith only [(abs_le.mp h₁).1, hθδ, hδ]
  have hh : z'.1 - z.1 ≤ 3 * scCellScale a J / 2 := by
    dsimp only [z, z', scCellNode]
    linarith only [(abs_le.mp h₁).2, hθδ, hδ]
  have hlo := mul_le_mul_of_nonneg_left hl hn.le
  have hhi := mul_le_mul_of_nonneg_left hh hn.le
  obtain ⟨hs, hs', hr, hslope⟩ := scCell_physical_edge ht hw hwn hδ hθ₁ hJ d
    (X := X) (y := y) (by dsimp only [X]; linarith only [hlo])
    (by dsimp only [X]; linarith only [hhi]) h₂ hx hk
  refine ⟨hs, hs', h₂, hr, hslope, ?_, by linarith only [hslope, hs', hJ']⟩
  rw [abs_of_nonneg (by linarith only [hs, hJ])]
  linarith only [hs', hJ']

theorem scCell_stop {n a : ℝ} (h : 32 ≤ n * a) :
    ∃ J : ℕ, 32 ≤ n * scCellScale a J ∧ n * scCellScale a J < 64 ∧
      ∀ j ≤ J, 32 ≤ n * scCellScale a j := by
  have hlim : Tendsto (fun j => (n * a) * (1 / 2 : ℝ) ^ j) atTop (𝓝 ((n * a) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  have hev := hlim.eventually (gt_mem_nhds (show (n * a) * 0 < 64 by rw [mul_zero]; norm_num))
  have hex : ∃ J : ℕ, n * scCellScale a J < 64 := by
    obtain ⟨J, hJ⟩ := hev.exists
    exact ⟨J, by simpa only [scCellScale, mul_assoc] using hJ⟩
  have hstop : 32 ≤ n * scCellScale a (Nat.find hex) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hzero | hpos
    · rw [hzero]
      simpa only [scCellScale, pow_zero, mul_one] using h
    · obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hbefore := Nat.find_min hex (show J < Nat.find hex by omega)
      rw [hJ, scCellScale_succ]
      linarith only [le_of_not_gt hbefore]
  refine ⟨Nat.find hex, hstop, Nat.find_spec hex, ?_⟩
  intro j hj
  rcases lt_or_eq_of_le hj with hj | rfl
  · exact (by norm_num : (32 : ℝ) ≤ 64).trans (le_of_not_gt (Nat.find_min hex hj))
  · exact hstop

end FPPLattice
