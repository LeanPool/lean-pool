/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Marks

/-!
# Collar stencil

Recover the marked word from its central stencil outside extra low sites.
-/

@[expose] public section

noncomputable section
open C185Square Set
namespace C185Collar
/-- Length of an eight-edge core with a collar of width `d` on each side. -/
def span (d : ℕ) := d+8+d
/-- Translate a core edge index into the full collared segment. -/
def idx (d : ℕ) (k : Fin 8) : Fin (span d) := ⟨d+k.val,by have := k.isLt; dsimp [span]; omega⟩
/-- Translate a core site index into the full collared segment. -/
def pos (d : ℕ) (k : Fin 9) : Fin (span d + 1) := ⟨d+k.val,by have := k.isLt; dsimp [span]; omega⟩
/-- The four odd-indexed core sites forced below the threshold by a mark. -/
def lows (d : ℕ) : Fin 4 ↪ Fin (span d + 1) :=
  ⟨fun i => pos d (oddSite i), by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [pos, oddSite] at this
    omega⟩
/-- Restrict a collared word to its eight central letters. -/
def central (d : ℕ) (w : C185Fine.Cell (span d)) : C185Fine.Cell 8 := fun k => w (idx d k)
/-- Read the optional mark determined by the central letters of a collared word. -/
def coarse (d : ℕ) (w : C185Fine.Cell (span d)) := mark (central d w)
/-- Return the full collared word when its central letters carry a mark. -/
def detailed (d : ℕ) (w : C185Fine.Cell (span d)) := (coarse d w).map (fun _ => w)

/-- The alternating core word with its two endpoint letters fixed by the mark. -/
def coreWord (a : Mark) : C185Fine.Cell 8 :=
  ![if a.1 then 2 else 0, 1, 2, 1, 2, 1, 2, if a.2 then 1 else 0]

/-- The marked core word extended by zeros on the two collars. -/
def stencil (d : ℕ) (a : Mark) (j : Fin (span d)) : Fin 3 :=
  if h : d ≤ j.val ∧ j.val < d+8 then coreWord a ⟨j.val-d,by omega⟩ else 0

theorem central_cell (d : ℕ) (s : ℝ) (x : Fin (span d + 1) → ℝ) :
    central d (cell (span d) s x) = cell 8 s (x ∘ pos d) := by
  funext j; unfold central cell; congr 2

theorem stencil_idx (d : ℕ) (a : Mark) (j : Fin 8) :
    stencil d a (idx d j) = coreWord a j := by
  have h := j.isLt
  simp [stencil,idx,h]

theorem project_exact (d : ℕ) (w : C185Fine.Cell (span d)) :
    (detailed d w).bind (coarse d) = coarse d w := by
  cases h : coarse d w <;> simp [detailed,h]

private theorem trigger {w : C185Fine.Cell 8} {a : Mark} (h : mark w = some a) :
    base w ∧ a=(decide (w 0=2),decide (w 7=1)) := by
  classical unfold mark at h; split_ifs at h with hb; simp_all

theorem forced_four {d : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (x : Fin (span d + 1) → ℝ) (hx : ∀ i, x i ∈ Ioc (0 : ℝ) 1)
    {a : Mark} (ha : coarse d (cell (span d) s x) = some a) :
    ∀ i, x (lows d i) < s := by
  unfold coarse at ha; rw [central_cell] at ha
  rcases (trigger ha).1 with ⟨hA,hB,hC,hD,hE,hF⟩
  change C185Square.code s _ _ = 1 at hA hC hE
  change C185Square.code s _ _ = 2 at hF
  rw [code_one] at hA hC hE
  change C185Square.code s (x (pos d 6)) (x (pos d 7)) = 2 at hF
  rw [code_two h1 (hx (pos d 6)).1.le (hx (pos d 7)).1.le] at hF
  have cap (j : Fin 9) := mul_le_of_le_one_right h0 (hx (pos d j)).2
  intro i; fin_cases i
  · exact hA.trans_le (cap 2)
  · exact hC.trans_le (cap 4)
  · exact hE.trans_le (cap 6)
  · exact hF.trans_le (cap 6)

private theorem inactive {s u v : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) (hv : s ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) : C185Square.code s u v = 0 := by
  have h := (mul_le_of_le_one_right hs hv').trans hu
  have h' := (mul_le_of_le_one_right hs hu').trans hv
  simp [C185Square.code,not_lt.mpr h,not_lt.mpr h']

private theorem center_recover {s : ℝ} (hs : 0 ≤ s) (x : Fin 9 → ℝ)
    (hx : ∀ i, x i ≤ 1) (hL : s ≤ x 0) (hR : s ≤ x 8)
    {a : Mark} (h : mark (cell 8 s x) = some a) : cell 8 s x = coreWord a := by
  rcases trigger h with ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,rfl⟩
  have hA : cell 8 s x 0 ≠ 1 := by
    change C185Square.code s _ _ ≠ 1
    intro hz
    exact (not_lt.mpr ((mul_le_of_le_one_right hs (hx 1)).trans hL)) ((code_one ..).mp hz)
  have hB : cell 8 s x 7 ≠ 2 := by
    have hh := not_lt.mpr ((mul_le_of_le_one_right hs (hx 7)).trans hR)
    change C185Square.code s (x 7) (x 8) ≠ 2
    simp only [C185Square.code, ite_eq_right hh]
    split_ifs <;> decide
  funext j; fin_cases j
  · change cell 8 s x 0 = if decide (cell 8 s x 0=2) then 2 else 0
    generalize cell 8 s x 0=z at *; fin_cases z <;> simp_all
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · change cell 8 s x 7 = if decide (cell 8 s x 7=1) then 1 else 0
    generalize cell 8 s x 7=z at *; fin_cases z <;> simp_all

theorem recover_off_extra {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (x : Fin (span d + 1) → ℝ) (hx : ∀ i, x i ≤ 1)
    (clear : ∀ i ∉ range (lows d), s ≤ x i) :
    detailed d (cell (span d) s x) = (coarse d (cell (span d) s x)).map (stencil d) := by
  cases hh : coarse d (cell (span d) s x) with
  | none => simp [detailed,hh]
  | some a =>
    simp only [detailed,hh,Option.map_some,Option.some.injEq]
    unfold coarse at hh; rw [central_cell] at hh
    have endpoint (k : Fin 9) (hk : k=0 ∨ k=8) : s ≤ x (pos d k) := by
      apply clear
      rintro ⟨i,he⟩
      have eq := congrArg Fin.val he; have hi := i.isLt
      change d+(2*i.val+1)=d+k.val at eq
      rcases hk with rfl|rfl
      · norm_num at eq
      · norm_num at eq; omega
    have hcen := center_recover hs (x ∘ pos d) (fun _ => hx _)
      (endpoint 0 (.inl rfl)) (endpoint 8 (.inr rfl)) hh
    funext j
    by_cases hj : d ≤ j.val ∧ j.val < d+8
    · let k : Fin 8 := ⟨j.val-d,by omega⟩
      have he : idx d k=j := Fin.ext (by dsimp [idx,k]; omega)
      rw [←he,stencil_idx,←hcen,←central_cell]; rfl
    · have hl : j.castSucc ∉ range (lows d) := by
        rintro ⟨i, he⟩
        have eq := congrArg Fin.val he
        have := i.isLt
        change d + (2 * i.val + 1) = j.val at eq
        omega
      have hr : j.succ ∉ range (lows d) := by
        rintro ⟨i, he⟩
        have eq := congrArg Fin.val he
        have := i.isLt
        change d + (2 * i.val + 1) = j.val + 1 at eq
        omega
      simp only [stencil, hj, ↓reduceDIte]
      exact inactive hs (clear _ hl) (clear _ hr) (hx _) (hx _)

end C185Collar
