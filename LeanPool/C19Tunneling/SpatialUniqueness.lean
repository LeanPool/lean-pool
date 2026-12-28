/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Harmonic

/-! # Obstruction to an exactly homogeneous outgoing lead in the static axial sector -/

@[expose] public section
namespace Tunneling

noncomputable section

open scoped ComplexConjugate

/-- Agreement of the matter and chi amplitudes on one plane. -/
def SamePlane (p a q b : Profile) (i : ℤ) : Prop := p i = q i ∧ a i = b i

theorem same_plane_laplacians {freqSq : ℝ} {p a q b : Profile} {i : ℤ}
    (left : HarmonicProfile freqSq p a) (right : HarmonicProfile freqSq q b)
    (center : SamePlane p a q b i) (hn : a i ≠ 0) :
    lineLap a i = lineLap b i ∧ lineLap (weighted p a) i = lineLap (weighted q b) i := by
  obtain ⟨ep, ea⟩ := center
  have m := (left i).1
  have m' := (right i).1
  unfold matterGrad at m m'
  rw [← ep, ← ea] at m'
  have hprod : conj (a i) * (lineLap (weighted p a) i - lineLap (weighted q b) i) = 0 := by
    linear_combination 361 * m - 361 * m'
  have hc : conj (a i) ≠ 0 := by simpa using hn
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hc)
  have c := (left i).2
  have c' := (right i).2
  unfold regulatorGrad at c c'
  rw [ep, ea, hw] at c
  exact ⟨by linear_combination c - c', hw⟩

theorem continue_to_neighbor {freqSq : ℝ} {p a q b : Profile} {i j k : ℤ}
    (left : HarmonicProfile freqSq p a) (right : HarmonicProfile freqSq q b)
    (orientation : (j = i + 1 ∧ k = i - 1) ∨ (j = i - 1 ∧ k = i + 1))
    (center : SamePlane p a q b i) (near : SamePlane p a q b j)
    (hi : a i ≠ 0) (hk : a k ≠ 0) : SamePlane p a q b k := by
  obtain ⟨ha, hw⟩ := same_plane_laplacians left right center hi
  have centerW : weighted p a i = weighted q b i := by simp [weighted, center.1, center.2]
  have nearW : weighted p a j = weighted q b j := by simp [weighted, near.1, near.2]
  have hnext {f g : Profile} (he : lineLap f i = lineLap g i) (hc : f i = g i)
      (hj : f j = g j) : f k = g k := by
    unfold lineLap at he
    rw [hc] at he
    rcases orientation with ⟨ej, ek⟩ | ⟨ej, ek⟩
    · rw [ej] at hj
      rw [hj] at he
      rw [ek]
      linear_combination -(1 / 12 : ℂ) * he
    · rw [ej] at hj
      rw [hj] at he
      rw [ek]
      linear_combination -(1 / 12 : ℂ) * he
  have ak := hnext ha center.2 near.2
  have wk := hnext hw centerW nearW
  refine ⟨mul_left_cancel₀ hk ?_, ak⟩
  simpa only [weighted, ← ak] using wk

/-- At fixed frequency a nonvanishing static axial field makes the spatial
profile reversible. Matching both fields at two consecutive planes fixes
the entire nonlinear monochromatic solution. -/
theorem harmonic_unique {freqSq : ℝ} {p a q b : Profile}
    (left : HarmonicProfile freqSq p a) (right : HarmonicProfile freqSq q b)
    (nonzero : ∀ i, a i ≠ 0) (i : ℤ)
    (here : SamePlane p a q b i) (next : SamePlane p a q b (i + 1)) : p = q ∧ a = b := by
  have forward (n : ℕ) : SamePlane p a q b (i + n) ∧ SamePlane p a q b (i + n + 1) := by
    induction n with
    | zero => simpa using And.intro here next
    | succ n ih =>
        have h := continue_to_neighbor left right
          (Or.inr (show i + (n : ℤ) = (i + n + 1) - 1 ∧ i + n + 2 = (i + n + 1) + 1 by
            constructor <;> omega))
          ih.2 ih.1 (nonzero _) (nonzero _)
        constructor
        · rw [show i + ((n + 1 : ℕ) : ℤ) = i + (n : ℤ) + 1 by omega]
          exact ih.2
        · rw [show i + ((n + 1 : ℕ) : ℤ) + 1 = i + (n : ℤ) + 2 by omega]
          exact h
  have backward (n : ℕ) : SamePlane p a q b (i - n) ∧ SamePlane p a q b (i - n + 1) := by
    induction n with
    | zero => simpa using And.intro here next
    | succ n ih =>
        have h := continue_to_neighbor left right
          (Or.inl (show i - (n : ℤ) + 1 = (i - n) + 1 ∧ i - n - 1 = (i - n) - 1 by
            constructor <;> omega))
          ih.1 ih.2 (nonzero _) (nonzero _)
        constructor
        · rw [show i - ((n + 1 : ℕ) : ℤ) = i - (n : ℤ) - 1 by omega]
          exact h
        · rw [show i - ((n + 1 : ℕ) : ℤ) + 1 = i - (n : ℤ) by omega]
          exact ih.1
  have all (j : ℤ) : SamePlane p a q b j := by
    by_cases h : i ≤ j
    · have hf := (forward (j - i).toNat).1
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)] at hf
      rwa [show i + (j - i) = j by omega] at hf
    · have hb := (backward (i - j).toNat).1
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at hb
      rwa [show i - (i - j) = j by omega] at hb
  exact ⟨funext fun j => (all j).1, funext fun j => (all j).2⟩

/-- In this sector an exact unforced homogeneous outgoing lead cannot be
smoothly attached to a distinct finite barrier while retaining two exact
lead planes and a nonvanishing chi field. -/
theorem no_exact_lead_splice {freqSq : ℝ} {p a q : Profile} {R : ℂ}
    (actual : HarmonicProfile freqSq p a) (lead : HarmonicProfile freqSq q (fun _ => R))
    (nonzero : ∀ i, a i ≠ 0) (i : ℤ)
    (here : SamePlane p a q (fun _ => R) i) (next : SamePlane p a q (fun _ => R) (i + 1)) :
    ∀ j : ℤ, a j = R := by
  have h := (harmonic_unique actual lead nonzero i here next).2
  exact fun j => congrFun h j

end

end Tunneling
