/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.JointEntropyTree

/-! # Choosing one of eight directions for a complex number -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierSector
open scoped BigOperators
open MeasureTheory JointEntropyTree WeakSelectionCore WeakVarianceCore
open Complex
/-- Eight rational directions: axes and diagonals of length √.98. -/
noncomputable def dirs : Finset (ℝ×ℝ) := by
  classical
  exact {(1,0),(-1,0),(0,1),(0,-1),(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)}

theorem dirs_card : dirs.card≤8 := by
  classical
  unfold dirs
  calc
    _ ≤ ({(-1,0),(0,1),(0,-1),(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)} : Finset
        (ℝ×ℝ)).card+1 := Finset.card_insert_le _ _
    _ ≤ ({(0,1),(0,-1),(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)} : Finset
        (ℝ×ℝ)).card+2 := by have h := Finset.card_insert_le ((-1,0):ℝ×ℝ) { (0,1),(0,-1),(7/10,
            7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)}; omega
    _ ≤ ({(0,-1),(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)} : Finset (ℝ×ℝ)).card+3 := by
        have h := Finset.card_insert_le ((0,1):ℝ×ℝ)
            {(0,-1),(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)}; omega
    _ ≤ ({(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)} : Finset (ℝ×ℝ)).card+4 := by
        have h := Finset.card_insert_le ((0,-1):ℝ×ℝ)
            {(7/10,7/10),(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)}; omega
    _ ≤ ({(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)} : Finset (ℝ×ℝ)).card+5 := by
        have h := Finset.card_insert_le ((7/10,7/10):ℝ×ℝ)
            {(7/10,-7/10),(-7/10,7/10),(-7/10,-7/10)}; omega
    _ ≤ ({(-7/10,7/10),(-7/10,-7/10)} : Finset (ℝ×ℝ)).card+6 := by
        have h := Finset.card_insert_le ((7/10,-7/10):ℝ×ℝ) {(-7/10,7/10),(-7/10,-7/10)}; omega
    _ ≤ ({(-7/10,-7/10)} : Finset (ℝ×ℝ)).card+7 := by
        have h := Finset.card_insert_le ((-7/10,7/10):ℝ×ℝ) {(-7/10,-7/10)}; omega
    _ = 8 := by simp

theorem dirs_norm (u : ℝ × ℝ) (hu : u ∈ dirs) : u.1^2+u.2^2≤1 := by
  classical
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with h|h|h|h|h|h|h|h <;> subst u <;> norm_num

theorem sector_choice (x y r : ℝ) (hr : 0 ≤ r) (he : r ^ 2 = x ^ 2 + y ^ 2) :
    ∃ u ∈ dirs,(9/10:ℝ)*r≤u.1*x+u.2*y := by
  classical
  let a := |x|
  let b := |y|
  have ha : 0≤a := abs_nonneg _
  have hb : 0≤b := abs_nonneg _
  have hab : a^2+b^2=r^2 := by dsimp [a,b]; rw [sq_abs,sq_abs]; exact he.symm
  by_cases hA : (9/10:ℝ)*r≤a
  · by_cases hx : 0≤x
    · refine ⟨(1,0),by simp [dirs],?_⟩
      dsimp [a] at hA
      rw [abs_of_nonneg hx] at hA
      simpa using hA
    · refine ⟨(-1,0),by simp [dirs],?_⟩
      dsimp [a] at hA
      rw [abs_of_neg (lt_of_not_ge hx)] at hA
      simpa using hA
  · by_cases hB : (9/10:ℝ)*r≤b
    · by_cases hy : 0≤y
      · refine ⟨(0,1),by simp [dirs],?_⟩
        dsimp [b] at hB
        rw [abs_of_nonneg hy] at hB
        simpa using hB
      · refine ⟨(0,-1),by simp [dirs],?_⟩
        dsimp [b] at hB
        rw [abs_of_neg (lt_of_not_ge hy)] at hB
        simpa using hB
    · have ha2 : a^2≤(81/100:ℝ)*r^2 := by
        have H := (sq_le_sq₀ ha (by positivity : 0≤(9/10:ℝ)*r)).mpr (le_of_not_ge hA)
        nlinarith
      have hb2 : b^2≤(81/100:ℝ)*r^2 := by
        have H := (sq_le_sq₀ hb (by positivity : 0≤(9/10:ℝ)*r)).mpr (le_of_not_ge hB)
        nlinarith
      have hprod2 : ((1/3:ℝ)*r^2)^2≤(a*b)^2 := by
        have hmul := mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)
        have hh := congrArg (fun z : ℝ=>z*r^2) hab
        nlinarith [sq_nonneg (r^2)]
      have hprod : (1/3:ℝ)*r^2≤a*b :=
        (sq_le_sq₀ (by positivity) (mul_nonneg ha hb)).mp hprod2
      have hdiag : (9/10:ℝ)*r≤(7/10:ℝ)*(a+b) := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        nlinarith
      by_cases hx : 0≤x <;> by_cases hy : 0≤y
      · refine ⟨(7/10,7/10),by simp [dirs],?_⟩
        dsimp [a,b] at hdiag
        rw [abs_of_nonneg hx,abs_of_nonneg hy] at hdiag
        linarith
      · refine ⟨(7/10,-7/10),by simp [dirs],?_⟩
        dsimp [a,b] at hdiag
        rw [abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)] at hdiag
        linarith
      · refine ⟨(-7/10,7/10),by simp [dirs],?_⟩
        dsimp [a,b] at hdiag
        rw [abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy] at hdiag
        linarith
      · refine ⟨(-7/10,-7/10),by simp [dirs],?_⟩
        dsimp [a,b] at hdiag
        rw [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy)] at hdiag
        linarith

/-- The real inner product `u.1 * Re z + u.2 * Im z` of `z` with the direction `u`. -/
def proj (u : ℝ × ℝ) (z : ℂ) : ℝ := u.1*z.re+u.2*z.im

theorem complex_sector_choice (z : ℂ) : ∃ u∈dirs,(9/10:ℝ)*‖z‖≤proj u z :=
  sector_choice z.re z.im ‖z‖ (norm_nonneg _) (by rw [Complex.sq_norm,Complex.normSq_apply]; ring)

/-- Classical decidable equality on the finite set of sector directions. -/
noncomputable local instance : DecidableEq ↥dirs := Classical.decEq _
variable {τ H : Type*} [DecidableEq τ] [Fintype τ] [Fintype H] [DecidableEq H] [Nonempty H]

omit [DecidableEq τ] in
omit [Fintype τ] in
/-- The actual label choice is a failed test number and one of eight
rational direction bins. Each retained fiber has common projection lower
bound, and there are at most 8 times as many labels as tests. -/
theorem hit_labels (S : Finset τ) (Z : H → τ → ℂ) (g : ℝ)
    (hfail : ∀ t ∈ S, ∃ k : H, g ≤ ‖Z k t‖) :
    ∃ bin : τ→H×↥dirs,
      (∀ t∈S,(9/10:ℝ)*g≤proj (bin t).2.val (Z (bin t).1 t)) ∧
      (S.image bin).card≤8*Fintype.card H := by
  classical
  classical
  have hd : Nonempty ↥dirs := ⟨⟨(1,0),by simp [dirs]⟩⟩
  have hchoice (t : τ) : ∃ b : H×↥dirs,t∈S→(9/10:ℝ)*g≤proj b.2.val (Z b.1 t) := by
    by_cases ht : t∈S
    · obtain ⟨k,hk⟩ := hfail t ht
      obtain ⟨u,hu,hproj⟩ := complex_sector_choice (Z k t)
      exact ⟨(k,⟨u,hu⟩),fun _=> (mul_le_mul_of_nonneg_left hk (by norm_num)).trans hproj⟩
    · exact ⟨⟨Classical.choice ‹Nonempty H›,Classical.choice hd⟩,fun h=>False.elim (ht h)⟩
  choose bin hbin using hchoice
  refine ⟨bin,hbin,?_⟩
  calc
    (S.image bin).card ≤ Fintype.card (H×↥dirs) := Finset.card_le_univ _
    _ = Fintype.card H*dirs.card := by simp
    _ ≤ 8*Fintype.card H := by nlinarith [dirs_card]

end FourierSector


end
end FourierBank
