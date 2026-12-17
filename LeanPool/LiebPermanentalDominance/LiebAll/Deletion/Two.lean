/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Path

/-! # The two-deletion inequality along the interpolation path -/

public section

namespace Lieb.Deletion

open Matrix Finset
open scoped ComplexOrder

private theorem normalize {P X Y W t : ℝ} (hp : 0 < P) (ht : t < 1)
    (h : 0 ≤ P + (t / 5 - 1) * (X + Y) + (1 - 2 * t / 5) * W) :
    1 - (1 + 1/(1-2*t/5)) * (1-(X/P + Y/P)/2) ≤ W/P := by
  have ht' : 0 < 1-2*t/5 := by linarith
  have ht0 : 0 < 5 - 2*t := by linarith
  field_simp
  linarith

private theorem pair_bound {ι : Type} [Fintype ι] {a b : ι → ℂ}
    {P X Y W t : ℝ} (hp : 0 < P) (ht : 0 < t) (hu : t < 1)
    (ha : a ⬝ᵥ star a = 1) (hb : b ⬝ᵥ star b = 1)
    {n : ℕ} (V : Fin n → ι → ℂ) :
    let w := fun z => ∏ i, factor t (V i ⬝ᵥ z)
    Expect (fun z => factor t (a ⬝ᵥ z) * (factor t (b ⬝ᵥ z) * w z)) P →
    Expect (fun z => factor t (b ⬝ᵥ z) * w z) X →
    Expect (fun z => factor t (a ⬝ᵥ z) * w z) Y →
    Expect w W →
    1 - (1 + 1/(1-2*t/5)) * (1-(X/P + Y/P)/2) ≤ W/P := by
  classical
  intro w hP hX hY hW
  have hh := ((hP.add ((hX.add hY).mul (t/5-1))).add (hW.mul (1-2*t/5))).mul (t^2)⁻¹
  have he : Expect (fun z => w z * defect (a ⬝ᵥ z) (b ⬝ᵥ z))
      ((t^2)⁻¹ * (P + (t/5-1)*(X+Y) + (1-2*t/5)*W)) := by
    apply hh.congr
    intro z
    unfold factor defect
    field_simp
    ring
  apply normalize hp hu
  apply nonneg_of_mul_nonneg_right _ (show 0 < (t^2)⁻¹ by positivity)
  rw [← he.2]
  exact pair_nonneg ha hb univ V (sub_nonneg.mpr hu.le) ht.le he.1

/-- The mean of the two one-row losses controls the loss of deleting both rows. -/
theorem two_deletion {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    1 - (1 + 1/(1-2*t/5)) * (1-(pathDelRatio A i t + pathDelRatio A (i.succAbove j) t)/2) ≤
      pathDelRatio₂ A i j t := by
  obtain ⟨V,hV⟩ := Frame.gram_repr hA
  have hg (a b) : A a b = V a ⬝ᵥ star (V b) := by rw [hV]; rfl
  have hd (a) : V a ⬝ᵥ star (V a) = 1 := (hg a a).symm.trans (hdiag a)
  have hp := lt_of_lt_of_le one_pos (one_le_permanent_pathMat hA hdiag ht0.le ht1.le)
  let r := i.succAbove j
  let U := fun k => V (i.succAbove (j.succAbove k))
  have hdel (a : Fin (n+2)) := path_expect ht0.le ht1.le (A := delMat a A)
    (fun k => V (a.succAbove k)) (fun k l => hg _ _)
  have hdel₂ := path_expect ht0.le ht1.le (A := delMat j (delMat i A))
    U (fun k l => hg _ _)
  let f := fun z k => factor t (V k ⬝ᵥ z)
  have hf (z k) : 0 < f z k := add_pos_of_pos_of_nonneg (sub_pos.mpr ht1)
    (mul_nonneg ht0.le (sq_nonneg _))
  have hprod z := products (f z) (hf z) i j
  rw [pathDelRatio, pathDelRatio, pathDelRatio₂, delMat_pathMat, delMat_pathMat,
    delMat_pathMat]
  exact pair_bound hp ht0 ht1 (hd i) (hd r) U
    ((path_expect ht0.le ht1.le V hg).congr fun z => (hprod z).1)
    ((hdel i).congr fun z => (hprod z).2.1)
    ((hdel r).congr fun z => (hprod z).2.2) hdel₂

end Lieb.Deletion
