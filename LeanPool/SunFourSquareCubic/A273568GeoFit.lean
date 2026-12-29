/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GeoBox
public import LeanPool.SunFourSquareCubic.A273568GeoAlgebra

/-! # Geo Fit -/

@[expose] public section

namespace Sun273568.Geo

lemma parity (a b c : ℤ) (h : (a * a + b * b + c * c) % 4 = 0) : 2 ∣ a ∧ 2 ∣ b + c := by
  have aux (x : ℤ) : (x * x) % 4 = x % 2 := by
    rw [Int.mul_emod]
    have e := Int.emod_nonneg x (show (4 : ℤ) ≠ 0 by decide)
    have f := Int.emod_lt_of_pos x (show (0 : ℤ) < 4 by decide)
    generalize hu : x % 4 = u at *
    interval_cases u <;> omega
  have h1 := aux a
  have h2 := aux b
  have h3 := aux c
  omega

/-- The aligned data for the geo fit construction. -/
def Aligned (x v : Vec) (t : ℤ) := ∀ f : Vec, dot f v ≡ t * dot f x [ZMOD 11]

lemma from_mod {x v : Vec} {t : ℤ} (hx : Aligned x v t) (f : Vec)
    (hf : (dot f x + 45) % 11 = 0) (z : ℤ) (hz : dot f v = 45 * z) : 11 ∣ t + z := by
  have h : dot f x ≡ -45 [ZMOD 11] := by unfold Int.ModEq; omega
  have q := (hx f).trans ((Int.ModEq.refl t).mul h)
  rw [hz] at q
  unfold Int.ModEq at q
  omega

theorem found_fit (x v : Vec) (m N : ℕ) (hv : dot v v = (N : ℤ)) (h4 : N % 4 = 0)
    (ht : (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ)) (hx : Aligned x v (2 * (m : ℤ) ^ 3))
    (h : Found x v) : Fits N m := by
  obtain ⟨a,b,r,k,l,hk,hl,hb,hgood,h9,h5⟩ := h
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hgood
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hr⟩,hs⟩,hf⟩,hg⟩,hw⟩,hj⟩,hu⟩,he⟩ := hgood
  obtain ⟨⟨i,j,z⟩,hy⟩ := integral hr hs h9 h5
  have hn := (RotationStep.norm (by decide : (45 : ℤ) ≠ 0) (orth_ok ha) hy).trans hv
  change i * i + j * j + z * z = (N : ℤ) at hn
  have hp := parity i j z (by omega)
  have d (f : Vec) : dot (right f a.M) v = 45 * dot f (i,j,z) := by
    rw [right_dot,hy,scale_dot]
  have df : dot (right (-1,-2,4) a.M) v = 45 * (-i - 2 * j + 4 * z) := by
    rw [d]; simp only [dot]; ring
  have dg : dot (right (1,-4,-2) a.M) v = 45 * (i - 4 * j - 2 * z) := by
    rw [d]; simp only [dot]; ring
  have dw := from_mod hx _ hf _ df
  have dx := from_mod hx _ hg _ dg
  simp only [lo,hi,Int.natCast_natAbs] at hw hj hu he
  refine fits_of_box m N i j z 8 k l 45 v b r (right (-1,-2,4) a.M) (right (1,-4,-2) a.M)
    (right (4,1,1) a.M) (right (2,-1,1) a.M) hk hl (by decide) hb hv
    (by simpa only [sq] using hn) hp.1 hp.2 (by omega) (by omega) (by decide) ht df dg ?_ ?_ hw hj
      hu he
  · rw [d]; simp only [dot]; ring
  · rw [d]; simp only [dot]; ring

end Sun273568.Geo
