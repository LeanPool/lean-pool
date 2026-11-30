/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitFixedZ

/-! Literal compact scalar maximum evaluated for every admissible control.
The six source branches include d < z_s; no fixed-control specialization occurs. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma product_le_line (xi z : ℝ) (hz : z ∈ Set.Icc P.d 1) :
    P.a*min xi P.beta≤P.a*xi+P.alpha*P.L z := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left xi P.beta) P.a_pos.le
  have h2 := mul_nonneg P.ha.le (P.L_nonneg z ⟨le_trans P.d_pos.le hz.1,hz.2⟩)
  linarith
lemma H_initial (xi : ℝ) (hxi : xi ∈ Set.Icc 0 (P.alpha * P.d)) :
    P.H xi=P.B P.d*xi := by
  have hd : P.d∈Set.Icc P.d 1 := ⟨le_rfl,P.d_le_one⟩
  have he := P.G_early P.d xi le_rfl hxi.2
  apply le_antisymm
  · apply P.H_le
    · have h1 := mul_le_mul_of_nonneg_left (min_le_left xi P.beta) P.a_pos.le
      have h2 := mul_le_mul_of_nonneg_right (P.a_le_B P.d ⟨P.d_pos.le,P.d_le_one⟩) hxi.1
      linarith
    · intro z hz
      have h1 := P.G_le_B_input z xi hz
      have h2 := mul_le_mul_of_nonneg_right
        (P.B_antitone P.d_pos.le (le_trans P.d_pos.le hz.1) hz.1) hxi.1
      linarith
  · rw [←he]
    exact P.G_le_H P.d xi hd
lemma H_matched_at (v : ℝ) (hv : v ∈ Set.Icc P.d P.zs) :
    P.H (P.alpha*v)=P.alpha*P.w v := by
  have hv1 : v≤1 := le_trans hv.2 P.zs_mem.2
  have hv0 : 0≤v := le_trans P.d_pos.le hv.1
  have hvI : v∈Set.Icc P.d 1 := ⟨hv.1,hv1⟩
  have he : P.G v (P.alpha*v)=P.alpha*P.w v := by
    rw [P.G_early v (P.alpha*v) hv.1 le_rfl]
    unfold w
    ring
  apply le_antisymm
  · apply P.H_le
    · have h := P.product_le_line (P.alpha*v) v hvI
      dsimp only [L,w] at h ⊢
      nlinarith
    · intro z hz
      rcases le_total z v with hzv | hvz
      · have h1 := P.G_le_line z (P.alpha*v) hz
        have h2 := P.L_mono_before_zs ⟨hz.1,le_trans hzv hv.2⟩ hv hzv
        have h3 := mul_le_mul_of_nonneg_left h2 P.ha.le
        dsimp only [L,w] at h1 h3 ⊢
        nlinarith
      · have h1 := P.G_le_B_input z (P.alpha*v) hz
        have h2 := P.B_antitone hv0 (le_trans P.d_pos.le hz.1) hvz
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg P.ha.le hv0)
        unfold w
        nlinarith
  · rw [←he]
    exact P.G_le_H v (P.alpha*v) hvI
lemma H_matched (xi : ℝ) (hxi : xi ∈ Set.Icc (P.alpha * P.d) (P.alpha * P.zs)) :
    P.H xi=P.alpha*P.w (xi/P.alpha) := by
  have hv : xi/P.alpha∈Set.Icc P.d P.zs := by
    constructor
    · exact (le_div_iff₀ P.ha).2 (by nlinarith [hxi.1])
    · exact (div_le_iff₀ P.ha).2 (by nlinarith [hxi.2])
  have h := P.H_matched_at (xi/P.alpha) hv
  have he : P.alpha*(xi/P.alpha)=xi := by field_simp [ne_of_gt P.ha]
  rwa [he] at h
lemma H_linear (xi : ℝ)
    (hxi : xi ∈ Set.Icc (P.alpha * P.zs) (P.Cap P.zs)) :
    P.H xi=P.a*xi+P.alpha*P.L P.zs := by
  have he := P.G_middle P.zs xi hxi.1 hxi.2
  apply le_antisymm
  · apply P.H_le
    · exact P.product_le_line xi P.zs P.zs_mem
    · intro z hz
      have h1 := P.G_le_line z xi hz
      have h2 := mul_le_mul_of_nonneg_left (P.L_le_at_zs z hz) P.ha.le
      linarith
  · rw [←he]
    exact P.G_le_H P.zs xi P.zs_mem
lemma H_curved_at_capacity (v : ℝ) (hv : v ∈ Set.Icc P.zs 1) :
    P.H (P.Cap v)=P.a*P.Cap v+P.alpha*P.L v := by
  have hvd : P.d≤v := le_trans P.zs_mem.1 hv.1
  have hvI : v∈Set.Icc P.d 1 := ⟨hvd,hv.2⟩
  have he : P.G v (P.Cap v)=P.a*P.Cap v+P.alpha*P.L v := by
    rw [P.G_at_capacity v hvd,P.Y_eq]
  apply le_antisymm
  · apply P.H_le
    · exact P.product_le_line (P.Cap v) v hvI
    · intro z hz
      rcases le_total z v with hzv | hvz
      · have h1 := P.G_le_Y z (P.Cap v) hz
        have h2 := P.Y_mono hz.1 hvd hzv
        simp only [P.Y_eq] at h1 h2
        linarith
      · have h1 := P.G_le_line z (P.Cap v) hz
        have h2 := P.L_antitone_after_zs hv.1 (le_trans hv.1 hvz) hvz
        have h3 := mul_le_mul_of_nonneg_left h2 P.ha.le
        linarith
  · rw [←he]
    exact P.G_le_H v (P.Cap v) hvI
lemma H_product_tail (xi : ℝ) (hxi : P.Cap 1 ≤ xi) :
    P.H xi=P.a*min xi P.beta := by
  apply max_eq_left
  obtain ⟨z,hz,he⟩ := C149.DRE44.QubitPhysicalProfileLower.exists_angleMaximum
    P.p P.q P.c P.alpha P.beta xi P.hp P.hq P.hpq P.hc P.hc1
  rw [←he]
  have h1 := P.G_le_Y z xi hz
  have h2 := P.Y_mono hz.1 P.d_le_one hz.2
  rw [P.Y_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_min hxi P.Cap_one_le_beta) P.a_pos.le
  exact le_trans (le_trans h1 h2) h3
lemma H_product (xi : ℝ) (hxi : xi ∈ Set.Icc (P.Cap 1) P.beta) :
    P.H xi=P.a*xi := by rw [P.H_product_tail xi hxi.1,min_eq_left hxi.2]
lemma H_plateau (xi : ℝ) (hxi : P.beta ≤ xi) : P.H xi=P.a*P.beta := by
  rw [P.H_product_tail xi (le_trans P.Cap_one_le_beta hxi),min_eq_right hxi]

end C149.GeneralQubitScalar.Params
