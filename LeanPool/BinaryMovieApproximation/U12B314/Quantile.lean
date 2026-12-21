/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzkCrossingArray

/-! Literal first binary digits as a measurable deterministic function
of the original A-duration. The native conditional A laws really live
on the indicated quantile cells. -/

@[expose] public section
namespace U12B314
open Set Filter MeasureTheory A62U12.Ideal A62U12.Family A62U12.Bridge A62U12.Mark
noncomputable section



open scoped Classical ENNReal NNReal Topology in
private theorem survive_bit (N i : ℕ) (t : ℝ) : survive N i t=0 ∨ survive N i t=1 := by
  unfold survive above
  split_ifs <;> simp

open scoped Classical ENNReal NNReal Topology in
private theorem word_row_bit (k : ℕ) (t : ℝ) (w : Word k) :
    wordRow k t w=0 ∨ wordRow k t w=1 := by
  have h := (word_row_prob k t).1 w
  let N := 2^(k+1)
  let i : Fin N := wordIndex k w
  change survive N i t-survive N (i+1) t=0 ∨ survive N i t-survive N (i+1) t=1
  change 0≤survive N i t-survive N (i+1) t at h
  rcases survive_bit N i t with a|a <;> rcases survive_bit N (i+1) t with b|b
  · exact Or.inl (by linarith)
  · exfalso
    linarith
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

open scoped Classical ENNReal NNReal Topology in
theorem has_read_word (k : ℕ) (t : ℝ) : ∃ w : Word k,wordRow k t w=1 := by
  by_contra no
  have z (w : Word k) : wordRow k t w=0 :=
    (word_row_bit k t w).resolve_right (fun e=>no ⟨w,e⟩)
  have h := (word_row_prob k t).2
  simp [z] at h

open scoped Classical ENNReal NNReal Topology in
private theorem word_cell_unique (k : ℕ) (t : ℝ) {u v : Word k}
    (hu : wordRow k t u = 1) (hv : wordRow k t v = 1) : u=v := by
  by_contra ne
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (s:=({u,v}:Finset (Word k)))
    (t:=Finset.univ) (f:=wordRow k t) (Finset.subset_univ _)
    (fun w _ _=>(word_row_prob k t).1 w)
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne),
    Finset.sum_singleton,hu,hv,(word_row_prob k t).2] at bound
  norm_num at bound

open scoped Classical ENNReal NNReal Topology in
/-- Actual binary quantile word of a real observed duration, using the
original lower-cell convention at cut points. -/
def readWord (k : ℕ) (t : ℝ) : Word k := (has_read_word k t).choose

open scoped Classical ENNReal NNReal Topology in
theorem read_word_iff (k : ℕ) (t : ℝ) (w : Word k) :
    readWord k t=w ↔ wordRow k t w=1 := by
  have a : wordRow k t (readWord k t)=1 := (has_read_word k t).choose_spec
  exact ⟨fun e=>e ▸ a,word_cell_unique k t a⟩

open scoped Classical ENNReal NNReal Topology in
theorem read_word_meas (k : ℕ) : Measurable (readWord k) := by
  apply measurable_to_countable'
  intro w
  have e : readWord k ⁻¹' ({w}:Set (Word k))={t | wordRow k t w=1} := by
    ext t
    exact read_word_iff k t w
  rw [e]
  exact measurableSet_eq_fun (quant_meas _ (wordIndex k w)) measurable_const

open scoped Classical ENNReal NNReal Topology in
/-- Identification with the actual native cut cell for the binary
index (the MSB order is the original word_index_msb). -/
theorem read_word_threshold (k : ℕ) (t : ℝ) (w : Word k) :
    let N : ℕ := 2^(k+1)
    let i : ℕ := (wordIndex k w).val
    readWord k t=w ↔
      (i=0 ∨ threshold N i<t) ∧ (i+1=N ∨ t≤threshold N (i+1)) := by
  dsimp only
  rw [read_word_iff]
  let N : ℕ := 2^(k+1)
  let i : ℕ := (wordIndex k w).val
  have ilt : i<N := (wordIndex k w).isLt
  change survive N i t-survive N (i+1) t=1 ↔
    (i=0 ∨ threshold N i<t) ∧ (i+1=N ∨ t≤threshold N (i+1))
  rw [show (survive N i t-survive N (i+1) t=1) ↔ survive N i t=1 ∧ survive N (i+1) t=0 by
    rcases survive_bit N i t with a|a <;> rcases survive_bit N (i+1) t with b|b <;> norm_num [a,b]]
  have first : survive N i t=1 ↔ i=0 ∨ threshold N i<t := by
    by_cases zi : i=0 <;> by_cases h : threshold N i<t <;>
      simp [survive,above,zi,h,ilt.not_ge]
  have second : survive N (i+1) t=0 ↔ i+1=N ∨ t≤threshold N (i+1) := by
    by_cases b : i+1=N
    · simp [survive,b,show N≠0 by omega]
    · have small : ¬ N ≤ i+1 := by omega
      by_cases h : threshold N (i+1)<t
      · simp [survive,above,small,b,h,h.not_ge]
      · simp [survive,above,small,b,h,le_of_not_gt h]
  rw [first,second]

open scoped Classical ENNReal NNReal Topology in
private theorem threshold_uniform (N i : ℕ) (hi : i < N) (t : ℝ) :
    threshold N i<t ↔ (i:ℝ)/(N:ℝ)<1-Real.exp (-t) := by
  have pN : (0:ℝ)<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have p : 0<1-(i:ℝ)/(N:ℝ) :=
    sub_pos.mpr ((div_lt_one pN).mpr (by exact_mod_cast hi))
  unfold threshold
  calc
    -Real.log (1-(i:ℝ)/(N:ℝ))<t ↔ -t<Real.log (1-(i:ℝ)/(N:ℝ)) := by
      constructor <;> intro h <;> linarith
    _ ↔ Real.exp (-t)<Real.exp (Real.log (1-(i:ℝ)/(N:ℝ))) := Real.exp_lt_exp.symm
    _ ↔ (i:ℝ)/(N:ℝ)<1-Real.exp (-t) := by
      rw [Real.exp_log p]
      constructor <;> intro h <;> linarith

open scoped Classical ENNReal NNReal Topology in
/-- In uniformized duration coordinates the readout picks exactly
the original dyadic cell of 1-exp(-t). At a dyadic tie it picks
the lower cell; word_index_msb gives the original digit order. -/
theorem read_word_uniform_quantile (k : ℕ) (t : ℝ) (w : Word k) :
    let N : ℕ := 2^(k+1)
    let i : ℕ := (wordIndex k w).val
    let u := 1-Real.exp (-t)
    readWord k t=w ↔
      (i=0 ∨ (i:ℝ)/(N:ℝ)<u) ∧ (i+1=N ∨ u≤((i+1:ℕ):ℝ)/(N:ℝ)) := by
  dsimp only
  have cell := read_word_threshold k t w
  dsimp only at cell
  rw [cell]
  let N : ℕ := 2^(k+1)
  let i : ℕ := (wordIndex k w).val
  have hi : i<N := (wordIndex k w).isLt
  change ((i=0 ∨ threshold N i<t) ∧ (i+1=N ∨ t≤threshold N (i+1))) ↔
    ((i=0 ∨ (i:ℝ)/(N:ℝ)<1-Real.exp (-t)) ∧
      (i+1=N ∨ 1-Real.exp (-t)≤((i+1:ℕ):ℝ)/(N:ℝ)))
  rw [threshold_uniform N i hi]
  by_cases q : i+1=N
  · simp [q]
  · have h : i+1<N := by omega
    have eq := not_congr (threshold_uniform N (i+1) h t)
    have z : t≤threshold N (i+1) ↔ 1-Real.exp (-t)≤((i+1:ℕ):ℝ)/(N:ℝ) := by
      simpa only [not_lt] using eq
    rw [z]

open scoped Classical ENNReal NNReal Topology in
private theorem survival_locally_constant (N i : ℕ) {t : ℝ} (nt : t ∉ cuts N) :
    ∀ᶠ s in 𝓝 t,survive N i s=survive N i t := by
  unfold survive
  split_ifs with zi large
  · exact Eventually.of_forall (fun _=>rfl)
  · exact Eventually.of_forall (fun _=>rfl)
  have ot : threshold N i≠t := fun e=>nt (e ▸ Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr (lt_of_not_ge large),rfl⟩)
  rcases lt_or_gt_of_ne ot with h|h
  · filter_upwards [Ioi_mem_nhds h] with s hs
    simp [above,h,show threshold N i<s from hs]
  · filter_upwards [Iio_mem_nhds h] with s hs
    simp [above,h.not_gt,(show s<threshold N i from hs).not_gt]

open scoped Classical ENNReal NNReal Topology in
/-- Only the finitely many original binary duration cuts can change
any digit locally. No boundary regularity on a law is assumed. -/
theorem read_word_locally_constant (k : ℕ) {t : ℝ} (nt : t ∉ cuts (2 ^ (k + 1))) :
    ∀ᶠ s in 𝓝 t,readWord k s=readWord k t := by
  let i := wordIndex k (readWord k t)
  filter_upwards [survival_locally_constant (2^(k+1)) i.val nt,
    survival_locally_constant (2^(k+1)) (i.val+1) nt] with s h₀ h₁
  apply (read_word_iff k s (readWord k t)).mpr
  change survive (2^(k+1)) i.val s-survive (2^(k+1)) (i.val+1) s=1
  rw [h₀,h₁]
  exact (read_word_iff k t _).mp rfl

open scoped Classical ENNReal NNReal Topology in
/-- Under the exact native conditional A dwell, the observed original
quantile reader returns that actual environment word almost surely. -/
theorem a_read_word_ae (k c hc) (w : Word k) :
    ∀ᵐ t : ℝ≥0 ∂dwell k c hc false w,readWord k (t:ℝ)=w := by
  have R : MeasurableSet {t : ℝ≥0 | readWord k (t:ℝ)≠w} :=
    (measurableSet_eq_fun ((read_word_meas k).comp measurable_coe_nnreal_real)
      measurable_const).compl
  rw [ae_iff]
  change (clockVol.withDensity (fun t => rawVisit (s2 k c hc false) (w, t)))
    {t : ℝ≥0 | readWord k (t : ℝ) ≠ w} = 0
  rw [withDensity_apply _ R]
  apply setLIntegral_eq_zero R
  intro t ht
  have no := (word_row_bit k (t:ℝ) w).resolve_right
    (fun e=>ht ((read_word_iff k t w).mpr e))
  change ENNReal.ofReal (age t*wordRow k t w/_) = 0
  simp [no]

end
end U12B314
