/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Lattice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Frames.Basis

/-! # Real coordinates and bases of divisor lattices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace AdFrame

open Frames Matrix

variable {a : Divisor K}

open scoped Classical in
/-- The `σ`-coordinate of `x` scaled by `exp` of minus the divisor at `σ`. -/
def coord (a : Divisor K) (σ : Arch K) : K →+ ℝ where
  toFun x := exp (-a (.arch σ)) * hart σ x
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]

open scoped Classical in
omit [NumberField K] in
lemma coord_def (a : Divisor K) (σ : Arch K) (x : K) :
    coord a σ x = exp (-a (.arch σ)) * hart σ x := rfl

open scoped Classical in
/-- The real square matrix of coordinates of a lattice basis. -/
def mat (b : Chart a) : Matrix (Arch K) (Arch K) ℝ := .of fun σ i => coord a σ (b i)

open scoped Classical in
lemma mat_vec (b : Chart a) (v : Arch K → ℤ) :
    mat b *ᵥ zv v = fun σ => coord a σ (b.equivFun.symm v) := by
  ext σ
  simp only [mulVec, dotProduct, mat, of_apply, zv, mul_comm, Basis.equivFun_symm_apply,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

open scoped Classical in
omit [NumberField K] in
lemma arch_abs_star (σ : Arch K) :
    (Place.arch (star σ)).abs = (Place.arch σ).abs := by ext; simp

open scoped Classical in
omit [NumberField K] in
lemma star_apply (a : Divisor K) (σ : Arch K) : a (.arch (star σ)) = a (.arch σ) :=
  a.consistent (arch_abs_star _)

open scoped Classical in
lemma coord_pair (a : Divisor K) (x y : K) :
    ∑ σ, coord a σ x * coord (-a) (star σ) y = (Algebra.traceForm ℚ K x y : ℝ) := by
  rw [Algebra.traceForm_apply, ← hart_pairing]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coord_def, coord_def, Divisor.neg_apply, neg_neg, star_apply, mul_mul_mul_comm,
    ← exp_add, neg_add_cancel, exp_zero, one_mul]

open scoped Classical in
lemma mat_polar (b : Chart a) (v : Arch K → ℤ) :
    ∃ y, Polar a y ∧ (mat b)ᵀ *ᵥ (fun σ => coord (-a) (star σ) y) = zv v := by
  obtain ⟨y,h,e⟩ := polar_vector b v
  refine ⟨y,h,funext fun i => ?_⟩
  simpa [e, mulVec, dotProduct, mat] using coord_pair a (b i) y

open scoped Classical in
lemma mat_unit (b : Chart a) : IsUnit (mat b) := by
  choose y _ h using fun j : Arch K => mat_polar b (fun i => if i = j then 1 else 0)
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
  refine ⟨.of (fun σ j => coord (-a) (star σ) (y j)), ?_⟩
  ext i j
  simpa [mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply] using congrFun (h j) i

open scoped Classical in
/-- The coordinate matrix of a lattice basis as an element of the general linear group. -/
def gl (b : Chart a) : GL (Arch K) ℝ := (mat_unit b).unit

open scoped Classical in
lemma change_chart (b : Chart a) (k : GL (Arch K) ℤ) :
    ∃ c : Chart a, gl c = gl b * Frames.zg k := by
  let e := (GeneralLinearGroup.toLin k).toLinearEquiv
  let c : Chart a := (Pi.basisFun ℤ _).map (e.trans b.equivFun.symm)
  refine ⟨c,Units.ext ?_⟩
  ext σ j
  have he : e (Pi.basisFun ℤ _ j) = fun i => k.val i j := by
    change k.val *ᵥ _ = _
    ext; simp
  have hc : c j = b.equivFun.symm (fun i => k.val i j) := by
    rw [← he]; exact Basis.map_apply ..
  change coord a σ (c j) = _
  rw [hc]
  exact congrFun (mat_vec b _).symm σ

open scoped Classical in
omit [NumberField K] in
lemma norm_scaled (a : Divisor K) (σ : Arch K) (x : K) (B : ℝ)
    (h : |coord a σ x| ≤ B) (h' : |coord a (star σ) x| ≤ B) :
    exp (-a (.arch σ)) * ‖σ x‖ ≤ B := by
  rw [coord_def, abs_mul, abs_of_pos (exp_pos _)] at h h'
  rw [star_apply] at h'
  rw [← le_div_iff₀' (exp_pos _)] at h h' ⊢
  exact norm_le_hart h h'

open scoped Classical in
lemma dot_lower {x : K} (hx : x ≠ 0) (h : Healthy a x) (w : Arch K → ℝ)
    (hw : ∀ σ, ∃ i, coord a σ x = w i) :
    exp (-a.deg - rdLog K) ^ 2 ≤ w ⬝ᵥ w := by
  obtain ⟨σ,hσ⟩ := arch_min hx h
  have hb (τ : Arch K) : |coord a τ x| ≤ ‖w‖ := by
    obtain ⟨i,hi⟩ := hw τ
    rw [hi]
    exact norm_le_pi_norm w i
  apply le_trans _ (sup_sq_le_dot w)
  exact pow_le_pow_left₀ (exp_pos _).le (hσ.trans (norm_scaled a σ x _ (hb _) (hb _))) _

open scoped Classical in
lemma primal (b : Chart a) :
    exp (-a.deg - rdLog K) ^ 2 ≤ minSq (gram (gl b)) := by
  apply le_minSq
  intro v hv
  rw [eval_gram, show (gl b).val = mat b from rfl, mat_vec]
  let x := b.equivFun.symm v
  have hx : (x : K) ≠ 0 := fun h => (map_ne_zero_iff _ b.equivFun.symm.injective |>.mpr hv)
    (Subtype.ext h)
  exact dot_lower hx (healthy_of_mem hx x.prop) _ fun σ => ⟨σ,rfl⟩

open scoped Classical in
lemma dual (b : Chart a) :
    exp (a.deg - rdLog K) ^ 2 ≤ minSq (gram (star (gl b)⁻¹)) := by
  apply le_minSq
  intro v hv
  obtain ⟨y,hy,e⟩ := mat_polar b v
  have hn : y ≠ 0 := by
    rintro rfl
    apply hv
    apply zv_injective
    rw [← e]; ext; simp [mulVec,dotProduct]
  have hinv : (star (gl b)⁻¹).val * (mat b)ᵀ = 1 := by
    change star ((gl b)⁻¹).val * ((gl b).val)ᵀ = _
    simp [star_eq_conjTranspose, ← transpose_mul]
  rw [eval_gram, ← e, mulVec_mulVec, hinv, one_mulVec,
    show a.deg = -(-a).deg by simp]
  exact dot_lower hn (healthy_of_polar hn hy) _ fun σ => ⟨star σ,by simp⟩

open scoped Matrix.Norms.Frobenius

open scoped Classical in
lemma factor_bound (n : ℕ) (hn : 0 < n) :
    basisFactor n ≤ exp (20 * (1 + log n)^2) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := Divisor.log_nat_nonneg n
  have hc : (Nat.clog 2 n : ℝ) ≤ 2 * (1 + log n) := by
    cases e : Nat.clog 2 n with
    | zero => simp only [Nat.cast_zero]; linarith
    | succ k =>
      have hk : (2 : ℝ)^k ≤ n := by
          exact_mod_cast
            (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le
      have h := log_le_log (by positivity) hk
      rw [log_pow] at h
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg (α := ℝ) k)]
  unfold basisFactor
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow]
  calc
    _ ≤ (2 * (1 + log n)) * (10 * (1 + log n)) := by
      apply mul_le_mul hc
      · norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
      · have : 0 ≤ log 8 := log_nonneg (by norm_num)
        positivity
      · positivity
    _ = _ := by ring

open scoped Classical in
/-- The quantity `10 * (1 + log [K:ℚ])^2 + rdLog K`. -/
def flatCost (K : Type*) [Field K] [NumberField K] :=
  10 * (1 + log (finrank ℚ K))^2 + rdLog K

open scoped Classical in
lemma entry_bound (g : Matrix (Arch K) (Arch K) ℝ) (r : ℝ)
    (h : exp (r - rdLog K) ^ 2 * ‖g‖ ^ 2 ≤ basisFactor (Fintype.card (Arch K)))
    (i j : Arch K) : |g i j| ≤ exp (flatCost K - r) := by
  have e : (g i j)^2 ≤ ‖g‖^2 := by
    rw [SPD.frob_sq]
    exact le_trans (Finset.single_le_sum (f := fun j => (g i j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, g i j ^ 2)
         (fun _ _ => by positivity) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs]
  apply e.trans
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos (r - rdLog K)))
  refine h.trans ?_
  rw [card_arch, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← exp_add]
  apply (factor_bound _ finrank_pos).trans
  apply le_of_eq; congr 1; unfold flatCost; push_cast; ring

open scoped Classical in
lemma reduced (a : Divisor K) :
    ∃ b : Chart a, (∀ i j, |mat b i j| ≤ exp (flatCost K - a.deg)) ∧
      ∀ i j, |(gl b)⁻¹.val i j| ≤ exp (flatCost K - -a.deg) := by
  obtain ⟨b⟩ := chart_exists a
  obtain ⟨k,h,h'⟩ := Frames.basis (gl b)
  obtain ⟨c,hc⟩ := change_chart b k
  rw [← hc] at h h'
  exact ⟨c,entry_bound (gl c).val _
      ((mul_le_mul_of_nonneg_right (dual b) (sq_nonneg _)).trans h),
    entry_bound _ _ ((mul_le_mul_of_nonneg_right (primal b) (sq_nonneg _)).trans h')⟩

end AdFrame
end OAI.NumberTheory.RankCircuits
