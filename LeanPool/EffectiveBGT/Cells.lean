/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Algebra.Order.Star.Real
public import LeanPool.EffectiveBGT.Operator

/-! # Cells in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The full product of the sixteen squared reciprocal thresholds. -/
def precision (k d : ℕ) := k ^ 240 * d ^ 32

open Classical in
/-- An upper bound for the number of quantized matrix cells with the specified budget and
precision. -/
def cellCount (w k d : ℕ) :=
  let l := 16 * w * d ^ 2
  (2 * w * (precision k d * l) + 1) ^ (l * l)

open Classical in
/-- The indices of eigenvalues whose absolute values exceed the reciprocal cutoff. -/
def retained {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :=
  univ.filter (fun i => (D : ℝ)⁻¹ < |h.eigenvalues i|)

open Classical in
theorem retained_card {J : Matrix ι ι ℝ} (h : J.IsHermitian)
    {H D : ℕ} (bound : mass J ≤ (H : ℝ)) (hd : 0 < D) :
    (retained h D).card ≤ H * D ^ 2 := by
  let S := retained h D
  have b : (S.card : ℝ) * ((D : ℝ)⁻¹) ^ 2 ≤ H := by
    calc
      _ = ∑ _ ∈ S, ((D : ℝ)⁻¹) ^ 2 := by simp
      _ ≤ ∑ i ∈ S, h.eigenvalues i ^ 2 := by
        apply sum_le_sum
        intro i hi
        rw [← sq_abs (h.eigenvalues i)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.le _
      _ ≤ ∑ i, h.eigenvalues i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := (spectral_mass h).le.trans bound
  field_simp at b
  rw [mul_comm H]
  exact_mod_cast b

open Classical in
omit [DecidableEq ι] in
theorem entry_bound {M : Matrix ι ι ℝ} {H : ℕ} (hh : 0 < H)
    (bound : mass M ≤ (H : ℝ)) (i j : ι) : |M i j| ≤ H := by
  have b : M i j ^ 2 ≤ H := by
    refine le_trans (single_le_sum (f := fun k => M i k ^ 2) (by intros; positivity)
      (mem_univ j)) ?_
    exact (single_le_sum (f := fun k => ∑ l, M k l ^ 2) (by intros; positivity)
      (mem_univ i)).trans bound
  have one : (1 : ℝ) ≤ H := by exact_mod_cast hh
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (by positivity)

open Classical in
/-- The integer index obtained by shifting the interval `[-H, H]` and rounding down at resolution
`m`. -/
def bin (H m : ℕ) (x : ℝ) (hx : |x| ≤ H) : Fin (2 * H * m + 1) :=
  ⟨⌊(x + H) * m⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (by positivity)))⟩

open Classical in
theorem bin_dist {H m : ℕ} (hm : 0 < m) {x y : ℝ} {hx : |x| ≤ H} {hy : |y| ≤ H}
    (eq : bin H m x hx = bin H m y hy) : |x - y| ≤ (m : ℝ)⁻¹ := by
  have e : ⌊(x + H) * m⌋₊ = ⌊(y + H) * m⌋₊ := congrArg Fin.val eq
  have p := Nat.floor_le (mul_nonneg (show 0 ≤ x + H by linarith [(abs_le.mp hx).1])
    (Nat.cast_nonneg m))
  have q := Nat.floor_le (mul_nonneg (show 0 ≤ y + H by linarith [(abs_le.mp hy).1])
    (Nat.cast_nonneg m))
  have a := Nat.lt_floor_add_one ((x + H) * m)
  have b := Nat.lt_floor_add_one ((y + H) * m)
  rw [e] at p a
  rw [← one_div, le_div_iff₀ (by positivity), ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
    ← abs_mul, abs_le]
  constructor <;> linarith

open Classical in
/-- The nonzero eigenspaces of a Gram matrix give the two bases in
which the translated operators will be compared. -/
def active {J : Matrix ι ι ℝ} (h : J.IsHermitian) :=
  univ.filter (fun i => 0 < |h.eigenvalues i|)

open Classical in
theorem active_card {J : Matrix ι ι ℝ} (h : J.IsHermitian) :
    (active h).card ≤ J.rank := by
  have e : (active h).card = (diagonal h.eigenvalues).rank := by
    rw [rank_diagonal]
    simp [active, abs_pos, Fintype.card_subtype]
  rw [e, ← diag_change h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

open Classical in
theorem projection_rank {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :
    (projection h (D : ℝ)⁻¹).rank ≤ (retained h D).card := by
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_right _ _).trans
  rw [cut, rank_diagonal]
  simp [retained, Fintype.card_subtype]

open Classical in
omit [Fintype ι] [DecidableEq ι] in
theorem rank_sum [Finite ι] (A B : Matrix ι ι ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  let := Fintype.ofFinite ι
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

open Classical in
theorem gram_right (N : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (h : J.IsHermitian) (e : Nᴴ * N = J) :
    N * (1 - projection h 0) = 0 := by
  subst J
  have e : (Nᴴ * N) * (1 - projection h 0) = 0 := by
    apply Function.LeftInverse.injective (back_change h.eigenvectorUnitary)
    rw [change_mul, change_sub, change_one, projection, change_back, diag_change h,
      mul_sub, mul_one, cut, diagonal_mul_diagonal]
    have w : (fun i => h.eigenvalues i * (if 0 < |h.eigenvalues i| then 1 else 0)) =
        h.eigenvalues := by
      funext i
      by_cases z : h.eigenvalues i = 0
      · rw [z, zero_mul]
      · simp only [abs_pos, ne_eq, z, not_false_eq_true, ↓reduceIte, mul_one]
    rw [w, sub_self]
    simp [change]
  rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      Nᴴ, e,
    Matrix.mul_zero]

open Classical in
theorem gram_left (N : Matrix ι ι ℝ) :
    (1 - projection (isHermitian_mul_conjTranspose_self N) 0) * N = 0 := by
  have e := gram_right Nᴴ (isHermitian_mul_conjTranspose_self N) (by rw
      [conjTranspose_conjTranspose])
  have u := congrArg star e
  rw [StarMul.star_mul, star_sub, star_one, (projection_laws _ _).2, star_zero,
    Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] at u
  exact u

open Classical in
/-- The matrix of an operator after independent unitary changes of its source and target bases. -/
def changeLR (U V : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :=
  star (U : Matrix ι ι ℝ) * M * (V : Matrix ι ι ℝ)

open Classical in
theorem mass_changeLR (U V : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    mass (changeLR U V M) = mass M := by
  rw [mass_trace, mass_trace]
  unfold changeLR
  rw [StarMul.star_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (V : Matrix ι ι ℝ),
    V.property.2, Matrix.mul_one, StarMul.star_mul, star_star, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, U.property.2, one_mul]

open Classical in
theorem compressed_dist {J K M N : Matrix ι ι ℝ} (h : J.IsHermitian) (g : K.IsHermitian)
    {l D : ℕ} (hl : 0 < l) (hd : 0 < D) (sl : (active h).card ≤ l) (rl : (active g).card ≤ l)
    (close : ∀ i ∈ active h, ∀ j ∈ active g,
      |changeLR h.eigenvectorUnitary g.eigenvectorUnitary M i j -
        changeLR h.eigenvectorUnitary g.eigenvectorUnitary N i j| ≤ ((D : ℝ) * l)⁻¹) :
    let P := projection h 0
    let Q := projection g 0
    OpSq (P * M * Q - P * N * Q) (((D : ℝ)⁻¹) ^ 2) := by
  let S := active h
  let R := active g
  let U := h.eigenvectorUnitary
  let V := g.eigenvectorUnitary
  let T := cut h.eigenvalues 0
  let W := cut g.eigenvalues 0
  let B := T * changeLR U V M * W - T * changeLR U V N * W
  have point (i j : ι) : B i j ^ 2 ≤
      if i ∈ S then if j ∈ R then (((D : ℝ) * l)⁻¹) ^ 2 else 0 else 0 := by
    simp only [B, T, W, cut, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    by_cases hi : i ∈ S
    · have a := (mem_filter.mp hi).2
      by_cases hj : j ∈ R
      · have b := (mem_filter.mp hj).2
        simp only [a, b, hi, hj, ite_true, one_mul, mul_one]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (close i hi j hj) _
      have b : ¬ 0 < |g.eigenvalues j| := fun z => hj (mem_filter.mpr ⟨mem_univ _, z⟩)
      simp [hi, hj, b]
    have a : ¬ 0 < |h.eigenvalues i| := fun z => hi (mem_filter.mpr ⟨mem_univ _, z⟩)
    simp [hi, a]
  dsimp only
  apply op_of_mass
  rw [← mass_changeLR U V]
  have e (Z : Matrix ι ι ℝ) :
      changeLR U V (projection h 0 * Z * projection g 0) = T * changeLR U V Z * W := by
    change changeLR U V (back U T * Z * back V W) = _
    simp only [changeLR, back, ← Matrix.mul_assoc, U.property.1, Matrix.one_mul]
    rw [Matrix.mul_assoc _ (star (V : Matrix ι ι ℝ)), V.property.1, Matrix.mul_one]
  rw [show ∀ X Y, changeLR U V (X - Y) = changeLR U V X - changeLR U V Y from
    fun _ _ => by simp [changeLR, mul_sub, sub_mul], e, e]
  change mass B ≤ _
  calc
    _ ≤ _ := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => point i j))
    _ = (S.card : ℝ) * ((R.card : ℝ) * (((D : ℝ) * l)⁻¹) ^ 2) := by
      simp only [sum_ite_irrel, sum_const_zero]
      simp only [← sum_filter, filter_mem_eq_inter,
        univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ (l : ℝ) * (l * (((D : ℝ) * l)⁻¹) ^ 2) := by
      gcongr
    _ = _ := by
      field_simp

variable {α : Type}

open Classical in
theorem large_fiber {β : Type} [Fintype β] (A : Finset α)
    (ha : A.Nonempty) (f : α → β) :
    ∃ F ⊆ A, A.card ≤ Fintype.card β * F.card ∧ ∀ s ∈ F, ∀ t ∈ F, f s = f t := by
  let B := fun i => A.filter (fun a => f a = i)
  obtain ⟨x, hx⟩ := ha
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset β) (fun j => (B j).card)
    ⟨f x, mem_univ _⟩
  refine ⟨B i, filter_subset _ _,?_, fun _ hs _ ht =>
    (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm⟩
  have e : ∑ j, (B j).card = A.card := by
    simpa [B] using sum_card_fiberwise_eq_card_filter A univ f
  simpa only [e, sum_const, card_univ, smul_eq_mul] using
    sum_le_sum (s := univ) (f := fun j => (B j).card) (g := fun _ => (B i).card) hi

open Classical in
/-- The left and right bases come from the column and row spaces of a
single low-rank approximation. Both dimensions are at most its rank. -/
theorem spectral_cell {w k d : ℕ} (hw : 0 < w) (hk : 0 < k) (hd : 0 < d)
    (N : Matrix ι ι ℝ) (rank : N.rank ≤ 16 * w * d ^ 2)
    (A : Finset α) (ha : A.Nonempty) (M : α → Matrix ι ι ℝ)
    (energy : ∀ s, mass (M s) ≤ (w : ℝ)) :
    let P := projection (isHermitian_mul_conjTranspose_self N) 0
    let Q := projection (isHermitian_conjTranspose_mul_self N) 0
    ∃ F ⊆ A, A.card ≤ cellCount w k d * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, OpSq (P * M s * Q - P * M t * Q) (((precision k d : ℝ)⁻¹) ^ 2) := by
  have h := isHermitian_mul_conjTranspose_self N
  have g := isHermitian_conjTranspose_mul_self N
  let S := active h
  let R := active g
  let l := 16 * w * d ^ 2
  let m := precision k d * l
  let B := fun s => changeLR h.eigenvectorUnitary g.eigenvectorUnitary (M s)
  have bd (s : α) : mass (B s) ≤ (w : ℝ) := (mass_changeLR _ _ _).le.trans (energy s)
  let color := fun s (i : ↥S) (j : ↥R) => bin w m (B s i j)
    (entry_bound hw (bd s) i j)
  obtain ⟨F, sub, size, eq⟩ := large_fiber A ha color
  have sl : S.card ≤ l := (active_card h).trans ((rank_mul_le_left _ _).trans rank)
  have rl : R.card ≤ l := (active_card g).trans ((rank_mul_le_right _ _).trans rank)
  refine ⟨F, sub, size.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
      ← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul rl sl)
  intro s hs t ht
  have hl : 0 < l := by unfold l; positivity
  have pd : 0 < precision k d := by unfold precision; positivity
  apply compressed_dist h g hl pd sl rl
  intro i hi j hj
  have e := congrFun (congrFun (eq s hs t ht) ⟨i, hi⟩) ⟨j, hj⟩
  have hm : 0 < m := Nat.mul_pos pd hl
  simpa only [m, Nat.cast_mul] using bin_dist hm e

end BGT.Spectral
