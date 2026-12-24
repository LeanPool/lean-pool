/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Application
public import LeanPool.OrdinaryChowla.Levels.Blocks

/-! # The support-restricted supremum used at the last block length -/

@[expose] public section
noncomputable section

/-! ## Finite partial summation and estimates on an individual block -/

section

open scoped ComplexConjugate

namespace Chowla.Levels

/-- Unnormalized complex correlation on the finite set `s`. -/
def corr (f a : Word) (s : Finset ℕ) : ℂ :=
  ∑ n ∈ s, f n * conj (a n)

theorem corr_add (f a b : Word) (s : Finset ℕ) :
    corr f (a + b) s = corr f a s + corr f b s := by
  simp [corr, mul_add, Finset.sum_add_distrib]

theorem corr_smul (f a : Word) (s : Finset ℕ) (t : ℝ) :
    corr f (t • a) s = t • corr f a s := by
  simp only [corr, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_corr (f : Word) (s : Finset ℕ) :
    Continuous (fun a : Word => corr f a s) := by
  unfold corr
  apply continuous_finsetSum
  intro n _
  fun_prop

theorem Waves.Scaled.corr_le {W : Waves} {a : Word} {k M : ℝ} (ha : W.Scaled k a)
    (hk : 0 ≤ k) {f : Word} {s : Finset ℕ}
    (h : ∀ x ∈ W.atoms, ‖corr f x s‖ ≤ M) :
    ‖corr f a s‖ ≤ k * M := by
  let C := {x : Word | ‖corr f x s‖ ≤ M}
  have hs : W.atoms ⊆ C := fun x hx => h x hx
  have hc : IsClosed C := isClosed_le (continuous_corr f s).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖corr f x s‖ ≤ M at hx
    change ‖corr f y s‖ ≤ M at hy
    change ‖corr f (u • x + v • y) s‖ ≤ M
    rw [corr_add, corr_smul, corr_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * M) huv]
  obtain ⟨x, hx, rfl⟩ := ha
  have hh : ‖corr f x s‖ ≤ M := closedConvexHull_min hs hv hc hx
  rw [corr_smul, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left hh hk

namespace Harmonic

private theorem sum_Ioc_succ (f : Word) {l r : ℕ} (hle : l ≤ r) :
    ∑ n ∈ Finset.Ioc l (r + 1), f n = ∑ n ∈ Finset.Ioc l r, f n + f (r + 1) := by
  have hs : Finset.Ioc l (r + 1) = insert (r + 1) (Finset.Ioc l r) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- A decreasing nonnegative weight costs only its initial value in a
uniform estimate for all prefix sums. -/
theorem summation_by_parts {f : Word} {l r : ℕ} {M : ℝ} {w : ℕ → ℝ}
    (hl : l ≤ r) (hw : ∀ n, l < n → 0 ≤ w n ∧ w (n + 1) ≤ w n)
    (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, w n • f n‖ ≤ w (l + 1) * M := by
  let S (j : ℕ) := ∑ n ∈ Finset.Ioc l j, f n
  let T (j : ℕ) := ∑ n ∈ Finset.Ioc l j, w n • f n
  have hd (j : ℕ) (hle : l ≤ j) (hje : j ≤ r) :
      ‖T j - w (j + 1) • S j‖ ≤ (w (l + 1) - w (j + 1)) * M := by
    induction j, hle using Nat.le_induction with
    | base => simp [S, T]
    | succ j hle ih =>
      have h₁ : S (j + 1) = S j + f (j + 1) := sum_Ioc_succ f hle
      have h₂ : T (j + 1) = T j + w (j + 1) • f (j + 1) :=
        sum_Ioc_succ (fun n => w n • f n) hle
      have h₄ := h (j + 1) (by omega) hje
      have he : T (j + 1) - w (j + 1 + 1) • S (j + 1) =
          (T j - w (j + 1) • S j) + (w (j + 1) - w (j + 1 + 1)) • S (j + 1) := by
        rw [h₁, h₂, sub_smul, smul_add, smul_add]
        abel
      rw [he]
      have hp := sub_nonneg.mpr (hw (j + 1) (by omega)).2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hp]
      have hi := ih (by omega)
      have hv : ‖S (j + 1)‖ ≤ M := h₄
      linarith [mul_le_mul_of_nonneg_left hv hp]
  change ‖T r‖ ≤ _
  have hb : ‖S r‖ ≤ M := h r hl le_rfl
  have hp := (hw (r + 1) (by omega)).1
  have ht := norm_add_le (T r - w (r + 1) • S r) (w (r + 1) • S r)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hp] at ht
  linarith [hd r hl le_rfl, mul_le_mul_of_nonneg_left hb hp]

theorem harmonic_sum_le {f : Word} {l r : ℕ} {M : ℝ}
    (hl : l ≤ r) (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, f n / (n : ℂ)‖ ≤ (↑(l + 1) : ℝ)⁻¹ * M := by
  have hw (n : ℕ) (hn : l < n) : 0 ≤ (n : ℝ)⁻¹ ∧ (↑(n + 1) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
    have hpos : 0 < n := by omega
    refine ⟨by positivity, ?_⟩
    have hle : (n : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.le_succ n
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ)) hle
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm] using summation_by_parts (w := fun n => (n : ℝ)⁻¹) hl hw h

end Harmonic
end Chowla.Levels

end

/-! ## Sliding sums give harmonic bounds for aligned tests

For an active aligned block use all starts in the preceding block.
These sets of starts are disjoint. The whole tested block lies in every
one of the corresponding sliding intervals of length 3H.
-/

section

open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

/-- The integer points of a half-open real interval. -/
def points (x y : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈y⌉₊

theorem mem_points {x y : ℝ} {n : ℕ} :
    n ∈ points x y ↔ x ≤ (n : ℝ) ∧ (n : ℝ) < y := by
  simp [points, Nat.ceil_le, Nat.lt_ceil]

namespace Sliding

/-- An envelope on unweighted sums against individual waves. -/
def Envelope (W : Waves) (f : Word) (u h : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ W.atoms, ∀ l r : ℕ, u ≤ l + 1 → r < u + h →
    ‖corr f x (Finset.Ioc l r)‖ ≤ M

/-- A uniform sliding estimate on the dyadic intervals meeting the support.
The common nonnegative envelope M may be the local supremum. -/
def Estimate (W : Waves) (f : Word) (Y : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u, 0 ≤ M u) ∧
    (∀ u ∈ points (Y / 16) (8 * Y), Envelope W f u h (M u)) ∧
    ∀ X : ℝ, Y / 16 ≤ X → X ≤ 4 * Y →
      ∑ u ∈ points X (2 * X), M u ≤ X * h * ε

theorem dyadic {M : ℕ → ℝ} {x ε : ℝ} (hx : 0 ≤ x) (he : 0 ≤ ε) (m : ℕ)
    (h : ∀ t : ℝ, x ≤ t → 2 * t ≤ 2 ^ m * x → ∑ u ∈ points t (2 * t), M u ≤ t * ε) :
    ∑ u ∈ points x (2 ^ m * x), M u ≤ 2 ^ m * x * ε := by
  induction m with
  | zero => simp [points, mul_nonneg hx he]
  | succ m ih =>
    have h₁ : x ≤ 2 ^ m * x := le_mul_of_one_le_left hx (one_le_pow₀ (by norm_num))
    have h₂ : 2 ^ (m + 1) * x = 2 * (2 ^ m * x) := by ring
    have h₃ : 2 ^ m * x ≤ 2 ^ (m + 1) * x := by rw [h₂]; linarith
    have hb := ih fun t ht ht' => h t ht (ht'.trans h₃)
    have hc := h (2 ^ m * x) h₁ h₂.ge
    have hu : points x (2 ^ (m + 1) * x) =
        points x (2 ^ m * x) ∪ points (2 ^ m * x) (2 * (2 ^ m * x)) := by
      ext n
      rw [h₂, Finset.mem_union, mem_points, mem_points, mem_points]
      constructor
      · intro hn
        by_cases hlt : (n : ℝ) < 2 ^ m * x
        · exact Or.inl ⟨hn.1, hlt⟩
        · exact Or.inr ⟨le_of_not_gt hlt, hn.2⟩
      · rintro (hn | hn)
        · exact ⟨hn.1, hn.2.trans_le (h₃.trans_eq h₂)⟩
        · exact ⟨h₁.trans hn.1, hn.2⟩
    have hd : Disjoint (points x (2 ^ m * x)) (points (2 ^ m * x) (2 * (2 ^ m * x))) := by
      exact Finset.disjoint_left.mpr fun _ h₄ h₅ =>
        (mem_points.mp h₄).2.not_ge (mem_points.mp h₅).1
    rw [hu, Finset.sum_union hd, h₂]
    linarith

/-- Seven dyadic intervals cover [Y/16,8Y). -/
theorem cover {M : ℕ → ℝ} {Y ε : ℝ} {h : ℕ} (hY : 0 < Y) (he : 0 ≤ ε)
    (hdy : ∀ X : ℝ, Y / 16 ≤ X → X ≤ 4 * Y →
      ∑ u ∈ points X (2 * X), M u ≤ X * h * ε) :
    ∑ u ∈ points (Y / 16) (8 * Y), M u ≤ 8 * Y * h * ε := by
  have h₁ : (2 : ℝ) ^ 7 * (Y / 16) = 8 * Y := by ring
  rw [← h₁, mul_assoc]
  apply dyadic (by positivity) (by positivity)
  intro t ht ht'
  rw [h₁] at ht'
  rw [← mul_assoc]
  exact hdy t ht (by linarith)

/-- The i-th aligned block, numbered from zero. -/
def cell (H i : ℕ) : Finset ℕ := Finset.Ioc (i * H) ((i + 1) * H)

theorem cell_card (H i : ℕ) : (cell H i).card = H := by
  simp [cell, Nat.add_mul]

theorem cell_disjoint (H : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell H i) (cell H j) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  obtain ⟨hi, hi'⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj, hj'⟩ := Finset.mem_Ioc.mp hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hj.not_ge (hi'.trans (Nat.mul_le_mul_right H h))
  · exact hi.not_ge (hj'.trans (Nat.mul_le_mul_right H h))

theorem cells (H : ℕ) (s : Finset ℕ) (k : ℕ) :
    Set.PairwiseDisjoint (↑s) (fun i => cell H (i + k)) := by
  intro i _ j _ hij
  exact cell_disjoint H (by omega)

theorem previous {n H : ℕ} (hH : 0 < H) (hn : H < n) :
    n ∈ cell H ((n - 1) / H - 1 + 1) := by
  have hdiv : 1 ≤ (n - 1) / H := (Nat.le_div_iff_mul_le hH).mpr (by omega)
  rw [Nat.sub_add_cancel hdiv, cell, Finset.mem_Ioc, Nat.add_mul, one_mul]
  constructor
  · have := Nat.div_mul_le_self (n - 1) H
    omega
  · have : n - 1 < (n - 1) / H * H + H := Nat.lt_div_mul_add hH
    omega

theorem inside {n u H i : ℕ} {Y : ℝ} (hY : 32 * (H : ℝ) ≤ Y)
    (hn : n ∈ cell H (i + 1)) (hn' : Y ≤ (n : ℝ) * 8 ∧ (n : ℝ) ≤ Y * 8)
    (hu : u ∈ cell H i) : u ∈ points (Y / 16) (8 * Y) := by
  obtain ⟨hn, hn''⟩ := Finset.mem_Ioc.mp hn
  obtain ⟨hu, hu'⟩ := Finset.mem_Ioc.mp hu
  have h₁ : u < n := hu'.trans_lt hn
  have h₂ : n < u + 2 * H := by
    simp only [Nat.add_mul, one_mul] at hn''
    omega
  have h₃ : (u : ℝ) < n := by exact_mod_cast h₁
  have h₄ : (n : ℝ) < u + 2 * (H : ℝ) := by exact_mod_cast h₂
  rw [mem_points]
  constructor <;> linarith [hn'.1, hn'.2]

theorem on_cell {W : Waves} {f a : Word} {H i u : ℕ} {k M : ℝ}
    (ha : W.Aligned H k a) (hu : u ∈ cell H i)
    (hb : Envelope W f u (3 * H) M) :
    ‖∑ n ∈ cell H (i + 1), f n * conj (a n) / (n : ℂ)‖ ≤
      (↑((i + 1) * H + 1) : ℝ)⁻¹ * (k * M) := by
  change ‖∑ n ∈ Finset.Ioc ((i + 1) * H) ((i + 1 + 1) * H), (f n * conj (a n)) / (n : ℂ)‖ ≤ _
  apply harmonic_sum_le (f := fun n => f n * conj (a n)) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro j _ hj'
  change j ≤ (i + 1 + 1) * H at hj'
  obtain ⟨hu, hu'⟩ := Finset.mem_Ioc.mp hu
  have hi : j < u + 3 * H := by
    simp only [Nat.add_mul, one_mul] at hj'
    omega
  have he : ∑ n ∈ Finset.Ioc ((i + 1) * H) j, f n * conj (a n) =
      corr f (cut ((i + 1) * H) ((i + 1 + 1) * H) a) (Finset.Ioc ((i + 1) * H) j) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hn
    simp only [cut, ite_eq_left (And.intro hl (hr.trans hj'))]
  rw [he]
  exact (ha.read (i + 1)).corr_le ha.nonneg fun x hx => hb x hx _ _ (by omega) hi

/-- The averaged bound does not require comparing any individual sliding
maximum with a pointwise envelope on unrelated intervals. -/
theorem Estimate.aligned {W : Waves} {f a : Word} {H : ℕ} {Y ε r k : ℝ}
    (h : Estimate W f Y (3 * H) ε) (hH : 0 < H) (hY : 32 * (H : ℝ) ≤ Y) (he : 0 ≤ ε)
    (ha : W.Aligned H k a) (hr : r ≤ 3) (hs : InWindow Y r a) :
    ‖ip f a‖ ≤ 384 * k * ε := by
  classical
  obtain ⟨M, hm, hb, hdy⟩ := h
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hwin (n : ℕ) (hn : a n ≠ 0) : Y ≤ (n : ℝ) * 8 ∧ (n : ℝ) ≤ Y * 8 := by
    have ht := hs.mono hy hr n hn
    norm_num at ht
    exact ht
  have hlt (n : ℕ) (hn : a n ≠ 0) : H < n := by
    have h₁ : (H : ℝ) < n := by
      have hp : 0 < (H : ℝ) := by positivity
      linarith [(hwin n hn).1]
    exact_mod_cast h₁
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  let s := T.image fun n => (n - 1) / H - 1
  have hins {i u : ℕ} (hi : i ∈ s) (hu : u ∈ cell H i) :
      u ∈ points (Y / 16) (8 * Y) := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    have hn' := (ht n).mp hn
    exact inside hY (previous hH (hlt n hn')) (hwin n hn') hu
  let b (i : ℕ) := ∑ n ∈ cell H (i + 1), f n * conj (a n) / (n : ℂ)
  have hip : ip f a = ∑ i ∈ s, b i := by
    unfold b
    rw [← Finset.sum_biUnion (cells H s 1)]
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨(n - 1) / H - 1,
        Finset.mem_image_of_mem _ ((ht n).mpr hne), previous hH (hlt n hne)⟩)
    simp [hz]
  have hcell (i : ℕ) (hi : i ∈ s) :
      (H : ℝ) * ‖b i‖ ≤ ∑ u ∈ cell H i, (Y / 16)⁻¹ * k * M u := by
    have heq : (H : ℝ) * ‖b i‖ = ∑ _ ∈ cell H i, ‖b i‖ := by
      rw [Finset.sum_const, cell_card, nsmul_eq_mul]
    rw [heq]
    refine Finset.sum_le_sum fun u hu => ?_
    have hs' := hins hi hu
    have hlow := (mem_points.mp hs').1
    have hup : (u : ℝ) ≤ (↑((i + 1) * H + 1) : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hu).2.trans (Nat.le_succ _)
    have hinv : (↑((i + 1) * H + 1) : ℝ)⁻¹ ≤ (Y / 16)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : 0 < Y / 16) (hlow.trans hup)
    rw [mul_assoc]
    exact (on_cell ha hu (hb u hs')).trans
      (mul_le_mul_of_nonneg_right hinv (mul_nonneg ha.nonneg (hm u)))
  have hsub : s.biUnion (cell H) ⊆ points (Y / 16) (8 * Y) := by
    intro u hu
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    exact hins hi hu
  have hpair : Set.PairwiseDisjoint (↑s) (cell H) := cells H s 0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H : ℝ))
  have hk := ha.nonneg
  calc
    _ ≤ (H : ℝ) * ∑ i ∈ s, ‖b i‖ := by
      rw [hip]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i ∈ s, ∑ u ∈ cell H i, (Y / 16)⁻¹ * k * M u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcell
    _ = (Y / 16)⁻¹ * k * ∑ u ∈ s.biUnion (cell H), M u := by
      rw [← Finset.sum_biUnion hpair, Finset.mul_sum]
    _ ≤ (Y / 16)⁻¹ * k * (8 * Y * (↑(3 * H) : ℝ) * ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hm u)).trans
        (cover hy he hdy)
    _ = _ := by
      push_cast
      field_simp
      ring

end Sliding
end Chowla.Levels.Harmonic

end

open scoped ComplexConjugate

namespace Chowla.Levels

variable {W : Waves} {f a : Word} {H : ℕ} {k : ℝ}

/-- Intersecting a test with a subinterval is free on every block. -/
theorem Waves.Aligned.cut_mem (h : W.Aligned H k a) (l r : ℕ) :
    W.Aligned H k (cut l r a) where
  nonneg := h.nonneg
  at_zero := by simp [cut]
  read i := by
    have he : cut (i * H) ((i + 1) * H) (cut l r a) =
        cut l r (cut (i * H) ((i + 1) * H) a) := by
      funext n
      simp only [cut]
      split_ifs <;> rfl
    rw [he]
    exact (h.read i).restrict l r

/-- Restriction to any other block length h ≤ mH multiplies cost by
at most m+1, including when an old endpoint lies inside a new block. -/
theorem Waves.Aligned.realign (ha : W.Aligned H k a) (hH : 0 < H) {h m : ℕ}
    (hsize : h ≤ m * H) :
    W.Aligned h (((m + 1 : ℕ) : ℝ) * k) a := by
  have hd : dilate 1 a = a := by funext n; simp [dilate]
  simpa only [hd] using
    ha.dilation hH (by norm_num : 0 < 1) (show 1 * h ≤ m * H by simpa using hsize)

namespace Harmonic

/-- Real correlations attained by aligned tests of cost one. -/
def values (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ (ip f a).re = x}

/-- The quantity b_f(Z,H,r). -/
def best (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : ℝ :=
  sSup (values W f Z H r)

variable {Z r v : ℝ}

theorem values_zero : (0 : ℝ) ∈ values W f Z H r := by
  refine ⟨0, fun n hn => (hn rfl).elim,
    (Waves.Aligned.zero W H).mono zero_le_one, ?_⟩
  simp [ip]

theorem values_bdd (hH : 0 < H) : BddAbove (values W f Z H r) := by
  let S := Finset.Iic ⌈Z * (2 : ℝ) ^ r⌉₊
  refine ⟨∑ n ∈ S, ‖f n‖ / (n : ℝ), ?_⟩
  rintro x ⟨b, hb, hc, rfl⟩
  have he : ip f b = ∑ n ∈ S, f n * conj (b n) / (n : ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : b n = 0 := by
      by_contra hne
      apply hn
      apply Finset.mem_Iic.mpr
      exact_mod_cast ((hb n hne).2.trans (Nat.le_ceil _))
    simp [hz]
  exact (Complex.re_le_norm _).trans <| he ▸ by
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ => ?_
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (hc.bound hH n)) (by positivity)

theorem best_le (h : ∀ a : Word, InWindow Z r a → W.Aligned H 1 a → (ip f a).re ≤ v) :
    best W f Z H r ≤ v := by
  apply csSup_le ⟨0, values_zero⟩
  rintro x ⟨a, ha, hk, rfl⟩
  exact h a ha hk

theorem exists_gt_of_lt_best (h : v < best W f Z H r) :
    ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ v < (ip f a).re := by
  by_contra! hn
  exact h.not_ge (best_le hn)

theorem ip_le_best (hH : 0 < H) (ha : InWindow Z r a) (hc : W.Aligned H 1 a) :
    (ip f a).re ≤ best W f Z H r :=
  le_csSup (values_bdd hH) ⟨a, ha, hc, rfl⟩

theorem best_nonneg (hH : 0 < H) : 0 ≤ best W f Z H r :=
  le_csSup (values_bdd hH) values_zero

theorem ip_real_smul (f a : Word) (t : ℝ) : ip f (t • a) = t • ip f a := by
  unfold ip
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : (ip f a).re ≤ k * best W f Z H r := by
  rcases hc.nonneg.eq_or_lt with h|h
  · have hz : a = 0 := by
      funext n
      exact norm_le_zero_iff.mp ((hc.bound hH n).trans_eq h.symm)
    simp [hz, ← h, ip]
  · have hk := hc.scale (inv_nonneg.mpr h.le)
    rw [inv_mul_cancel₀ h.ne'] at hk
    have hi := ip_le_best (f := f) hH (ha.scale k⁻¹) hk
    rw [ip_real_smul, Complex.smul_re, smul_eq_mul] at hi
    exact (inv_mul_le_iff₀ h).mp hi

theorem abs_re_ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : |(ip f a).re| ≤ k * best W f Z H r := by
  have hn : InWindow Z r (-a) := by simpa using ha.scale (-1)
  have hi := ip_le_cost_mul_best (f := f) hH hn hc.neg
  have he : ip f (-a) = -ip f a := by simpa using ip_real_smul f a (-1)
  rw [he, Complex.neg_re] at hi
  exact abs_le.mpr ⟨neg_le.mp hi, ip_le_cost_mul_best hH ha hc⟩

end Harmonic
end Chowla.Levels
