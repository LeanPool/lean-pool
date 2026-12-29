/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Multiplier
public import LeanPool.SetsOfUniqueness.Abel
public import LeanPool.SetsOfUniqueness.WindowCases

/-!
# The estimate for one window (PROOF.md, 5)

Let the partial sums of the pseudofunction `S` be at most `M` on the closed set `F`, and let `φ` be
a window function of height `B` and length `ℓ ≤ 1`. Then some `Φ` in the Wiener algebra equals `φ`
near `F`, vanishes off the window, and has `‖Φ • S‖ ≤ C B M ℓ` (`window_estimate`). The parts of the
proof are in the files `Cells`, `CellBounds`, `CellSums`, `WindowParts`, `WindowCoefficients` and
`WindowCases`. The key estimate (7.1) adds up such estimates over a partition of unity.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

private def oddCutoff (J : Finset ℕ) (Z : ℤ → ℂ) (j : ℤ) : ℂ :=
  if 1 ≤ j ∧ j.toNat ∈ J then Z j else
    if j ≤ -1 ∧ (-j).toNat ∈ J then -Z (-j) else 0

/-- Replacing the large modes by an exactly odd family leaves uniformly bounded coefficients. -/
private lemma norm_sub_oddCutoff_le {M : ℝ} (hM : 0 < M) (J : Finset ℕ) (Z : ℤ → ℂ)
    (hJ : ∀ k : ℕ, k ∈ J ↔ 1 ≤ k ∧ 12180 * M ≤ ‖Z k‖)
    (odd : ∀ j : ℤ, 1 ≤ j → ‖Z j + Z (-j)‖ ≤ 2 * M) (hzero : ‖Z 0‖ ≤ M) :
    ∀ j, ‖Z j - oddCutoff J Z j‖ ≤ 12182 * M := by
  classical
  intro j
  simp only [oddCutoff]
  have small : ∀ j : ℤ, 1 ≤ j → j.toNat ∉ J → ‖Z j‖ ≤ 12180 * M := by
    intro j hj hn
    rw [hJ, Int.toNat_of_nonneg (by omega)] at hn
    by_contra h
    exact hn ⟨by omega, (not_le.mp h).le⟩
  split_ifs with c1 c2
  · simp only [sub_self, norm_zero]
    positivity
  · have := odd (-j) (by omega)
    rw [neg_neg] at this
    rw [sub_neg_eq_add, add_comm]; linarith
  · rw [sub_zero]
    rcases lt_trichotomy j 0 with h | h | h
    · have k1 := small (-j) (by omega) (fun hh => c2 ⟨by omega, hh⟩)
      have k2 := odd (-j) (by omega)
      rw [neg_neg] at k2
      have : Z j = (Z (-j) + Z j) - Z (-j) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [h]; linarith [hzero]
    · linarith [small j (by omega) (fun hh => c1 ⟨by omega, hh⟩)]

/-- The positive and negative large modes combine into a finite sine sum. -/
private lemma hasSum_oddCutoff (J : Finset ℕ) (hJ : ∀ k ∈ J, 1 ≤ k) (Z : ℤ → ℂ) (y₀ d : ℝ)
    (Λ : (ℝ → ℂ) → ℂ) (Λzero : Λ (fun _ ↦ 0) = 0)
    (Λadd : ∀ g h : ℝ → ℂ, Continuous g → Continuous h →
      Λ (fun x ↦ g x + h x) = Λ g + Λ h)
    (Λsum : ∀ (I : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ k ∈ I, Continuous (f k)) →
      Λ (fun x ↦ ∑ k ∈ I, f k x) = ∑ k ∈ I, Λ (f k)) :
    HasSum
      (fun j : ℤ ↦ Λ (fun x ↦ Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) *
        Complex.I) * oddCutoff J Z j))
      (Λ (fun x ↦ ∑ k ∈ J, 2 * Complex.I * Z k *
        (Real.sin (k * (2 * Real.pi * (x - y₀) / d)) : ℂ))) := by
  classical
  let Ex : ℤ → ℝ → ℂ := fun j x ↦ Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I)
  have Exc : ∀ j, Continuous (Ex j) := fun j ↦ by simp only [Ex]; fun_prop
  let Y := oddCutoff J Z
  let G : ℝ → ℂ := fun x ↦ ∑ k ∈ J, 2 * Complex.I * Z k *
    (Real.sin (k * (2 * Real.pi * (x - y₀) / d)) : ℂ)
  change HasSum (fun j : ℤ ↦ Λ (fun x ↦ Ex j x * Y j)) (Λ G)
  have sup : ∀ j ∉ J.image (fun k : ℕ => (k : ℤ)) ∪ J.image (fun k : ℕ => -(k : ℤ)),
      Λ (fun x => Ex j x * Y j) = 0 := by
    intro j hj
    rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image] at hj
    have : Y j = 0 := by
      simp only [Y, oddCutoff]
      rw [ite_eq_right (fun h => hj.1 ⟨j.toNat, h.2, by omega⟩),
        ite_eq_right (fun h => hj.2 ⟨(-j).toNat, h.2, by omega⟩)]
    simp only [this, mul_zero]
    exact Λzero
  have h : HasSum (fun j : ℤ => Λ (fun x => Ex j x * Y j))
      (∑ j ∈ J.image (fun k : ℕ => (k : ℤ)) ∪ J.image (fun k : ℕ => -(k : ℤ)),
        Λ (fun x => Ex j x * Y j)) := hasSum_sum_of_ne_finset_zero sup
  convert h using 1
  rw [Finset.sum_union, Finset.sum_image (fun x _ y _ h => by simpa using h),
    Finset.sum_image (fun x _ y _ h => by simpa using h), ← Finset.sum_add_distrib]
  · have hsum : Λ G = ∑ k ∈ J, Λ (fun x => 2 * Complex.I * Z k *
        (Real.sin (k * (2 * Real.pi * (x - y₀) / d)) : ℂ)) := by
      exact Λsum J _ (fun k _ => by fun_prop)
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := hJ k hk
    have y1 : Y k = Z k := by
      simp only [Y, oddCutoff]; rw [ite_eq_left ⟨by omega, by simpa using hk⟩]
    have y2 : Y (-k) = -Z k := by
      simp only [Y, oddCutoff]
      rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by simpa using hk⟩, neg_neg]
    refine Eq.trans ?_ (Λadd (fun x => Ex k x * Y k) (fun x => Ex (-k) x * Y (-k))
      ((Exc _).mul continuous_const) ((Exc _).mul continuous_const))
    congr 1; funext x
    simp only [Ex]
    rw [y1, y2, Complex.ofReal_sin, Complex.sin]
    have e1 : ((k * (2 * Real.pi * (x - y₀) / d) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ((k : ℤ) : ℝ) / d * (x - y₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : -((k * (2 * Real.pi * (x - y₀) / d) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) / d * (x - y₀) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2]
    have := Complex.I_mul_I
    linear_combination (Z k *
      (Complex.exp (((2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) / d * (x - y₀) : ℝ) : ℂ)
      * Complex.I) - Complex.exp (((2 * Real.pi * ((k : ℤ) : ℝ) / d * (x - y₀) : ℝ) : ℂ) *
      Complex.I))) * this
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_image] at hj1 hj2
    obtain ⟨k, hk, rfl⟩ := hj1
    obtain ⟨k', hk', h⟩ := hj2
    have := hJ k hk
    omega


/-- Factor the common phase of a frequency cell out of its finite Fourier sum. -/
private lemma cellSum_eq (S : PF) (y₀ d : ℝ) (hdc : (d : ℂ) ≠ 0)
    (j p q : ℤ) (x : ℝ) :
    (∑ n ∈ Finset.Icc p q, S n * fourier n (x : 𝕋)) =
      Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * bb S y₀ d j p q x := by
  simp only [bb]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fourier_coe_two_pi, fourier_coe_two_pi]
  have : Complex.exp (n * x * Complex.I) =
      Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) *
      Complex.exp (n * y₀ * Complex.I) *
      Complex.exp ((Complex.I * ((n * d - 2 * Real.pi * j : ℝ) : ℂ) / d) *
        ((x - y₀ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [this]; ring

/-- (5) The estimate for one window if `F` meets the window in at least two points, of which `y₀` is
the smallest and `y₁` the largest: some `Φ` vanishes off the window, equals `φ` near `F`, and has
`‖Φ • S‖ ≤ C B M ℓ`, with `C` absolute. -/
theorem two_point : ∃ C : ℝ, 0 < C ∧ ∀ (S : PF) (F : Set 𝕋) (M : ℝ) (φ : ℝ → ℂ)
    (a ℓ B y₀ y₁ : ℝ), 0 < M → (∀ x ∈ F, ∀ N : ℕ, ‖partialSum S N x‖ ≤ M) → 0 < ℓ → ℓ ≤ 1 →
    IsWindow φ a ℓ B → y₀ ∈ Icc a (a + ℓ) → y₁ ∈ Icc a (a + ℓ) → y₀ < y₁ →
    (y₀ : 𝕋) ∈ F → (y₁ : 𝕋) ∈ F →
    (∀ y ∈ Icc a (a + ℓ), (y : 𝕋) ∈ F → y₀ ≤ y ∧ y ≤ y₁) → ∃ Φ : Wiener,
      (∀ x : ℝ, x ∈ Ico a (a + 2 * Real.pi) → x ∉ Icc a (a + ℓ) → ev Φ (x : 𝕋) = 0) ∧
      (∀ᶠ x in 𝓝ˢ F, ev Φ x = AddCircle.liftIco (2 * Real.pi) a φ x) ∧
      ‖Φ • S‖ ≤ C * B * M * ℓ := by
  classical
  obtain ⟨CΘ, hCΘ, mult⟩ := multiplier
  obtain ⟨β, Bβ, hBβ, hβ, hβ1⟩ := exists_bump (-(1 / 2)) 1 (1 / 4) (by norm_num) (by norm_num)
  refine ⟨100000000 * Bβ * CΘ, by positivity, ?_⟩
  intro S F M φ a ℓ B y₀ y₁ hM hF hℓ hℓ1 hφ hy0 hy1 hlt hy0F hy1F hmm
  have hB := hφ.height_nonneg
  have hpi := Real.two_pi_pos
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * (y₁ - y₀) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; linarith
  have hdℓ : d ≤ 2 * ℓ := by rw [hd]; linarith [hy0.1, hy1.2]
  have hd2 : d ≤ 2 := by linarith
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  choose p q h1 using exists_fibre hd0
  have hb : ∀ j n : ℤ, p j ≤ n → n ≤ q j → |(n : ℝ) * d - 2 * Real.pi * j| ≤ Real.pi := by
    intro j n hp hq
    have := cell_bound d n
    rwa [(h1 j n).mpr ⟨hp, hq⟩] at this
  let W : ℤ → ℝ → ℂ := fun j x => ∑ n ∈ Finset.Icc (p j) (q j), S n * fourier n (x : 𝕋)
  let Z : ℤ → ℂ := fun j => W j y₀
  let b : ℤ → ℝ → ℂ := fun j => bb S y₀ d j (p j) (q j)
  have hW : ∀ j x, W j x =
      Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I) * b j x :=
    fun j x ↦ cellSum_eq S y₀ d hdc j (p j) (q j) x
  have hbZ : ∀ j, b j y₀ = Z j := fun j => by have := hW j y₀; simp at this; exact this.symm
  have bbd := fun j x hx => bb_bounds S y₀ y₁ M d hlt hd hd2 (hF _ hy0F) (hF _ hy1F) j (p j) (q j)
    (hb j) x hx
  have h53 : ∀ y : ℝ, (y : 𝕋) ∈ F → ∀ j : ℤ, 1 ≤ j → ‖W j y + W (-j) y‖ ≤ 2 * M := fun y hy j hj =>
    near_odd S y M d hd0 (hF _ hy) j hj _ _ _ _ (h1 j) (h1 (-j))
  have h50 : ‖Z 0‖ ≤ M := centre S _ M d (hF _ hy0F) _ _ (h1 0)
  have h54 : ∀ y ∈ Icc a (a + ℓ), (y : 𝕋) ∈ F → ∀ j : ℤ, 1 ≤ j →
      ‖Z j‖ * |Real.sin (2 * Real.pi * j / d * (y - y₀))| ≤ 1218 * M := by
    intro y hy hyF j hj
    have hm := hmm y hy hyF
    have hyd : |y - y₀| ≤ d := abs_le.mpr ⟨by linarith, by rw [hd]; linarith⟩
    have k1 := (bbd j y hyd).2.2
    have k2 := (bbd (-j) y hyd).2.2
    have := sin_bound (Z j) (Z (-j)) (b j y) (b (-j) y) (2 * Real.pi * j / d * (y - y₀)) M 1216
      (by rw [← hbZ j]; exact k1) (by rw [← hbZ (-j)]; exact k2) (h53 y₀ hy0F j hj) (by
        have h := h53 y hyF j hj
        rw [hW j y, hW (-j) y] at h
        convert h using 4
        · rw [mul_comm]
        · congr 1; push_cast; ring)
    linarith
  -- 5.5
  have hfin := finite_large S d hd0 (y₀ : 𝕋) p q h1 (12180 * M) (by positivity)
  let J : Finset ℕ := (hfin.toFinset.filter fun j => 1 ≤ j).image Int.toNat
  have hJ : ∀ k : ℕ, k ∈ J ↔ 1 ≤ k ∧ 12180 * M ≤ ‖Z k‖ := by
    intro k
    simp only [J, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, ⟨hj, hj1⟩, rfl⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨by omega, hj⟩
    · rintro ⟨hk, hk2⟩
      exact ⟨k, ⟨hk2, by omega⟩, by simp⟩
  clear_value J
  let α : ℕ → ℝ := fun k => 1218 * M / ‖Z k‖
  have hZpos : ∀ k ∈ J, 0 < ‖Z k‖ := fun k hk => lt_of_lt_of_le (by positivity) ((hJ k).mp hk).2
  have hα : ∀ k ∈ J, 0 < k ∧ 0 < α k ∧ α k ≤ 1 / 10 := by
    intro k hk
    have hz := hZpos k hk
    refine ⟨((hJ k).mp hk).1, by positivity, ?_⟩
    simp only [α]
    rw [div_le_iff₀ hz]; linarith [((hJ k).mp hk).2]
  obtain ⟨Θ, t1, t2, t3⟩ := mult J α hα
  have near1 : ∀ y ∈ Icc a (a + ℓ), (y : 𝕋) ∈ F → ∀ᶠ x in 𝓝 y, ThI Θ y₀ d x = 1 := by
    intro y hy hyF
    have : ∀ᶠ x in 𝓝 y, ∀ k ∈ J, |Real.sin (k * (2 * Real.pi * (x - y₀) / d))| < 2 * α k := by
      rw [Finset.eventually_all]
      intro k hk
      have hc : Continuous fun x : ℝ => |Real.sin (k * (2 * Real.pi * (x - y₀) / d))| := by fun_prop
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      have hz := hZpos k hk
      have h := h54 y hy hyF k (by have := ((hJ k).mp hk).1; omega)
      have e : (k : ℝ) * (2 * Real.pi * (y - y₀) / d) =
          2 * Real.pi * ((k : ℤ) : ℝ) / d * (y - y₀) := by push_cast; ring
      rw [e]
      have h2 : |Real.sin (2 * Real.pi * ((k : ℤ) : ℝ) / d * (y - y₀))| ≤ α k := by
        simp only [α]; rw [le_div_iff₀ hz]; linarith
      linarith [(hα k hk).2.1]
    exact this.mono fun x hx => t2 _ hx
  -- 5.7
  have hf := cut_window hβ hφ (by norm_num) hℓ y₀ d hd0 3 (by norm_num) (by linarith)
  set Bf := 4 * Bβ * (3 ^ 2 * B) with hBf
  have hBf0 : 0 ≤ Bf := by positivity
  rw [show y₀ + d * -(1 / 2) = y₀ - d / 2 by ring,
    show d * (1 - -(1 / 2)) = 3 * d / 2 by ring] at hf
  set f : ℝ → ℂ := fun x => β ((x - y₀) / d) * φ x with hfdef
  obtain ⟨Φ, v1, v2⟩ := exists_Phi Θ y₀ d f Bf hd0 hd2 hf
  let A : ℝ → ℂ := fun x => f x * ThI Θ y₀ d x
  have hAc : Continuous A := hf.contDiff.continuous.mul (ThI_continuous Θ y₀ d)
  have A0 : ∀ x ∉ Icc a (a + ℓ), A x = 0 := fun x hx => by
    simp only [A, hfdef]; rw [hφ.eq_zero x hx]; ring
  have A0' : ∀ x ∉ Icc (y₀ - d / 2) (y₀ - d / 2 + 3 * d / 2), A x = 0 := fun x hx => by
    simp only [A]; rw [hf.eq_zero x hx, zero_mul]
  have v1' := rebase Φ A a ℓ _ _ (by linarith) (by linarith : 3 * d / 2 ≤ 5) A0 A0' v1
  refine ⟨Φ, fun x hx hx' => by rw [v1' x hx, A0 x hx'], ?_, ?_⟩
  · refine glue F Φ φ A a ℓ hℓ1 hφ.eq_zero A0 v1' fun y hy hyF => ?_
    have hm := hmm y hy hyF
    have : Ioo (y₀ - d / 4) (y₀ + 3 * d / 4) ∈ 𝓝 y :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [this, near1 y hy hyF] with x hx hx1
    simp only [A, hfdef]
    rw [hx1, hβ1, one_mul, mul_one]
    · rw [le_div_iff₀ hd0]; linarith [hx.1]
    · rw [div_le_iff₀ hd0]; linarith [hx.2]
  -- 5.8
  refine norm_le_of_apply (by positivity) fun n => ?_
  have hs := by_cells Φ S A (y₀ - d / 2) (3 * d / 2) hAc
    (fun x hx => A0' x (by convert hx using 2)) v2 d p q h1 n
  let Λ : (ℝ → ℂ) → ℂ := fun g => ∫ x : ℝ, A x * Complex.exp (-(n * x * Complex.I)) * g x
  have Λi : ∀ g : ℝ → ℂ, Continuous g →
      Integrable fun x : ℝ => A x * Complex.exp (-(n * x * Complex.I)) * g x := fun g hg =>
    integrable_of_support (a := a) (ℓ := ℓ) (by fun_prop) fun x hx => by rw [A0 x hx]; ring
  have Λadd : ∀ g h : ℝ → ℂ, Continuous g → Continuous h → Λ (fun x => g x + h x) = Λ g + Λ h := by
    intro g h hg hh
    simp only [Λ, mul_add]
    exact integral_add (Λi g hg) (Λi h hh)
  let Y := oddCutoff J Z
  have hY : ∀ j, ‖Z j - Y j‖ ≤ 12182 * M :=
    norm_sub_oddCutoff_le hM J Z hJ (h53 y₀ hy0F) h50
  let Ex : ℤ → ℝ → ℂ := fun j x => Complex.exp ((2 * Real.pi * j / d * (x - y₀) : ℝ) * Complex.I)
  have Exc : ∀ j, Continuous (Ex j) := fun j => by simp only [Ex]; fun_prop
  have bc : ∀ j, ContDiff ℝ 2 (b j) := fun j => bb_contDiff S y₀ d j (p j) (q j)
  have split : ∀ j, Λ (W j) = Λ (fun x => Ex j x * Y j) + Λ (fun x => Ex j x * (b j x - Y j)) := by
    intro j
    refine Eq.trans ?_ (Λadd (fun x => Ex j x * Y j) (fun x => Ex j x * (b j x - Y j))
      ((Exc j).mul continuous_const) ((Exc j).mul ((bc j).continuous.sub continuous_const)))
    congr 1; funext x; rw [hW j x]; simp only [Ex]; ring
  -- the rest
  have R : ∀ j : ℤ, ‖Λ (fun x => Ex j x * (b j x - Y j))‖ ≤
      ∑' l : ℤ, ‖coeff Θ l‖ * (4 * (4 * Bf * (13398 * M)) * (3 * d / 2) *
        (1 / (1 + 1 * |(j : ℝ) - (n * d / (2 * Real.pi) - l)|) ^ 2)) := by
    intro j
    have dr : deriv (fun x => b j x - Y j) = deriv (b j) := by funext x; exact deriv_sub_const _
    refine rest_part Θ y₀ d hd0 f (fun x => b j x - Y j) Bf (13398 * M) hf
      ((bc j).sub contDiff_const) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) n j
    · have k := (bbd j x hx).2.2
      have e : b j x - Y j = (b j x - b j y₀) + (Z j - Y j) := by rw [hbZ]; ring
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [hY j])
    · rw [dr]; refine (bbd j x hx).1.trans ?_
      rw [div_le_div_iff₀ hd0 (by positivity)]; nlinarith [mul_pos hM hd0]
    · rw [dr]; refine (bbd j x hx).2.1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hM (pow_pos hd0 2)]
  -- the large part
  let G : ℝ → ℂ := fun x => ∑ k ∈ J, 2 * Complex.I * Z k *
    (Real.sin (k * (2 * Real.pi * (x - y₀) / d)) : ℂ)
  have L : HasSum (fun j : ℤ => Λ (fun x => Ex j x * Y j)) (Λ G) := by
    refine hasSum_oddCutoff J (fun k hk ↦ ((hJ k).mp hk).1) Z y₀ d Λ ?_ Λadd ?_
    · simp only [Λ, mul_zero, integral_zero]
    · intro I g hg
      simp only [Λ, Finset.mul_sum]
      exact integral_finsetSum _ fun k hk ↦ Λi _ (hg k hk)
  have LB : ‖Λ G‖ ≤ Bf * (2 * (1218 * M)) * (d / (2 * Real.pi) * (2 * CΘ)) := by
    refine large_part Θ CΘ J α (fun k hk => (hα k hk).2.1) t3 y₀ d hd0 f Bf hBf0
      hf.eq_zero hf.bound₀
      (fun k => Z k) (1218 * M) (by positivity) (fun k hk => ?_)
      (fun x => Complex.exp (-(n * x * Complex.I))) (fun x => ?_)
    · have hz := hZpos k hk
      simp only [α]
      rw [div_div_eq_mul_div, mul_comm (1218 * M), mul_div_assoc, div_self (by positivity), mul_one]
    · rw [show -((n : ℂ) * x * Complex.I) = ((-(n * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
  have hc0 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hpi).ne'
  have hs' : HasSum (fun j => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Λ (W j)) ((Φ • S : PF) n) := hs
  have hs2 : HasSum (fun j => Λ (W j)) ((((2 * Real.pi)⁻¹ : ℝ) : ℂ)⁻¹ * (Φ • S : PF) n) := by
    have := hs'.mul_left ((((2 * Real.pi)⁻¹ : ℝ) : ℂ)⁻¹)
    convert this using 1
    funext j; rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  set T := (((2 * Real.pi)⁻¹ : ℝ) : ℂ)⁻¹ * (Φ • S : PF) n with hT
  have hs4 : HasSum (fun j => Λ (fun x => Ex j x * (b j x - Y j))) (T - Λ G) := by
    convert hs2.sub L using 1
    funext j; rw [split j]; ring
  obtain ⟨ds1, ds2⟩ := double_sum Θ (4 * (4 * Bf * (13398 * M)) * (3 * d / 2))
    (n * d / (2 * Real.pi)) (by positivity)
  have RB : ‖T - Λ G‖ ≤ 4 * (4 * (4 * Bf * (13398 * M)) * (3 * d / 2)) * wnorm Θ :=
    (hs4.tsum_eq ▸ tsum_of_norm_bounded ds1.hasSum R).trans ds2
  have eT : (Φ • S : PF) n = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((T - Λ G) + Λ G) := by
    rw [sub_add_cancel, hT, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hinv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hP : 0 ≤ Bβ * CΘ * B * M := by positivity
  have RB' : ‖T - Λ G‖ ≤ 46303488 * (Bβ * CΘ * B * M * d) := by
    refine RB.trans ?_
    calc _ ≤ 4 * (4 * (4 * Bf * (13398 * M)) * (3 * d / 2)) * CΘ :=
          mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by rw [hBf]; ring
  have LB' : ‖Λ G‖ ≤ 175392 * (Bβ * CΘ * B * M * d) := by
    refine LB.trans ?_
    calc _ = (2 * Real.pi)⁻¹ * (175392 * (Bβ * CΘ * B * M * d)) := by rw [hBf]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hinv
  have hfinal : ‖(Φ • S : PF) n‖ ≤ ‖T - Λ G‖ + ‖Λ G‖ := by
    rw [eT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hinv).trans (norm_add_le _ _)
  have hPd : Bβ * CΘ * B * M * d ≤ Bβ * CΘ * B * M * (2 * ℓ) := mul_le_mul_of_nonneg_left hdℓ hP
  have hPl : 0 ≤ Bβ * CΘ * B * M * ℓ := by positivity
  calc _ ≤ 46478880 * (Bβ * CΘ * B * M * (2 * ℓ)) := by linarith
    _ ≤ 100000000 * (Bβ * CΘ * B * M * ℓ) := by linarith
    _ = _ := by ring

/-- (5) The estimate for one window: let the partial sums of `S` be at most `M` on the closed set
`F`, and let `φ` be a window function of height `B` and length `ℓ ≤ 1`. Then some `Φ` vanishes off
the window, equals `φ` near `F`, and has `‖Φ • S‖ ≤ C B M ℓ`, with `C` absolute. -/
theorem window_estimate : ∃ C : ℝ, 0 < C ∧ ∀ (S : PF) (F : Set 𝕋) (M : ℝ) (φ : ℝ → ℂ) (a ℓ B : ℝ),
    IsClosed F → 0 < M → (∀ x ∈ F, ∀ N : ℕ, ‖partialSum S N x‖ ≤ M) → 0 < ℓ → ℓ ≤ 1 →
    IsWindow φ a ℓ B → ∃ Φ : Wiener,
      (∀ x : ℝ, x ∈ Ico a (a + 2 * Real.pi) → x ∉ Icc a (a + ℓ) → ev Φ (x : 𝕋) = 0) ∧
      (∀ᶠ x in 𝓝ˢ F, ev Φ x = AddCircle.liftIco (2 * Real.pi) a φ x) ∧
      ‖Φ • S‖ ≤ C * B * M * ℓ := by
  obtain ⟨C, hC, h2⟩ := two_point
  refine ⟨C + 1, by linarith, ?_⟩
  intro S F M φ a ℓ B hFc hM hF hℓ hℓ1 hφ
  have hB := hφ.height_nonneg
  have hBM : 0 ≤ B * M * ℓ := by positivity
  let Ft : Set ℝ := {y | y ∈ Icc a (a + ℓ) ∧ (y : 𝕋) ∈ F}
  have hcomp : IsCompact Ft :=
    isCompact_Icc.inter_right (hFc.preimage (AddCircle.continuous_mk' (2 * Real.pi)))
  rcases Ft.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun x _ _ => ev_zero _, ?_, ?_⟩
    · refine glue F 0 φ (fun _ => 0) a ℓ hℓ1 hφ.eq_zero (fun _ _ => rfl) (fun x _ => ev_zero _)
        fun y hy hyF => ?_
      have : y ∈ Ft := ⟨hy, hyF⟩
      rw [he] at this; exact this.elim
    · rw [zero_smul, norm_zero]; nlinarith
  · obtain ⟨y₀, h0, h0'⟩ := hcomp.exists_isLeast hne
    obtain ⟨y₁, h1, h1'⟩ := hcomp.exists_isGreatest hne
    rcases (h0' h1).eq_or_lt with e | hlt
    · obtain ⟨Φ, k1, k2, k3⟩ := one_point S F M φ a ℓ B y₀ hM hℓ hℓ1 hφ fun y hy hyF =>
        le_antisymm (e ▸ h1' ⟨hy, hyF⟩) (h0' ⟨hy, hyF⟩)
      exact ⟨Φ, k1, k2, k3.trans (by nlinarith)⟩
    · obtain ⟨Φ, k1, k2, k3⟩ := h2 S F M φ a ℓ B y₀ y₁ hM hF hℓ hℓ1 hφ h0.1 h1.1 hlt h0.2 h1.2
        fun y hy hyF => ⟨h0' ⟨hy, hyF⟩, h1' ⟨hy, hyF⟩⟩
      exact ⟨Φ, k1, k2, k3.trans (by nlinarith)⟩

end Uniq
