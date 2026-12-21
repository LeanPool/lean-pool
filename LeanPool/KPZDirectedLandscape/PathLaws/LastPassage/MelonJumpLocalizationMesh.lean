/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Melon jump localization mesh -/

@[expose] public section

namespace PathLaws.DL

/-- DOV L:zk-unif-bound, E:with-part, with the DL-ERRATA §2 orientation:
clipped physical mesh points bracket a source-admissible point, so the increasing
term is evaluated at the upper endpoint and the decreasing term at the lower. -/
theorem melon_jump_clipped_mesh_bound (F G : ℝ → ℝ) (p y z l r : ℝ)
    (hp : p ≤ z) (hy : z ≤ y) (hl : l ≤ z) (hr : z ≤ r)
    (hF : MonotoneOn F (Set.Icc p y)) (hG : AntitoneOn G (Set.Icc p y)) :
    F z + G z ≤ F (min y r) + G (max p l) := by
  -- Clipping preserves both inequalities and puts both mesh points in the domain.
  have hzr : z ≤ min y r := le_min hy hr
  have hlz : max p l ≤ z := max_le hp hl
  have hrmem : min y r ∈ Set.Icc p y := ⟨hp.trans hzr, min_le_left _ _⟩
  have hlmem : max p l ∈ Set.Icc p y := ⟨le_max_left _ _, hlz.trans hy⟩
  -- Apply monotonicity in the two opposite directions.
  exact add_le_add (hF ⟨hp, hy⟩ hrmem hzr) (hG hlmem ⟨hp, hy⟩ hlz)

/-- DOV L:zk-unif-bound and DL-ERRATA §2: the large-parameter exterior
uses the increasing term at the clipped image of 2 and a uniform bound for G. -/
theorem melon_jump_large_exterior_bound (F G : ℝ → ℝ) (p y z q M : ℝ)
    (hp : p ≤ z) (hy : z ≤ y) (hzq : z ≤ q)
    (hF : MonotoneOn F (Set.Icc p y)) (hG : G z ≤ M) :
    F z + G z ≤ F (min y q) + M := by
  -- The upper physical endpoint clips the comparison point into the domain.
  have hz' : z ≤ min y q := le_min hy hzq
  exact add_le_add (hF ⟨hp, hy⟩ ⟨hp.trans hz', min_le_left _ _⟩ hz') hG

/-- DOV L:zk-unif-bound and DL-ERRATA §2: the small-parameter exterior
uses the physical upper endpoint for F and the clipped image of 1/4 for G. -/
theorem melon_jump_small_exterior_bound (F G : ℝ → ℝ) (p y z q : ℝ)
    (hp : p ≤ z) (hy : z ≤ y) (hqz : q ≤ z)
    (hF : MonotoneOn F (Set.Icc p y)) (hG : AntitoneOn G (Set.Icc p y)) :
    F z + G z ≤ F y + G (max p q) := by
  -- The lower physical endpoint clips the comparison point into the domain.
  have hz' : max p q ≤ z := max_le hp hqz
  exact add_le_add (hF ⟨hp, hy⟩ ⟨hp.trans hy, le_rfl⟩ hy)
    (hG ⟨le_max_left _ _, hz'.trans hy⟩ ⟨hp, hy⟩ hz')

/-- The endpoint grid brackets every point with one mesh spacing (DOV E:floorznk, DL-ERRATA §2). -/
theorem normalized_jump_mesh_brackets (m : ℕ) (hm : 0 < m) {a : ℝ}
    (ha₀ : 1 / 4 ≤ a) (ha₁ : a ≤ 2) :
    let q := fun i : Fin (m + 1) => (1 / 4 : ℝ) + (7 / 4) * ((i.val : ℝ) / m)
    ∃ l r : Fin (m + 1), q l ≤ a ∧ a ≤ q r ∧ q r - q l ≤ (7 / 4 : ℝ) / m := by
  dsimp only
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
  -- Treat the right endpoint separately; otherwise take consecutive floors.
  by_cases ha : a = 2
  · subst a
    let e : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have he : (1 / 4 : ℝ) + (7 / 4) * ((m : ℝ) / m) = 2 := by
      field_simp
      ring
    refine ⟨e, e, ?_, ?_, ?_⟩
    · simpa [e] using he.le
    · simpa [e] using he.ge
    · simp only [one_div, sub_self]
      positivity
  · have ha_lt : a < 2 := lt_of_le_of_ne ha₁ ha
    have hsub : (0 : ℝ) ≤ a - 1 / 4 := by linarith
    let x : ℝ := ((a - 1 / 4) / (7 / 4)) * (m : ℝ)
    let k : ℕ := Nat.floor x
    have hnonneg : 0 ≤ x := by
      dsimp [x]
      positivity
    -- The floor gives consecutive mesh indices bracketing the normalized point.
    have hk_le : (k : ℝ) ≤ x := by
      simpa [k] using Nat.floor_le hnonneg
    have hx_lt : x < (k : ℝ) + 1 := by
      simpa [k] using Nat.lt_floor_add_one x
    have hfrac : (a - 1 / 4) / (7 / 4 : ℝ) < 1 := by
      rw [div_lt_one (by norm_num : (0 : ℝ) < 7 / 4)]
      linarith
    have hxm : x < (m : ℝ) := by
      calc
        x = ((a - 1 / 4) / (7 / 4)) * (m : ℝ) := rfl
        _ < 1 * (m : ℝ) := mul_lt_mul_of_pos_right hfrac hmR
        _ = (m : ℝ) := one_mul _
    have hk_lt_m_real : (k : ℝ) < (m : ℝ) := lt_of_le_of_lt hk_le hxm
    have hk_m : k < m := by exact_mod_cast hk_lt_m_real
    let l : Fin (m + 1) := ⟨k, by omega⟩
    let r : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hk' : (k : ℝ) / m ≤ (a - 1 / 4) / (7 / 4 : ℝ) := by
      apply (div_le_iff₀ hmR).2
      simpa [x] using hk_le
    have hx' : (a - 1 / 4) / (7 / 4 : ℝ) < ((k : ℝ) + 1) / m := by
      apply (lt_div_iff₀ hmR).2
      simpa [x] using hx_lt
    refine ⟨l, r, ?_, ?_, ?_⟩
    · change (1 / 4 : ℝ) + (7 / 4) * ((k : ℝ) / m) ≤ a
      nlinarith
    · change a ≤ (1 / 4 : ℝ) + (7 / 4) * (((k + 1 : ℕ) : ℝ) / m)
      push_cast
      nlinarith
    · change
        ((1 / 4 : ℝ) + (7 / 4) * (((k + 1 : ℕ) : ℝ) / m)) -
          ((1 / 4 : ℝ) + (7 / 4) * ((k : ℝ) / m)) ≤ (7 / 4 : ℝ) / m
      push_cast
      field_simp
      ring_nf; norm_num

/-- DOV L:zk-unif-bound, E:floorznk–E:with-part, with the endpoint-inclusive
mesh and corrected exterior assignments of DL-ERRATA §2. The number of mesh
points depends only on η, uniformly in the scale parameters. -/
theorem melon_jump_finite_mesh_reduction (η : ℝ) (hη : 0 < η) :
    ∃ m : ℕ, 0 < m ∧ (7 / 4 : ℝ) / m ≤ η ^ 2 / 36 ∧
      let q := fun i : Fin (m + 1) => (1 / 4 : ℝ) + (7 / 4) * ((i.val : ℝ) / m)
      q 0 = 1 / 4 ∧ q (Fin.last m) = 2 ∧
      (∀ i, q i ∈ Set.Icc (1 / 4 : ℝ) 2) ∧
      (∀ a ∈ Set.Icc (1 / 4 : ℝ) 2, ∃ l r, q l ≤ a ∧ a ≤ q r ∧
        q r - q l ≤ η ^ 2 / 36) ∧
      ∀ (k x p y : ℝ), 0 < k → 0 < x →
        ∀ (F G : ℝ → ℝ) (M : ℝ), MonotoneOn F (Set.Icc p y) →
        AntitoneOn G (Set.Icc p y) → (∀ z ∈ Set.Icc p y, G z ≤ M) →
        ∀ z ∈ Set.Icc p y, ∀ a : ℝ, z = -a * Real.sqrt (k / x) →
          (a ≥ 2 ∧ F z + G z ≤ F (min y (-2 * Real.sqrt (k / x))) + M) ∨
          (a ≤ 1 / 4 ∧ F z + G z ≤ F y + G (max p (-(1 / 4) * Real.sqrt (k / x)))) ∨
          (∃ l r, q l ≤ a ∧ a ≤ q r ∧ q r - q l ≤ η ^ 2 / 36 ∧
            F z + G z ≤ F (min y (-(q l) * Real.sqrt (k / x))) +
              G (max p (-(q r) * Real.sqrt (k / x)))) := by
  -- Choose an integer mesh size from the normalized tolerance alone.
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  obtain ⟨m, hm⟩ := exists_nat_gt (63 / η ^ 2 + 1)
  have hmR : (0 : ℝ) < m := by
    have : 0 ≤ 63 / η ^ 2 := div_nonneg (by norm_num) hη2.le
    linarith
  have hmN : 0 < m := by exact_mod_cast hmR
  have hgap : (7 / 4 : ℝ) / m ≤ η ^ 2 / 36 := by
    apply (div_le_iff₀ hmR).2
    have hmul : 63 < (m : ℝ) * η ^ 2 := by
      have := (div_lt_iff₀ hη2).1 (show 63 / η ^ 2 < (m : ℝ) by linarith)
      nlinarith
    nlinarith
  refine ⟨m, hmN, hgap, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [Fin.val_last, ne_of_gt hmR]; norm_num
  · intro i
    have hi : (i.val : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    constructor
    · have hd : 0 ≤ (i.val : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hmR.le
      nlinarith
    · have hd : (i.val : ℝ) / m ≤ 1 := (div_le_one hmR).2 hi
      nlinarith
  · intro a ha
    obtain ⟨l, r, hl, hr, hg⟩ := normalized_jump_mesh_brackets m hmN ha.1 ha.2
    exact ⟨l, r, hl, hr, hg.trans hgap⟩
  · intro k x p y hk hx F G M hF hG hM z hz a hza
    have hs : 0 ≤ Real.sqrt (k / x) := Real.sqrt_nonneg _
    -- Split into the two corrected exterior regions and the interior mesh.
    by_cases hlarge : 2 ≤ a
    · left
      refine ⟨hlarge, ?_⟩
      apply melon_jump_large_exterior_bound F G p y z _ M hz.1 hz.2 ?_ hF (hM z hz)
      rw [hza]
      nlinarith
    · by_cases hsmall : a ≤ 1 / 4
      · right; left
        refine ⟨hsmall, ?_⟩
        apply melon_jump_small_exterior_bound F G p y z _ hz.1 hz.2 ?_ hF hG
        rw [hza]
        nlinarith
      · right; right
        obtain ⟨l, r, hl, hr, hg⟩ := normalized_jump_mesh_brackets m hmN
          (le_of_not_ge hsmall) (le_of_not_ge hlarge)
        refine ⟨l, r, hl, hr, hg.trans hgap, ?_⟩
        apply melon_jump_clipped_mesh_bound F G p y z _ _ hz.1 hz.2 ?_ ?_ hF hG
        · rw [hza]; nlinarith
        · rw [hza]; nlinarith

end PathLaws.DL

end
