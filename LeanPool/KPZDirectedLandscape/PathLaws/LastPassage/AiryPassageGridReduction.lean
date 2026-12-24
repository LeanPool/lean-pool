/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPiecewiseSlopeBound
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGraph
import Mathlib.Tactic
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeConcatenatedLaw

/-! # Airy passage grid reduction -/

@[expose] public section

namespace PathLaws.DL

/-- DOV T:airy-lp, Step 3: a chord varies by at most its endpoint difference
inside a cell. -/
theorem airy_chord_increment_bound (a b u v p q : ℝ) (hab : a < b)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    |((q - p) / (b - a)) * (v - u)| ≤ |q - p| := by
  have hw : 0 < b - a := sub_pos.mpr hab
  have huv : |v - u| ≤ b - a := by
    apply abs_le.mpr
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  rw [abs_mul, abs_div, abs_of_pos hw]
  calc
    |q - p| / (b - a) * |v - u| ≤ |q - p| / (b - a) * (b - a) :=
      mul_le_mul_of_nonneg_left huv (div_nonneg (abs_nonneg _) hw.le)
    _ = |q - p| := div_mul_cancel₀ _ (ne_of_gt hw)

/-- Deterministic residual cell estimate used before the Gaussian and Airy tail
estimates in DOV T:airy-lp, Step 3: the increment is bounded by the two cell
oscillations and the two node-increment bounds. -/
theorem airy_residual_cell_increment_bound {k ℓ : ℕ}
    (B H R X : RowProfiles k) (s : Fin (ℓ + 1) → ℝ) (hs : StrictMono s)
    (A₀ H₀ A₁ H₁ : ℝ)
    (hX : ∀ j t, X j t = B j t - H j t - R j t)
    (hnode : ∀ j i, R j (s i) = B j (s i) - H j (s i))
    (hlinear : ∀ (j : Fin (k + 1)) (i : Fin ℓ) u v,
      u ∈ Set.Icc (s i.castSucc) (s i.succ) →
      v ∈ Set.Icc (s i.castSucc) (s i.succ) →
      R j v - R j u = ((R j (s i.succ) - R j (s i.castSucc)) /
        (s i.succ - s i.castSucc)) * (v - u))
    (hB₀ : ∀ (j : Fin (k + 1)) (i : Fin ℓ),
      |B j (s i.succ) - B j (s i.castSucc)| ≤ A₀)
    (hH₀ : ∀ (j : Fin (k + 1)) (i : Fin ℓ),
      |H j (s i.succ) - H j (s i.castSucc)| ≤ H₀)
    (hB₁ : ∀ (i : Fin ℓ) (j : Fin (k + 1)) (u : ℝ), u ∈ Set.Icc (s i.castSucc) (s i.succ) →
      ∀ v ∈ Set.Icc (s i.castSucc) (s i.succ), |B j v - B j u| ≤ A₁)
    (hH₁ : ∀ (i : Fin ℓ) (j : Fin (k + 1)) (u : ℝ), u ∈ Set.Icc (s i.castSucc) (s i.succ) →
      ∀ v ∈ Set.Icc (s i.castSucc) (s i.succ), |H j v - H j u| ≤ H₁)
    (i : Fin ℓ) (j : Fin (k + 1)) u (hu : u ∈ Set.Icc (s i.castSucc) (s i.succ))
    v (hv : v ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    |X j v - X j u| ≤ A₁ + H₁ + A₀ + H₀ := by
  -- The interpolation chord is controlled by its two node increments.
  have hn : |R j (s i.succ) - R j (s i.castSucc)| ≤ A₀ + H₀ := by
    rw [hnode j i.succ, hnode j i.castSucc]
    have he : (B j (s i.succ) - H j (s i.succ)) -
        (B j (s i.castSucc) - H j (s i.castSucc)) =
        (B j (s i.succ) - B j (s i.castSucc)) -
        (H j (s i.succ) - H j (s i.castSucc)) := by ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (hB₀ j i) (hH₀ j i))
  have hc : |R j v - R j u| ≤ A₀ + H₀ := by
    rw [hlinear j i u v hu hv]
    exact (airy_chord_increment_bound _ _ _ _ _ _ (hs Fin.castSucc_lt_succ) hu hv).trans hn
  -- Expand the residual and apply the triangle inequality twice.
  rw [hX j v, hX j u]
  have he : (B j v - H j v - R j v) - (B j u - H j u - R j u) =
      (B j v - B j u) - (H j v - H j u) - (R j v - R j u) := by ring
  rw [he]
  have ht := (abs_sub ((B j v - B j u) - (H j v - H j u)) (R j v - R j u)).trans
    (add_le_add (abs_sub _ _) (le_refl _))
  linarith [hB₁ i j u hu v hv, hH₁ i j u hu v hv]

/-- DOV T:airy-lp, Step 3: the floor rank block, reversed into path order. -/
def airyFloorBlock {k ℓ : ℕ} (hℓ : 0 < ℓ) (j : Fin (k + 1)) : Fin ℓ :=
  ⟨ℓ - 1 - (((k + 1 - j.val) * ℓ - 1) / (k + 1)), by
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hℓ (by omega))⟩

/-- DOV T:airy-lp, Step 3: reversed floor blocks increase along the path. -/
theorem airy_floor_block_monotone {k ℓ : ℕ} (hℓ : 0 < ℓ) :
    Monotone (airyFloorBlock (k := k) hℓ) := by
  intro i j hij
  -- Reversing the path index reverses the physical rank and its quotient.
  have hr : k + 1 - j.val ≤ k + 1 - i.val := by
    have := Fin.le_iff_val_le_val.mp hij
    omega
  have hm : (k + 1 - j.val) * ℓ - 1 ≤ (k + 1 - i.val) * ℓ - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right ℓ hr) 1
  have hd : ((k + 1 - j.val) * ℓ - 1) / (k + 1) ≤
      ((k + 1 - i.val) * ℓ - 1) / (k + 1) := Nat.div_le_div_right hm
  change ℓ - 1 - (((k + 1 - i.val) * ℓ - 1) / (k + 1)) ≤
    ℓ - 1 - (((k + 1 - j.val) * ℓ - 1) / (k + 1))
  omega

/-- DOV T:airy-lp, Step 3: a reversed block is exactly the corresponding
floor interval, with its lower endpoint excluded and upper endpoint included. -/
theorem airy_floor_block_mem_iff {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (j : Fin (k + 1)) (i : Fin ℓ) :
    airyFloorBlock (k := k) hℓ j = i ↔
      ((ℓ - 1 - i.val) * (k + 1)) / ℓ < k + 1 - j.val ∧
      k + 1 - j.val ≤ ((ℓ - i.val) * (k + 1)) / ℓ := by
  have hr : 0 < k + 1 - j.val := by have := j.isLt; omega
  have hp : 0 < (k + 1 - j.val) * ℓ := Nat.mul_pos hr hℓ
  have hq : ((k + 1 - j.val) * ℓ - 1) / (k + 1) < ℓ := by
    -- Every selected rank is at most k + 1, so its quotient fits in the mesh.
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    have hj : k + 1 - j.val ≤ k + 1 := by omega
    have hm := Nat.mul_le_mul_right ℓ hj
    have hs : (k + 1 - j.val) * ℓ - 1 < (k + 1 - j.val) * ℓ := by omega
    exact hs.trans_le (by simpa only [Nat.mul_comm] using hm)
  have hleft : ((ℓ - 1 - i.val) * (k + 1)) / ℓ < k + 1 - j.val ↔
      (ℓ - 1 - i.val) * (k + 1) < (k + 1 - j.val) * ℓ :=
    Nat.div_lt_iff_lt_mul hℓ
  have hright : k + 1 - j.val ≤ ((ℓ - i.val) * (k + 1)) / ℓ ↔
      (k + 1 - j.val) * ℓ ≤ (ℓ - i.val) * (k + 1) :=
    Nat.le_div_iff_mul_le hℓ
  rw [hleft, hright]
  -- Division inequalities convert the two inclusive integer boundaries into
  -- the lower and upper bounds for the quotient defining the block.
  have hlo : ((ℓ - 1 - i.val) * (k + 1) ≤ (k + 1 - j.val) * ℓ - 1) ↔
      ℓ - 1 - i.val ≤ ((k + 1 - j.val) * ℓ - 1) / (k + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
  have hhi : ((k + 1 - j.val) * ℓ - 1 < (ℓ - i.val) * (k + 1)) ↔
      ((k + 1 - j.val) * ℓ - 1) / (k + 1) < ℓ - i.val := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hi := i.isLt
  simp only [Fin.ext_iff, airyFloorBlock]
  omega

/-- Singleton vanishing is the premise from Step 1 of DOV Theorem T:airy-lp.
Lean derives the active-row budget used in Step 3 by injecting the active rows
of a floor box into incident vertices of the full graph, including edges beyond
the selected ranks. -/
theorem airy_active_box_card_le_incident {k ℓ : ℕ} (hℓ : 0 < ℓ)
    (X : RowProfiles k) (s : Fin (ℓ + 1) → ℝ) (δ : ℝ)
    (z : Fin (2 * (k + 1)) → Fin (ℓ + 1) → ℝ)
    (hsingle : ∀ (j : Fin (k + 1)) (r : Fin ℓ),
      PathLaws.LastPassage.AiryBridgeGraph.incident δ z
        (⟨k - j.val, by have := j.isLt; omega⟩, r) = false →
      ∀ t ∈ Set.Icc (s r.castSucc) (s r.succ), X j t = 0)
    (p : Fin ℓ × Fin ℓ) :
    (activeBoxRows X s (airyFloorBlock (k := k) hℓ) p).card ≤
      (Finset.univ.filter (fun v : Fin (2 * (k + 1)) =>
        ((ℓ - 1 - p.1.val) * (k + 1)) / ℓ < v.val + 1 ∧
        v.val + 1 ≤ ((ℓ - p.1.val) * (k + 1)) / ℓ ∧
        PathLaws.LastPassage.AiryBridgeGraph.incident δ z (v, p.2) = true)).card := by
  classical
  let rank (j : Fin (k + 1)) : Fin (2 * (k + 1)) := ⟨k - j.val, by
    have := j.isLt
    omega⟩
  apply Finset.card_le_card_of_injOn rank
  · intro j hj
    have hj' : airyFloorBlock (k := k) hℓ j = p.1 ∧
        ∃ t ∈ Set.Icc (s p.2.castSucc) (s p.2.succ), X j t ≠ 0 := by
      simpa only [Finset.mem_coe, activeBoxRows, Finset.mem_filter, Finset.mem_univ, true_and] using
        hj
    have hb := (airy_floor_block_mem_iff hℓ j p.1).1 hj'.1
    have hi : PathLaws.LastPassage.AiryBridgeGraph.incident δ z (rank j, p.2) = true := by
      cases he : PathLaws.LastPassage.AiryBridgeGraph.incident δ z (rank j, p.2) with
      | false =>
          obtain ⟨t, ht, hn⟩ := hj'.2
          exact False.elim (hn (hsingle j p.2 he t ht))
      | true => rfl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hjlt := j.isLt
    have hr : (rank j).val + 1 = k + 1 - j.val := by dsimp [rank]; omega
    rw [hr]
    exact ⟨hb.1, hb.2, hi⟩
  · intro i _ j _ hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    dsimp [rank] at h
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- DOV T:airy-lp, Step 2: the node interpolation of the difference has
signed passage bounded by the number of cells times the node increment bound. -/
theorem passage_mesh_linear_bound {k ℓ : ℕ} (x : ℝ) (hx : 0 < x) (hℓ : 0 < ℓ)
    (B H R : RowProfiles k) (A₀ H₀ : ℝ)
    (hnode : ∀ (j : Fin (k + 1)) (i : Fin (ℓ + 1)), R j (x * (i.val : ℝ) / ℓ) =
      B j (x * (i.val : ℝ) / ℓ) - H j (x * (i.val : ℝ) / ℓ))
    (hlinear : ∀ (j : Fin (k + 1)) (i : Fin ℓ) u v,
      u ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ) →
      v ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ) →
      R j v - R j u = ((R j (x * (i.succ.val : ℝ) / ℓ) -
        R j (x * (i.castSucc.val : ℝ) / ℓ)) /
        (x * (i.succ.val : ℝ) / ℓ - x * (i.castSucc.val : ℝ) / ℓ)) * (v - u))
    (hB : ∀ (j : Fin (k + 1)) (i : Fin ℓ),
      |B j (x * (i.succ.val : ℝ) / ℓ) - B j (x * (i.castSucc.val : ℝ) / ℓ)| ≤ A₀)
    (hH : ∀ (j : Fin (k + 1)) (i : Fin ℓ),
      |H j (x * (i.succ.val : ℝ) / ℓ) - H j (x * (i.castSucc.val : ℝ) / ℓ)| ≤ H₀) :
    |lastPassage R ⟨(0, x), hx.le⟩| ≤ (ℓ : ℝ) * (A₀ + H₀) ∧
    |lastPassage (negatedRows R) ⟨(0, x), hx.le⟩| ≤ (ℓ : ℝ) * (A₀ + H₀) := by
  let s : Fin (ℓ + 1) → ℝ := fun i => x * (i.val : ℝ) / ℓ
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hs : StrictMono s := by
    intro i j hij
    dsimp [s]
    apply (div_lt_div_iff_of_pos_right hl).2
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hx
  have hs₀ : s 0 = 0 := by simp [s]
  have hs₁ : s (Fin.last ℓ) = x := by
    simp only [s, Fin.val_last]
    field_simp
  have hw (i : Fin ℓ) : s i.succ - s i.castSucc = x / ℓ := by
    have hmesh :=
      PathLaws.LastPassage.AiryBridgeConcatenatedLaw.meshTime_succ_sub_castSucc
        x ℓ i
    simpa only [s, PathLaws.LastPassage.AiryBridgeGraph.meshTime,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, Nat.cast_add,
      Nat.cast_one, mul_comm] using hmesh
  have hsl (j : Fin (k + 1)) (i : Fin ℓ) :
      |(R j (s i.succ) - R j (s i.castSucc)) / (s i.succ - s i.castSucc)| ≤
        ((ℓ : ℝ) / x) * (A₀ + H₀) := by
    have hi : |R j (s i.succ) - R j (s i.castSucc)| ≤ A₀ + H₀ := by
      rw [hnode j i.succ, hnode j i.castSucc]
      have heq : (B j (s i.succ) - H j (s i.succ)) -
          (B j (s i.castSucc) - H j (s i.castSucc)) =
          (B j (s i.succ) - B j (s i.castSucc)) -
          (H j (s i.succ) - H j (s i.castSucc)) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add (hB j i) (hH j i))
    rw [hw, abs_div, abs_of_pos (div_pos hx hl)]
    calc
      _ ≤ (A₀ + H₀) / (x / ℓ) := div_le_div_of_nonneg_right hi (le_of_lt (div_pos hx hl))
      _ = ((ℓ : ℝ) / x) * (A₀ + H₀) := by field_simp
  have h := passage_abs_le_of_piecewise_slope R ⟨(0, x), hx.le⟩ s
    ((ℓ : ℝ) / x * (A₀ + H₀)) hs hs₀ hs₁ hlinear hsl
  have hc : ((ℓ : ℝ) / x * (A₀ + H₀)) * (x - 0) =
      (ℓ : ℝ) * (A₀ + H₀) := by field_simp; ring
  rw [backwardFirstPassage_eq_neg_lastPassage, abs_neg] at h
  simpa only [hc] using h

/-- Deterministic Steps 2–3 of DOV Theorem T:airy-lp, before the Gaussian and
Airy tail estimates: the mesh slope bound controls interpolation for both
signs, while the residual estimate and active-row counting are Lean derivations
from the stated premises. The clipped-box comparison in `passage_abs_le_sparse_boxes`
implements E:Xk by bounding the full passage by `2 * ℓ - 1` times the same-box
maximum. The separate `sameBoxSup_le` estimate bounds that maximum by the
active-row count times the residual increment bound. Apply both estimates to
each sign. -/
theorem passage_mesh_error_bounds {k ℓ : ℕ} (x : ℝ) (hx : 0 < x) (hℓ : 0 < ℓ)
    (B H R X : RowProfiles k) (A₀ H₀ A₁ H₁ : ℝ)
    (δ : ℝ) (z : Fin (2 * (k + 1)) → Fin (ℓ + 1) → ℝ) (N : ℕ)
    (hX : ∀ j t, X j t = B j t - H j t - R j t)
    (hnode : ∀ (j : Fin (k + 1)) (i : Fin (ℓ + 1)), R j (x * (i.val : ℝ) / ℓ) =
      B j (x * (i.val : ℝ) / ℓ) - H j (x * (i.val : ℝ) / ℓ))
    (hlinear : ∀ (j : Fin (k + 1)) (i : Fin ℓ) u v,
      u ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ) →
      v ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ) →
      R j v - R j u = ((R j (x * (i.succ.val : ℝ) / ℓ) -
        R j (x * (i.castSucc.val : ℝ) / ℓ)) /
        (x * (i.succ.val : ℝ) / ℓ - x * (i.castSucc.val : ℝ) / ℓ)) * (v - u))
    (hB₀ : ∀ (j : Fin (k + 1)) (i : Fin ℓ),
      |B j (x * (i.succ.val : ℝ) / ℓ) - B j (x * (i.castSucc.val : ℝ) / ℓ)| ≤ A₀)
    (hH₀ : ∀ (j : Fin (k + 1)) (i : Fin ℓ),
      |H j (x * (i.succ.val : ℝ) / ℓ) - H j (x * (i.castSucc.val : ℝ) / ℓ)| ≤ H₀)
    (hB₁ : ∀ (i : Fin ℓ) (j : Fin (k + 1)) u,
      u ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ) →
      ∀ v ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ),
        |B j v - B j u| ≤ A₁)
    (hH₁ : ∀ (i : Fin ℓ) (j : Fin (k + 1)) u,
      u ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ) →
      ∀ v ∈ Set.Icc (x * (i.castSucc.val : ℝ) / ℓ) (x * (i.succ.val : ℝ) / ℓ),
        |H j v - H j u| ≤ H₁)
    (hsingle : ∀ (j : Fin (k + 1)) (r : Fin ℓ),
      PathLaws.LastPassage.AiryBridgeGraph.incident δ z
        (⟨k - j.val, by have := j.isLt; omega⟩, r) = false →
      ∀ t ∈ Set.Icc (x * (r.castSucc.val : ℝ) / ℓ) (x * (r.succ.val : ℝ) / ℓ), X j t = 0)
    (hN : ∀ p : Fin ℓ × Fin ℓ,
      (Finset.univ.filter (fun v : Fin (2 * (k + 1)) =>
        ((ℓ - 1 - p.1.val) * (k + 1)) / ℓ < v.val + 1 ∧
        v.val + 1 ≤ ((ℓ - p.1.val) * (k + 1)) / ℓ ∧
        PathLaws.LastPassage.AiryBridgeGraph.incident δ z (v, p.2) = true)).card ≤ N) :
    (|lastPassage R ⟨(0, x), hx.le⟩| ≤ (ℓ : ℝ) * (A₀ + H₀) ∧
      |lastPassage (negatedRows R) ⟨(0, x), hx.le⟩| ≤ (ℓ : ℝ) * (A₀ + H₀)) ∧
    (|lastPassage X ⟨(0, x), hx.le⟩| ≤ ((ℓ + ℓ - 1 : ℕ) : ℝ) * (N : ℝ) * (A₁ + H₁ + A₀ + H₀) ∧
      |lastPassage (negatedRows X) ⟨(0, x), hx.le⟩| ≤
        ((ℓ + ℓ - 1 : ℕ) : ℝ) * (N : ℝ) * (A₁ + H₁ + A₀ + H₀)) := by
  -- Step 2. The cell slope factor ℓ / x cancels the passage duration x.
  have hR := passage_mesh_linear_bound x hx hℓ B H R A₀ H₀ hnode hlinear hB₀ hH₀
  refine ⟨hR, ?_⟩
  let s : Fin (ℓ + 1) → ℝ := fun i => x * (i.val : ℝ) / ℓ
  let xy : TimeInterval := ⟨(0, x), hx.le⟩
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hs : StrictMono s := by
    intro i j hij
    exact (div_lt_div_iff_of_pos_right hl).2 (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hx)
  have hs₀ : s 0 = xy.val.1 := by simp [s, xy]
  have hs₁ : s (Fin.last ℓ) = xy.val.2 := by
    simp only [s, xy, Fin.val_last]
    field_simp
  -- Step 3. Bound the increment of each active row by the same cell budget.
  have hinc := airy_residual_cell_increment_bound B H R X s hs A₀ H₀ A₁ H₁
    hX hnode hlinear hB₀ hH₀ hB₁ hH₁
  let i : Fin ℓ := ⟨0, hℓ⟩
  have hi : s i.castSucc ∈ Set.Icc (s i.castSucc) (s i.succ) :=
    ⟨le_rfl, (hs Fin.castSucc_lt_succ).le⟩
  have hD := (abs_nonneg _).trans (hinc i 0 _ hi _ hi)
  -- An active row is incident in the full graph, so the floor box contains
  -- at most N active rows even when the top selected rank has a next-rank edge.
  have hcard (p : Fin ℓ × Fin ℓ) : (activeBoxRows X s (airyFloorBlock hℓ) p).card ≤ N :=
    (airy_active_box_card_le_incident hℓ X s δ z hsingle p).trans (hN p)
  -- The clipped-box count gives the passage bound from the same-box bound.
  have hSparse := passage_abs_le_sparse_boxes X xy s hs.monotone hs₀ hs₁
    (airyFloorBlock hℓ) (airy_floor_block_monotone hℓ) N (A₁ + H₁ + A₀ + H₀) hD hinc hcard
  rw [backwardFirstPassage_eq_neg_lastPassage, abs_neg] at hSparse
  simpa only [mul_assoc] using hSparse

end PathLaws.DL
end
