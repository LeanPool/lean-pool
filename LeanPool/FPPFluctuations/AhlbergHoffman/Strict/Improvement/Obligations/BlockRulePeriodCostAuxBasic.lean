/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.OccurrenceCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadPeriodCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk

/-!
# The period cost of a concatenated walk is at most the cost of the blocks it meets (helpers for
`blockRule_periodCost`)

Source: Part V, Section 9.5 ("These portions lie in a bounded number of integrable complete
periods").

The deterministic part of the proof. For a parametrized walk whose nominal clock at the occurrence
label `idx m + k` is `T m / D`
and whose edge occurrences from `idx m + k` to `idx (m + 1) + k` are the edges of a walk `W m` (no
connector), the period cost of
the level `i` is at most the sum of the raw costs of the walks `W m` of the blocks `m` with `T m / D
< i + 1` and
`i < T (m + 1) / D`, a deterministic range of blocks since `T m ∈ {m b, m b + a₁}`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRulePeriodCostAux

/-! ### The overlap coefficients -/

theorem overlap_zero_of_le_left {l r : ℝ} {k : ℤ} (h : (k : ℝ) + 1 ≤ l) :
    Roads.occurrenceOverlap l r k = 0 := by
  unfold Roads.occurrenceOverlap
  refine max_eq_left (sub_nonpos.2 ?_)
  exact (min_le_right _ _).trans (h.trans (le_max_left _ _))

theorem overlap_zero_of_right_le {l r : ℝ} {k : ℤ} (h : r ≤ (k : ℝ)) :
    Roads.occurrenceOverlap l r k = 0 := by
  unfold Roads.occurrenceOverlap
  refine max_eq_left (sub_nonpos.2 ?_)
  exact (min_le_left _ _).trans (h.trans (le_max_right _ _))

theorem overlap_le_one (l r : ℝ) (k : ℤ) : Roads.occurrenceOverlap l r k ≤ 1 := by
  unfold Roads.occurrenceOverlap
  refine max_le zero_le_one ?_
  have h1 := min_le_right r ((k : ℝ) + 1)
  have h2 := le_max_right l (k : ℝ)
  linarith

theorem overlap_nonneg (l r : ℝ) (k : ℤ) : 0 ≤ Roads.occurrenceOverlap l r k :=
  le_max_left _ _

/-- The period cost is nonnegative. -/
theorem roadPeriodCost_nonneg (ω : Config) (p : ParametrizedWalk) (i : ℤ) : 0 ≤ roadPeriodCost ω p
  i := by
  unfold roadPeriodCost
  exact Finset.sum_nonneg fun k _ => mul_nonneg (le_max_left _ _) (NNReal.coe_nonneg _)

/-! ### The edges of a period lie between two occurrence labels -/

/-- If the clock is below `i` at the label `u₀` and above `i + 1` at the label `u₁`, the period cost
of the level `i` is at most
the raw cost of the edge occurrences from `u₀` to `u₁`. -/
theorem roadPeriodCost_le_sum_Ico (ω : Config) (p : ParametrizedWalk) (i u₀ u₁ : ℤ)
    (h₀ : p.val.2 (u₀ : ℝ) < i) (h₁ : (i : ℝ) + 1 < p.val.2 (u₁ : ℝ)) :
    roadPeriodCost ω p i ≤
      ∑ j ∈ Finset.Ico u₀ u₁, (ω ⟨s(p.val.1 j, p.val.1 (j + 1)), p.property.1 j⟩ : ℝ) := by
  classical
  have hl : (u₀ : ℝ) < cutParameter p i := by
    by_contra hcon
    have := (Roads.cutParameter_le_iff p (i : ℝ) u₀).1 (not_lt.1 hcon)
    linarith
  have hr : cutParameter p ((i : ℝ) + 1) ≤ (u₁ : ℝ) :=
    (Roads.cutParameter_le_iff p _ _).2 h₁.le
  set l := cutParameter p i with hldef
  set r := cutParameter p ((i : ℝ) + 1) with hrdef
  set wt : ℤ → ℝ := fun j => (ω ⟨s(p.val.1 j, p.val.1 (j + 1)), p.property.1 j⟩ : ℝ) with hwt
  have hwt0 : ∀ j, 0 ≤ wt j := fun j => NNReal.coe_nonneg _
  have hterm : ∀ k : ℤ, k ∉ Finset.Ico u₀ u₁ → Roads.occurrenceOverlap l r k * wt k = 0 := by
    intro k hk
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · have : (k : ℝ) + 1 ≤ l := by
        have : k + 1 ≤ u₀ := by omega
        have h' : ((k + 1 : ℤ) : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast this
        push_cast at h'
        linarith
      rw [overlap_zero_of_le_left this, zero_mul]
    · have : r ≤ (k : ℝ) := by
        have h' : (u₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [overlap_zero_of_right_le this, zero_mul]
  have hfun : roadPeriodCost ω p i =
      ∑ k ∈ Finset.Icc ⌊l⌋ ⌈r⌉, Roads.occurrenceOverlap l r k * wt k := rfl
  rw [hfun]
  calc ∑ k ∈ Finset.Icc ⌊l⌋ ⌈r⌉, Roads.occurrenceOverlap l r k * wt k
      = ∑ k ∈ (Finset.Icc ⌊l⌋ ⌈r⌉).filter (· ∈ Finset.Ico u₀ u₁),
          Roads.occurrenceOverlap l r k * wt k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rfl
        · exact hterm k hk
    _ ≤ ∑ k ∈ (Finset.Icc ⌊l⌋ ⌈r⌉).filter (· ∈ Finset.Ico u₀ u₁), wt k :=
        Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (hwt0 k) (overlap_le_one l r k)
    _ ≤ ∑ k ∈ Finset.Ico u₀ u₁, wt k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ _ =>
        hwt0 k

/-! ### Splitting the edge occurrences into blocks -/

/-- The sum over the labels `e m₁ ≤ j < e m₂` is the sum over the blocks `m₁ ≤ m < m₂`. -/
theorem sum_Ico_blocks (F : ℤ → ℝ) (e : ℤ → ℤ) (he : ∀ m, e m ≤ e (m + 1)) (m₁ : ℤ) :
    ∀ m₂ : ℤ, m₁ ≤ m₂ →
      ∑ j ∈ Finset.Ico (e m₁) (e m₂), F j =
        ∑ m ∈ Finset.Ico m₁ m₂, ∑ j ∈ Finset.Ico (e m) (e (m + 1)), F j := by
  have hmono : Monotone e := monotone_int_of_le_succ he
  intro m₂ hm
  induction m₂, hm using Int.leInduction with
  | base => simp
  | succ m₂ hm ih =>
    have hI : Finset.Ico m₁ (m₂ + 1) = insert m₂ (Finset.Ico m₁ m₂) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp), ← ih, ← Finset.Ico_union_Ico_eq_Ico (hmono hm) (he m₂),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), add_comm]

/-- The sum over `a ≤ j < a + n` as a sum over `0 ≤ i < n`. -/
theorem sum_Ico_int_eq_range (F : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Ico a (a + (n : ℤ)), F j = ∑ i ∈ Finset.range n, F (a + (i : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + (n : ℤ)) (Finset.Ico a (a + (n :
    ℤ))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    rw [hI, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

/-- The raw cost of the edge occurrences of a block that reads the walk `w`. -/
theorem sum_Ico_eq_walkCost (ω : Config) (p : ParametrizedWalk) (w : AnyWalk) (a : ℤ)
    (hv : ∀ i : ℕ, i ≤ w.length → p.val.1 (a + (i : ℤ)) = w.2.2.getVert i) :
    ∑ j ∈ Finset.Ico a (a + (w.length : ℤ)), (ω ⟨s(p.val.1 j, p.val.1 (j + 1)),
        p.property.1 j⟩ : ℝ) =
      (walkCost ω w.2.2 : ℝ) := by
  rw [Roads.walkCost_eq_sum_getVert, Finset.sum_fin_eq_sum_range,
    sum_Ico_int_eq_range (fun j => (ω ⟨s(p.val.1 j, p.val.1 (j + 1)),
        p.property.1 j⟩ : ℝ)) a w.length]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < w.length := Finset.mem_range.1 hi
  have hi'' : i < w.2.2.length := hi'
  simp only [hi'', ↓reduceDIte]
  have h1 := hv i hi'.le
  have h2 := hv (i + 1) hi'
  have e1 : p.val.1 (a + (i : ℤ) + 1) = w.2.2.getVert (i + 1) := by
    have e : a + (i : ℤ) + 1 = a + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact h2
  congr 2
  exact Subtype.ext (by simp only [h1, e1])

/-! ### The range of blocks of a period -/

/-- The first block that can meet the period of level `i` (`D` the scale). -/
def blockLo (L D : ℕ) (i : ℤ) : ℤ := i * (D : ℤ) / blockLength L - 2

/-- One more than the last block that can meet the period of level `i`. -/
def blockHi (L D : ℕ) (i : ℤ) : ℤ := (i + 1) * (D : ℤ) / blockLength L + 2

theorem blockLength_pos {L : ℕ} (hL : 0 < L) : 0 < blockLength L := by
  unfold blockLength
  omega

theorem blockLo_le_blockHi (L D : ℕ) (hL : 0 < L) (i : ℤ) : blockLo L D i ≤ blockHi L D i := by
  unfold blockLo blockHi
  have hb := blockLength_pos hL
  have : i * (D : ℤ) / blockLength L ≤ (i + 1) * (D : ℤ) / blockLength L :=
    Int.ediv_le_ediv hb (by nlinarith [(Int.natCast_nonneg D)])
  omega

/-- Before the block `blockLo`, the cut index is below the level `i`. -/
theorem end_lt_of_le_blockLo {L D : ℕ} (hL : 0 < L) (i : ℤ) {t m : ℤ}
    (ht : t = m * blockLength L ∨ t = m * blockLength L + blockShift L) (hm : m ≤ blockLo L D i) :
    t < i * (D : ℤ) := by
  have hb := blockLength_pos hL
  have h1 := Int.ediv_mul_le (i * (D : ℤ)) hb.ne'
  unfold blockLo at hm
  have h2 : m * blockLength L ≤ (i * (D : ℤ) / blockLength L - 2) * blockLength L :=
    mul_le_mul_of_nonneg_right hm hb.le
  have h3 : blockShift L < 2 * blockLength L := by
    unfold blockShift blockLength
    omega
  rcases ht with ht | ht <;> nlinarith

/-- From the block `blockHi`, the cut index is above the level `i + 1`. -/
theorem lt_end_of_blockHi_le {L D : ℕ} (hL : 0 < L) (i : ℤ) {t m : ℤ}
    (ht : t = m * blockLength L ∨ t = m * blockLength L + blockShift L) (hm : blockHi L D i ≤ m) :
    (i + 1) * (D : ℤ) < t := by
  have hb := blockLength_pos hL
  have h1 := Int.lt_ediv_add_one_mul_self ((i + 1) * (D : ℤ)) hb
  unfold blockHi at hm
  have h2 : ((i + 1) * (D : ℤ) / blockLength L + 2) * blockLength L ≤ m * blockLength L :=
    mul_le_mul_of_nonneg_right hm hb.le
  have h3 : 0 ≤ blockShift L := by
    unfold blockShift
    omega
  rcases ht with ht | ht <;> nlinarith

/-- The period cost of the level `i` of a concatenation of walks without connectors is at most the
sum of the raw costs of the
walks of the blocks `blockLo ≤ m < blockHi` (deterministic). -/
theorem roadPeriodCost_le_blocks (ω : Config) (p : ParametrizedWalk) (i : ℤ) (L D : ℕ) (hL : 0 < L)
(hD : 0 < D)
    (k : ℤ) (idx : ℤ → ℤ) (W : ℤ → AnyWalk) (T : ℤ → ℤ)
    (hT : ∀ m, T m = m * blockLength L ∨ T m = m * blockLength L + blockShift L)
    (hclock : ∀ m, p.val.2 ((idx m + k : ℤ) : ℝ) = (T m : ℝ) / (D : ℝ))
    (hidx : ∀ m, idx (m + 1) = idx m + (W m).length)
    (hv : ∀ m, ∀ i : ℕ, i ≤ (W m).length → p.val.1 (idx m + k + (i : ℤ)) = (W m).2.2.getVert i) :
    roadPeriodCost ω p i ≤ ∑ m ∈ Finset.Ico (blockLo L D i) (blockHi L D i), (walkCost ω (W m).2.2 :
    ℝ) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hmono : ∀ m, idx m + k ≤ idx (m + 1) + k := fun m => by
    have := hidx m
    omega
  have hlo : p.val.2 ((idx (blockLo L D i) + k : ℤ) : ℝ) < i := by
    rw [hclock, div_lt_iff₀ hDr]
    have := end_lt_of_le_blockLo (D := D) hL i (hT (blockLo L D i)) le_rfl
    exact_mod_cast this
  have hhi : (i : ℝ) + 1 < p.val.2 ((idx (blockHi L D i) + k : ℤ) : ℝ) := by
    rw [hclock, lt_div_iff₀ hDr]
    have := lt_end_of_blockHi_le (D := D) hL i (hT (blockHi L D i)) le_rfl
    have h' : ((i + 1) * (D : ℤ) : ℤ) < T (blockHi L D i) := this
    have h'' : (((i + 1) * (D : ℤ) : ℤ) : ℝ) < (T (blockHi L D i) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    linarith
  refine (roadPeriodCost_le_sum_Ico ω p i _ _ hlo hhi).trans ?_
  rw [sum_Ico_blocks (fun j => (ω ⟨s(p.val.1 j, p.val.1 (j + 1)),
      p.property.1 j⟩ : ℝ)) (fun m => idx m + k)
  hmono _ _
    (blockLo_le_blockHi L D hL i)]
  refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
  have e : idx (m + 1) + k = idx m + k + ((W m).length : ℤ) := by
    rw [hidx m]
    ring
  simp only [e]
  exact sum_Ico_eq_walkCost ω p (W m) (idx m + k) (hv m)

end AhlbergHoffman.Strict.Improvement.BlockRulePeriodCostAux
