/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Growth

/-! # Connecting the varying lengths to the ordered-prime walk -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The two exterior partitions. The first is indexed by its endpoint
P. Both unions and partitions are independent of the earlier lengths. -/
structure Marks where
  /-- First set of marked primes. -/
  A : Finset ℕ
  /-- Second set of marked primes. -/
  B : Finset ℕ
  /-- Indices of the partition of the first prime set. -/
  s : Finset ℕ
  /-- Indices of the partition of the second prime set. -/
  t : Finset ℕ
  /-- Blocks of the first partition. -/
  P : ℕ → Finset ℕ
  /-- Blocks of the second partition. -/
  Q : ℕ → Finset ℕ

/-- Quantitative conditions on the fixed marks. -/
structure Sound (d : Marks) (X a b δ : ℝ) : Prop where
  partition₁ : Partition d.A d.s d.P
  partition₂ : Partition d.B d.t d.Q
  prime₁ : ∀ p ∈ d.A, Nat.Prime p
  prime₂ : ∀ p ∈ d.B, Nat.Prime p
  separate : Disjoint d.A d.B
  mass₁ : 2 ≤ mass d.A
  mass₂ : 2 ≤ mass d.B
  enough₁ : 1000 ≤ mass d.A * (b / 6) ^ 2
  enough₂ : 1000 ≤ mass d.B * (b / 6) ^ 2
  card₁ : (d.A.card : ℝ) ≤ 2 * X
  card₂ : (d.B.card : ℝ) ≤ 2 * X
  large₁ : ∀ p ∈ d.A, a * R X ≤ Real.log p
  large₂ : ∀ p ∈ d.B, a * R X ≤ Real.log p
  endpoint_pos : ∀ i ∈ d.s, 0 < i
  endpoint_large : ∀ i ∈ d.s, a * R X ≤ Real.log i
  band : ∀ i ∈ d.s, ∀ p ∈ d.P i, (i : ℝ) ≤ p ∧ (p : ℝ) ≤ (i : ℝ) * (2 : ℝ) ^ (δ ^ 10)

/-- Two remaining analytic estimates, on a single narrow band and a
single broad band. The sliding estimate uses the original waves. -/
structure LastEstimates (d : Marks) (W : Waves) (J H : ℕ) (Z δ C η : ℝ) : Prop where
  raise : ∀ i ∈ d.s, ∀ j : ℕ, j + 1 < J →
    Raised W (d.P i) (Z * (i : ℝ) ^ j) (Z * (i : ℝ) ^ (j + 1)) (H * i ^ j) (H * i ^ (j + 1))
      (δ ^ 10) (z δ)
  sliding : ∀ i ∈ d.s, ∀ l ∈ d.t, Sliding.Estimate W
    (fun n => (F (d.P i) (mark (d.Q l)) J n : ℂ)) (Z * (i : ℝ) ^ (J - 1))
      (3 * (H * i ^ (J - 1))) (C * (Real.log (i : ℝ)) ^ (-η))

/-- Base inequalities depending on a fixed lower band exponent a and
the fixed logarithmic saving η. -/
structure Big (X a η : ℝ) : Prop extends Base X (height X) where
  fence : Ladder.fence (height X) ≤ a * R X
  posA : 0 < a
  power : 2 * Real.sqrt (Real.log (R X)) ≤ η * Real.log (a * R X)

variable {X a b c C η δ Z : ℝ} {J H H₀ M : ℕ} {W : Waves} {d : Marks}

theorem big_eventually (ha : 0 < a) (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, Big X a η := by
  have h₁ := R_tendsto.eventually (fence_exp ha)
  have h₂ := Real.tendsto_log_atTop.comp R_tendsto
  filter_upwards [base_eventually, h₁, h₂.eventually_ge_atTop ((4 / η) ^ 2),
    h₂.eventually_ge_atTop (-2 * Real.log a)] with X h h₃ h₄ h₅
  refine ⟨h, (h₃ _ h.upper).le, ha, ?_⟩
  change (4 / η) ^ 2 ≤ Real.log (R X) at h₄
  change -2 * Real.log a ≤ Real.log (R X) at h₅
  have h₆ : 0 ≤ Real.log (R X) := (sq_nonneg _).trans h₄
  have h₇ : 4 / η ≤ Real.sqrt (Real.log (R X)) :=
    (Real.le_sqrt (by positivity) h₆).mpr h₄
  have h₈ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h₇)
    (Real.sqrt_nonneg (Real.log (R X)))
  rw [Real.log_mul ha.ne' h.pos.ne']
  linarith [mul_le_mul_of_nonneg_left h₅ he.le,
    congrArg (η * ·) (Real.sq_sqrt h₆)]

theorem Sound.exterior (s : Sound d X a b δ) (h : Big X a η) :
    Exterior d.A d.B (height X) :=
  ⟨s.prime₁, s.prime₂, s.separate, s.mass₁, s.mass₂,
    fun p hp => h.fence.trans (s.large₁ p hp),
    fun p hp => h.fence.trans (s.large₂ p hp)⟩

/-- The walk's auxiliary large parameter may be log R, since
the final length H is at most log X. -/
theorem final_log_z {X c : ℝ} {H : ℕ} (hc : c ≤ 1) (hh : H ≤ height X)
    (hbase : Base X (height X)) (h₁ : 1 ≤ triple H)
    (h₂ : 0 < Real.log (Real.log (H : ℝ))) (h₃ : 0 < Real.log (H : ℝ)) (hH : 0 < H) :
    z (threshold c H) ≤ Real.log (R X) := by
  rw [threshold_z c (by linarith)]
  have ht : (triple H) ^ c ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hc
  have hh' : (H : ℝ) ≤ height X := by exact_mod_cast hh
  exact ht.trans (Real.log_le_log h₂ ((Real.log_le_self h₃.le).trans
    (Real.log_le_log (by positivity) (hh'.trans hbase.log_size))))

theorem last (h : Big X a η) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (ht : Tail c b C J M) (hl : M ≤ H) (hu : H ≤ height X)
    (hZ : 32 * (H : ℝ) ≤ Z)
    (s : Sound d X a b (threshold c H))
    (est : LastEstimates d W J H Z (threshold c H) C η) :
    best W (fixed d.A d.B) Z H 2 < threshold c H := by
  obtain ⟨h₁, h₂, h₃⟩ := ht.logs H hl
  have hH := (ht.usable H hl).pos
  have hz := final_log_z ht.exponent hu h.toBase h₁ h₂ h₃ hH
  have hpos := (ht.usable H hl).ready.small.pos
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  refine lt_of_le_of_lt (best_le ?_) (show threshold c H / 2 < threshold c H by linarith)
  intro w hw hk
  refine (s.partition₁.initial_aligned s.partition₂ (B := id) hH hy s.prime₁ s.prime₂
    s.separate s.mass₂ s.endpoint_pos s.band
    (fun i hi => raising_of_raised (est.raise i hi)) ?_ hJ
    (ht.constants H hl) rfl hz (ht.cost H hl) hw hk).le
  intro i hi l hl
  have hb : 0 < (i : ℝ) := by exact_mod_cast s.endpoint_pos i hi
  have hl₀ := mul_pos h.posA h.pos
  have hl₁ : 0 < Real.log i := hl₀.trans_le (s.endpoint_large i hi)
  have hp := h.power.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hl₀ (s.endpoint_large i hi)) he.le)
  let t := η * Real.log (Real.log i) / Real.log i
  have het : t * Real.log i = η * Real.log (Real.log i) := div_mul_cancel₀ _ hl₁.ne'
  have heq : (Real.log (i : ℝ)) ^ (-η) = (i : ℝ) ^ (-t) := by
    rw [Real.rpow_def_of_pos hl₁, Real.rpow_def_of_pos hb]
    congr 1
    linarith
  have hs := est.sliding i hi l hl
  rw [heq] at hs
  intro r k v hr hr' hk hk' hv hal
  exact terminal_of_power hH (s.endpoint_pos i hi) hZ hC hz (hp.trans_eq het.symm) hs
    hr hr' hk hk' hv hal

theorem first (h : Big X a η) (hb : 0 < b)
    (ht : Tail c b C J M) (d₀ : Early W c M)
    (hr : Route H₀ H) (hl : M ≤ H₀) (hu : H ≤ height X)
    (s : Sound d X a b (threshold c H))
    (hstart : b / 6 ≤ best W plain (2 * X) H₀ 1) :
    threshold c H ≤ best W (fixed d.A d.B) (Y X H₀ H) H 2 := by
  have hh := (ht.usable H₀ hl).pos
  have hx : 0 < X := lt_trans zero_lt_one h.gt
  have hs := insert_marks s.prime₁ s.prime₂ s.mass₁ s.mass₂ (by positivity)
    s.card₁ s.card₂ (by positivity : 0 < b / 6) s.enough₁ s.enough₂ hh hstart
  exact reach_last hr hu h.toBase ⟨ht.usable, d₀⟩ hl (s.exterior h)
    (by linarith [ht.small H₀ hl])

/-- The analytic assumptions needed at the final length are local to
that length. The number of changes below it does not enter them. -/
def Late (W : Waves) (X a b c C η : ℝ) (J : ℕ) : Prop :=
  ∀ H : ℕ, H ≤ height X → height X < 2 * H →
  ∀ Z : ℝ, 2 * X ≤ Z → Z ≤ 2 * X * height X →
  ∃ d : Marks, Sound d X a b (threshold c H) ∧
    LastEstimates d W J H Z (threshold c H) C η

/-- The finite implication at any original length h in [2^M,X]. -/
theorem sliding_bound {x h : ℕ} {A : ℕ → Word}
    (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2 ^ M ≤ h) (hh' : h ≤ x) (D : SlidingTests W x h A) :
    ∑ u ∈ Finset.Ico x (2 * x), ‖corr plain (A u) (Finset.Ico u (u + h))‖ < b * x * h := by
  by_contra! hstart
  obtain ⟨H₀, H, h₁, h₂, hr, hu, h₃⟩ := route_to_target ht.pos hh ht.powers _ hl
  have hH := (ht.usable H₀ h₁).pos
  have hpos : 0 < (x : ℝ) := zero_lt_one.trans hx.gt
  have hpos' : 0 < x := by exact_mod_cast hpos
  have hinit := initial_of_norm D hphase hpos' hh' hH h₂ hstart
  have hl₁ := Y_lower hpos hH hr.mono
  have hu₁ := Y_upper hpos hH hu
  obtain ⟨d, s, est⟩ := late H hu h₃ _ hl₁ hu₁
  have hy : 32 * (H : ℝ) ≤ Y x H₀ H := by
    have hy' := (hx.toBase.comparisons hH hr.mono hu).2.2.1
    linarith [Nat.cast_nonneg (α := ℝ) H]
  exact (last hx he hC hJ ht (h₁.trans hr.mono) hu hy s est).not_ge
    (first hx hb ht d₀ hr h₁ hu s hinit)

end Chowla.Ladder
