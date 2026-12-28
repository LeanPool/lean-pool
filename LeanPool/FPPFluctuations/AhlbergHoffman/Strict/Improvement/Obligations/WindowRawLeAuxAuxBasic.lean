/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntegerPrimitive

/-!
# Walk-level lemmas for `windowRaw_le_aux`

Additivity of the raw occurrence cost and of the forward excess over consecutive occurrence
intervals, the absolute
value of the signed excess as the forward excess between the ordered ends, and the two bounds of the
paper's raw
estimate (Part V, Section 4.3) for an abstract lower bound `-Kr` of the forward excess of every
subinterval of a window:

* a subinterval `[a, b]` of a period `[s, t]` satisfies `|Q(a, b)| ≤ |Q(s, t)| + 2 Kr`
  (`abs_forwardExcess_le_period`), because `Q(a, b) = Q(s, t) - Q(s, a) - Q(b, t)` and `Q(s, a),
  Q(b, t) ≥ -Kr`;
* an interval across the periods `i, …, j` satisfies `|Q(a, b)| ≤ ∑_{k ∈ [i, j]} (|q_k| + 2 Kr)`
  (`abs_forwardExcess_le_sum`), by splitting at the cuts.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement.WindowRawLeAuxAux

/-- The raw cost of an occurrence interval is the increment of the interpolated integer primitive of
the
occurrence weights. -/
theorem occCost_eq_sub (ω : Config) (p : ParametrizedWalk) {a b : ℝ} (hab : a ≤ b) :
    fractionalOccurrenceCost ω p a b =
      Roads.interpolateSequence
          (Roads.integerPrimitive fun k =>
            (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) b -
        Roads.interpolateSequence
          (Roads.integerPrimitive fun k =>
            (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) a := by
  have he (k : ℤ) :
      Roads.integerPrimitive
          (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) (k + 1) -
        Roads.integerPrimitive
          (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) k =
        (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) := by
    rw [Roads.integerPrimitive_add_one]
    ring
  unfold fractionalOccurrenceCost
  simpa only [he] using Roads.sum_occurrenceOverlap_sub
    (Roads.integerPrimitive fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ)) hab

/-- Additivity of the raw occurrence cost over consecutive intervals. -/
theorem occCost_add (ω : Config) (p : ParametrizedWalk) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    fractionalOccurrenceCost ω p a b + fractionalOccurrenceCost ω p b c =
      fractionalOccurrenceCost ω p a c := by
  rw [occCost_eq_sub ω p hab, occCost_eq_sub ω p hbc, occCost_eq_sub ω p (hab.trans hbc)]
  ring

/-- Additivity of the forward excess over consecutive occurrence intervals. -/
theorem excess_add (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    forwardExcess h n ω p a b + forwardExcess h n ω p b c = forwardExcess h n ω p a c := by
  have := occCost_add ω p hab hbc
  unfold forwardExcess
  simp only [map_sub]
  linarith only [this]

/-- The forward excess of an empty interval vanishes. -/
theorem excess_self (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a : ℝ) :
    forwardExcess h n ω p a a = 0 := by
  have := occCost_add ω p (le_refl a) (le_refl a)
  have h0 : fractionalOccurrenceCost ω p a a = 0 := by linarith only [this]
  simp [forwardExcess, h0]

/-- The absolute value of the signed excess is that of the forward excess between the ordered ends.
-/
theorem abs_signedExcess_eq (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (a b :
ℝ) :
    |signedExcess h n ω p a b| = |forwardExcess h n ω p (min a b) (max a b)| := by
  by_cases hab : a ≤ b
  · simp [signedExcess, hab]
  · have hba : b ≤ a := (not_le.1 hab).le
    simp [signedExcess, hab, min_eq_right hba, max_eq_left hba]

/-- A subinterval `[a, b]` of a period `[s, t]` costs at most `|Q(s, t)| + 2 Kr` in absolute value,
if every
forward subinterval of the points `s, a, b, t` has excess at least `-Kr`. -/
theorem abs_forwardExcess_le_period (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    {G : ℝ → Prop} {Kr : ℝ} (hKr : 0 ≤ Kr)
    (hK : ∀ a b, G a → G b → a ≤ b → -Kr ≤ forwardExcess h n ω p a b)
    {s a b t : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hs : G s) (ha : G a) (hb : G b) (ht : G
    t) :
    |forwardExcess h n ω p a b| ≤ |forwardExcess h n ω p s t| + 2 * Kr := by
  have e1 := excess_add h n ω p hsa hab
  have e2 := excess_add h n ω p (hsa.trans hab) hbt
  have k1 := hK s a hs ha hsa
  have k2 := hK b t hb ht hbt
  have k3 := hK a b ha hb hab
  have l1 := le_abs_self (forwardExcess h n ω p s t)
  have l2 := neg_abs_le (forwardExcess h n ω p s t)
  rw [abs_le]
  constructor <;> linarith

/-- An interval from the period `i` to the period `j ≥ i` of a sequence of cuts costs at most the
sum over the
periods `i, …, j` of `|q_k| + 2 Kr`, where `q_k` is the excess of the period `[cut k,
  cut (k + 1)]`. -/
theorem abs_forwardExcess_le_sum (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    {G : ℝ → Prop} {Kr : ℝ} (hKr : 0 ≤ Kr)
    (hK : ∀ a b, G a → G b → a ≤ b → -Kr ≤ forwardExcess h n ω p a b)
    (cut : ℤ → ℝ) (hmono : Monotone cut) {L H : ℤ}
    (hG : ∀ k, L ≤ k → k ≤ H → ∀ y, cut k ≤ y → y ≤ cut (k + 1) → G y)
    {i : ℤ} (hLi : L ≤ i) {a : ℝ} (hia : cut i ≤ a) (hai : a ≤ cut (i + 1)) :
    ∀ j : ℤ, i ≤ j → j ≤ H → ∀ b, cut j ≤ b → b ≤ cut (j + 1) → a ≤ b →
      |forwardExcess h n ω p a b| ≤
        ∑ k ∈ Finset.Icc i j, (|forwardExcess h n ω p (cut k) (cut (k + 1))| + 2 * Kr) := by
  intro j hij
  induction j, hij using Int.leInduction with
  | base =>
    intro hiH b hb1 hb2 hab
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact abs_forwardExcess_le_period h n ω p hKr hK hia hab hb2
      (hG i hLi hiH _ le_rfl (hmono (by omega))) (hG i hLi hiH a hia hai)
      (hG i hLi hiH b hb1 hb2) (hG i hLi hiH _ (hmono (by omega)) le_rfl)
  | succ j hij ih =>
    intro hjH b hb1 hb2 hab
    have hj : j ≤ H := by omega
    have hcj : cut (j + 1) ≤ cut (j + 1) := le_rfl
    have hacj : a ≤ cut (j + 1) := hai.trans (hmono (by omega))
    have hih := ih hj (cut (j + 1)) (hmono (by omega)) le_rfl hacj
    have hsplit := excess_add h n ω p hacj hb1
    have hper := abs_forwardExcess_le_period h n ω p hKr hK (s := cut (j + 1)) (t := cut (j + 1 +
    1))
      le_rfl hb1 hb2
      (hG (j + 1) (by omega) hjH _ le_rfl (hmono (by omega)))
      (hG (j + 1) (by omega) hjH _ le_rfl (hmono (by omega))) (hG (j + 1) (by omega) hjH b hb1 hb2)
      (hG (j + 1) (by omega) hjH _ (hmono (by omega)) le_rfl)
    have hIcc : Finset.Icc i (j + 1) = insert (j + 1) (Finset.Icc i j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have := abs_add_le (forwardExcess h n ω p a (cut (j + 1))) (forwardExcess h n ω p (cut (j + 1))
    b)
    rw [hsplit] at this
    linarith only [this, hih, hper]

end AhlbergHoffman.Strict.Improvement.WindowRawLeAuxAux
