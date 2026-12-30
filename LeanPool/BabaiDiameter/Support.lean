/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.TupleLaws
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Numerical estimates for Lemma 10, parts (2) and (3)

We use exp (−1000 L²) for both the norm threshold and the exceptional
fraction. This allows the same estimate in the two ranges. Only the
choice of the contraction rate and the walk length will differ.
-/

@[expose] public section

namespace BabaiDiameter

-- LargeNums.lean
section

open LayerNorm
namespace Ten
noncomputable section

/-- The threshold given by `Real.exp (-1000 * L ^ 2)`. -/
def threshold (L : ℝ) := Real.exp (-1000 * L ^ 2)

end
end Ten

end

-- Overlap.lean
section

/-!
# From a uniform error bound to a pointwise lower bound

After a sample from p, apply the inverse of an independent sample.
The probability of taking x to y is then the inner product of the two
image distributions. Their pointwise minimum has mass at least 3/4,
so Cauchy--Schwarz gives the required lower bound.
-/

namespace Ten
open Finset LowDegree Law

theorem overlap {X : Type*} [Fintype X] [Nonempty X] (a b : X → ℝ)
    (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hea : ∑ z, |a z - (Fintype.card X : ℝ)⁻¹| ≤ 1 / 8)
    (heb : ∑ z, |b z - (Fintype.card X : ℝ)⁻¹| ≤ 1 / 8) :
    1 / (2 * (Fintype.card X : ℝ)) ≤ ∑ z, a z * b z := by
  let c := (Fintype.card X : ℝ)⁻¹
  let d (z : X) := min (a z) (b z)
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmass : 3 / 4 ≤ ∑ z, d z := calc
    _ ≤ ∑ z, (c - |a z - c| - |b z - c|) := by
      unfold c
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hn.ne']
      linarith only [hea, heb]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => le_min ?_ ?_
      · linarith only [neg_le_abs (a z - c), abs_nonneg (b z - c)]
      · linarith only [neg_le_abs (b z - c), abs_nonneg (a z - c)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hprod : (∑ z, d z ^ 2) ≤ ∑ z, a z * b z := by
    refine sum_le_sum fun z _ => ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (ha z) (hb z)) (ha z)
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hmass 2, hcs,
    mul_le_mul_of_nonneg_left hprod hn.le]

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem image_nonneg (p : Prob V) (x y : Tuple V k) : 0 ≤ p.imageMass x y := by
  refine sum_nonneg fun g _ => ?_
  split
  · exact p.nonneg _
  · exact le_rfl

theorem image_indicator (p : Prob V) (x y : Tuple V k) :
    p.imageMass x y = p.E (fun g => if onTuple k g x = y then (1 : ℝ) else 0) := by
  simp only [Prob.imageMass, Prob.E, mul_ite, mul_one, mul_zero]

theorem reverse_image (p : Prob V) (x y : Tuple V k) :
    p.reverse.imageMass x y = p.imageMass y x := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple k g x = y then p.w g⁻¹ else 0) =
    (if onTuple k g⁻¹ y = x then p.w g⁻¹ else 0)
  have he : onTuple k g x = y ↔ onTuple k g⁻¹ y = x := by
    constructor
    · intro h
      rw [← h, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro h
      rw [← h, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he]

theorem collision (p : Prob V) (x y : Tuple V k) :
    (p.thenP p.reverse).imageMass x y = ∑ z, p.imageMass x z * p.imageMass y z := by
  have h (z : Tuple V k) :
      p.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = p.imageMass y z :=
    (image_indicator p.reverse z y).symm.trans (reverse_image p z y)
  rw [image_indicator, Prob.E_thenP]
  simp only [onTuple_mul, h]
  exact p.E_image x (p.imageMass y)

theorem mixing {S : Finset (Equiv.Perm V)} {k R : ℕ} {p : Prob V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Supported S R) (he : p.Err k (1 / 8)) :
    ∃ u : Prob V, u.Supported S (2 * R) ∧ ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ u.imageMass x y := by
  refine ⟨p.thenP p.reverse, ?_, ?_⟩
  · rw [two_mul]
    exact hp.thenP (hp.reverse hs)
  · intro x y
    let : Nonempty (Tuple V k) := ⟨x⟩
    rw [collision]
    have herr := (Prob.err_iff p k _).mp he
    exact overlap _ _ (image_nonneg p x) (image_nonneg p y) (herr x) (herr y)

end Ten

end

-- PointBudget.lean
section

/-!
# The one-point error for all prefixes below k

Only the exceptional set and its bound may vary with i. The permutation
law, including the number q of independent steps, stays fixed.
-/
namespace Ten
open Finset LowDegree WordBall BoundaryDecay StepBridge Law Law.Prob
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U F k q D m : ℕ} {σ : Prob V} {b : ℝ}

/--
The uniform condition `∀ i < k, ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ b / k ∧ Envelope
w i a`.
-/
def Good (w : Prob V) (k : ℕ) (b : ℝ) : Prop :=
  ∀ i < k, ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ b / k ∧ Envelope w i a

theorem budget (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ F)
    (hk : k ≤ m) (hm : (m : ℝ) ≤ 49 / 100 * (Fintype.card V : ℝ))
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (hnum : ∀ i < k, ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      singleRate S W m i F + δ ≤ r ^ 2 ∧
      (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D - 2))) ^ 2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ ^ 2 ∧
      (k : ℝ) * ((q : ℝ) * p + r ^ q * Real.sqrt (Fintype.card V)) ≤ b) :
    Good (chunk S W σ q) k b := by
  have hhalf : 2 * m ≤ Fintype.card V := by
    have h : 2 * (m : ℝ) ≤ Fintype.card V := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
    exact_mod_cast h
  intro i hi
  obtain ⟨p, δ, r, hδ, hr, hrate, hnum', hfinal⟩ := hnum i hi
  obtain ⟨a, ha, hav, hpoint⟩ := one_point_envelope hs hF (hi.le.trans hk)
    (by omega : m ≤ Fintype.card V) (by omega) hd hD σ hinv hmix p δ r hδ hr hrate hnum' q
  refine ⟨a, ha, hav.trans ?_, hpoint⟩
  rw [le_div_iff₀ (show (0 : ℝ) < k by exact_mod_cast Nat.zero_lt_of_lt hi), mul_comm]
  exact hfinal

theorem length_bound (hσ : σ.Supported S U) (W q : ℕ) :
    (chunk S W σ q).Supported S (q * (W + U)) := by
  induction q with
  | zero =>
    intro g hg
    have he : g = 1 := by by_contra h; simp [chunk, ident, h] at hg
    rw [he]
    exact one_mem _ _
  | succ q ih =>
    rw [chunk, show (q + 1) * (W + U) = U + W + q * (W + U) by ring]
    exact (hσ.thenP (onBall_support S W)).thenP ih

theorem small_radius {L : ℝ} (hL : 100000000 ≤ L) (hk : (k : ℝ) ≤ 5 * L ^ 4)
    (hq : q = ⌈100 * L⌉₊) (W U : ℕ) :
    ((2 * (k * (q * (W + U))) : ℕ) : ℝ) ≤ 1010 * ((W : ℝ) + U) * L ^ 5 := by
  have h : 0 ≤ L := by linarith
  have hc : (q : ℝ) ≤ 101 * L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100 * L by positivity)).le.trans (by linarith)
  push_cast
  calc
    _ ≤ 2 * (5 * L ^ 4 * (101 * L * ((W : ℝ) + U))) := by gcongr
    _ = _ := by ring

end
end Ten

end

-- PointIteration.lean
section

/-!
# Average and worst-case error from (S)

The average estimate uses one copy of the law for every position.
The worst-case estimate applies an independent copy after each new point.
-/
open Finset LowDegree Law Law.Prob StepBridge TupleSplit
namespace Ten
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {w : Prob V} {i k R : ℕ} {e b : ℝ} {a : Tuple V i → ℝ}

/-- The mean tv given by `av (fun y : Tuple V i => Ten.dist w y)`. -/
def meanTV (w : Prob V) (i : ℕ) := av (fun y : Tuple V i => Ten.dist w y)

lemma av_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma av_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  rw [av, sum_add_distrib, mul_add]
  rfl

/-- B can be expectation under any joint law of the prefix and last point.
Truncation at one lets us use just the prefix error, once. -/
theorem Single.transfer (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (B : (Tuple V (i + 1) → ℝ) → ℝ) (hB : Monotone B)
    (hpre : ∀ g, unitTest g → B (fun y => g (left y)) ≤ av g + e)
    {f : Tuple V (i + 1) → ℝ} (hf : unitTest f) :
    B (fun y => evalRow w y f) ≤ av f + (e + av a) := by
  let g := fun x => min (evalRow w x (bar f) + a x) 1
  have hg : unitTest g := fun x => ⟨le_min
    (add_nonneg (unit_eval w (unit_bar hi hf) x).1 (ha x)) zero_le_one, min_le_right _ _⟩
  have h1 (y : Tuple V (i + 1)) : evalRow w y f ≤ g (left y) := by
    refine le_min ?_ (unit_eval w hf y).2
    linarith only [(abs_le.mp (hw f hf y)).2]
  have h2 : av g ≤ av (fun x => evalRow w x (bar f) + a x) :=
    av_mono fun _ => min_le_left _ _
  rw [av_add, av_eval, av_bar] at h2
  exact (hB h1).trans ((hpre g hg).trans (by linarith only [h2]))

theorem Single.independent (hw : Single w i a) (hi : i < Fintype.card V)
    (ha : ∀ y, 0 ≤ a y) (p : Prob V) (y : Tuple V (i + 1)) :
    Ten.dist (p.thenP w) y ≤ Ten.dist p (left y) + av a := by
  apply dist_le
  intro f hf
  rw [eval_then]
  refine hw.transfer hi ha (evalRow p y) ?_ ?_ hf
  · intro g h hgh
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hgh _) (p.nonneg u)
  · intro g hg
    exact eval_le p (left y) hg

lemma total_le (k : ℕ) (hb : 0 ≤ b) : (k : ℝ) * (b / k) ≤ b := by
  by_cases hk : k = 0
  · simpa [hk] using hb
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

/-- Successive independent copies yield the bound for each starting tuple. -/
theorem Good.every (hw : Good w k b) (hk : k ≤ Fintype.card V) (hb : 0 ≤ b)
    (hR : w.Supported S R) :
    ∃ p : Prob V, p.Supported S (k * R) ∧ ∀ y : Tuple V k, Ten.dist p y ≤ b := by
  have aux (j : ℕ) (hj : j ≤ k) :
      ∃ p : Prob V, p.Supported S (j * R) ∧ ∀ y : Tuple V j, Ten.dist p y ≤ (j : ℝ) * (b / k) := by
    induction j with
    | zero =>
      refine ⟨ident V,?_, fun y => by rw [dist_zero, Nat.cast_zero, zero_mul]⟩
      intro g hg
      have he : g = 1 := by by_contra h; simp [ident, h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    | succ j ih =>
      obtain ⟨p, hp, hp'⟩ := ih (by omega)
      obtain ⟨a, ha, havg, henv⟩ := hw j hj
      have hi : j < Fintype.card V := by omega
      rw [Nat.succ_mul]
      refine ⟨p.thenP w, hp.thenP hR, fun y => ?_⟩
      refine ((single hi henv).independent hi ha p y).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (hp' _) havg
  obtain ⟨p, hp, hp'⟩ := aux k le_rfl
  exact ⟨p, hp, fun y => (hp' y).trans (total_le k hb)⟩

end
end Ten

end

-- LemmaTen.lean
section

/-!
# Lemma 10. The image of one additional point

The letter U below is the radius called V in the manuscript. V is the
type of points. All logarithms are natural.
-/

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten

namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W U D : ℕ} {σ : Prob V}

lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log (n : ℝ)) : 2 ≤ n := by
  by_contra! h
  have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL, Real.log_nonpos (Nat.cast_nonneg n) h1]

/-- Lemma 10 (1). The mixing law gives a lower bound on each transition
probability, for every pair of ordered injective k-tuples. -/
theorem lemma_ten_one (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V) ^ 4)
    (hD : D = ⌊(1 - eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V) ^ 20 ≤ F)
    (hF' : F ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000))
    (hfix : ∀ g ∈ ball S (2 * W), g ≠ 1 → ((fixed g).card : ℝ) ≤ F)
    (hσ : σ.Supported S U) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    ∃ (R : ℕ) (u : Prob V), (R : ℝ) ≤ 1010 * ((W : ℝ) + U) * Real.log (Fintype.card V) ^ 5 ∧
      u.Supported S R ∧ ∀ x y : Tuple V k,
        1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ u.imageMass x y := by
  intro m k
  have hn := two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL, hT]
  obtain ⟨hm, hhalf, hmt, htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT, hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn, ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1 / 16) := by
    refine budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p, hp, herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1 / 8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u, hu, hmix'⟩ := Ten.mixing hs hp he
  have hk : (k : ℝ) ≤ 5 * Real.log (Fintype.card V) ^ 4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  exact ⟨_, u, small_radius (q:=q) hL hk rfl W U, hu, hmix'⟩

end
end WordBall

end

-- StabBasic.lean
section

/-! # Averaging, support, and relative errors for Lemma 11 -/

open Finset LowDegree WordBall Law Law.Prob _root_.BabaiDiameter.Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j s U : ℕ} {p : Prob V}

lemma suffix_card (x : Tuple V j) (s : ℕ) :
    Fintype.card (Tuple ↥(outside x) s) = (Fintype.card V-j).descFactorial s := by
  rw [label_card, Complement.card]

lemma full_card (V : Type*) [Fintype V] (j s : ℕ) :
    Fintype.card (Tuple V (j + s)) =
      Fintype.card (Tuple V j) * (Fintype.card V-j).descFactorial s := by
  rw [label_card, label_card, Nat.mul_comm]
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.descFactorial_mul_descFactorial (n:=Fintype.card V) (Nat.le_add_right j s)).symm

/-- All images of a prefix under the ball, regardless of their probability. -/
def imagesOf (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S U).image (fun g => onTuple j g x)

lemma many_images (hp : p.Supported S U) (x : Tuple V j) (hd : Ten.dist p x < 1 / 2) :
    Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card := by
  let A := imagesOf S U x
  let f (y : Tuple V j) := if y ∈ A then (1 : ℝ) else 0
  have he : Ten.evalRow p x f = 1 := by
    rw [Ten.evalRow, E,← p.total]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : p.w g = 0
    · simp [hg]
    · have hA : onTuple j g x ∈ A := mem_image.mpr ⟨g, hp g hg, rfl⟩
      simp [f, hA]
  have hu : Ten.av f = (A.card : ℝ) / Fintype.card (Tuple V j) := by
    simp only [Ten.av, f,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, mul_one, div_eq_inv_mul]
  have ht := Ten.eval_le p x (f:=f) (by intro y; unfold f; split <;> norm_num)
  rw [he, hu] at ht
  have ha : 0 < (Fintype.card (Tuple V j) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h : (1 : ℝ) / 2 < (A.card : ℝ) / Fintype.card (Tuple V j) := by linarith only [hd, ht]
  rw [lt_div_iff₀ ha] at h
  have h' : (Fintype.card (Tuple V j) : ℝ) < 2 * A.card := by linarith only [h]
  exact_mod_cast h'

end
end Eleven

end

-- Completions.lean
section

/-!
# Completing a prefix by an ordered tuple in its complement

Splitting a full tuple gives a prefix and a completion. The complement
depends on the prefix, so the inner sum is taken in its own tuple space.
-/

namespace Eleven
open LowDegree Finset Law Law.Prob _root_.BabaiDiameter.Complement InvariantEntries TupleSplit

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

/-- Append all entries of the completion in order. -/
def complete (x : Tuple V j) (z : Tuple ↥(outside x) s) : Tuple V (j + s) :=
  TupleSplit.join x (lift x z)
    ⟨(lift x z).injective, fun a => mem_outside.mp (z a).property⟩

lemma left_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    left (complete x z) = x := left_join _ _ _

lemma right_complete (x : Tuple V j) (z : Tuple ↥(outside x) s) :
    right (complete x z) = (lift x z : Fin s → V) := right_join _ _ _

lemma lift_injective (x : Tuple V j) :
    Function.Injective (lift (s := s) x) := by
  intro z t h
  apply Function.Embedding.ext
  intro a
  exact Subtype.ext (congrArg (fun u : Tuple V s => u a) h)

omit [Fintype V] [DecidableEq V] in
lemma split_ext {u v : Tuple V (j + s)}
    (hl : left u = left v) (hr : right u = right v) : u = v := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl b => exact congrArg (fun x : Tuple V j => x b) hl
  | inr b => exact congrFun hr b

theorem move_outside (x y : Tuple V j) (h : Equiv.Perm V)
    (hh : onTuple j h x = y) (v : Tuple ↥(outside x) s) :
    ∃ t : Tuple ↥(outside y) s, lift y t = onTuple s h (lift x v) := by
  subst y
  have ho (a : Fin s) : h (v a).val ∈ outside (onTuple j h x) := by
    apply mem_outside.mpr
    intro b he
    exact mem_outside.mp (v a).property b (h.injective he)
  refine ⟨⟨fun a => ⟨h (v a).val, ho a⟩,?_⟩, rfl⟩
  intro a b he
  exact v.injective (Subtype.ext (h.injective (congrArg Subtype.val he)))

lemma move_complete (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) (g : Equiv.Perm V) :
    onTuple (j + s) g (complete x z) = complete y v ↔
      onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v := by
  constructor
  · intro he
    have hl := congrArg (left (i := j) (r := s)) he
    have hr := congrArg (right (i := j) (r := s)) he
    rw [left_act, left_complete, left_complete] at hl
    rw [right_act, right_complete, right_complete] at hr
    exact ⟨hl, Function.Embedding.ext (congrFun hr)⟩
  · rintro ⟨hl, hr⟩
    apply split_ext
    · rw [left_act, left_complete, left_complete, hl]
    · rw [right_act, right_complete, right_complete]
      exact congrArg (fun t : Tuple V s => (t : Fin s → V)) hr

theorem mass_complete (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s)
    (v : Tuple ↥(outside y) s) :
    p.imageMass (complete x z) (complete y v) =
      ∑ g, if onTuple j g x = y ∧ onTuple s g (lift x z) = lift y v then p.w g else 0 := by
  simp only [imageMass, move_complete]

theorem marginal (p : Prob V) (x y : Tuple V j) (z : Tuple ↥(outside x) s) :
    (∑ v : Tuple ↥(outside y) s, p.imageMass (complete x z) (complete y v)) =
      p.imageMass x y := by
  simp only [mass_complete]
  rw [sum_comm, imageMass]
  apply sum_congr rfl
  intro g _
  by_cases hg : onTuple j g x = y
  · obtain ⟨t, ht⟩ := move_outside x y g hg z
    rw [ite_eq_left hg, sum_eq_single t]
    · exact ite_eq_left ⟨hg, ht.symm⟩
    · intro v _ hvt
      exact ite_eq_right (fun h => hvt (lift_injective y (h.2.symm.trans ht.symm)))
    · simp
  · simp [hg]

end Eleven

end

-- SelectPrefix.lean
section

/-!
# The two averages in Lemma 11

First minimize the sum of row distances over all completions of the
input prefix. Then choose one output prefix using all pairs of
completions at once. Neither choice depends on a particular suffix.
-/

open Finset LowDegree Law Law.Prob WordBall _root_.BabaiDiameter.Complement
namespace Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ} {ε : ℝ}

/-- The rest given by `Tuple ↥(outside x) s`. -/
abbrev Rest (x : Tuple V j) (s : ℕ) := Tuple ↥(outside x) s

/-- The count given by `Fintype.card (Tuple V j)`. -/
def count (V : Type*) [Fintype V] (j : ℕ) : ℝ := Fintype.card (Tuple V j)
/-- The width given by `(Fintype.card V-j).descFactorial s`. -/
def width (V : Type*) [Fintype V] (j s : ℕ) : ℝ := (Fintype.card V-j).descFactorial s

omit [DecidableEq V] in
lemma width_pos (hs : j + s ≤ Fintype.card V) : 0 < width V j s := by
  unfold width
  rw [Nat.cast_pos, Nat.descFactorial_pos]
  omega

lemma full_size (V : Type*) [Fintype V] (j s : ℕ) :
    (Fintype.card (Tuple V (j + s)) : ℝ) = count V j * width V j s := by
  rw [full_card, Nat.cast_mul]
  rfl

lemma rest_size (x : Tuple V j) (s : ℕ) :
    (Fintype.card (Rest x s) : ℝ) = width V j s := by
  rw [suffix_card]
  rfl

lemma rest_exists (x : Tuple V j) (hs : j + s ≤ Fintype.card V) :
    Nonempty (Rest x s) := by
  apply Fintype.card_pos_iff.mp
  rw [suffix_card, Nat.descFactorial_pos]
  omega

/--
The sum over `z : Rest x s` of `∑ v : Rest y s, |p.imageMass (complete x z) (complete y v) -
(count V j * width V j s)⁻¹|`.
-/
def cost (p : Prob V) (s : ℕ) (x y : Tuple V j) : ℝ :=
  ∑ z : Rest x s, ∑ v : Rest y s,
    |p.imageMass (complete x z) (complete y v) - (count V j * width V j s)⁻¹|

lemma mass_error (p : Prob V) (x y : Tuple V j) (z : Rest x s)
    {γ : ℝ} (hb : 0 < width V j s)
    (hentry : ∀ v : Rest y s, |count V j * width V j s *
      p.imageMass (complete x z) (complete y v) - 1| ≤ γ) :
    |count V j * p.imageMass x y - 1| ≤ γ := by
  have ha := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun v _ => hentry v)
  rw [sum_sub_distrib,← mul_sum, marginal, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, rest_size, mul_one, mul_comm (count V j), mul_assoc,← mul_sub_one, abs_mul,
    abs_of_pos hb] at ha
  exact (mul_le_mul_iff_right₀ hb).mp ha

end
end Eleven

end

-- StabProjection.lean
section

/-!
# Projection to shorter ordered tuples

A uniformly chosen prefix has the same number of completions for every
value. This preserves the mean bound upon projection. For a relative
bound on individual masses it suffices to fix one input completion and
sum over all output completions.
-/

namespace Eleven
open Finset LowDegree Law Law.Prob

variable {V : Type*} [Fintype V] [DecidableEq V] {i k : ℕ}

/-- The same relative error holds for every pair of shorter tuples. -/
theorem relative_mono {p : Prob V} {δ : ℝ} (hi : i ≤ k) (hk : k ≤ Fintype.card V)
    (h : ∀ x y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass x y - 1| ≤ δ) :
    ∀ x y : Tuple V i, |(Fintype.card (Tuple V i) : ℝ) * p.imageMass x y - 1| ≤ δ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hi
  intro x y
  obtain ⟨z⟩ := rest_exists x hk
  apply mass_error p x y z (width_pos hk)
  intro v
  rw [← full_size]
  exact h (complete x z) (complete y v)

end Eleven

end

-- StabMixing.lean
section

/-!
# The mixing law on the remaining points

The same law on the complement works for all lengths up to 2r.
Every permutation with positive weight comes from the stated word ball.
-/
open Finset LowDegree Law Law.Prob Eleven _root_.BabaiDiameter.Complement InvariantEntries
namespace WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U j k r : ℕ} {p : Prob V}

/-- Both laws are included so one can use word lengths in the original
group and tuple probabilities directly in the smaller symmetric group. -/
def StabilizerMixing (S : Finset (Equiv.Perm V)) (U j r : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (imagesOf S U x).card ∧
    ∃ u : Prob V, u.Supported S (2 * U) ∧ (∀ g, u.w g ≠ 0 → ∀ t, g (x t) = x t) ∧
      ∃ w : Prob ↥(outside x),
        (∀ h, w.w h ≠ 0 → ∃ g : Equiv.Perm V, u.w g ≠ 0 ∧
          ∀ a : ↥(outside x), (h a).val = g a.val) ∧
        ∀ s ≤ 2 * r, ∀ z v : Tuple ↥(outside x) s,
          w.imageMass z v = u.imageMass (lift x z) (lift x v) ∧
          |(Fintype.card (Tuple ↥(outside x) s) : ℝ) * w.imageMass z v - 1| ≤
            ((Fintype.card V-j : ℕ) : ℝ) ^ (-5 : ℝ) ∧
          1 / (2 * (Fintype.card (Tuple ↥(outside x) s) : ℝ)) ≤ w.imageMass z v

end WordBall

end

end BabaiDiameter

namespace BabaiDiameter

-- PartitionKernel.lean
section

/-!
# The averaging matrix of a partition

For each equivalence class of size m, the diagonal contributes m terms
of size 1/m. We use this trace as the number of classes. The predicate
definition of the orbit relation makes invariance under generators
sufficient for propagating a fixed point.
-/
open Finset
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X]

/-- The filtered set `by classical exact univ.filter (fun y => E.r x y)` used by `Twelve`. -/
def cls (E : Setoid X) (x : X) : Finset X := by
  classical
  exact univ.filter (fun y => E.r x y)

lemma mem_cls (E : Setoid X) (x y : X) : y ∈ cls E x ↔ E.r x y := by
  simp [cls]

/-- The weight given by `((cls E x).card : ℝ)⁻¹`. -/
def weight (E : Setoid X) (x : X) : ℝ := ((cls E x).card : ℝ)⁻¹

/-- The kernel data in the twelve construction. -/
def kernel (E : Setoid X) (x y : X) : ℝ := by
  classical
  exact if E.r x y then weight E x else 0

/-- The sum over `x` of `weight E x`. -/
def blocks (E : Setoid X) : ℝ := ∑ x, weight E x

/-- The orbit equivalence of the listed permutations. -/
def orbits (L : List (Equiv.Perm X)) : Setoid X where
  r x y := ∀ P : X → Prop, (∀ g ∈ L, ∀ z, P z ↔ P (g z)) → (P x ↔ P y)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h P hP => (h P hP).symm,
    fun h k P hP => (h P hP).trans (k P hP)⟩

omit [Fintype X] in
lemma gen_rel {L : List (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ L) (x : X) :
    (orbits L).r x (g x) := fun _ hP => hP _ hg x

end
end Twelve

end

-- OrbitBound.lean
section

/-!
# Merging the orbits after adjoining one permutation

Average over the old orbit and then over the inverse images of the old
orbits under g. The rows stay inside the enlarged orbit. Their sum of
squares is the intersection statistic of the paper.
-/
open Finset
namespace Twelve
noncomputable section
variable {X : Type*} [Fintype X]

/-- The sum over `z` of `kernel E x z * kernel E (g z) (g y)`. -/
def mix (E : Setoid X) (g : Equiv.Perm X) (x y : X) : ℝ :=
  ∑ z, kernel E x z * kernel E (g z) (g y)

end
end Twelve

end

-- OrbitMean.lean
section

/-!
# The expected score of a permutation

Separate the diagonal of K from the ordered pairs of distinct points.
On either set, a relative upper bound on every transition probability
controls the weighted sum by the same multiple of its uniform mean.
-/

open Finset Law Law.Prob LowDegree
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum over `x` of `∑ y, K x y * K (g x) (g y)`. -/
def score (K : X → X → ℝ) (g : Equiv.Perm X) : ℝ :=
  ∑ x, ∑ y, K x y * K (g x) (g y)

/-- The ordered pair data in the twelve construction. -/
def orderedPair (x y : X) (h : x ≠ y) : Tuple X 2 where
  toFun i := if i = 0 then x else y
  inj' := by
    intro i j he
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact (h (by simpa only [hi, hj, ↓reduceIte] using he)).elim
    · exact (h (by simpa only [hi, hj, ↓reduceIte] using he.symm)).elim
    · omega

end
end Twelve

end

-- CountNums.lean
section

/-!
# Numerical bounds for counting conjugates in a tuple stabilizer

We take t = ⌊log n / 2000⌋ and use the 2^t products of disjoint
transpositions. The logarithmic gain in the final count is explicit.
-/

namespace Twelve
noncomputable section

/-- The power at given by `min ((3 / 2 : ℝ) ^ i / 10000) 1`. -/
def powerAt (i : ℕ) := min ((3 / 2 : ℝ) ^ i / 10000) 1

lemma log_two_bounds : 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 5 / 6 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  have hv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have he : Real.log (4 / 3) + Real.log (3 / 2) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  exact ⟨by linarith only [hl], by linarith only [hu, hv, he]⟩

/-- In this range the logarithm of the complement size differs from log n
by at most 1/1000. This controls the cost of sampling without replacement. -/
lemma complement (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hu : (j : ℝ) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) + 1) :
    let N := n-j
    2 ≤ N ∧ (n : ℝ) ^ ((999 : ℝ) / 1000) < (N : ℝ) ∧
      (n : ℝ) / 2 ≤ (N : ℝ)-1 ∧ Real.log n - 1 / 1000 ≤ Real.log N := by
  intro N
  have hn' : 0 < (n : ℝ) := by positivity
  have hbig : 100000000 ≤ (n : ℝ) := by
    have h := Real.add_one_le_exp (Real.log n)
    rw [Real.exp_log hn'] at h
    linarith only [hL, h]
  have hF : 100000 * (n : ℝ) ^ ((999 : ℝ) / 1000) ≤ n := by
    rw [Real.rpow_def_of_pos hn']
    calc
      _ ≤ Real.exp (Real.log n / 1000) * Real.exp (Real.log n * (999 / 1000)) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hL, Real.add_one_le_exp (Real.log n / 1000)]) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, show Real.log n / 1000 + Real.log n * (999 / 1000) = Real.log n
          by ring, Real.exp_log hn']
  have hj : 10000 * (j : ℝ) ≤ n := by linarith only [hbig, hF, hu]
  have hjn : j ≤ n := by
    have hh : (j : ℝ) ≤ n := by linarith only [hj, hbig]
    exact_mod_cast hh
  have he : (N : ℝ) = n - (j : ℝ) := Nat.cast_sub hjn
  have hN : (2 : ℝ) ≤ N := by linarith only [he, hbig, hj]
  have hp : 0 < (N : ℝ) := by linarith only [hN]
  refine ⟨by exact_mod_cast hN, by linarith only [he, hbig, hj, hF],
    by linarith only [he, hbig, hj],?_⟩
  have hr : (n : ℝ) / N ≤ 1 + 1 / 1000 := by
    rw [div_le_iff₀ hp]
    linarith only [he, hbig, hj]
  have hl := Real.log_le_sub_one_of_pos (div_pos hn' hp)
  rw [Real.log_div hn'.ne' hp.ne'] at hl
  linarith only [hr, hl]

lemma index_size (j : ℕ) (L : ℝ) (hL : 100000000 ≤ L) (hl : L ≤ j) :
    let t := ⌊L / 2000⌋₊
    1000 * t ≤ j ∧ 1 ≤ t ∧ (4 * (t + 1) : ℝ) ≤ L ^ 12 ∧
      L / 10000 + 3 ≤ (t : ℝ) * Real.log 2 ∧
      2 * ((t : ℝ) * Real.log 2) + L * (999 / 1000) ≤ L - L / 10000 - 3 := by
  intro t
  have ht : (t : ℝ) ≤ L / 2000 := Nat.floor_le (by linarith only [hL])
  have ht' : L / 2000 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlow := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg t)
  have hupp := mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg t)
  have hp : L ≤ L ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ L by linarith only [hL])
      (show (1 : ℕ) ≤ 12 by decide)
  refine ⟨?_,?_, by linarith only [ht, hL, hp],
    by linarith only [hlow, ht', hL], by linarith only [hupp, ht, hL]⟩
  · have h : 1000 * (t : ℝ) ≤ j := by linarith only [ht, hL, hl]
    exact_mod_cast h
  · have h : (1 : ℝ) ≤ t := by linarith only [ht', hL]
    exact_mod_cast h

/-- The number of products and the pairwise coincidence bound put the
initial orbit count within the range of orbit_iteration. -/
theorem sizes (n j : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hl : Real.log n ≤ (j : ℝ)) (hu : (j : ℝ) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) + 1) :
    let L := Real.log n
    let N := n-j
    let t := ⌊L / 2000⌋₊
    let M : ℕ := 2 ^ t
    let F := (n : ℝ) ^ ((999 : ℝ) / 1000)
    2 * t ≤ j ∧ 1 ≤ t ∧ 2 ≤ N ∧ F < (N : ℝ) ∧ 1000000 ≤ Real.log N ∧
      (4 * (t + 1) : ℝ) ≤ L ^ 12 ∧
      (N : ℝ) / M + (M : ℝ) ^ 2 * F ≤ 1 + ((N : ℝ)-1) * (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
  intro L N t M F
  obtain ⟨hN, hF, hhalf, hlog⟩ := complement n j hn hL hu
  obtain ⟨hj, ht, ht', hlo, hhi⟩ := index_size j L hL hl
  change 1000 * t ≤ j at hj
  refine ⟨by omega, ht, hN, hF, by linarith only [hlog, hL], ht', ?_⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < n-j by omega)
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hM : (M : ℝ) = Real.exp ((t : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    unfold M
    push_cast
    rfl
  let E := Real.exp (L - L / 10000 - 3)
  have he : Real.exp L = n := Real.exp_log hn'
  have h₁ : (N : ℝ) / M ≤ E := by
    rw [hM]
    refine (div_le_div_of_nonneg_right hNn (Real.exp_pos _).le).trans ?_
    rw [← he, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hlo])
  have h₂ : (M : ℝ) ^ 2 * F ≤ E := by
    have hf : F = Real.exp (L * (999 / 1000)) := Real.rpow_def_of_pos hn' _
    rw [hM, hf, sq,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hhi])
  have h₃ : 4 * E ≤ (n : ℝ) * Real.exp (-L / 10000) := calc
    _ ≤ Real.exp 3 * E := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    _ = _ := by
      unfold E
      rw [← he,← Real.exp_add,← Real.exp_add]; congr 1; ring
  have h₄ : Real.exp (-L / 10000) ≤ (N : ℝ) ^ (-(1 : ℝ) / 10000) := by
    rw [Real.rpow_def_of_pos hN', Real.exp_le_exp]
    unfold L
    linarith only [Real.log_le_log hN' hNn]
  refine (add_le_add h₁ h₂).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  refine le_trans ?_ (mul_le_mul hhalf h₄ (Real.exp_pos _).le
    (by linarith only [hhalf, hn']))
  linarith only [h₃]

/-- The last ⌊j/3⌋ factors of d! each exceed ⌊j/3⌋. This crude
factorial estimate suffices after division by the 25 commutators. -/
lemma factorial_log (j d : ℕ) (hj : 100000000 ≤ j) (hd : 2 * (j / 3) ≤ d) :
    (j : ℝ) * Real.log j ≤ 8 * Real.log d.factorial := by
  let u := j / 3
  have hu : 4 ≤ u := by unfold u; omega
  have hju : j ≤ 4 * u := by unfold u; omega
  have hud : 2 * u ≤ d := hd
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hju' : (j : ℝ) ≤ 4 * u := by exact_mod_cast hju
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjsq : (j : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith only [hu', hju']
  have hl := Real.log_le_log (by linarith only [hj'] : 0 < (j : ℝ)) hjsq
  rw [Real.log_pow] at hl
  push_cast at hl
  have hpow : u ^ u ≤ d.factorial := calc
    _ ≤ (d + 1-u) ^ u := Nat.pow_le_pow_left (by omega) _
    _ ≤ d.descFactorial u := Nat.pow_sub_le_descFactorial d u
    _ ≤ (d-u).factorial * d.descFactorial u :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = _ := Nat.factorial_mul_descFactorial (by omega)
  have hlog : Real.log ((u : ℝ) ^ u) ≤ Real.log d.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hh := mul_le_mul hju' hl (Real.log_nonneg hj') (by positivity)
  linarith only [hh, hlog]

lemma log_j (j : ℕ) (hj : 100000000 ≤ j) : 16 ≤ Real.log j := by
  have hj' : (100000000 : ℝ) ≤ j := by exact_mod_cast hj
  apply (Real.le_log_iff_exp_le (by positivity : 0 < (j : ℝ))).mpr
  calc
    _ = (Real.exp 1) ^ 16 := by rw [Real.exp_one_pow]; norm_num
    _ ≤ (3 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 16
    _ ≤ _ := by linarith only [hj']

/-- The two integer counts give (16) with b = 1/1000. -/
theorem conclusion (n j C B : ℕ) (hn : 2 ≤ n) (hL : 100000000 ≤ Real.log n)
    (hl : Real.log n ≤ (j : ℝ)) (hu : (j : ℝ) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) + 1)
    (hC : 1 ≤ C) (hc : (j - 2 * ⌊Real.log n / 2000⌋₊).factorial ≤ n * C ^ 25)
    (hB : n.descFactorial j * C ≤ 2 * B) :
    (j : ℝ) * Real.log n + (1 / 1000 : ℝ) * j * Real.log j ≤ Real.log B := by
  obtain ⟨hN, _, _, hlog⟩ := complement n j hn hL hu
  have ht := (index_size j _ hL hl).1
  let d := j - 2 * ⌊Real.log n / 2000⌋₊
  have hd : 2 * (j / 3) ≤ d := by unfold d; omega
  have hj : 100000000 ≤ j := by
    have hh : (100000000 : ℝ) ≤ j := hL.trans hl
    exact_mod_cast hh
  have hfac := factorial_log j d hj hd
  have hdesc : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr (by omega)
  have hB' : 0 < B := by
    have hh := (Nat.mul_pos hdesc (show 0 < C from hC)).trans_le hB
    omega
  have hfact : Real.log d.factorial ≤ Real.log ((n : ℝ) * (C : ℝ) ^ 25) := by
    have hp := Nat.factorial_pos d
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show d.factorial ≤ n * C ^ 25 from hc)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hfact
  push_cast at hfact
  have hcnt : Real.log ((n.descFactorial j : ℝ) * C) ≤ Real.log (2 * (B : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hB)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
    (by positivity)] at hcnt
  have hfall : (j : ℝ) * (Real.log n - 1 / 1000) ≤ Real.log (n.descFactorial j) := by
    have hprev : (n-j) ^ j ≤ n.descFactorial j :=
      (Nat.pow_le_pow_left (show n-j ≤ n + 1-j by omega) _).trans
        (Nat.pow_sub_le_descFactorial n j)
    have hh : Real.log (((n-j : ℕ) : ℝ) ^ j) ≤ Real.log (n.descFactorial j) := by
      have hp : 0 < n-j := by omega
      exact Real.log_le_log (by positivity) (by exact_mod_cast hprev)
    rw [Real.log_pow] at hh
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)).trans hh
  have hlarge := mul_le_mul_of_nonneg_left (log_j j hj) (Nat.cast_nonneg j)
  linarith only [hfac, hfact, hcnt, hfall, hlarge, hl, hL, log_two_bounds.2]

end
end Twelve

end

-- OrbitMerge.lean
section

/-! # From a relative mixing bound on pairs to transitivity -/
open Finset Law LowDegree
namespace Twelve
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/--
The uniform condition `∀ x y : Tuple X 2, |(Fintype.card (Tuple X 2) : ℝ) * p.imageMass x y -
1| ≤ (Fintype.card X : ℝ) ^ (-2 : ℝ)`.
-/
def PairMix (p : Prob X) : Prop :=
  ∀ x y : Tuple X 2, |(Fintype.card (Tuple X 2) : ℝ) * p.imageMass x y - 1| ≤
        (Fintype.card X : ℝ) ^ (-2 : ℝ)

/-- The ratio given by `(blocks (orbits L) - 1) / ((Fintype.card X : ℝ) - 1)`. -/
def ratio (L : List (Equiv.Perm X)) : ℝ :=
  (blocks (orbits L) - 1) / ((Fintype.card X : ℝ) - 1)

end
end Twelve

end

-- BinaryWords.lean
section

/-!
# Distinct binary words in two permutations

Rotate a cycle of t pairs in both generators. One generator also
interchanges the two entries as they leave position zero. Starting at
zero reads the first letter, since the next t-1 steps never leave zero
again. Cancelling the first generator then recovers the rest of the word.
-/

namespace Twelve

section
variable (t d : ℕ) [NeZero t]

/-- The numerical generator used in the twelve estimate. -/
def generator (b : Bool) : Equiv.Perm ((Fin t × Bool) ⊕ Fin d) :=
  let cycle : Equiv.Perm (Fin t × Bool) := {
    toFun := fun p => (p.1 + 1, if p.1 = 0 ∧ b = true then !p.2 else p.2)
    invFun := fun p => (p.1 - 1, if p.1 - 1 = 0 ∧ b = true then !p.2 else p.2)
    left_inv := by
      rintro ⟨i, c⟩
      by_cases h : i = 0 ∧ b = true <;> simp [h]
    right_inv := by
      rintro ⟨i, c⟩
      refine Prod.ext (sub_add_cancel _ _) ?_
      by_cases h : i - 1 = 0 ∧ b = true <;> simp [h]
  }
  Equiv.sumCongr cycle (Equiv.refl _)

lemma generator_inl (b c : Bool) (i : Fin t) :
    generator t d b (.inl (i, c)) =
      .inl (i + 1, if i = 0 ∧ b = true then !c else c) := rfl

/-- The read bit data in the twelve construction. -/
def readBit : ((Fin t × Bool) ⊕ Fin d) → Bool
  | .inl p => p.2
  | .inr _ => false

/-- The rightmost factor acts first. -/
def run (l : List Bool) : Equiv.Perm ((Fin t × Bool) ⊕ Fin d) :=
  (l.reverse.map (generator t d)).prod

lemma run_cons (b : Bool) (l : List Bool) :
    run t d (b :: l) = run t d l * generator t d b := by
  simp [run, List.prod_append]

lemma tail_preserves (l : List Bool) (i : Fin t) (c : Bool)
    (hl : i.val + l.length + 1 ≤ t) :
    readBit t d (run t d l (.inl (i + 1, c))) = c := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons] at hl
    have hv : (i + 1).val = i.val + 1 :=
      Fin.val_add_one_of_lt' (i := i) (by omega)
    have hn : i + 1 ≠ 0 := by
      intro he
      rw [he, Fin.val_zero] at hv
      omega
    rw [run_cons, Equiv.Perm.mul_apply, generator_inl, ite_eq_right (fun h => hn h.1)]
    exact ih (i + 1) (by omega)

lemma read_head (b : Bool) (l : List Bool) (hl : (b::l).length ≤ t) :
    readBit t d (run t d (b::l) (.inl (0, false))) = b := by
  rw [run_cons, Equiv.Perm.mul_apply, generator_inl]
  have he : (if (0 : Fin t) = 0 ∧ b = true then !false else false) = b := by
    cases b <;> simp
  rw [he]
  exact tail_preserves t d l 0 b (by simpa using hl)

lemma run_inj (u v : List Bool) (he : u.length = v.length) (hu : u.length ≤ t)
    (h : run t d u = run t d v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at he
    | cons c v =>
      have hb : b = c := by
        rw [← read_head t d b u hu, h, read_head t d c v (he ▸ hu)]
      subst c
      rw [run_cons, run_cons] at h
      have hl : u.length = v.length := Nat.succ.inj he
      exact congrArg (List.cons b) (ih v hl (Nat.le_of_succ_le hu)
        (mul_right_cancel h))

end

theorem binary_words (t d : ℕ) (ht : 1 ≤ t) :
    ∃ h : Bool → Equiv.Perm ((Fin t × Bool) ⊕ Fin d),
      (∀ b v, h b (.inr v) = .inr v) ∧
      ∃ words : (Fin t → Bool) → List Bool, (∀ w, (words w).length ≤ t) ∧
        Function.Injective (fun w => ((words w).map h).prod) := by
  let : NeZero t := ⟨by omega⟩
  refine ⟨generator t d, fun _ _ => rfl, fun w => (List.ofFn w).reverse,
    fun w => by simp,?_⟩
  intro u v he
  apply List.ofFn_injective
  exact run_inj t d _ _ (by simp) (by simp) he

end Twelve

end

-- FullAction.lean
section

/-! # Realizing all permutations of the positions in a tuple -/

namespace Twelve
open Finset LowDegree WordBall

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U j : ℕ}

/-- More than half of all tuples are images of x. The same holds after
reindexing their coordinates, so the two sets have a common tuple. -/
theorem full_action (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2 * (Eleven.imagesOf S U x).card)
    (τ : Equiv.Perm (Fin j)) :
    ∃ g ∈ WordBall.ball S (2 * U), ∀ a, g (x a) = x (τ a) := by
  let A := Eleven.imagesOf S U x
  let reindex : Tuple V j → Tuple V j := fun y => τ.toEmbedding.trans y
  have hi : Function.Injective reindex := by
    intro y z he
    apply Function.Embedding.ext
    intro b
    obtain ⟨a, rfl⟩ := τ.surjective b
    exact congrArg (fun u : Tuple V j => u a) he
  have hpos : 0 < (A ∩ A.image reindex).card := by
    have he := card_union_add_card_inter A (A.image reindex)
    rw [card_image_of_injective _ hi] at he
    have hu := card_le_univ (A ∪ A.image reindex)
    change Fintype.card (Tuple V j) < 2 * A.card at hx
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  obtain ⟨ha, hb⟩ := mem_inter.mp hy
  obtain ⟨a, haS, rfl⟩ := mem_image.mp ha
  obtain ⟨z, hz, he⟩ := mem_image.mp hb
  obtain ⟨b, hbS, rfl⟩ := mem_image.mp hz
  refine ⟨b⁻¹ * a, quotient_mem hs haS hbS,?_⟩
  intro c
  have hc : b (x (τ c)) = a (x c) := congrArg (fun u : Tuple V j => u c) he
  change b.symm (a (x c)) = _
  rw [← hc, b.symm_apply_apply]

end Twelve

end

-- Seeds.lean
section

/-!
# Two letters and a family of permutations commuting on the prefix

The two letters use the first 2t positions, leaving the other positions
for a full symmetric group. We realize each permutation separately in
the ball. Only their restrictions to the prefix need to commute.
-/

namespace Twelve
open LowDegree Finset WordBall _root_.BabaiDiameter.Complement

section
variable {α β : Type*}

/-- The on right given by `Equiv.sumCongr (Equiv.refl _) a`. -/
def onRight (α : Type*) (a : Equiv.Perm β) : Equiv.Perm (α ⊕ β) :=
  Equiv.sumCongr (Equiv.refl _) a

lemma disjoint_actions (a : Equiv.Perm β) (h : Equiv.Perm (α ⊕ β))
    (hf : ∀ y, h (.inr y) = .inr y) (u : α ⊕ β) :
    onRight α a (h u) = h (onRight α a u) := by
  cases u with
  | inr y =>
    rw [hf]
    exact (hf (a y)).symm
  | inl x =>
    change onRight α a (h (.inl x)) = h (.inl x)
    cases he : h (.inl x) with
    | inl z => rfl
    | inr y => exact (Sum.inl_ne_inr (h.injective (he.trans (hf y).symm))).elim

lemma word_action (e : α → β) (H : Bool → Equiv.Perm α)
    (h : Bool → Equiv.Perm β) (he : ∀ b u, h b (e u) = e (H b u))
    (l : List Bool) (u : α) :
    (l.map h).prod (e u) = e ((l.map H).prod u) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, he]
    rfl

end

variable {V : Type*} [Fintype V] [DecidableEq V] {j U : ℕ}
  {S : Finset (Equiv.Perm V)}

lemma preserves_outside (x : Tuple V j) (h : Equiv.Perm V)
    (τ : Equiv.Perm (Fin j)) (he : ∀ l, h (x l) = x (τ l)) (a : V) :
    a ∈ outside x ↔ h a ∈ outside x := by
  rw [mem_outside, mem_outside]
  constructor
  · intro ha k
    obtain ⟨l, rfl⟩ := τ.surjective k
    exact fun hh => ha l (h.injective (hh.trans (he l).symm))
  · intro ha l hh
    exact ha (τ l) ((congrArg h hh).trans (he l))

theorem seeds (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2 * (Eleven.imagesOf S U x).card)
    (t : ℕ) (ht : 1 ≤ t) (htj : 2 * t ≤ j) :
    ∃ (h : Bool → Equiv.Perm V) (g : Bool → Equiv.Perm ↥(outside x))
      (v : Equiv.Perm (Fin (j-2 * t)) → Equiv.Perm V) (words : (Fin t → Bool) → List Bool),
      (∀ b, h b ∈ ball S (2 * U)) ∧
      (∀ b a, (g b a).val = h b a.val) ∧
      Function.Injective v ∧
      (∀ a, v a ∈ ball S (2 * U)) ∧
      (∀ a b l, v a (h b (x l)) = h b (v a (x l))) ∧
      (∀ w, (words w).length ≤ t) ∧
      Function.Injective (fun w => ((words w).map h).prod) ∧
      (∀ a, ∃ τ : Equiv.Perm (Fin j), ∀ l, v a (x l) = x (τ l)) := by
  let A := (Fin t × Bool) ⊕ Fin (j-2 * t)
  let e : A ≃ Fin j := Fintype.equivOfCardEq (by
    simp only [A, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega)
  let act (σ : Equiv.Perm A) : Equiv.Perm (Fin j) := e.symm.trans (σ.trans e)
  let L (σ : Equiv.Perm A) := Classical.choose (full_action hs x hx (act σ))
  have hmem (σ : Equiv.Perm A) : L σ ∈ ball S (2 * U) :=
    (Classical.choose_spec (full_action hs x hx (act σ))).1
  have hact (σ : Equiv.Perm A) (l : Fin j) : L σ (x l) = x (act σ l) :=
    (Classical.choose_spec (full_action hs x hx (act σ))).2 l
  have hL (σ : Equiv.Perm A) (u : A) : L σ (x (e u)) = x (e (σ u)) := by
    rw [hact]
    simp [act]
  have hLi : Function.Injective L := by
    intro σ τ he
    apply Equiv.ext
    intro u
    apply e.injective
    apply x.injective
    rw [← hL,← hL, he]
  obtain ⟨H, hfix, words, hlen, hinj⟩ := binary_words t (j-2 * t) ht
  let g (b : Bool) : Equiv.Perm ↥(outside x) :=
    (L (H b)).subtypeEquiv (preserves_outside x _ (act (H b)) (hact (H b)))
  let R := onRight (Fin t × Bool) (β := Fin (j-2 * t))
  refine ⟨fun b => L (H b), g, fun a => L (R a), words, fun _ => hmem _,
    fun _ _ => rfl,?_, fun _ => hmem _,?_, hlen,?_, fun a => ⟨act (R a), hact _⟩⟩
  · intro a b hab
    apply Equiv.ext
    intro y
    exact Sum.inr.inj (congrArg (fun f : Equiv.Perm A => f (.inr y)) (hLi hab))
  · intro a b l
    obtain ⟨u, rfl⟩ := e.surjective l
    rw [hL, hL, hL, hL]
    exact congrArg (fun y => x (e y)) (disjoint_actions a (H b) (hfix b) u)
  · intro w w' he
    apply hinj
    apply Equiv.ext
    intro u
    apply e.injective
    apply x.injective
    have hw := word_action (fun y : A => x (e y)) H (fun b => L (H b))
      (fun b => hL (H b)) (words w) u
    have hw' := word_action (fun y : A => x (e y)) H (fun b => L (H b))
      (fun b => hL (H b)) (words w') u
    exact hw.symm.trans ((congrArg (fun f : Equiv.Perm V => f (x (e u))) he).trans hw')

end Twelve

end

-- ConjugateCount.lean
section

/-!
# Counting commutators in a tuple stabilizer

The code of v records the inverse image of a chosen point off the
tuple and one commutator for each h in H. Equality of the codes forces
the quotient to fix all remaining points, hence to be the identity.
-/

open Finset LowDegree WordBall _root_.BabaiDiameter.Complement BoundaryDecay
namespace Twelve
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {S : Finset (Equiv.Perm V)} {U j : ℕ}

/--
The uniform condition `∀ P : ↥(outside x) → Prop, (∀ h ∈ H, ∀ a b : ↥(outside x), h a.val =
b.val → (P a ↔ P b)) → ∀ a b, P a ↔ P b`.
-/
def Connected (x : Tuple V j) (H : List (Equiv.Perm V)) : Prop :=
  ∀ P : ↥(outside x) → Prop,
    (∀ h ∈ H, ∀ a b : ↥(outside x), h a.val = b.val → (P a ↔ P b)) →
    ∀ a b, P a ↔ P b

/-- The filtered set `(ball S (8 * U)).filter (fun g => onTuple j g x = x)` used by `Twelve`. -/
def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (8 * U)).filter (fun g => onTuple j g x = x)

/-- The comm given by `(v * h)⁻¹ * (h * v)`. -/
def comm (v h : Equiv.Perm V) := (v * h)⁻¹ * (h * v)

end
end Twelve

end

-- FewOrbits.lean
section

/-!
# The two initial generators on the unused points

The longer binary products are used only to estimate the initial orbit
count. The subsequent tuple of commutators will use the generators themselves.
-/

open Finset LowDegree WordBall _root_.BabaiDiameter.Complement BoundaryDecay
namespace Twelve
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {U t j : ℕ}

lemma word_length {h : Bool → Equiv.Perm V} (hb : ∀ b, h b ∈ ball S (2 * U))
    (l : List Bool) : (l.map h).prod ∈ ball S (2 * U * l.length) := by
  induction l with
  | nil => exact one_mem _ _
  | cons b l ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.map_cons, List.prod_cons]
    exact mul_mem (hb b) ih

end
end Twelve

end

-- TupleGenerators.lean
section

/-! # Lifting the orbit-merging choices to words in the original ball -/
open Finset LowDegree Law WordBall _root_.BabaiDiameter.Complement
namespace Twelve
noncomputable section
variable {V ι : Type*} [Fintype V] [DecidableEq V]
    {j U : ℕ} {S : Finset (Equiv.Perm V)}

/-- A law on the complement together with a short lift of each supported permutation. -/
def ShortLifts (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j)
    (p : Prob ↥(outside x)) : Prop :=
  ∀ g, p.w g ≠ 0 → ∃ a ∈ ball S U, (∀ l, a (x l) = x l) ∧
    ∀ z : ↥(outside x), (g z).val = a z.val

end
end Twelve

end

-- WordPaths.lean
section

/-!
# Paths of two words

Products act from right to left. A nonempty prefix in order of execution
is therefore stored as (i,w), where w is the path to the parent and i
is the last generator applied. A union of two paths counts the common
part once.
-/
open Finset
namespace Thirteen
noncomputable section

/-- The letter type represented by `Fin 3`. -/
abbrev Letter := Fin 3
/-- The path given by `List Letter`. -/
abbrev Path := List Letter
/-- The edge given by `Letter × Path`. -/
abbrev Edge := Letter × Path
/-- The tree type represented by `Finset Edge`. -/
abbrev Tree := Finset Edge

/-- The visit data in the thirteen construction. -/
def visit : Path → Tree
  | [] => ∅
  | i::w => insert (i, w) (visit w)

/-- The valid data in the thirteen construction. -/
def valid (T : Tree) : Path → Prop
  | [] => True
  | i::w => (i, w) ∈ T

/-- The uniform condition `∀ e ∈ T, valid T e.2`. -/
def Closed (T : Tree) : Prop := ∀ e ∈ T, valid T e.2

/-- The filtered set `T.filter (fun e => e.1 = i)` used by `Thirteen`. -/
def fiber (T : Tree) (i : Letter) := T.filter (fun e => e.1 = i)

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree} {x : X}

/-- The assignment given by `↥T ↪ ↥(univ.erase x)`. -/
abbrev Assignment (T : Tree) (x : X) := ↥T ↪ ↥(univ.erase x)

/-- The at path data in the thirteen construction. -/
def atPath (a : Assignment T x) : Path → X
  | [] => x
  | i::w => if h : (i, w) ∈ T then (a ⟨(i, w), h⟩).val else x

lemma at_edge (a : Assignment T x) {i : Letter} {w : Path} (h : (i, w) ∈ T) :
    atPath a (i::w) = (a ⟨(i, w), h⟩).val := by simp [atPath, h]

lemma edge_ne (a : Assignment T x) {i : Letter} {w : Path} (h : (i, w) ∈ T) :
    atPath a (i::w) ≠ x := by
  rw [at_edge a h]
  exact (mem_erase.mp (a ⟨(i, w), h⟩).property).1

lemma path_injective (a : Assignment T x) {u v : Path} (hu : valid T u) (hv : valid T v)
    (he : atPath a u = atPath a v) : u = v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => exact (edge_ne a hv he.symm).elim
  | cons i u =>
    cases v with
    | nil => exact (edge_ne a hu he).elim
    | cons j v =>
      rw [at_edge a hu, at_edge a hv] at he
      have h : (i, u) = (j, v) := congrArg Subtype.val (a.injective (Subtype.ext he))
      exact congrArg (fun e : Edge => e.1 :: e.2) h

/-- The run given by `(w.map g).prod x`. -/
def run (g : Letter → Equiv.Perm X) (w : Path) (x : X) := (w.map g).prod x

end
end Thirteen

end

end BabaiDiameter

namespace BabaiDiameter

-- PathConditions.lean
section

/-!
# Conditions prescribing the path of a point

Each letter prescribes one tuple of distinct inputs and distinct outputs.
The realized assignment is unique, since the image of the root determines
the image of every vertex of the tree.
-/
open Finset
namespace Thirteen
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {x : X} {T : Tree}

lemma member {i : Letter} (e : ↥(fiber T i)) : (i, e.val.2) ∈ T := by
  obtain ⟨he, hi⟩ := mem_filter.mp e.property
  have heq : (i, e.val.2) = e.val := Prod.ext hi.symm rfl
  rw [heq]
  exact he

lemma parent (ht : Closed T) {i : Letter} (e : ↥(fiber T i)) : valid T e.val.2 :=
  ht e.val (mem_filter.mp e.property).1

lemma same_edge {i : Letter} {e f : ↥(fiber T i)} (h : e.val.2 = f.val.2) : e = f :=
  Subtype.ext (Prod.ext ((mem_filter.mp e.property).2.trans
    (mem_filter.mp f.property).2.symm) h)

/-- The sources data in the thirteen construction. -/
def sources (ht : Closed T) (a : Assignment T x) (i : Letter) : ↥(fiber T i) ↪ X where
  toFun e := atPath a e.val.2
  inj' e f he := same_edge (path_injective a (parent ht e) (parent ht f) he)

/-- The targets data in the thirteen construction. -/
def targets (a : Assignment T x) (i : Letter) : ↥(fiber T i) ↪ X where
  toFun e := atPath a (i::e.val.2)
  inj' e f he := same_edge (List.cons.inj (path_injective a
    (show valid T (i::e.val.2) from member e)
    (show valid T (i::f.val.2) from member f) he)).2

/-- The uniform condition `∀ e : ↥(fiber T i), s (atPath a e.val.2) = atPath a (i::e.val.2)`. -/
def fits (a : Assignment T x) (i : Letter) (s : Equiv.Perm X) : Prop :=
  ∀ e : ↥(fiber T i), s (atPath a e.val.2) = atPath a (i::e.val.2)

end
end Thirteen

end

-- ThreeDraws.lean
section

/-!
# Three independent draws from a permutation law

A prescription with an arbitrary finite index set is reindexed to an
ordered tuple. Its probability is controlled by a marginal of the given
law. Taking a product handles all three letters, including unused letters.
-/
open Finset LowDegree Law Law.Prob
namespace Thirteen
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

open scoped Classical in
/--
The uniform condition `∀ u v : Tuple X k, |(Fintype.card (Tuple X k) : ℝ) * p.imageMass u v -
1| ≤ (Fintype.card X : ℝ) ^ (-5 : ℝ)`.
-/
def Relative (p : Prob X) (k : ℕ) : Prop :=
  ∀ u v : Tuple X k, |(Fintype.card (Tuple X k) : ℝ) * p.imageMass u v - 1| ≤
    (Fintype.card X : ℝ) ^ (-5 : ℝ)

open scoped Classical in
/-- The product over `i` of `p.w (g i)`. -/
def draw (p : Prob X) (g : Letter → Equiv.Perm X) : ℝ := ∏ i, p.w (g i)

end
end Thirteen

end

-- WordCollision.lean
section

/-!
# Collision probability of two distinct words

A labelling by distinct points other than the root has a uniform lower
bound on its probability. At most one such labelling is realized by any
triple of permutations. When there is a collision, none can be realized.
-/
open Finset Law
namespace Thirteen
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {x : X} {T : Tree} {k r : ℕ}

open scoped Classical in
/-- The contribution given by `if ∀ i, fits a i (g i) then draw p g else 0`. -/
def contribution (p : Prob X) (a : Assignment T x) (g : Letter → Equiv.Perm X) : ℝ :=
  if ∀ i, fits a i (g i) then draw p g else 0

end
end Thirteen

end

-- LemmaThirteen.lean
section

/-!
# From the mixing law on a complement to four short generators

Theorem Thirteen.lemma_thirteen is the statement on a finite set.
Here we apply it to the output of Lemma 11. The four permutations
come from the original word ball and fix the same tuple, retaining
its lower bound on the number of images.
-/
open LowDegree _root_.BabaiDiameter.Complement Law Twelve Thirteen
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {j r U k : ℕ}

/-- The existence condition on four on complement used in the word ball argument. -/
def FourOnComplement (S : Finset (Equiv.Perm V)) (U j : ℕ) : Prop :=
  ∃ x : Tuple V j, Fintype.card (Tuple V j) < 2 * (Eleven.imagesOf S U x).card ∧
    ∃ L : List (Equiv.Perm V), L.length = 4 ∧
      (∀ g ∈ L, g ∈ ball S (2 * U) ∧ ∀ i, g (x i) = x i) ∧ Connected x L ∧
      ∀ a b : ↥(outside x), ∃ g : Equiv.Perm V,
        g ∈ Subgroup.closure {s | s ∈ L} ∧ g a.val = b.val

end WordBall

end

-- CentralDefs.lean
section

/-! # Short elements of the centralizer fixing a set pointwise -/
namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W : ℕ} {g h : Equiv.Perm V} {X Y : Finset V}

/--
The filtered set `(ball S (2 * W)).filter fun g => g * h = h * g ∧ ∀ z ∈ X, g z = z` used by
`Fourteen`.
-/
def central (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : Finset (Equiv.Perm V) :=
  (ball S (2 * W)).filter fun g => g * h = h * g ∧ ∀ z ∈ X, g z = z

theorem mem_central : g ∈ central S W h X ↔
    g ∈ ball S (2 * W) ∧ g * h = h * g ∧ ∀ z ∈ X, g z = z := mem_filter

/-- The restrictions given by `C.image (fun g z => g z.val)`. -/
def restrictions (C : Finset (Equiv.Perm V)) (U : Finset V) : Finset (↥U → V) :=
  C.image (fun g z => g z.val)

lemma central_anti (hx : X ⊆ Y) : central S W h Y ⊆ central S W h X := by
  intro g hg
  obtain ⟨hb, hc, hf⟩ := mem_central.mp hg
  exact mem_central.mpr ⟨hb, hc, fun z hz => hf z (hx hz)⟩

theorem central_fixed (hg : g ∈ central S W h X) (x : V) (hx : x ∈ fixed h) :
    g x ∈ fixed h := by
  have hc := (mem_central.mp hg).2.1
  have he : g (h x) = h (g x) := congrArg (fun a : Equiv.Perm V => a x) hc
  exact mem_filter.mpr ⟨mem_univ _, he.symm.trans (congrArg g (mem_filter.mp hx).2)⟩

end
end Fourteen

end

-- CentralCount.lean
section

/-!
# Counting restrictions of a short centralizer

Both counts use the same pointwise stabilizer of a single k-tuple.
Keeping its cardinality as an integer avoids any division by the
number of ordered tuples or by a fiber size.
-/

namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k ℓ : ℕ}

/-- The filtered set `(ball S (3 * W)).filter (fun g => ∀ i, g (p i) = p i)` used by `Fourteen`. -/
def fixers (S : Finset (Equiv.Perm V)) (W : ℕ) (p : Tuple V k) :=
  (ball S (3 * W)).filter (fun g => ∀ i, g (p i) = p i)

/-- Translate the stabilizer on the left by a representative for each
possible ordered image. The image determines the translate. -/
theorem fixer_count
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i) (p : Tuple V k) :
    (fixers S W p).card * (Fintype.card V).descFactorial k ≤ (ball S (4 * W)).card := by
  choose v hv he using ht p
  let A := fixers S W p
  let f : ↥A × Tuple V k → ↥(ball S (4 * W)) :=
    fun b => ⟨v b.2 * b.1.val, ball_mono (by omega : W + 3 * W ≤ 4 * W)
      (WordBall.mul_mem (hv _) (mem_filter.mp b.1.property).1)⟩
  have hval (b : ↥A × Tuple V k) (i : Fin k) : (f b).val (p i) = b.2 i := by
    change v b.2 (b.1.val (p i)) = _
    rw [(mem_filter.mp b.1.property).2 i, he]
  have hinj : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hxy : x = y := Function.Embedding.ext fun i =>
      (hval (a, x) i).symm.trans ((congrArg (fun z => z.val (p i)) h).trans (hval (b, y) i))
    subst y
    have hmul : v x * a.val = v x * b.val := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (mul_left_cancel hmul)) rfl
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, WordBall.label_card] at hc
  exact hc

omit [Fintype V] [DecidableEq V] in
/-- Equal conjugates give a quotient in the centralizer. -/
lemma commute {a b h : Equiv.Perm V}
    (he : a⁻¹ * (h * a) = b⁻¹ * (h * b)) : (a * b⁻¹) * h = h * (a * b⁻¹) := by
  suffices ((a * b⁻¹) * h) * b = (h * (a * b⁻¹)) * b from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [← he, mul_inv_cancel_left]

/-- Record the conjugate, and the quotient by a fixed representative
of that conjugate. Together these two entries recover v. -/
theorem lower_count {A : Type*} [Fintype A]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S W)
    (X : Finset V) (p : Tuple V k) (v : A → Equiv.Perm V)
    (hv : ∀ a, v a ∈ ball S W) (hinj : Function.Injective v)
    (hX : ∀ a, ∀ z ∈ X, v a z = z)
    (hf : ∀ a i, h (v a (p i)) = v a (p i)) :
    Fintype.card A ≤ (central S W h X).card * (fixers S W p).card := by
  let w (a : A) := (v a)⁻¹ * (h * v a)
  have hw (a : A) : w a ∈ fixers S W p := by
    refine mem_filter.mpr ⟨ball_mono (by omega : W + (W + W) ≤ 3 * W)
      (WordBall.mul_mem (inv_mem hs (hv a)) (WordBall.mul_mem hh (hv a))),?_⟩
    intro i
    change (v a).symm (h (v a (p i))) = _
    rw [hf, Equiv.symm_apply_apply]
  let Q := univ.image w
  have hex (q : ↥Q) : ∃ a, w a = q.val := by
    obtain ⟨a, _, ha⟩ := mem_image.mp q.property
    exact ⟨a, ha⟩
  choose rep hrep using hex
  let pick (a : A) : ↥Q := ⟨w a, mem_image_of_mem w (mem_univ a)⟩
  let u (a : A) := v (rep (pick a))
  have hcentral (a : A) : v a * (u a)⁻¹ ∈ central S W h X := by
    refine mem_central.mpr ⟨ball_mono (by omega : W + W ≤ 2 * W)
      (WordBall.mul_mem (hv a) (inv_mem hs (hv _))), commute (hrep (pick a)).symm,?_⟩
    intro z hz
    change v a ((u a).symm z) = z
    rw [show (u a).symm z = z from (u a).symm_apply_eq.mpr (hX _ z hz).symm, hX _ z hz]
  let code (a : A) : ↥(central S W h X) × ↥(fixers S W p) :=
    (⟨v a * (u a)⁻¹, hcentral a⟩, ⟨w a, hw a⟩)
  have hcode : Function.Injective code := by
    intro a b he
    have hw' : w a = w b := congrArg (fun c => c.2.val) he
    have hp : pick a = pick b := Subtype.ext hw'
    have heq : v a * (u a)⁻¹ = v b * (u b)⁻¹ := congrArg (fun c => c.1.val) he
    unfold u at heq
    rw [hp] at heq
    exact hinj (mul_right_cancel heq)
  have hc := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

/-- When a label determines the image of p, multiply on the left by
the inverse of a short representative for that image. The result fixes p. -/
theorem upper_count {B : Type*} [DecidableEq B]
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (p : Tuple V k) (C : Finset (Equiv.Perm V)) (hc : ∀ g ∈ C, g ∈ ball S (2 * W))
    (label : Equiv.Perm V → B)
    (hlabel : ∀ a ∈ C, ∀ b ∈ C, label a = label b → ∀ i, a (p i) = b (p i)) :
    C.card ≤ (C.image label).card * (fixers S W p).card := by
  let R := C.image label
  have hex (y : ↥R) : ∃ g ∈ ball S W,
      ∀ a ∈ C, label a = y.val → ∀ i, g (p i) = a (p i) := by
    obtain ⟨b, hb, he⟩ := mem_image.mp y.property
    obtain ⟨g, hg, hgp⟩ := ht p (onTuple k b p)
    exact ⟨g, hg, fun a ha hy i => (hgp i).trans (hlabel b hb a ha (he.trans hy.symm) i)⟩
  choose v hv he using hex
  let r (a : ↥C) : ↥R := ⟨label a.val, mem_image_of_mem label a.property⟩
  have hfix (a : ↥C) : (v (r a))⁻¹ * a.val ∈ fixers S W p := by
    refine mem_filter.mpr ⟨ball_mono (by omega : W + 2 * W ≤ 3 * W)
      (WordBall.mul_mem (inv_mem hs (hv _)) (hc _ a.property)),?_⟩
    intro i
    exact (v (r a)).symm_apply_eq.mpr (he (r a) a.val a.property rfl i).symm
  let code (a : ↥C) : ↥R × ↥(fixers S W p) :=
    (r a, ⟨(v (r a))⁻¹ * a.val, hfix a⟩)
  have hinj : Function.Injective code := by
    intro a b h
    have hr : r a = r b := congrArg Prod.fst h
    have hm : (v (r a))⁻¹ * a.val = (v (r b))⁻¹ * b.val := congrArg (fun z => z.2.val) h
    rw [hr] at hm
    exact Subtype.ext (mul_left_cancel hm)
  have hcount := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcount
  exact hcount

/-- The assemble data in the fourteen construction. -/
def assemble {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) : Tuple V k :=
  e.symm.toEmbedding.trans
    { toFun := Sum.elim Subtype.val (fun i => (z i).val)
      inj' := by
        rintro (x|i) (y|j) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · change x.val = (z j).val at h
          exact (hY _ (z j).property (h ▸ x.property)).elim
        · change (z i).val = y.val at h
          exact (hY _ (z i).property (h.symm ▸ y.property)).elim
        · exact congrArg Sum.inr (z.injective (Subtype.ext h)) }

omit [Fintype V] [DecidableEq V] in
theorem assemble_left {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) (x : ↥X) :
    assemble e hY z (e (.inl x)) = x.val := by
  change Sum.elim Subtype.val (fun i => (z i).val) (e.symm (e (.inl x))) = x.val
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem assemble_right {X Y : Finset V} (e : ↥X ⊕ Fin ℓ ≃ Fin k)
    (hY : ∀ y ∈ Y, y ∉ X) (z : Tuple ↥Y ℓ) (i : Fin ℓ) :
    assemble e hY z (e (.inr i)) = (z i).val := by
  change Sum.elim Subtype.val (fun i => (z i).val) (e.symm (e (.inr i))) = (z i).val
  rw [Equiv.symm_apply_apply]
  rfl

/-- The record given by `fun i => g (u i).val`. -/
def record {U : Finset V} (u : Tuple ↥U ℓ) (g : Equiv.Perm V) : Fin ℓ → V :=
  fun i => g (u i).val

omit [Fintype V] in
/-- The record counts restrictions to the chosen positions in U. -/
theorem record_bounds (C : Finset (Equiv.Perm V)) (U : Finset V)
    (u : Tuple ↥U ℓ) (hi : ∀ g ∈ C, ∀ a ∈ U, g a ∈ U) :
    (C.image (record u)).card ≤ U.card ^ ℓ ∧
    (C.image (record u)).card ≤ (restrictions C U).card := by
  constructor
  · let φ (z : Fin ℓ → ↥U) := fun i => (z i).val
    have hsub : C.image (record u) ⊆ univ.image φ := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun i => ⟨g (u i).val, hi g hg _ (u i).property⟩, mem_univ _, rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  · let ψ (a : ↥U → V) := fun i => a (u i)
    have hsub : C.image (record u) ⊆ (restrictions C U).image ψ := by
      intro y hy
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun a => g a.val, mem_image_of_mem _ hg, rfl⟩
    exact (card_le_card hsub).trans card_image_le

/-- In the notation of (18), M counts the distinct images of a fixed
ordered tuple of k − |X| points of U under the short centralizer. -/
theorem central_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S W)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (X U : Finset V) (hx : X ⊆ fixed h) (ha : X.card ≤ k)
    (hu : U ⊆ fixed h \ X) (hsize : k-X.card ≤ U.card)
    (hi : ∀ g ∈ central S W h X, ∀ a ∈ U, g a ∈ U) :
    ∃ M : ℕ, ((fixed h).card-X.card).descFactorial (k-X.card) *
        ((Fintype.card V).descFactorial k) ^ 2 ≤ M * (ball S (4 * W)).card ^ 2 ∧
      M ≤ U.card ^ (k-X.card) ∧ M ≤ (restrictions (central S W h X) U).card := by
  let l := k-X.card
  let C := central S W h X
  let Y := fixed h \ X
  let e : ↥X ⊕ Fin l ≃ Fin k := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    exact Nat.add_sub_of_le ha)
  obtain ⟨u⟩ : Nonempty (Tuple ↥U l) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hsize)
  have hU : ∀ y ∈ U, y ∉ X := fun _ hy => (mem_sdiff.mp (hu hy)).2
  have hY : ∀ y ∈ Y, y ∉ X := fun _ hy => (mem_sdiff.mp hy).2
  let p := assemble e hU u
  let q (z : Tuple ↥Y l) := assemble e hY z
  let M := (C.image (record u)).card
  refine ⟨M,?_, record_bounds C U u hi⟩
  choose v hv he using fun z => ht p (q z)
  have hleft (z : Tuple ↥Y l) (x : ↥X) : v z x.val = x.val := by
    have hh' := he z (e (.inl x))
    unfold p q at hh'
    rwa [assemble_left, assemble_left] at hh'
  have hright (z : Tuple ↥Y l) (i : Fin l) : v z (u i).val = (z i).val := by
    have hh' := he z (e (.inr i))
    unfold p q at hh'
    rwa [assemble_right, assemble_right] at hh'
  have hinj : Function.Injective v := by
    intro a b hab
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [← hright,← hright, hab]
  have hfix (z : Tuple ↥Y l) (i : Fin k) : h (v z (p i)) = v z (p i) := by
    rw [he]
    unfold q
    obtain ⟨x|a, rfl⟩ := e.surjective i
    · rw [assemble_left]
      exact (mem_filter.mp (hx x.property)).2
    · rw [assemble_right]
      exact (mem_filter.mp (mem_sdiff.mp (z a).property).1).2
  have hlo := lower_count hs h hh X p v hv hinj (fun z x hx => hleft z ⟨x, hx⟩) hfix
  rw [WordBall.label_card, Fintype.card_coe] at hlo
  have hycard : Y.card = (fixed h).card - X.card := card_sdiff_of_subset hx
  rw [hycard] at hlo
  have hup : C.card ≤ M * (fixers S W p).card := by
    refine upper_count hs ht p C (fun _ hg => (mem_central.mp hg).1) (record u) ?_
    intro a ha b hb hab i
    unfold p
    obtain ⟨x|j, rfl⟩ := e.surjective i
    · rw [assemble_left, (mem_central.mp ha).2.2 _ x.property,
        (mem_central.mp hb).2.2 _ x.property]
    · rw [assemble_right]
      exact congrFun hab j
  have hcard := fixer_count ht p
  calc
    _ ≤ (M * (fixers S W p).card * (fixers S W p).card) *
        ((Fintype.card V).descFactorial k) ^ 2 :=
      Nat.mul_le_mul_right _ (hlo.trans (Nat.mul_le_mul_right _ hup))
    _ = M * ((fixers S W p).card * (Fintype.card V).descFactorial k) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hcard 2)

end
end Fourteen

end

-- CentralNums.lean
section

/-!
# Counting restrictions and finding a large orbit

Only the last k factors of the two falling factorials enter the count.
For both factorials, replacing each factor by the last one costs at most
one ten-millionth per factor on the logarithmic scale.
-/

namespace Fourteen
open Real

lemma room {k n : ℕ} (hk : 100000000 ≤ k) (hn : k ^ 3 ≤ n) :
    10000001 * k ≤ n := by
  calc
    _ ≤ k * k := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ 2 := (sq _).symm
    _ ≤ k ^ 3 := pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide)
    _ ≤ n := hn

lemma log_gap {n k : ℕ} (hk : 100000000 ≤ k) (hn : k ^ 3 ≤ n) :
    log n - 1 / 10000000 ≤ log ((n-k : ℕ) : ℝ) := by
  have hs := room hk hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < ((n-k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (n : ℝ) / ((n-k : ℕ) : ℝ) ≤ 1 + 1 / 10000000 := by
    apply (div_le_iff₀ hd).mpr
    rw [Nat.cast_sub (show k ≤ n by omega)]
    have hs' : 10000001 * (k : ℝ) ≤ n := by exact_mod_cast hs
    linarith only [hs']
  have h := log_le_sub_one_of_pos (div_pos hn0 hd)
  rw [log_div hn0.ne' hd.ne'] at h
  linarith only [h, hr]

lemma fall_log (n k a : ℕ) (hk : 100000000 ≤ k) (hn : k ^ 3 ≤ n)
    (ha : a ≤ k) :
    ((k-a : ℕ) : ℝ) * (log n - 1 / 10000000) ≤ log ((n-a).descFactorial (k-a)) := by
  have hs := room hk hn
  have hd : 0 < ((n-k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n-k) ^ (k-a) ≤ (n-a).descFactorial (k-a) :=
    (Nat.pow_le_pow_left (show n-k ≤ n-a + 1-(k-a) by omega) _).trans
      (Nat.pow_sub_le_descFactorial (n-a) (k-a))
  have h : log (((n-k : ℕ) : ℝ) ^ (k-a)) ≤ log ((n-a).descFactorial (k-a)) :=
    log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [log_pow] at h
  exact (mul_le_mul_of_nonneg_left (log_gap hk hn) (Nat.cast_nonneg _)).trans h

theorem restriction_bound (n f k a B M : ℕ) (hk : 100000000 ≤ k)
    (hf : k ^ 3 ≤ f) (hfn : f ≤ n) (ha : 4 * a ≤ 3 * k) (hB : 0 < B)
    (hlog : Real.log B ≤ (k : ℝ) * Real.log n + (1 / 10000000 : ℝ) * k * Real.log f)
    (hcount : (f - a).descFactorial (k - a) * (n.descFactorial k) ^ 2 ≤ M * B ^ 2) :
    (f : ℝ) ^ (((k-a : ℕ) : ℝ) - (1 / 1000000 : ℝ) * k) ≤ M := by
  have hf' := room hk hf
  have hf0 : 0 < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF : 0 < (f-a).descFactorial (k-a) := Nat.descFactorial_pos.mpr (by omega)
  have hN : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  have hM : 0 < M := by
    by_contra! h
    have hp := (Nat.mul_pos hF (pow_pos hN 2)).trans_le hcount
    rw [show M = 0 by omega, zero_mul] at hp
    exact lt_irrefl _ hp
  have hc : log (((f-a).descFactorial (k-a) : ℝ) * (n.descFactorial k : ℝ) ^ 2) ≤
      log ((M : ℝ) * (B : ℝ) ^ 2) := log_le_log (by positivity) (by exact_mod_cast hcount)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_ofNat] at hc
  have h₁ := fall_log f k a hk hf (by omega)
  have h₂ := fall_log n k 0 hk (hf.trans hfn) (Nat.zero_le _)
  rw [Nat.sub_zero, Nat.sub_zero] at h₂
  have hflog : 1 ≤ log f := (le_log_iff_exp_le hf0).mpr
    (exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ f by omega)))
  have hlarge := mul_le_mul_of_nonneg_left hflog (Nat.cast_nonneg k)
  have hka : ((k-a : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [rpow_def_of_pos hf0]
  apply (le_log_iff_exp_le (Nat.cast_pos.mpr hM)).mp
  linarith only [hc, h₁, h₂, hlog, hlarge, hka, Nat.cast_nonneg (α := ℝ) k]

theorem large_orbit (f k a u M : ℕ) (hk : 100000000 ≤ k) (hf : k ^ 3 ≤ f)
    (ha : 4 * a ≤ 3 * k)
    (hM : (f : ℝ) ^ (((k - a : ℕ) : ℝ) - (1 / 1000000 : ℝ) * k) ≤ M)
    (hu : M ≤ u ^ (k - a)) :
    (f : ℝ) ^ ((9999 : ℝ) / 10000) ≤ u := by
  have hs := room hk hf
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have hka : (k : ℝ) ≤ 4 * ((k-a : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 4 * (k-a) by omega)
  apply le_of_pow_le_pow_left₀ (show k-a ≠ 0 by omega) (Nat.cast_nonneg _)
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  refine (rpow_le_rpow_of_exponent_le hf1 ?_).trans (hM.trans ?_)
  · linarith only [hka, Nat.cast_nonneg (α := ℝ) (k-a)]
  · exact_mod_cast hu

theorem large_image (f k a u M : ℕ) (hk : 100000000 ≤ k) (hf : k ^ 3 ≤ f)
    (ha : 100000 * a ≤ k) (huf : u ≤ f)
    (hM : (f : ℝ) ^ (((k - a : ℕ) : ℝ) - (1 / 1000000 : ℝ) * k) ≤ M) :
    (u : ℝ) ^ ((9998 : ℝ) / 10000 * k) ≤ M := by
  have hs := room hk hf
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have ha' : 100000 * (a : ℝ) ≤ k := by exact_mod_cast ha
  refine (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr huf) (by positivity)).trans
    ((rpow_le_rpow_of_exponent_le hf1 ?_).trans hM)
  rw [Nat.cast_sub (show a ≤ k by omega)]
  linarith only [ha', Nat.cast_nonneg (α := ℝ) k]

end Fourteen

end

-- InducedAction.lean
section

/-!
# Induced permutations on an invariant subset

On a finite invariant subset each generator restricts to a bijection.
Restrictions of products and inverses therefore remain in the subgroup
generated by the induced permutations.
-/

namespace Fourteen
open Finset LowDegree

variable {V : Type*}

lemma generated_restriction (C : Finset (Equiv.Perm V)) (Y : Finset V)
    (P : Finset (Equiv.Perm ↥Y))
    (hgen : ∀ g ∈ C, ∃ s ∈ P, ∀ y : ↥Y, (s y).val = g y.val)
    (g : Equiv.Perm V) (hg : g ∈ Subgroup.closure (C : Set (Equiv.Perm V))) :
    ∃ s ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)), ∀ y : ↥Y, (s y).val = g y.val := by
  let G := Subgroup.closure (P : Set (Equiv.Perm ↥Y))
  refine Subgroup.closure_induction
    (p := fun a _ => ∃ s ∈ G, ∀ y : ↥Y, (s y).val = a y.val) ?_ ?_ ?_ ?_ hg
  · intro a ha
    obtain ⟨s, hs, he⟩ := hgen a ha
    exact ⟨s, Subgroup.subset_closure hs, he⟩
  · exact ⟨1, G.one_mem, fun _ => rfl⟩
  · rintro a b _ _ ⟨s, hs, he⟩ ⟨t, ht, hf⟩
    refine ⟨s * t, G.mul_mem hs ht, fun y => ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he, hf]
  · rintro a _ ⟨s, hs, he⟩
    refine ⟨s⁻¹, G.inv_mem hs, fun y => ?_⟩
    apply a.injective
    change a (s.symm y).val = a (a.symm y.val)
    rw [← he, s.apply_symm_apply, a.apply_symm_apply]

theorem induced_action [Finite V] [DecidableEq V] (C : Finset (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ C, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (C : Set (Equiv.Perm V)),
      ∀ i, g (p i).val = (q i).val) :
    ∃ P : Finset (Equiv.Perm ↥Y),
      (∀ s, s ∈ P ↔ ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val) ∧
      P.card = (restrictions C Y).card ∧
      ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
        ∀ i, g (p i) = q i := by
  classical
  let := Fintype.ofFinite V
  let P := univ.filter (fun s : Equiv.Perm ↥Y => ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val)
  have hP (s : Equiv.Perm ↥Y) : s ∈ P ↔ ∃ g ∈ C, ∀ y : ↥Y, (s y).val = g y.val := by
    simp only [P, mem_filter, mem_univ, true_and]
  have hgen (g : Equiv.Perm V) (hg : g ∈ C) : ∃ s ∈ P, ∀ y : ↥Y, (s y).val = g y.val := by
    let f : ↥Y → ↥Y := fun y => ⟨g y.val, hp g hg y.val y.property⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (g.injective (congrArg Subtype.val
      he))
    let s := Equiv.ofBijective f hi.bijective_of_finite
    exact ⟨s, (hP s).mpr ⟨g, hg, fun _ => rfl⟩, fun _ => rfl⟩
  refine ⟨P, hP,?_,?_⟩
  · let R : Equiv.Perm ↥Y → (↥Y → V) := fun s y => (s y).val
    have hi : Function.Injective R := by
      intro s t he
      exact Equiv.ext (fun y => Subtype.ext (congrFun he y))
    have him : P.image R = restrictions C Y := by
      ext f
      constructor
      · intro hf
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hf
        obtain ⟨g, hg, he⟩ := (hP s).mp hs
        exact mem_image.mpr ⟨g, hg, (funext he).symm⟩
      · intro hf
        obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
        obtain ⟨s, hs, he⟩ := hgen g hg
        exact mem_image.mpr ⟨s, hs, funext he⟩
    rw [← him, card_image_of_injective _ hi]
  · intro p q
    obtain ⟨g, hg, he⟩ := ht p q
    obtain ⟨s, hs, hf⟩ := generated_restriction C Y P hgen g hg
    exact ⟨s, hs, fun i => Subtype.ext ((hf (p i)).trans (he i))⟩

end Fourteen

end

-- PinAction.lean
section

/-!
# Pointwise stabilizers and transitivity on tuples

An action can be tested one coordinate at a time. In the induction the
set of already matched images has at most eight elements.
-/
namespace Fourteen
open Finset LowDegree
noncomputable section
variable {V : Type*} [DecidableEq V] {X Y Z : Finset V}
    {G : Subgroup (Equiv.Perm V)}

/-- The pin data in the fourteen construction. -/
def pin (G : Subgroup (Equiv.Perm V)) (Z : Finset V) : Subgroup (Equiv.Perm V) where
  carrier := {g | g ∈ G ∧ ∀ a ∈ Z, g a = a}
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨G.mul_mem hg hh, fun a ha => ?_⟩
    rw [Equiv.Perm.mul_apply, hh' _ ha, hg' _ ha]
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨G.inv_mem hg, fun a ha => ?_⟩
    exact g.symm_apply_eq.mpr (hg' _ ha).symm

omit [DecidableEq V] in
lemma mem_pin {g : Equiv.Perm V} : g ∈ pin G Z ↔ g ∈ G ∧ ∀ a ∈ Z, g a = a := Iff.rfl

/-- The uniform condition `∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y`. -/
def invariant (G : Subgroup (Equiv.Perm V)) (Y : Finset V) : Prop :=
  ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y

/-- The uniform condition `∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b`. -/
def moves (G : Subgroup (Equiv.Perm V)) (Y : Finset V) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b

lemma pin_invariant (hy : invariant G Y) (Z : Finset V) :
    invariant (pin G Z) (Y \ Z) := by
  intro g hg a ha
  obtain ⟨hg, hz⟩ := mem_pin.mp hg
  obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨hy _ hg _ ha, fun h => hn (g.injective (hz (g a) h) ▸ h)⟩

lemma invariant_diff (hy : invariant G Y) (hz : invariant G Z) : invariant G (Y \ Z) := by
  intro g hg a ha
  obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨hy _ hg _ ha, fun h => hn ?_⟩
  simpa only [show g⁻¹ (g a) = a from g.symm_apply_apply a] using hz g⁻¹ (G.inv_mem hg) (g a) h

lemma split_action (hy : invariant G Y) (ht : ¬ moves G Y) :
    ∃ A : Finset V, A ⊆ Y ∧ A.Nonempty ∧ (Y \ A).Nonempty ∧ invariant G A := by
  classical
  unfold moves at ht
  push Not at ht
  obtain ⟨x, hx, y, hy', hne⟩ := ht
  let A := Y.filter fun z => ∃ g ∈ G, g x = z
  refine ⟨A, filter_subset _ _, ⟨x, mem_filter.mpr ⟨hx, 1, G.one_mem, rfl⟩⟩,
    ⟨y, mem_sdiff.mpr ⟨hy',?_⟩⟩,?_⟩
  · intro h
    obtain ⟨g, hg, he⟩ := (mem_filter.mp h).2
    exact hne g hg he
  · intro g hg z hz
    obtain ⟨hz, h, hh, rfl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hy _ hg _ hz, g * h, G.mul_mem hg hh, rfl⟩

omit [DecidableEq V] in
lemma small_piece (hy : invariant G Y) (ht : ¬ moves G Y) :
    ∃ A : Finset V, A ⊆ Y ∧ A.Nonempty ∧ 2 * A.card ≤ Y.card ∧ invariant G A := by
  classical
  obtain ⟨A, hs, ha, hb, hi⟩ := split_action hy ht
  by_cases h : 2 * A.card ≤ Y.card
  · exact ⟨A, hs, ha, h, hi⟩
  · refine ⟨Y \ A, sdiff_subset, hb,?_, invariant_diff hy hi⟩
    rw [card_sdiff_of_subset hs]
    omega

/-- Match a tuple by moving one coordinate at a time in the stabilizer
of the coordinates already matched. -/
theorem nine_of_pin (hy : invariant G Y)
    (ht : ∀ Z ⊆ Y, Z.card ≤ 8 → moves (pin G Z) (Y \ Z))
    (p q : Tuple ↥Y 9) :
    ∃ g ∈ G, ∀ i, g (p i).val = (q i).val := by
  have aux (s : Finset (Fin 9)) : ∃ g ∈ G, ∀ i ∈ s, g (p i).val = (q i).val := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, G.one_mem, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg, he⟩ := ih
      let Z := s.image fun j => (q j).val
      have hz : Z ⊆ Y := by
        intro a ha
        obtain ⟨j, _, rfl⟩ := mem_image.mp ha
        exact (q j).property
      have hn : Z.card ≤ 8 := by
        have hs := card_le_univ (insert i s)
        rw [card_insert_of_notMem hi, Fintype.card_fin] at hs
        exact card_image_le.trans (by omega)
      have ha : g (p i).val ∈ Y \ Z := by
        refine mem_sdiff.mpr ⟨hy g hg _ (p i).property,?_⟩
        intro h
        obtain ⟨j, hj, hj'⟩ := mem_image.mp h
        have hji := p.injective (Subtype.ext (g.injective ((he j hj).trans hj')))
        exact hi (hji ▸ hj)
      have hb : (q i).val ∈ Y \ Z := by
        refine mem_sdiff.mpr ⟨(q i).property,?_⟩
        intro h
        obtain ⟨j, hj, hj'⟩ := mem_image.mp h
        exact hi (q.injective (Subtype.ext hj') ▸ hj)
      obtain ⟨u, hu, hu'⟩ := ht Z hz hn _ ha _ hb
      obtain ⟨hu, hfix⟩ := mem_pin.mp hu
      refine ⟨u * g, G.mul_mem hu hg,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact hu'
      · rw [Equiv.Perm.mul_apply, he j h, hfix _ (mem_image_of_mem _ h)]
  obtain ⟨g, hg, he⟩ := aux univ
  exact ⟨g, hg, fun i => he i (mem_univ _)⟩

end
end Fourteen

end

-- SmallOrbit.lean
section

/-!
# Enlarging a small orbit of a point stabilizer

Choose a second point v in B. Transitivity lets us place disjoint copies
of the pair (u,v). Each first point forces the corresponding translate
of B to be preserved. The second points give a lower bound on the size
of the union even after removing all the first points.
-/

open Finset
namespace Fourteen

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Each of the two points has a uniform image in Y. Thus some translate
misses D in both coordinates whenever D occupies less than half of Y. -/
theorem avoid_pair [Finite V] (G : Subgroup (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b)
    {u v : V} (hu : u ∈ Y) (hv : v ∈ Y)
    (D : Finset V) (hD : D ⊆ Y) (hsmall : 2 * D.card < Y.card) :
    ∃ g ∈ G, g u ∉ D ∧ g v ∉ D := by
  classical
  let := Fintype.ofFinite V
  let f (z : V) : ℝ := if z ∈ D then 1 else 0
  have hsum (a : V) (ha : a ∈ Y) :
      (∑ g : G, f (g.val a)) = (Fintype.card G : ℝ) * (D.card / (Y.card : ℝ)) := by
    let act (g : G) : ↥Y := ⟨g.val a, hp _ g.property a ha⟩
    have hbal : Conjugation.Balanced act := by
      intro b c
      obtain ⟨h, hh, he⟩ := ht b.val b.property c.val c.property
      refine ⟨Equiv.mulLeft (⟨h, hh⟩ : G), fun g => ?_⟩
      constructor
      · intro hgb
        exact Subtype.ext ((congrArg h (congrArg Subtype.val hgb)).trans he)
      · intro hgc
        exact Subtype.ext (h.injective ((congrArg Subtype.val hgc).trans he.symm))
    have hs : (∑ z : ↥Y, f z.val) = (D.card : ℝ) := by
      rw [univ_eq_attach, sum_attach]
      simp only [f, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hD,
        sum_const, nsmul_eq_mul, mul_one]
    have h := Conjugation.sum_balanced hbal (fun z => f z.val)
    rw [hs, Fintype.card_coe] at h
    exact h
  by_contra! hall
  have hbad : (∑ _g : G, (1 : ℝ)) ≤ ∑ g : G, (f (g.val u) + f (g.val v)) := by
    apply sum_le_sum
    intro g _
    by_cases h : g.val u ∈ D
    · unfold f
      rw [ite_eq_left h]
      split <;> norm_num
    · have h' : g.val v ∈ D := hall g.val g.property h
      simp [f, h, h']
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib,
      hsum u hu, hsum v hv] at hbad
  have hG : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨u, hu⟩)
  have hsize : 2 * (D.card : ℝ) < Y.card := by exact_mod_cast hsmall
  have hhalf : (D.card : ℝ) / Y.card < 1 / 2 := (div_lt_iff₀ hY).mpr (by linarith)
  linarith only [hbad, mul_lt_mul_of_pos_left hhalf hG]

omit [Fintype V] in
/-- A translate of B is preserved by every element fixing the translated
base point. -/
theorem stable_image (G : Subgroup (Equiv.Perm V)) (u : V) (B : Finset V)
    (hi : ∀ g ∈ G, g u = u → ∀ a ∈ B, g a ∈ B)
    {g k : Equiv.Perm V} (hg : g ∈ G) (hk : k ∈ G) (hfix : k (g u) = g u)
    {z : V} (hz : z ∈ B.image g) : k z ∈ B.image g := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  have hbase : (g⁻¹ * (k * g)) u = u := by
    change g.symm (k (g u)) = u
    rw [hfix, Equiv.symm_apply_apply]
  have hmem := hi _ (G.mul_mem (G.inv_mem hg) (G.mul_mem hk hg)) hbase a ha
  exact mem_image.mpr ⟨_, hmem, g.apply_symm_apply (k (g a))⟩

omit [Fintype V] in
theorem amplify [Finite V] (G : Subgroup (Equiv.Perm V)) (Y : Finset V)
    (hp : ∀ g ∈ G, ∀ a ∈ Y, g a ∈ Y)
    (ht : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g ∈ G, g a = b)
    (u : V) (hu : u ∈ Y) (B : Finset V) (hb : B.Nonempty)
    (hsub : B ⊆ Y.erase u)
    (hi : ∀ g ∈ G, g u = u → ∀ a ∈ B, g a ∈ B)
    (m : ℕ) (hn : 4 * m < Y.card) :
    ∃ A U : Finset V, A ⊆ Y ∧ A.card = m ∧ U ⊆ Y \ A ∧ m ≤ U.card ∧
      U.card ≤ m * B.card ∧ ∀ g ∈ G, (∀ a ∈ A, g a = a) → ∀ z ∈ U, g z ∈ U := by
  let := Fintype.ofFinite V
  induction m with
  | zero => exact ⟨∅,∅, by simp⟩
  | succ m ih =>
    obtain ⟨A, U, hA, hAc, hU, hlower, hupper, hstable⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := hb
    obtain ⟨hne, hvY⟩ := mem_erase.mp (hsub hv)
    -- Keep just m witnesses to the old lower bound.
    obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq hlower
    have hDY : D ⊆ Y := fun _ hz => (mem_sdiff.mp (hU (hD hz))).1
    have hsize : 2 * (A ∪ D).card < Y.card := by
      have hsum := card_union_le A D
      omega
    obtain ⟨g, hg, htail, hhead⟩ :=
      avoid_pair G Y hp ht hu hvY (A ∪ D) (union_subset hA hDY) hsize
    have hgu : g u ∉ A := fun h => htail (mem_union_left _ h)
    have hgv : g v ∉ D := fun h => hhead (mem_union_right _ h)
    let A' := insert (g u) A
    let U' := (U ∪ B.image g) \ A'
    have hUY : U ∪ B.image g ⊆ Y := by
      apply union_subset
      · exact fun _ hz => (mem_sdiff.mp (hU hz)).1
      · intro z hz
        obtain ⟨b, hb', rfl⟩ := mem_image.mp hz
        exact hp g hg b (mem_erase.mp (hsub hb')).2
    refine ⟨A', U', insert_subset (hp g hg u hu) hA,?_,?_,?_,?_,?_⟩
    · unfold A'
      rw [card_insert_of_notMem hgu, hAc]
    · intro z hz
      exact mem_sdiff.mpr ⟨hUY (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
    · have hincl : insert (g v) D ⊆ U' := by
        apply insert_subset
        · refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem g hv),?_⟩
          intro h
          rcases mem_insert.mp h with he | ha
          · exact hne (g.injective he)
          · exact hhead (mem_union_left _ ha)
        · intro z hz
          refine mem_sdiff.mpr ⟨mem_union_left _ (hD hz),?_⟩
          intro h
          rcases mem_insert.mp h with he | ha
          · exact htail (mem_union_right _ (he ▸ hz))
          · exact (mem_sdiff.mp (hU (hD hz))).2 ha
      have hc := card_le_card hincl
      rwa [card_insert_of_notMem hgv, hDc] at hc
    · rw [Nat.succ_mul]
      exact (card_le_card (sdiff_subset : U' ⊆ U ∪ B.image g)).trans
        ((card_union_le _ _).trans (Nat.add_le_add hupper card_image_le))
    · intro k hk hfix z hz
      obtain ⟨hzU, hzA⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · rcases mem_union.mp hzU with h | h
        · exact mem_union_left _ (hstable k hk (fun a ha => hfix a (mem_insert_of_mem ha)) z h)
        · exact mem_union_right _
            (stable_image G u B hi hg hk (hfix _ (mem_insert_self _ _)) h)
      · intro h
        have he : k z = z := k.injective (hfix _ h)
        exact hzA (he ▸ h)

end Fourteen

end

-- MinimumCost.lean
section

/-!
# Minimizing the cost of an invariant set

The weight of one further fixed point is two. This lets us halve the
invariant set at the cost of fixing at most eight more points.
-/
namespace Fourteen
open Finset
noncomputable section

/-- The cost given by `2 ^ a * n ^ 9`. -/
def cost (a n : ℕ) := 2 ^ a * n ^ 9

lemma cost_smaller {a n m : ℕ} (h : m < n) : cost a m < cost a n :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 9 ≠ 0)) (by positivity)

lemma cost_half {a b n m : ℕ} (hn : 0 < n) (hb : b ≤ a + 8) (h : 2 * m ≤ n) :
    cost b m < cost a n := by
  by_cases hm : m = 0
  · subst m
    change 0 < 2 ^ a * n ^ 9
    positivity
  calc
    cost b m ≤ 2 ^ (a + 8) * m ^ 9 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    _ < 2 ^ (a + 9) * m ^ 9 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) (by positivity)
    _ = 2 ^ a * (2 * m) ^ 9 := by rw [pow_add, mul_pow, mul_assoc]
    _ ≤ cost a n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma cost_size (a n f k : ℕ) (hn : 1 ≤ n) (hf : 1 ≤ f)
    (h : cost a n ≤ cost 0 f) (hk : 100000000 * Real.log f ≤ (k : ℝ)) :
    (a : ℝ) ≤ 1000 * Real.log f ∧ 100000 * a ≤ k := by
  have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hlog := Real.log_nonneg hf'
  have hnat : 2 ^ a ≤ f ^ 9 := by
    have ha : 2 ^ a ≤ cost a n := Nat.le_mul_of_pos_right _ (by positivity)
    simpa [cost] using ha.trans h
  have hreal : (2 : ℝ) ^ a ≤ (f : ℝ) ^ 9 := by exact_mod_cast hnat
  have ht := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at ht
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hb
    linarith only [hb]
  have ha : (a : ℝ) ≤ 1000 * Real.log f := by
    push_cast at ht
    linarith only [hlog, ht, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)]
  exact ⟨ha, by exact_mod_cast (show (100000 : ℝ) * a ≤ k by linarith only [ha, hk])⟩

lemma cube_bound (k f : ℕ) (hf : (k : ℝ) ≤ (f : ℝ) ^ ((1 : ℝ) / 3)) : k ^ 3 ≤ f := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg k) hf 3
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg f),
    show (1 : ℝ) / 3 * (↑(3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact_mod_cast h

lemma gap_size (k f : ℕ) (hk : 100000000 ≤ k) (hf : k ^ 3 ≤ f) :
    (k : ℝ) ^ 2 < (f : ℝ) ^ ((9999 : ℝ) / 10000) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  calc
    (k : ℝ) ^ 2 = (k : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ < (k : ℝ) ^ (((3 : ℕ) : ℝ) * ((9999 : ℝ) / 10000)) :=
      Real.rpow_lt_rpow_of_exponent_lt hk' (by norm_num)
    _ = ((k : ℝ) ^ 3) ^ ((9999 : ℝ) / 10000) := by
      rw [Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast]
    _ ≤ (f : ℝ) ^ ((9999 : ℝ) / 10000) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hf) (by norm_num)

theorem minimize {V : Type*} [Finite V]
    (P : Finset V → Finset V → Prop) (F : Finset V) (h : P ∅ F) :
    ∃ X Y, P X Y ∧ ∀ A B, P A B → cost X.card Y.card ≤ cost A.card B.card := by
  classical
  let := Fintype.ofFinite V
  let s := (univ : Finset (Finset V × Finset V)).filter (fun q => P q.1 q.2)
  obtain ⟨⟨X, Y⟩, hm, hmin⟩ := exists_min_image s
    (fun q => cost q.1.card q.2.card) ⟨(∅, F), mem_filter.mpr ⟨mem_univ _, h⟩⟩
  exact ⟨X, Y, (mem_filter.mp hm).2, fun A B hp => hmin (A, B) (mem_filter.mpr ⟨mem_univ _, hp⟩)⟩

end
end Fourteen

end

end BabaiDiameter

namespace BabaiDiameter

-- OrbitGap.lean
section

/-!
# The small orbit obstruction

When the stabilizer of Z is transitive, a nonempty invariant set of
size less than k after fixing one more point would produce an invariant
set of intermediate size after fixing about k/2 more points.
-/
namespace Fourteen
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : Finset V → Subgroup (Equiv.Perm V)} {X Y Z F : Finset V} {k : ℕ}

/-- Fixing more points may also shrink the generating set. -/
def descends (J : Finset V → Subgroup (Equiv.Perm V)) : Prop :=
  ∀ X T, J (X ∪ T) ≤ pin (J X) T

/--
The uniform condition `∀ X ⊆ F, 4 * X.card ≤ 3 * k → ∀ U ⊆ F \ X, k-X.card ≤ U.card →
invariant (J X) U → k ^ 2 < U.card`.
-/
def gap (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ) : Prop :=
  ∀ X ⊆ F, 4 * X.card ≤ 3 * k → ∀ U ⊆ F \ X, k-X.card ≤ U.card →
    invariant (J X) U → k ^ 2 < U.card

omit [Fintype V] in
lemma pin_union {G : Subgroup (Equiv.Perm V)} :
    pin G (X ∪ Z) ≤ pin (pin G X) Z := by
  intro g hg
  obtain ⟨h, hf⟩ := mem_pin.mp hg
  exact mem_pin.mpr ⟨mem_pin.mpr ⟨h, fun a ha => hf a (mem_union_left _ ha)⟩,
    fun a ha => hf a (mem_union_right _ ha)⟩

omit [Fintype V] in
lemma rem_subset {T U : Finset V} (hy : Y ⊆ F \ X) (hu : U ⊆ Y \ T) :
    U ⊆ F \ (X ∪ T) := by
  intro z hz
  obtain ⟨ha, hb⟩ := mem_sdiff.mp (hu hz)
  obtain ⟨hc, hd⟩ := mem_sdiff.mp (hy ha)
  exact mem_sdiff.mpr ⟨hc, fun h => (mem_union.mp h).elim hd hb⟩

omit [Fintype V] in
theorem exclude_small [Finite V] (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (hx : X ⊆ F) (ha : 100000 * X.card ≤ k) (hy : Y ⊆ F \ X)
    (hn : k ^ 2 < Y.card) (hi : invariant (J X) Y) (hz : Z ⊆ Y) (hs : Z.card ≤ 7)
    (ht : moves (pin (J X) Z) (Y \ Z))
    (u : V) (hu : u ∈ Y \ Z) (B : Finset V) (hb : B.Nonempty)
    (hsub : B ⊆ (Y \ Z).erase u)
    (hstab : ∀ g ∈ pin (J X) Z, g u = u → ∀ a ∈ B, g a ∈ B) :
    k ≤ B.card := by
  let := Fintype.ofFinite V
  by_contra! hsmall
  let m := (k + 1) / 2
  have hroom : 4 * m < (Y \ Z).card := by
    rw [card_sdiff_of_subset hz]
    have hsq : 100 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
    unfold m
    omega
  obtain ⟨A, U, hA, hc, hU, hl, hh, hpres⟩ :=
    amplify _ _ (pin_invariant hi Z) ht u hu B hb hsub hstab m hroom
  let T := Z ∪ A
  have hty : T ⊆ Y := union_subset hz (hA.trans sdiff_subset)
  have hxf : X ∪ T ⊆ F := union_subset hx (hty.trans (hy.trans sdiff_subset))
  have hA' : A ⊆ X ∪ T := subset_union_right.trans subset_union_right
  have hm : m ≤ (X ∪ T).card := hc ▸ card_le_card hA'
  have hcap : 4 * (X ∪ T).card ≤ 3 * k := by
    have hu' := card_union_le X T
    have ht' : T.card ≤ Z.card + A.card := card_union_le _ _
    unfold m at hc
    omega
  have hsU : U ⊆ Y \ T := by
    intro x h
    obtain ⟨hyz, hna⟩ := mem_sdiff.mp (hU h)
    obtain ⟨hy', hnz⟩ := mem_sdiff.mp hyz
    exact mem_sdiff.mpr ⟨hy', fun h => (mem_union.mp h).elim hnz hna⟩
  have hlow : k - (X ∪ T).card ≤ U.card := by
    unfold m at hm hl
    omega
  have hp : invariant (J (X ∪ T)) U := by
    intro g hg
    obtain ⟨hg', hfix⟩ := mem_pin.mp (pin_union (X:=Z) (Z:=A) (hj X T hg))
    exact hpres g hg' hfix
  have hbad := hgap (X ∪ T) hxf hcap U (rem_subset hy hsU) hlow hp
  have hm' : m ≤ k := by unfold m; omega
  exact hbad.not_ge (hh.trans ((Nat.mul_le_mul hm' hsmall.le).trans_eq (sq k).symm))

end
end Fourteen

end

-- MinTransitive.lean
section

/-!
# Nine-transitivity at a minimum

If the action splits, the larger of two complementary invariant pieces
is admissible and shrinks Y. After fixing a positive number of points
we use the smaller piece instead. The orbit gap makes it admissible,
and halving Y pays for the extra points in X.
-/
namespace Fourteen
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : Finset V → Subgroup (Equiv.Perm V)} {X Y F : Finset V} {k : ℕ}

/--
The eligible given by `X ⊆ F ∧ 4 * X.card ≤ 3 * k ∧ Y ⊆ F \ X ∧ k ≤ Y.card ∧ invariant (J X)
Y`.
-/
def eligible (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ)
    (X Y : Finset V) : Prop :=
  X ⊆ F ∧ 4 * X.card ≤ 3 * k ∧ Y ⊆ F \ X ∧ k ≤ Y.card ∧ invariant (J X) Y

/-- The uniform condition `∀ A B, eligible J F k A B → cost X.card Y.card ≤ cost A.card B.card`. -/
def optimal (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ)
    (X Y : Finset V) : Prop :=
  ∀ A B, eligible J F k A B → cost X.card Y.card ≤ cost A.card B.card

omit [Fintype V] in
theorem minimal_moves (he : eligible J F k X Y) (hm : optimal J F k X Y)
    (hn : 2 * k ≤ Y.card) : moves (J X) Y := by
  obtain ⟨hx, ha, hy, _, hi⟩ := he
  by_contra h
  obtain ⟨A, hs, hA, hB, hst⟩ := split_action hi h
  have heq := card_sdiff_of_subset hs
  have hpos := card_pos.mpr hA
  have hpos' := card_pos.mpr hB
  by_cases hl : k ≤ A.card
  · exact (cost_smaller (a:=X.card) (show A.card < Y.card by omega)).not_ge
      (hm X A ⟨hx, ha, hs.trans hy, hl, hst⟩)
  · exact (cost_smaller (a:=X.card) (show (Y \ A).card < Y.card by omega)).not_ge
      (hm X (Y \ A) ⟨hx, ha, sdiff_subset.trans hy, by omega, invariant_diff hi hst⟩)

omit [Fintype V] in
/-- Every stabilizer of at most eight points is transitive on the rest. -/
theorem minimal_pin [Finite V] (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (he : eligible J F k X Y) (hm : optimal J F k X Y) (ha : 100000 * X.card ≤ k)
    (T : Finset V) (hT : T ⊆ Y) (hs : T.card ≤ 8) :
    moves (pin (J X) T) (Y \ T) := by
  let := Fintype.ofFinite V
  have hn := hgap X he.1 he.2.1 Y he.2.2.1
    ((Nat.sub_le _ _).trans he.2.2.2.1) he.2.2.2.2
  have hbig : 2 * k ≤ Y.card :=
    (Nat.mul_le_mul_right _ (show 2 ≤ k by omega)).trans ((sq k).symm.le.trans hn.le)
  induction T using Finset.induction_on with
  | empty =>
    rw [sdiff_empty]
    intro a ha b hb
    obtain ⟨g, hg, hg'⟩ := minimal_moves he hm hbig a ha b hb
    exact ⟨g, mem_pin.mpr ⟨hg, by simp⟩, hg'⟩
  | @insert u Z hu ih =>
    obtain ⟨huy, hz⟩ := insert_subset_iff.mp hT
    have hcard : Z.card ≤ 7 := by rw [card_insert_of_notMem hu] at hs; omega
    have ht := ih hz (by omega)
    obtain ⟨hx, _, hy, _, hi⟩ := he
    by_contra h
    obtain ⟨B, hsub, hB, hhalf, hI⟩ := small_piece (pin_invariant hi (insert u Z)) h
    have hsu : B ⊆ (Y \ Z).erase u := by
      intro a ha'
      obtain ⟨hay, han⟩ := mem_sdiff.mp (hsub ha')
      exact mem_erase.mpr ⟨fun h => han (mem_insert.mpr (Or.inl h)),
        mem_sdiff.mpr ⟨hay, fun h => han (mem_insert.mpr (Or.inr h))⟩⟩
    have hb : k ≤ B.card := by
      apply exclude_small hj hgap hk hx ha hy hn hi hz hcard ht u
        (mem_sdiff.mpr ⟨huy, hu⟩) B hB hsu
      intro g hg hu'
      obtain ⟨hg, hg'⟩ := mem_pin.mp hg
      refine hI g (mem_pin.mpr ⟨hg,?_⟩)
      intro a h
      rcases mem_insert.mp h with rfl|hm'
      · exact hu'
      · exact hg' a hm'
    have hcap := card_union_le X (insert u Z)
    have hey : eligible J F k (X ∪ insert u Z) B :=
      ⟨union_subset hx (hT.trans (hy.trans sdiff_subset)), by omega, rem_subset hy hsub,
        hb, fun g hg => hI g (hj _ _ hg)⟩
    have hhalf' : 2 * B.card ≤ Y.card := hhalf.trans (card_le_card sdiff_subset)
    exact (cost_half (a:=X.card) (b:=(X ∪ insert u Z).card)
      (by omega : 0 < Y.card) (by omega) hhalf').not_ge (hm _ _ hey)

omit [Fintype V] in
theorem nine_at_minimum [Finite V] (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (he : eligible J F k X Y) (hm : optimal J F k X Y) (ha : 100000 * X.card ≤ k)
    (p q : Tuple ↥Y 9) :
    ∃ g ∈ J X, ∀ i, g (p i).val = (q i).val := by
  let := Fintype.ofFinite V
  exact nine_of_pin he.2.2.2.2 (minimal_pin hj hgap hk he hm ha) p q

end
end Fourteen

end

-- CentralGap.lean
section

/-! # The action of the short centralizer on the fixed points, and equation (18) -/
namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W k : ℕ} {X : Finset V}

/-- The generated given by `Subgroup.closure (central S W h X : Set (Equiv.Perm V))`. -/
def generated (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : Subgroup (Equiv.Perm V) :=
  Subgroup.closure (central S W h X : Set (Equiv.Perm V))

lemma in_generated {h g : Equiv.Perm V} (hg : g ∈ central S W h X) :
    g ∈ generated S W h X := Subgroup.subset_closure hg

theorem generated_descends (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V) :
    descends (generated S W h) := by
  intro X T
  rw [generated, Subgroup.closure_le]
  intro g hg
  change g ∈ central S W h (X ∪ T) at hg
  exact mem_pin.mpr ⟨in_generated (central_anti subset_union_left hg),
    fun a ha => (mem_central.mp hg).2.2 a (mem_union_right _ ha)⟩

theorem generated_fixed (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : invariant (generated S W h X) (fixed h) := by
  intro g hg a ha
  have hiff : ∀ z, z ∈ fixed h ↔ g z ∈ fixed h := by
    refine Subgroup.closure_induction
      (p := fun b _ => ∀ z, z ∈ fixed h ↔ b z ∈ fixed h) ?_ ?_ ?_ ?_ hg
    · intro b hb z
      change b ∈ central S W h X at hb
      refine ⟨central_fixed hb z, fun hz => mem_filter.mpr ⟨mem_univ _, b.injective ?_⟩⟩
      have hc : b (h z) = h (b z) :=
        congrArg (fun s : Equiv.Perm V => s z) (mem_central.mp hb).2.1
      exact hc.trans (mem_filter.mp hz).2
    · exact fun _ => Iff.rfl
    · exact fun b c _ _ hb hc z => (hc z).trans (hb (c z))
    · intro b _ hb z
      change z ∈ fixed h ↔ b.symm z ∈ fixed h
      simpa only [b.apply_symm_apply] using (hb (b.symm z)).symm
  exact (hiff a).mp ha

/-- Equation (18). The integer M counts restrictions to k-|X| points of U. -/
theorem equation_eighteen (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k) (hf : k ^ 3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4 * W)).card ≤ (k : ℝ) * Real.log (Fintype.card V) +
      (1 / 10000000 : ℝ) * k * Real.log (fixed h).card)
    (X U : Finset V) (hx : X ⊆ fixed h) (ha : 4 * X.card ≤ 3 * k)
    (hu : U ⊆ fixed h \ X) (hsize : k-X.card ≤ U.card)
    (hi : ∀ g ∈ central S W h X, ∀ a ∈ U, g a ∈ U) :
    ∃ M : ℕ, ((fixed h).card : ℝ) ^ (((k-X.card : ℕ) : ℝ) - (1 / 1000000 : ℝ) * k) ≤ M ∧
      M ≤ U.card ^ (k-X.card) ∧ M ≤ (restrictions (central S W h X) U).card ∧
      ((fixed h).card : ℝ) ^ ((9999 : ℝ) / 10000) ≤ U.card := by
  obtain ⟨M, hc, hm, hr⟩ := central_count hs h hh ht X U hx (by omega) hu hsize hi
  have hB : 0 < (ball S (4 * W)).card := card_pos.mpr ⟨1, one_mem S _⟩
  have he := restriction_bound _ _ _ _ _ M hk hf (card_le_univ (fixed h)) ha hB hlog hc
  exact ⟨M, he, hm, hr, large_orbit _ _ _ _ _ hk hf ha he hm⟩

theorem central_gap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k) (hf : k ^ 3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4 * W)).card ≤ (k : ℝ) * Real.log (Fintype.card V) +
      (1 / 10000000 : ℝ) * k * Real.log (fixed h).card) :
    gap (generated S W h) (fixed h) k := by
  intro X hx ha U hu hsize hi
  obtain ⟨_, _, _, _, hlarge⟩ := equation_eighteen hs h hh hk hf ht hlog X U hx ha hu hsize
    (fun g hg => hi g (in_generated hg))
  exact_mod_cast (gap_size _ _ hk hf).trans_le hlarge

end
end Fourteen

end

-- LemmaFourteen.lean
section

/-!
# Lemma 14. The action of the centralizer on the fixed points

The lower and upper bounds on f in the manuscript are unnecessary here.
The proof uses k³ ≤ f, f ≤ n and a logarithmic lower bound on k.
The image size counts the restrictions of the short generators themselves.
-/

open Finset LowDegree BoundaryDecay Fourteen
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W k : ℕ}

/-- A strengthened form with the integer and logarithmic size estimates
as separate assumptions. -/
theorem lemma_fourteen_of_bounds (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k)
    (hfk : 100000000 * Real.log (fixed h).card ≤ (k : ℝ))
    (hf : k ^ 3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4 * W)).card ≤ (k : ℝ) * Real.log (Fintype.card V) +
      (1 / 10000000 : ℝ) * k * Real.log (fixed h).card) :
    ∃ X Y : Finset V, X ⊆ fixed h ∧ Y ⊆ fixed h \ X ∧
      (X.card : ℝ) ≤ 1000 * Real.log (fixed h).card ∧ 100000 * X.card ≤ k ∧
      ((fixed h).card : ℝ) ^ ((9999 : ℝ) / 10000) ≤ Y.card ∧ k ≤ Y.card ∧
      (∀ g ∈ central S W h X, Y.image g = Y) ∧
      (∀ p q : Tuple ↥Y 9, ∃ g ∈ generated S W h X, ∀ i, g (p i).val = (q i).val) ∧
      ∃ P : Finset (Equiv.Perm ↥Y),
        (∀ s, s ∈ P ↔ ∃ g ∈ central S W h X, ∀ y : ↥Y, (s y).val = g y.val) ∧
        (Y.card : ℝ) ^ ((9998 : ℝ) / 10000 * k) ≤ P.card ∧
        ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
          ∀ i, g (p i) = q i := by
  have hkl : k ≤ (fixed h).card :=
    (show k ≤ k ^ 3 by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤
        3)).trans hf
  let J := generated S W h
  have hinit : eligible J (fixed h) k ∅ (fixed h) :=
    ⟨empty_subset _, by simp, by simp, hkl, generated_fixed S W h ∅⟩
  obtain ⟨X, Y, he, hm⟩ := minimize (eligible J (fixed h) k) (fixed h) hinit
  have hbest : optimal J (fixed h) k X Y := hm
  have hcost : cost X.card Y.card ≤ cost 0 (fixed h).card := hm _ _ hinit
  have h9 := nine_at_minimum (generated_descends S W h)
    (central_gap hs h hh hk hf ht hlog) (by omega) he hbest
  obtain ⟨hx, ha, hy, hky, hi⟩ := he
  obtain ⟨hbudget, hsmall⟩ := cost_size _ _ _ _ (by omega : 1 ≤ Y.card)
    (by omega : 1 ≤ (fixed h).card) hcost hfk
  have hp : ∀ g ∈ central S W h X, ∀ z ∈ Y, g z ∈ Y :=
    fun g hg => hi g (in_generated hg)
  obtain ⟨M, hM, _, hr, hbig⟩ :=
    equation_eighteen hs h hh hk hf ht hlog X Y hx ha hy ((Nat.sub_le _ _).trans hky) hp
  have hrest := large_image _ _ _ _ M hk hf hsmall
    (card_le_card (hy.trans sdiff_subset)) hM
  have ht9 := h9 hsmall
  obtain ⟨P, hP, hc, htrans⟩ := induced_action _ Y hp ht9
  refine ⟨X, Y, hx, hy, hbudget, hsmall, hbig, hky,?_, ht9, P, hP,?_, htrans⟩
  · intro g hg
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hz
      exact hp g hg x hx'
    · exact (card_image_of_injective Y g.injective).symm.le
  · rw [hc]
    exact hrest.trans (Nat.cast_le.mpr hr)

end WordBall

end

-- ConjDefs.lean
section

/-! # Independent products of conjugates -/
namespace Fifteen
open Finset Law Law.Prob LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The turn given by `g * h * g⁻¹`. -/
def turn (h g : Equiv.Perm V) := g * h * g⁻¹

/--
The uniform condition `∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2) : ℝ) * p.imageMass a b -
1| ≤ (Fintype.card V : ℝ) ^ (-3 : ℝ)`.
-/
def Mix (p : Prob V) : Prop :=
  ∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2) : ℝ) * p.imageMass a b - 1| ≤
    (Fintype.card V : ℝ) ^ (-3 : ℝ)

/-- The mass data in the fifteen construction. -/
def mass (p : Prob V) (P : Equiv.Perm V → Prop) : ℝ := by
  classical
  exact ∑ g, if P g then p.w g else 0

/-- The product over `i` of `p.w (g i)`. -/
def draw (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : ℝ :=
  ∏ i, p.w (g i)

/-- The word given by `(List.ofFn fun i => turn h (g i)).prod`. -/
def word (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :=
  (List.ofFn fun i => turn h (g i)).prod

/-- The filtered set `univ.filter fun x => ∀ i, turn h (g i) x = x` used by `Fifteen`. -/
def common (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) : Finset V :=
  univ.filter fun x => ∀ i, turn h (g i) x = x

lemma draw_nn (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : 0 ≤ draw p g :=
  prod_nonneg fun _ _ => p.nonneg _

lemma draw_total (p : Prob V) (q : ℕ) : ∑ g : Fin q → Equiv.Perm V, draw p g = 1 := by
  unfold draw
  rw [← Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => p.w)]
  simp only [p.total, prod_const_one]

lemma mass_nn (p : Prob V) (P : Equiv.Perm V → Prop) : 0 ≤ mass p P := by
  unfold mass
  refine sum_nonneg fun a _ => ?_
  split
  · exact p.nonneg a
  · exact le_rfl

end
end Fifteen

end

-- ConjLength.lean
section

/-! # Length of a product of conjugates and the initial fixed fraction -/

namespace Fifteen
open Finset WordBall BoundaryDecay Law

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem word_length {S : Finset (Equiv.Perm V)} {U q : ℕ} {h : Equiv.Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hh : h ∈ ball S U)
    (g : Fin q → Equiv.Perm V) (hg : ∀ i, g i ∈ ball S U) :
    word h g ∈ ball S (3 * U * q) := by
  induction q with
  | zero => exact WordBall.one_mem _ _
  | succ q ih =>
    have h0 : turn h (g 0) ∈ ball S (3 * U) := by
      rw [show 3 * U = U + U + U by omega]
      exact WordBall.mul_mem (WordBall.mul_mem (hg 0) hh) (WordBall.inv_mem hs (hg 0))
    rw [word, List.ofFn_succ, List.prod_cons, Nat.mul_succ, Nat.add_comm]
    exact WordBall.mul_mem h0 (ih (fun i => g i.succ) (fun i => hg i.succ))

theorem fraction (h : Equiv.Perm V) (hn : 3 ≤ Fintype.card V)
    (hf : (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    let s := ((fixed h).card : ℝ) / (Fintype.card V : ℝ)
    (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 1000) < s ∧ s ≤ 49 / 100 := by
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(lt_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have he : (999 : ℝ) / 1000 = -1 / 1000 + 1 := by norm_num
    rw [he, Real.rpow_add hp, Real.rpow_one] at hf
    exact hf
  · have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun a => h a = a)
    rw [card_univ] at he
    change 51 * Fintype.card V < 100 * (univ.filter (fun a => ¬ h a = a)).card at hm
    have hl : 100 * (fixed h).card < 49 * Fintype.card V := by
      unfold fixed
      omega
    have hr : 100 * ((fixed h).card : ℝ) < 49 * Fintype.card V := by exact_mod_cast hl
    linarith only [hr]

end Fifteen

end

-- OneConjugate.lean
section

/-!
# A single random conjugate

For a fixed target tuple there is a unique preimage under each draw.
We sum the transition probabilities over the possible preimages,
first for a tuple of fixed points and then for a prescribed move.
-/

namespace Fifteen
open Finset Law LowDegree BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem event_bounds {A : Type*} [Fintype A] (p : Prob V) {δ : ℝ}
    (hp : ∀ z y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass z y - 1| ≤ δ)
    (P : Equiv.Perm V → Prop) (a : A → Tuple V k) (b : Tuple V k)
    (ha : Function.Injective a) (he : ∀ g, P g ↔ ∃ i, onTuple k g (a i) = b) :
    (1-δ) * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) ≤ mass p P ∧
    mass p P ≤ (1 + δ) * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) := by
  classical
  have hsum : mass p P = ∑ i, p.imageMass (a i) b := by
    unfold mass Prob.imageMass
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : P g
    · obtain ⟨i, hi⟩ := (he g).mp h
      rw [ite_eq_left h, sum_eq_single i, ite_eq_left hi]
      · intro j _ hj
        exact ite_eq_right (fun hj' => hj (ha ((onTuple k g).injective (hj'.trans hi.symm))))
      · simp
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ((he g).mpr ⟨i, hi⟩)))).symm
  have hc : 0 < (Fintype.card (Tuple V k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  have hconst (r : ℝ) : r * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) =
      ∑ _ : A, r / (Fintype.card (Tuple V k) : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hconst, hconst, hsum]
  constructor
  · refine sum_le_sum fun i _ => (div_le_iff₀ hc).mpr ?_
    linarith only [(abs_le.mp (hp (a i) b)).1]
  · refine sum_le_sum fun i _ => (le_div_iff₀ hc).mpr ?_
    linarith only [(abs_le.mp (hp (a i) b)).2]

/-- The forget given by `(z i).val inj' _ _ he := z.injective (Subtype.ext he)`. -/
def forget (h : Equiv.Perm V) (z : Tuple ↥(fixed h) k) : Tuple V k where
  toFun i := (z i).val
  inj' _ _ he := z.injective (Subtype.ext he)

theorem fixed_event (p : Prob V) {δ : ℝ}
    (hp : ∀ z y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass z y - 1| ≤ δ)
    (h : Equiv.Perm V) (b : Tuple V k) :
    let s := (Fintype.card (Tuple ↥(fixed h) k) : ℝ) / Fintype.card (Tuple V k)
    (1-δ) * s ≤ mass p (fun g => ∀ i, turn h g (b i) = b i) ∧
      mass p (fun g => ∀ i, turn h g (b i) = b i) ≤ (1 + δ) * s := by
  apply event_bounds p hp _ (forget h) b
  · intro z y he
    exact Function.Embedding.ext fun i => Subtype.ext
      (congrArg (fun a : Tuple V k => a i) he)
  intro g
  constructor
  · intro hg
    have hf (i : Fin k) : g.symm (b i) ∈ fixed h := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      apply g.injective
      rw [g.apply_symm_apply]
      exact hg i
    let z : Tuple ↥(fixed h) k :=
      ⟨fun i => ⟨g.symm (b i), hf i⟩,
        fun _ _ he => b.injective (g.symm.injective (congrArg Subtype.val he))⟩
    exact ⟨z, Function.Embedding.ext fun i => g.apply_symm_apply _⟩
  · rintro ⟨z, hz⟩ i
    have hi : g (z i).val = b i := congrArg (fun a : Tuple V k => a i) hz
    change g (h (g.symm (b i))) = b i
    rw [← hi, g.symm_apply_apply, (mem_filter.mp (z i).property).2]

/-- The pair data in the fifteen construction. -/
def pair (x y : V) (hxy : x ≠ y) : Tuple V 2 where
  toFun i := if i = 0 then x else y
  inj' := by
    intro i j he
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact (hxy (by simpa only [hi, hj,↓reduceIte] using he)).elim
    · exact (hxy (by simpa only [hi, hj,↓reduceIte] using he.symm)).elim
    · omega

theorem move_event (p : Prob V) (h : Equiv.Perm V) (hp : Mix p)
    (x y : V) (hxy : x ≠ y) :
    mass p (fun g => turn h g y = x) ≤
      (1 + (Fintype.card V : ℝ) ^ (-3 : ℝ)) *
        ((((fixed h)ᶜ).card : ℝ) / Fintype.card (Tuple V 2)) := by
  have hm (z : ↥(fixed h)ᶜ) : z.val ≠ h z.val := fun he =>
    mem_compl.mp z.property (mem_filter.mpr ⟨mem_univ _, he.symm⟩)
  let a (z : ↥(fixed h)ᶜ) := pair z.val (h z.val) (hm z)
  have ha : Function.Injective a := fun _ _ he => Subtype.ext
    (congrArg (fun t : Tuple V 2 => t 0) he)
  have he (g : Equiv.Perm V) :
      turn h g y = x ↔ ∃ z, onTuple 2 g (a z) = pair y x hxy.symm := by
    change g (h (g.symm y)) = x ↔ _
    constructor
    · intro hv
      have hz : g.symm y ∉ fixed h := by
        intro hmem
        rw [(mem_filter.mp hmem).2, g.apply_symm_apply] at hv
        exact hxy hv.symm
      refine ⟨⟨g.symm y, mem_compl.mpr hz⟩, Function.Embedding.ext (fun i => ?_)⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact g.apply_symm_apply y
      · exact hv
    · rintro ⟨z, hz⟩
      have hy : g z.val = y := congrArg (fun t : Tuple V 2 => t 0) hz
      have hx : g (h z.val) = x := congrArg (fun t : Tuple V 2 => t 1) hz
      rw [← hy, g.symm_apply_apply, hx]
  have h' := (event_bounds p hp (fun g => turn h g y = x) a _ ha he).2
  rw [Fintype.card_coe] at h'
  exact h'

theorem card_two (X : Type*) [Fintype X] :
    (Fintype.card (Tuple X 2) : ℝ) = ((Fintype.card X : ℝ)-1) * Fintype.card X := by
  rw [WordBall.label_card, Nat.descFactorial_succ, Nat.descFactorial_one]
  by_cases hx : 1 ≤ Fintype.card X
  · rw [Nat.cast_mul, Nat.cast_sub hx, Nat.cast_one]
  · simp [show Fintype.card X = 0 by omega]

lemma two_ratio (n f : ℝ) (hn : 3 ≤ n) (hf : 0 ≤ f) (hle : f ≤ n) :
    (f-1) * f / ((n-1) * n) ≤ (f / n) ^ 2 := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hle hf]

lemma move_ratio (n m : ℝ) (hn : 3 ≤ n) (hm : 0 ≤ m) (hle : m ≤ n) :
    (1 + n ^ (-3 : ℝ)) * (m / ((n-1) * n)) ≤ 2 / n := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  have he : n ^ (-3 : ℝ) ≤ n⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ ≤ (1 + n⁻¹) * (n / ((n-1) * n)) :=
      mul_le_mul (add_le_add le_rfl he) (div_le_div_of_nonneg_right hle (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by field_simp; linarith

/-- Marginal and joint fixed point probabilities, and a bound for moving
a specified point to a different specified point. -/
theorem one_conjugate (p : Prob V) (h : Equiv.Perm V)
    (hn : 3 ≤ Fintype.card V) (hp : Mix p) :
    let n := (Fintype.card V : ℝ)
    let s := ((fixed h).card : ℝ) / n
    (∀ x : V, (1-n ^ (-3 : ℝ)) * s ≤ mass p (fun g => turn h g x = x) ∧
      mass p (fun g => turn h g x = x) ≤ (1 + n ^ (-3 : ℝ)) * s) ∧
    (∀ x y : V, x ≠ y → mass p (fun g => turn h g x = x ∧ turn h g y = y) ≤
      (1 + n ^ (-3 : ℝ)) * s ^ 2) ∧
    (∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2 / n) := by
  intro n s
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · intro x
    have hp₁ := Eleven.relative_mono (by decide : 1 ≤ 2) (by omega : 2 ≤ Fintype.card V) hp
    have hm := fixed_event p hp₁ h (WordBall.single x)
    have he : (fun g => ∀ i, turn h g (WordBall.single x i) = WordBall.single x i) =
        (fun g => turn h g x = x) := by
      funext g
      exact propext ⟨fun h => h 0, fun h _ => h⟩
    simpa only [he, WordBall.label_card, Nat.descFactorial_one, Fintype.card_coe] using hm
  · intro x y hxy
    let b := pair x y hxy
    have hm := (fixed_event p hp h b).2
    have he : (fun g => ∀ i, turn h g (b i) = b i) =
        (fun g => turn h g x = x ∧ turn h g y = y) := by
      funext g
      apply propext
      refine ⟨fun hh => ⟨hh 0, hh 1⟩,?_⟩
      intro hh i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hh.1
      · exact hh.2
    rw [he, card_two, card_two, Fintype.card_coe] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact two_ratio _ _ hn' (by positivity) (Nat.cast_le.mpr (card_le_univ _))
  · intro x y hxy
    have hm := move_event p h hp x y hxy
    rw [card_two] at hm
    exact hm.trans (move_ratio _ _ hn' (by positivity) (Nat.cast_le.mpr (card_le_univ _)))

end
end Fifteen

end

-- CommonPoints.lean
section

/-!
# Common fixed points of independent conjugates

The one-point probability is raised to the q-th power. The same is true
of the two-point probability. In the second moment the equal pairs of
points are treated separately.
-/
namespace Fifteen
open Finset Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
theorem independent (p : Prob V) (q : ℕ) (P : Equiv.Perm V → Prop) :
    (∑ g : Fin q → Equiv.Perm V, if ∀ i, P (g i) then draw p g else 0) = (mass p P) ^ q := by
  let f (a : Equiv.Perm V) := if P a then p.w a else 0
  have h : (mass p P) ^ q = ∏ _i : Fin q, ∑ a, f a := by
    rw [prod_const, card_univ, Fintype.card_fin]
    rfl
  rw [h, Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => f)]
  refine sum_congr rfl fun g _ => ?_
  unfold draw f
  rw [Fintype.prod_ite_zero]
  by_cases hg : ∀ i, P (g i) <;> simp only [hg,↓reduceIte]

open scoped Classical in
lemma indicator_card (s : Finset V) : (s.card : ℝ) =
    ∑ x : V, if x ∈ s then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp

open scoped Classical in
theorem first_moment (p : Prob V) (h : Equiv.Perm V) (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * (common h g).card) =
      ∑ x, (mass p (fun a => turn h a x = x)) ^ q := by
  simp_rw [indicator_card, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← independent]
  refine sum_congr rfl fun g _ => ?_
  by_cases hh : ∀ i, turn h (g i) x = x <;> simp [common, hh]

open scoped Classical in
lemma pair_card (s : Finset V) : (s.card : ℝ) ^ 2 =
    ∑ x : V, ∑ y : V, if x ∈ s ∧ y ∈ s then (1 : ℝ) else 0 := by
  rw [sq, indicator_card, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy]

open scoped Classical in
theorem second_moment (p : Prob V) (h : Equiv.Perm V) (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * ((common h g).card : ℝ) ^ 2) =
      ∑ x, ∑ y, (mass p (fun a => turn h a x = x ∧ turn h a y = y)) ^ q := by
  simp_rw [pair_card, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← independent]
  refine sum_congr rfl fun g _ => ?_
  have he : x ∈ common h g ∧ y ∈ common h g ↔
      ∀ i, turn h (g i) x = x ∧ turn h (g i) y = y := by
    simp [common, forall_and]
  by_cases hh : x ∈ common h g ∧ y ∈ common h g
  · rw [ite_eq_left hh, ite_eq_left (he.mp hh), mul_one]
  · rw [ite_eq_right hh, ite_eq_right (mt he.mpr hh), mul_zero]

end
end Fifteen

end

-- PowerError.lean
section

/-!
# Accumulation of the relative error

Bernoulli's inequality suffices for both sides. For the upper bound
multiply by (1-δ)^q and use (1-δ)(1+δ) ≤ 1.
-/
namespace Fifteen

theorem power_error (n q : ℕ) (hL : 100000000 ≤ Real.log n)
    (hq : (q : ℝ) ≤ Real.log n) :
    3 ≤ n ∧ 0 ≤ 1-(n : ℝ) ^ (-3 : ℝ) ∧
    99 / 100 ≤ (1-(n : ℝ) ^ (-3 : ℝ)) ^ q ∧ (1 + (n : ℝ) ^ (-3 : ℝ)) ^ q ≤ 101 / 100 := by
  have hn : (100 : ℝ) ≤ n := by
    by_cases h0 : 0 < (n : ℝ)
    · linarith only [hL, Real.log_le_sub_one_of_pos h0]
    · linarith only [hL, Real.log_nonpos (Nat.cast_nonneg _) (by linarith only [h0] : (n : ℝ) ≤ 1)]
  have hn0 : 0 < (n : ℝ) := by linarith only [hn]
  have hn3 : 3 ≤ n := by exact_mod_cast (show (3 : ℝ) ≤ n by linarith only [hn])
  let δ := (n : ℝ) ^ (-3 : ℝ)
  have hd : 0 ≤ δ := (Real.rpow_pos_of_pos hn0 _).le
  have hd' : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith only [hn]) (by norm_num)
  have hsmall : (q : ℝ) * δ ≤ 1 / 1000 := by
    unfold δ
    rw [Real.rpow_neg hn0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have hsq : 1000 ≤ (n : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 2)
    rw [pow_succ]
    linarith only [hq, Real.log_le_sub_one_of_pos hn0, mul_le_mul_of_nonneg_right hsq hn0.le]
  have hlow : 999 / 1000 ≤ (1-δ) ^ q := by
    have hb := one_add_mul_le_pow (by linarith only [hd'] : -2 ≤ -δ) q
    rw [sub_eq_add_neg]
    linarith only [hb, hsmall]
  refine ⟨hn3, sub_nonneg.mpr hd', le_trans (by norm_num) hlow,?_⟩
  have hmul : (999 / 1000) * (1 + δ) ^ q ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ (1 + δ) ^ q)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hd') (by positivity))
      (by nlinarith only [sq_nonneg δ])
  change (1 + δ) ^ q ≤ 101 / 100
  linarith only [hmul]

end Fifteen

end

-- CommonMoments.lean
section

/-!
# Estimates for the common fixed-point count

Only an upper bound is needed on the contribution of distinct pairs.
The inequality (f)₂/(n)₂ ≤ (f/n)^2 removes any loss from replacing
the exact ratio by the square of the one-point probability.
-/
namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem common_moments (p : Prob V) (h : Equiv.Perm V) (q : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hq : (q : ℝ) ≤ Real.log (Fintype.card V)) (hp : Mix p) :
    let n := (Fintype.card V : ℝ)
    let s := ((fixed h).card : ℝ) / n
    let m := n * s ^ q
    (99 / 100) * m ≤ (∑ g : Fin q → Equiv.Perm V, draw p g * (common h g).card) ∧
    (∑ g : Fin q → Equiv.Perm V, draw p g * ((common h g).card : ℝ) ^ 2) ≤
      (101 / 100) * (m + m ^ 2) := by
  intro n s m
  obtain ⟨hn, hd, hl, hu⟩ := power_error _ q hL hq
  obtain ⟨h₁, h₂, _⟩ := one_conjugate p h hn hp
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlo (x : V) : (99 / 100) * s ^ q ≤ (mass p (fun a => turn h a x = x)) ^ q := by
    refine (mul_le_mul_of_nonneg_right hl (pow_nonneg hs q)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hd hs) (h₁ x).1 q
  have hup (x : V) : (mass p (fun a => turn h a x = x)) ^ q ≤ (101 / 100) * s ^ q := by
    refine (pow_le_pow_left₀ (mass_nn p _) (h₁ x).2 q).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg hs q)
  have hpair (x y : V) :
      (mass p (fun a => turn h a x = x ∧ turn h a y = y)) ^ q ≤
        (if x = y then (101 / 100) * s ^ q else 0) + (101 / 100) * (s ^ q) ^ 2 := by
    by_cases hxy : x = y
    · subst y
      simp only [and_self,↓reduceIte]
      exact (hup x).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hxy, zero_add]
      refine (pow_le_pow_left₀ (mass_nn p _) (h₂ x y hxy) q).trans ?_
      rw [mul_pow,← pow_mul, Nat.mul_comm 2 q, pow_mul]
      exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  constructor
  · rw [first_moment]
    refine le_trans ?_ (sum_le_sum (s := univ) fun x _ => hlo x)
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold m n
    exact (mul_left_comm _ _ _).le
  · rw [second_moment]
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hpair x y).trans_eq ?_
    simp only [sum_add_distrib, sum_ite_eq, mem_univ,↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
    unfold m n
    ring

end
end Fifteen

end

-- Returns.lean
section

/-!
# Fixed points created by a return

Expose a product from the right. If the tail fixes x, prepending a
factor cannot create a new fixed point at x outside the common fixed
set. If the tail moves x, the new factor must send its image back to x.
-/

namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The prepend given by `Fin.cons a g`. -/
def prepend {q : ℕ} (a : Equiv.Perm V) (g : Fin q → Equiv.Perm V) :
    Fin (q + 1) → Equiv.Perm V := Fin.cons a g

omit [Fintype V] [DecidableEq V] in
theorem word_prepend (h a : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    word h (prepend a g) = turn h a * word h g := by
  simp [word, prepend, List.ofFn_succ]

theorem common_prepend (h a : Equiv.Perm V) {q : ℕ}
    (g : Fin q → Equiv.Perm V) (x : V) :
    x ∈ common h (prepend a g) ↔ turn h a x = x ∧ x ∈ common h g := by
  simp [common, prepend, Fin.forall_fin_succ]

theorem common_sub (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    common h g ⊆ fixed (word h g) := by
  induction q with
  | zero => simp [word, fixed]
  | succ q ih =>
    obtain ⟨⟨a, t⟩, rfl⟩ :=
      (Fin.consEquiv (fun _ : Fin (q + 1) => Equiv.Perm V)).surjective g
    change common h (prepend a t) ⊆ fixed (word h (prepend a t))
    intro x hx
    obtain ⟨ha, ht⟩ := (common_prepend h a t x).mp hx
    have he := (mem_filter.mp (ih t ht)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [word_prepend, Equiv.Perm.mul_apply, he, ha]⟩

/-- The extra given by `if word h g x = x ∧ x ∉ common h g then 1 else 0`. -/
def extra (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) (x : V) : ℝ :=
  if word h g x = x ∧ x ∉ common h g then 1 else 0

theorem sum_extra (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    ((fixed (word h g)).card : ℝ) - (common h g).card = ∑ x, extra h g x := by
  have he : fixed (word h g) \ common h g =
      univ.filter (fun x => word h g x = x ∧ x ∉ common h g) := by
    ext x
    simp [fixed]
  rw [← Nat.cast_sub (card_le_card (common_sub h g)), ← card_sdiff_of_subset (common_sub h g),
    he]
  simp only [extra, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem one_step (p : Prob V) (h : Equiv.Perm V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2 / (Fintype.card V : ℝ))
    {q : ℕ} (g : Fin q → Equiv.Perm V) (x : V) :
    (∑ a, p.w a * extra h (prepend a g) x) ≤ extra h g x + 2 / (Fintype.card V : ℝ) := by
  by_cases he : word h g x = x
  · have hle (a : Equiv.Perm V) : extra h (prepend a g) x ≤ extra h g x := by
      by_cases ha : turn h a x = x
      · simp only [extra, word_prepend, Equiv.Perm.mul_apply, he, common_prepend,
          ha, true_and, le_rfl]
      · simp only [extra, word_prepend, Equiv.Perm.mul_apply, he, ha, false_and,
          ↓reduceIte, true_and]
        split <;> norm_num
    calc
      _ ≤ ∑ a, p.w a * extra h g x :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (p.nonneg a)
      _ ≤ _ := by
        rw [← sum_mul, p.total, one_mul]
        exact le_add_of_nonneg_right (by positivity)
  · have hzero : extra h g x = 0 := by simp [extra, he]
    rw [hzero, zero_add]
    refine le_trans ?_ (hret x (word h g x) (Ne.symm he))
    unfold mass
    apply sum_le_sum
    intro a _
    by_cases ha : turn h a (word h g x) = x
    · rw [ite_eq_left ha]
      exact mul_le_of_le_one_right (p.nonneg a) (by unfold extra; split <;> norm_num)
    · simp [extra, word_prepend, Equiv.Perm.mul_apply, ha]

theorem point_mean (p : Prob V) (h : Equiv.Perm V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2 / (Fintype.card V : ℝ))
    (q : ℕ) (x : V) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * extra h g x) ≤
      (q : ℝ) * (2 / (Fintype.card V : ℝ)) := by
  induction q with
  | zero => simp [extra, common]
  | succ q ih =>
    let e := Fin.consEquiv (fun _ : Fin (q + 1) => Equiv.Perm V)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    change (∑ g : Fin q → Equiv.Perm V, ∑ a, draw p (prepend a g) * extra h (prepend a g) x) ≤ _
    let c := 2 / (Fintype.card V : ℝ)
    calc
      _ ≤ ∑ g : Fin q → Equiv.Perm V, draw p g * (extra h g x + c) := by
        refine sum_le_sum fun g _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_step p h hret g x) (draw_nn p g))
        rw [mul_sum]
        refine le_of_eq (sum_congr rfl fun a _ => ?_)
        have hd : draw p (prepend a g) = p.w a * draw p g := by
          simp [draw, prepend, Fin.prod_univ_succ]
        rw [hd]
        ac_rfl
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, draw_total, one_mul, Nat.cast_succ,
          add_mul]
        exact add_le_add ih le_rfl

theorem extra_mean (p : Prob V) (h : Equiv.Perm V) (hn : 3 ≤ Fintype.card V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2 / (Fintype.card V : ℝ))
    (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g *
      (((fixed (word h g)).card : ℝ) - (common h g).card)) ≤ 2 * (q : ℝ) := by
  simp only [sum_extra, mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ => point_mean p h hret q x) ?_
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]

end
end Fifteen

end

-- Concentration.lean
section

/-!
# A simultaneous estimate for the common and extra fixed points

Let Z count common fixed points and F count fixed points of the product.
The single nonnegative quantity (Z-m)^2 + m(F-Z) controls both tails.
-/
namespace Fifteen
open Finset
noncomputable section

lemma outside_cost {z f m : ℝ} (hm : 0 ≤ m) (hz : z ≤ f)
    (h : ¬ (m / 2 ≤ f ∧ f ≤ 2 * m)) :
    m ^ 2 / 4 ≤ (z-m) ^ 2 + m * (f-z) := by
  by_cases hlow : m / 2 ≤ f
  · have hh : 2 * m < f := lt_of_not_ge (fun hf => h ⟨hlow, hf⟩)
    by_cases hmid : z ≤ 3 * m / 2
    · have he : m / 2 ≤ f-z := by linarith only [hmid, hh]
      linarith only [sq_nonneg (z-m), sq_nonneg m, mul_le_mul_of_nonneg_left he hm]
    · have he : m / 2 ≤ z-m := by linarith only [hmid]
      linarith only [pow_le_pow_left₀ (by positivity) he 2,
        mul_nonneg hm (sub_nonneg.mpr hz)]
  · have he : m / 2 ≤ m-z := by linarith only [hlow, hz]
    linarith only [pow_le_pow_left₀ (by positivity) he 2, mul_nonneg hm (sub_nonneg.mpr hz)]

/-- Under the moment estimates at least three quarters of the probability
is on products with between m/2 and 2m fixed points. -/
theorem good_mass {A : Type*} [Fintype A] (w Z F : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (hf : ∀ a, Z a ≤ F a)
    (m q : ℝ) (hq : 0 ≤ q) (hm : 100 * (q + 1) ≤ m)
    (hl : (99 / 100) * m ≤ ∑ a, w a * Z a)
    (h₂ : (∑ a, w a * (Z a) ^ 2) ≤ (101 / 100) * (m + m ^ 2))
    (he : (∑ a, w a * (F a - Z a)) ≤ 2 * q) :
    3 / 4 ≤ ∑ a, if m / 2 ≤ F a ∧ F a ≤ 2 * m then w a else 0 := by
  have hp : 0 < m := by linarith only [hm, hq]
  let score (a : A) := (Z a - m) ^ 2 + m * (F a - Z a)
  have hs : (∑ a, w a * score a) ≤ m ^ 2 / 16 := by
    have heq (a : A) : w a * score a = w a * (Z a) ^ 2 - 2 * m * (w a * Z a) +
        w a * m ^ 2 + m * (w a * (F a - Z a)) := by unfold score; ring
    simp only [heq, sum_add_distrib, sum_sub_distrib,← mul_sum,← sum_mul, ht, one_mul]
    linarith only [h₂, mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_left he hp.le, mul_le_mul_of_nonneg_left hm hp.le,
      hp, sq_nonneg m]
  have hpoint (a : A) : m ^ 2 / 4 * w a ≤ w a * score a +
      m ^ 2 / 4 * (if m / 2 ≤ F a ∧ F a ≤ 2 * m then w a else 0) := by
    split
    · have hnn : 0 ≤ score a := add_nonneg (sq_nonneg _)
        (mul_nonneg hp.le (sub_nonneg.mpr (hf a)))
      exact le_add_of_nonneg_left (mul_nonneg (hw a) hnn)
    · rename_i h
      rw [mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (outside_cost hp.le (hf a) h) (hw a)
  have h := sum_le_sum (s := univ) fun a _ => hpoint a
  rw [sum_add_distrib,← mul_sum,← mul_sum, ht, mul_one] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < m ^ 2 / 4)).mp
  linarith only [h, hs]

theorem choose_positive {A : Type*} [Fintype A] (w : A → ℝ) (P : A → Prop)
    [DecidablePred P] (h : (3 / 4 : ℝ) ≤ ∑ a, if P a then w a else 0) :
    ∃ a, w a ≠ 0 ∧ P a := by
  by_contra! hn
  have hzero (a : A) : (if P a then w a else 0) = 0 := by
    by_cases ha : w a = 0
    · simp [ha]
    · exact ite_eq_right (hn a ha)
  rw [sum_eq_zero (fun a _ => hzero a)] at h
  norm_num at h

end
end Fifteen

end

-- ReductionLength.lean
section

/-! # Choosing the number of factors in the support reduction -/

namespace Fifteen
open Real

lemma positive {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n : ℝ) := by
  by_contra! hn
  linarith only [hL, log_nonpos (Nat.cast_nonneg n) (hn.trans zero_le_one)]

/-- Round up the number of factors needed to decrease the logarithm by
one hundredth. The last factor costs at most one further thousandth. -/
theorem reduction_length (n : ℕ) (s : ℝ) (hL : 100000000 ≤ Real.log n)
    (hs : (n : ℝ) ^ (-(1 : ℝ) / 1000) < s) (hu : s ≤ 49 / 100) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log n ∧
      (n : ℝ) ^ ((989 : ℝ) / 1000) ≤ (n : ℝ) * s ^ q ∧
      (n : ℝ) * s ^ q ≤ (n : ℝ) ^ ((99 : ℝ) / 100) := by
  have hn := positive hL
  have hs0 : 0 < s := (rpow_pos_of_pos hn _).trans hs
  have hlo : 1 / 2 ≤ -log s := by
    linarith only [hu, log_le_sub_one_of_pos hs0]
  have hhi : -log s ≤ log n / 1000 := by
    rw [rpow_def_of_pos hn] at hs
    linarith only [(le_log_iff_exp_le hs0).mpr hs.le]
  have hd : 0 < -log s := by linarith only [hlo]
  have hp : 0 < (log n / 100) / (-log s) := div_pos (by linarith only [hL]) hd
  let q := ⌈(log n / 100) / (-log s)⌉₊
  have hq : (log n / 100) / (-log s) ≤ (q : ℝ) := Nat.le_ceil _
  have hq0 : 0 < q := Nat.cast_pos.mp (hp.trans_le hq)
  have hl := (div_le_iff₀ hd).mp hq
  have hr : ((q : ℝ)-1) * (-log s) < log n / 100 := by
    apply (lt_div_iff₀ hd).mp
    have hc : (q : ℝ) < (log n / 100) / (-log s) + 1 := Nat.ceil_lt_add_one hp.le
    linarith only [hc]
  have he : (n : ℝ) * s ^ q = exp (log n + (q : ℝ) * log s) := by
    rw [exp_add, exp_natCast_mul, exp_log hn, exp_log hs0]
  refine ⟨q, hq0,?_,?_,?_⟩
  · linarith only [hr, hhi, hL, mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg q)]
  · rw [he, rpow_def_of_pos hn, exp_le_exp]
    linarith only [hr, hhi]
  · rw [he, rpow_def_of_pos hn, exp_le_exp]
    linarith only [hl]

lemma double_le {n a b : ℝ} (hn : 0 < n)
    (h : 1 ≤ log n * (b - a)) : 2 * n ^ a ≤ n ^ b := by
  rw [rpow_def_of_pos hn, rpow_def_of_pos hn]
  calc
    _ ≤ exp (log n * (b-a)) * exp (log n * a) :=
      mul_le_mul_of_nonneg_right (by linarith only [h, add_one_le_exp (log n * (b-a))])
        (exp_pos _).le
    _ = _ := by rw [← exp_add, mul_sub, sub_add_cancel]

theorem room (n q : ℕ) (m : ℝ) (hL : 100000000 ≤ Real.log n)
    (hq : (q : ℝ) ≤ Real.log n) (hm : (n : ℝ) ^ ((989 : ℝ) / 1000) ≤ m)
    (hm' : m ≤ (n : ℝ) ^ ((99 : ℝ) / 100)) :
    (n : ℝ) ^ ((98 : ℝ) / 100) ≤ m / 2 ∧ 2 * m ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) ∧
      100 * ((q : ℝ) + 1) ≤ m := by
  have hn := positive hL
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact (double_le hn (by linarith only [hL])).trans hm
  · exact (mul_le_mul_of_nonneg_left hm' (by norm_num : (0 : ℝ) ≤ 2)).trans
      (double_le hn (by linarith only [hL]))
  · calc
      _ = ((q : ℝ) + 1) / 2 * 200 := by ring
      _ ≤ exp (log n / 2) * exp (log n * (489 / 1000)) :=
        mul_le_mul (by linarith only [hq, add_one_le_exp (log n / 2)])
          (by linarith only [hL, add_one_le_exp (log n * (489 / 1000))])
          (by norm_num) (exp_pos _).le
      _ = (n : ℝ) ^ ((989 : ℝ) / 1000) := by
        rw [← exp_add, rpow_def_of_pos hn]
        congr 1
        ring
      _ ≤ m := hm

end Fifteen

end

-- ReductionLaw.lean
section

/-!
# A positive probability of reducing the number of fixed points

We choose q before drawing any conjugators. The mean for the reference
uniform law is m = n (f/n)^q. For the given law the common fixed points
and the extra fixed points are controlled simultaneously.
-/
namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem typical (p : Prob V) (h : Equiv.Perm V) (q : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hq : (q : ℝ) ≤ Real.log (Fintype.card V)) (hp : Mix p) :
    let n := (Fintype.card V : ℝ)
    let s := ((fixed h).card : ℝ) / n
    let m := n * s ^ q
    100 * ((q : ℝ) + 1) ≤ m →
    3 / 4 ≤ ∑ g : Fin q → Equiv.Perm V,
      if m / 2 ≤ ((fixed (word h g)).card : ℝ) ∧ ((fixed (word h g)).card : ℝ) ≤ 2 * m
      then draw p g else 0 := by
  intro n s m hm
  have hn := (power_error _ q hL hq).1
  obtain ⟨hl, hu⟩ := common_moments p h q hL hq hp
  have he := extra_mean p h hn (one_conjugate p h hn hp).2.2 q
  exact good_mass (draw p) (fun g => ((common h g).card : ℝ))
    (fun g => ((fixed (word h g)).card : ℝ)) (draw_nn p) (draw_total p q)
    (fun g => Nat.cast_le.mpr (card_le_card (common_sub h g))) m q (Nat.cast_nonneg _) hm hl hu he

/-- The event in Lemma 15 has probability at least 3/4. -/
theorem reduction_probability (p : Prob V) (h : Equiv.Perm V)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hp : Mix p)
    (hf : (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (Fintype.card V) ∧
      3 / 4 ≤ ∑ g : Fin q → Equiv.Perm V,
        if (Fintype.card V : ℝ) ^ ((98 : ℝ) / 100) ≤ ((fixed (word h g)).card : ℝ) ∧
          ((fixed (word h g)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000)
        then draw p g else 0 := by
  have hn := (power_error _ 0 hL (by push_cast; linarith only [hL])).1
  obtain ⟨hs, hu⟩ := fraction h hn hf hm
  obtain ⟨q, hq, hq', hl, hh⟩ := reduction_length _ _ hL hs hu
  obtain ⟨hlo, hhi, hbig⟩ := room _ q _ hL hq' hl hh
  refine ⟨q, hq, hq', (typical p h q hL hq' hp hbig).trans ?_⟩
  refine sum_le_sum fun g _ => ?_
  split
  · rename_i hgood
    exact (ite_eq_left (And.intro (hlo.trans hgood.1) (hgood.2.trans hhi))).symm.le
  · split
    · exact draw_nn p g
    · exact le_rfl

end
end Fifteen

end

-- ConjugateProduct.lean
section

/-! # A product of conjugates with the desired number of fixed points -/
namespace WordBall
open Finset LowDegree BoundaryDecay Law Fifteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U : ℕ}

theorem lemma_fifteen_product (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U) (hp : Mix p)
    (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hf : (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (Fintype.card V) ∧
      ∃ g : Fin q → Equiv.Perm V, (∀ i, p.w (g i) ≠ 0 ∧ g i ∈ ball S U) ∧
        word h g ∈ ball S (3 * U * q) ∧
        (Fintype.card V : ℝ) ^ ((98 : ℝ) / 100) ≤ ((fixed (word h g)).card : ℝ) ∧
        ((fixed (word h g)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) := by
  obtain ⟨q, hq, hq', he⟩ := reduction_probability p h hL hp hf hm
  let good (g : Fin q → Equiv.Perm V) :=
    (Fintype.card V : ℝ) ^ ((98 : ℝ) / 100) ≤ ((fixed (word h g)).card : ℝ) ∧
    ((fixed (word h g)).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000)
  let _ : DecidablePred good := fun g => by unfold good; infer_instance
  obtain ⟨g, hg, hgood⟩ := choose_positive (draw p) good he
  have hpos (i : Fin q) : p.w (g i) ≠ 0 := prod_ne_zero_iff.mp hg i (mem_univ _)
  have hw (i : Fin q) := hsup (g i) (hpos i)
  exact ⟨q, hq, hq', g, fun i => ⟨hpos i, hw i⟩, Fifteen.word_length hs hh g hw, hgood⟩

/-- Lemma 15. All q conjugators come from the support of the same law.
Each of the q factors has radius at most 3U. -/
theorem lemma_fifteen (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U)
    (hp : ∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2) : ℝ) * p.imageMass a b - 1| ≤
      (Fintype.card V : ℝ) ^ (-3 : ℝ))
    (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hf : (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ w ∈ ball S ⌊3 * (U : ℝ) * Real.log (Fintype.card V)⌋₊,
      (Fintype.card V : ℝ) ^ ((98 : ℝ) / 100) ≤ ((fixed w).card : ℝ) ∧
      ((fixed w).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) := by
  obtain ⟨q, _, hq, g, _, hw, hbounds⟩ := lemma_fifteen_product hs hL p hsup hp h hh hf hm
  refine ⟨word h g, ball_mono (Nat.le_floor ?_) hw, hbounds⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end WordBall

end

-- AccuratePair.lean
section

/-! # Passing from an accurate law on D-tuples to relative error on pairs -/

namespace Fifteen
open Finset LowDegree Law Law.Prob

theorem mix_of_accurate {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hd : Real.log (Fintype.card V) ≤ (D : ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w) : Mix p := by
  have hD : 2 ≤ D := by
    exact_mod_cast (show (2 : ℝ) ≤ D by linarith only [hL, hd])
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hD.trans hn
  have hN₀ : 0 < (Fintype.card V : ℝ) := by linarith only [hN]
  have hpair := ((accurate_iff p D).mp hp).mono hD hn
  have hc : (Fintype.card (Tuple V 2) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [WordBall.label_card]
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) 2
  intro a b
  let M : ℝ := Fintype.card (Tuple V 2)
  have hM : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  have he : |p.imageMass a b - M⁻¹| ≤ 2 * Real.exp (-10 * D) := by
    refine le_trans ?_ ((err_iff p 2 _).mp hpair a)
    exact single_le_sum (f := fun y => |p.imageMass a y - M⁻¹|)
      (fun _ _ => abs_nonneg _) (mem_univ b)
  calc
    _ = M * |p.imageMass a b - M⁻¹| := by
      have hh := abs_mul M (p.imageMass a b - M⁻¹)
      rw [abs_of_pos hM, mul_sub, mul_inv_cancel₀ hM.ne'] at hh
      exact hh
    _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * Real.exp (-10 * D)) :=
      mul_le_mul hc (he.trans (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le))
        (abs_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hN₀, sq]
      conv_lhs => rw [← Real.exp_log hN₀]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hL, hd]

end Fifteen

end

-- LemmaFifteen.lean
section

/-!
# Using Lemma 15 with an accurate tuple law

WordBall.lemma_fifteen gives the fixed-point interval from mixing on pairs.
We can also start from the accurate law used in the growth argument.
The final corollary treats the two alternatives at the radius in Lemma 12.
-/
namespace WordBall
open Finset LowDegree BoundaryDecay Law Fifteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U R D j r : ℕ}

theorem lemma_fifteen_of_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U) (hur : U ≤ R)
    (hd : Real.log (Fintype.card V) ≤ (D : ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w) (h : Equiv.Perm V) (hh : h ∈ ball S R)
    (hf : (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ w ∈ ball S ⌊3 * (R : ℝ) * Real.log (Fintype.card V)⌋₊,
      (Fintype.card V : ℝ) ^ ((98 : ℝ) / 100) ≤ ((fixed w).card : ℝ) ∧
      ((fixed w).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000) :=
  lemma_fifteen hs hL p (fun g hg => ball_mono hur (hsup g hg))
    (mix_of_accurate p hL hd hn hp) h hh hf hm

end WordBall

end

-- GrowthBasics.lean
section

/-! Shared radius estimates for the three cases of Proposition 16. -/
namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section

/-- The radius given by `W * ⌈L⌉₊ ^ a`. -/
def rad (W : ℕ) (L : ℝ) (a : ℕ) := W * ⌈L⌉₊ ^ a

variable {L : ℝ} {a b W R c : ℕ}

lemma large_ceil (hL : 100000000 ≤ L) : 100000000 ≤ ⌈L⌉₊ := by
  exact_mod_cast hL.trans (Nat.le_ceil L)

lemma rad_mono (W : ℕ) (hL : 100000000 ≤ L) (hab : a ≤ b) :
    rad W L a ≤ rad W L b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := large_ceil hL; omega) hab)

lemma rad_base (W a : ℕ) (hL : 100000000 ≤ L) : W ≤ rad W L a := by
  simpa only [rad, pow_zero, mul_one] using rad_mono W hL (Nat.zero_le a)

lemma rad_factor (W : ℕ) (hL : 100000000 ≤ L) (hc : c ≤ 100000000) (hab : a < b) :
    c * rad W L a ≤ rad W L b := by
  refine le_trans ?_ (rad_mono W hL (show a + 1 ≤ b from hab))
  unfold rad
  rw [pow_succ, mul_comm c,← mul_assoc W]
  exact Nat.mul_le_mul_left _ (hc.trans (large_ceil hL))

lemma rad_real (W a b : ℕ) (hL : 100000000 ≤ L) :
    (rad W L a : ℝ) * L ^ b ≤ (rad W L (a + b) : ℝ) := by
  unfold rad
  rw [pow_add,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hL]) (Nat.le_ceil _) _) (by positivity)

lemma rad_floor (W a : ℕ) (hL : 100000000 ≤ L) :
    ⌊(rad W L a : ℝ) * L ^ 12⌋₊ ≤ rad W L (a + 12) := by
  exact Nat.floor_le_of_le (rad_real W a 12 hL)

lemma rad_product (W : ℕ) (hL : 100000000 ≤ L) :
    ⌊3 * (rad W L 32 : ℝ) * L⌋₊ ≤ rad W L 40 := by
  apply Nat.floor_le_of_le
  have h := rad_real W 32 1 hL
  rw [pow_one] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  exact_mod_cast rad_factor W hL (by decide : 3 ≤ 100000000) (by decide : 32 + 1 < 40)

lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log n) : 2 ≤ n := by
  by_contra! h
  have hu : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL, Real.log_nonpos (Nat.cast_nonneg n) hu]

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

lemma narrow (h : NoSmall S R) (hr : W ≤ R) : NoSmall S W :=
  fun g hg => h g (ball_mono (Nat.mul_le_mul_left 2 hr) hg)

lemma log_ball_mono (S : Finset (Equiv.Perm V)) (hr : W ≤ R) :
    Real.log (ball S W).card ≤ Real.log (ball S R).card :=
  Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_, WordBall.one_mem S W⟩))
    (Nat.cast_le.mpr (card_le_card (ball_mono hr)))

lemma exp_mono (S : Finset (Equiv.Perm V)) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hr : W ≤ R) : exponent S W ≤ exponent S R :=
  div_le_div_of_nonneg_right (log_ball_mono S hr) (by linarith only [hL])

end
end Sixteen

end

-- FirstMix.lean
section

/-!
# Reaching ordered tuples and conditioning in the first range

An accurate law gives a supported representative of every tuple image
after doubling the radius. For a stabilizer we first repeat the law of
Lemma 10 (1) enough times to apply the conditional estimate of Lemma 11.
-/

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten
namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W U D : ℕ} {σ : Prob V}

theorem reach_mass {R : ℕ} {u : Prob V} (hu : u.Supported S R)
    (hmin : ∀ x y : Tuple V D,
      1 / (2 * (Fintype.card (Tuple V D) : ℝ)) ≤ u.imageMass x y) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S R, ∀ i, g (p i) = q i := by
  intro p q
  have hc : 0 < (Fintype.card (Tuple V D) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hpos : 0 < u.imageMass p q := lt_of_lt_of_le (by positivity) (hmin p q)
  obtain ⟨g, hg, he⟩ : ∃ g ∈ ball S R, onTuple D g p = q := by
    by_contra! hnone
    apply hpos.ne'
    refine sum_eq_zero fun g _ => ?_
    split
    · rename_i he
      by_contra hg
      exact hnone g (hu g hg) he
    · exact rfl
  exact ⟨g, hg, fun i => congrArg (fun t : Tuple V D => t i) he⟩

theorem reach_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hd : 1 ≤ D)
    (hσ : σ.Supported S U) (hmix : Accuracy.Accurate D σ.w) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S (2 * U), ∀ i, g (p i) = q i := by
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hlow : 16 ≤ Real.exp (10 * D) := calc
    _ = (4 : ℝ) ^ 2 := by norm_num
    _ ≤ Real.exp (5 * D) ^ 2 :=
      pow_le_pow_left₀ (by norm_num)
        (le_trans (by linarith only [hd']) (Real.add_one_le_exp _)) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have he : 2 * Real.exp (-10 * D) ≤ 1 / 8 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hlow]
  have herr : σ.Err D (1 / 8) := fun x f hf => (((accurate_iff σ D).mp hmix) x f hf).trans he
  obtain ⟨u, hu, hmin⟩ := Ten.mixing hs hσ herr
  exact reach_mass hu hmin

end
end WordBall

end

end BabaiDiameter

namespace BabaiDiameter

-- FirstNums.lean
section

/-!
# The first range and the step following a support reduction

We compare both rounded tuple lengths with the same fraction of T.
The loss in the first range comes from deleting 10000 log F positions.
After a support reduction it comes from rounding down (1-eta)T.
-/

namespace Sixteen
open WordBall Real

lemma base_pos {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n : ℝ) := by
  by_contra! h
  linarith only [hL, log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]

theorem threshold (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    4 * (⌈Real.log n ^ 4⌉₊:ℝ) ≤ 5 * Real.log n ^ 4 ∧
    5 * Real.log n ^ 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 10000) ∧
    19 * Real.log (Real.log n) ≤ (9 / 10 : ℝ) * Real.log n := by
  have hn := base_pos hL
  let L := log n
  change 100000000 ≤ L at hL
  have hL0 : 0 < L := by linarith only [hL]
  refine ⟨?_,?_,?_⟩
  · change 4 * (⌈L ^ 4⌉₊:ℝ) ≤ 5 * L ^ 4
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ L ^ 4 by positivity),
      pow_le_pow_left₀ (by norm_num) hL 4]
  · rw [rpow_def_of_pos hn]
    change 5 * L ^ 4 ≤ exp (L * (1 / 10000))
    have hs : 5 * (120000 : ℝ) ^ 12 ≤ L ^ 8 :=
      (by norm_num : 5 * (120000 : ℝ) ^ 12 ≤ (100000000 : ℝ) ^ 8).trans
        (pow_le_pow_left₀ (by norm_num) hL 8)
    calc
      _ = (5 * (120000 : ℝ) ^ 12) * L ^ 4 / (120000 : ℝ) ^ 12 := by ring
      _ ≤ L ^ 8 * L ^ 4 / (120000 : ℝ) ^ 12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
          (by norm_num)
      _ = (L / 120000) ^ 12 := by ring
      _ ≤ exp (L / 120000) ^ 12 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith only [add_one_le_exp (L / 120000)]) 12
      _ = _ := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · change 19 * log L ≤ 9 / 10 * L
    have hh := log_le_sub_one_of_pos (show 0 < L / 100 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hh
    linarith only [hL, hh, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]

theorem reduced_sizes (n : ℕ) (T F : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10 ^ 30 * Real.log n ≤ T) (ht : T ≤ (n : ℝ) ^ ((1 : ℝ) / 10000))
    (hF : (n : ℝ) ^ ((98 : ℝ) / 100) ≤ F) :
    let L := Real.log n
    let k := ⌊(1-eta) * T⌋₊
    (9 / 10 : ℝ) * L ≤ (9999 / 10000 : ℝ) * Real.log F ∧
    (9999 / 10000 : ℝ) * T ≤ k ∧ (k : ℝ) ≤ F ^ ((1 : ℝ) / 3) ∧
    (T-(k : ℝ)) * L ≤ (1 / 10 ^ 8 : ℝ) * k * Real.log F := by
  have hn := base_pos hL
  have hF0 : 0 < F := (rpow_pos_of_pos hn _).trans_le hF
  rw [rpow_def_of_pos hn] at hF ht
  intro L k
  change 100000000 ≤ L at hL
  change 10 ^ 30 * L ≤ T at hT
  change T ≤ exp (L * (1 / 10000)) at ht
  have hlog : L * (98 / 100) ≤ log F := (le_log_iff_exp_le hF0).mpr hF
  have hL0 : 0 < L := by linarith only [hL]
  have hT0 : 0 < T := by linarith only [hT, hL]
  have hlow : (1-eta) * T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold eta at hlow
  have hk : (9999 / 10000 : ℝ) * T ≤ k := by linarith only [hlow, hL, hT]
  have hkT : (k : ℝ) ≤ T := by
    have he : 0 < eta := by norm_num [eta]
    have he' : 0 < 1-eta := by norm_num [eta]
    exact (Nat.floor_le (mul_pos he' hT0).le).trans
      (mul_le_of_le_one_left hT0.le (by linarith only [he]))
  refine ⟨by linarith only [hlog, hL], hk, hkT.trans (ht.trans ?_),?_⟩
  · rw [rpow_def_of_pos hF0, exp_le_exp]
    linarith only [hlog, hL]
  · have hgap : T-(k : ℝ) ≤ (1 / 10 ^ 9 : ℝ) * k := by linarith only [hlow, hT, hL]
    have hh := mul_le_mul_of_nonneg_right hgap hL0.le
    have hl := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    linarith only [hh, hl, mul_nonneg (Nat.cast_nonneg k) hL0.le]

lemma first_round (L T F : ℝ) (hL : 100000000 ≤ L) (hT : 10 ^ 30 * L ≤ T)
    (hlo : 1 ≤ log F) (hhi : log F ≤ L) :
    let k := ⌊T-1⌋₊ - ⌈10000 * log F⌉₊
    (9999 / 10000 : ℝ) * T ≤ k ∧ (k : ℝ) ≤ T ∧
      (T-(k : ℝ)) * L ≤ (1 / 10 ^ 8 : ℝ) * k * log F := by
  intro k
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10000 * log F by linarith only [hlo])
  have hnat : ⌊T-1⌋₊ ≤ k + ⌈10000 * log F⌉₊ := by unfold k; omega
  have hreal : (⌊T-1⌋₊:ℝ) ≤ (k : ℝ) + ⌈10000 * log F⌉₊ := by exact_mod_cast hnat
  have hgap : T-(k : ℝ) ≤ 10003 * log F := by
    linarith only [hceil, hreal, hlo, Nat.lt_floor_add_one (T-1)]
  have hk : (9999 / 10000 : ℝ) * T ≤ k := by linarith only [hgap, hhi, hL, hT]
  refine ⟨hk,?_,?_⟩
  · have hle : k ≤ ⌊T-1⌋₊ := Nat.sub_le _ _
    exact (Nat.cast_le.mpr hle).trans
      ((Nat.floor_le (by linarith only [hL, hT])).trans (by linarith))
  · have hfactor : 10003 * L ≤ (1 / 10 ^ 8 : ℝ) * k := by linarith only [hk, hL, hT]
    have hl := mul_le_mul_of_nonneg_right hgap (show 0 ≤ L by linarith only [hL])
    have hr := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ log F by linarith only [hlo])
    linarith only [hl, hr]

lemma first_gain (L T : ℝ) (k j : ℕ) (hL : 100000000 ≤ L)
    (hll : 1 ≤ log L) (hT : 10 ^ 30 * L ≤ T) (hk : (9999 / 10000 : ℝ) * T ≤ k)
    (hj : (j : ℝ) + 2 = k)
    (hloss : (T - (k : ℝ)) * L ≤ (1 / 10 ^ 8 : ℝ) * k * log (L ^ 20)) :
    T * L + (1 / 10 ^ 8 : ℝ) * T * log L ≤ (j : ℝ) * L + (1 / 1000 : ℝ) * j * log j := by
  rw [log_pow, Nat.cast_ofNat] at hloss
  have hlj : 1000000 * L ≤ j := by linarith only [hk, hT, hj, hL]
  have hkj : (k : ℝ) ≤ 2 * j := by linarith only [hlj, hL, hj]
  have htj : T ≤ 2 * (j : ℝ) := by linarith only [hk, hT, hj, hL]
  have hp : 0 < L := by linarith only [hL]
  have hp' : 0 ≤ log L := by linarith only [hll]
  have hlog : log L ≤ log j :=
    log_le_log hp (by linarith only [hlj, hL])
  have he := congrArg (fun x : ℝ => x * L) hj
  change ((j : ℝ) + 2) * L = (k : ℝ) * L at he
  have h₁ := mul_le_mul_of_nonneg_right hkj hp'
  have h₂ := mul_le_mul_of_nonneg_right htj hp'
  have h₃ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  have h₄ := mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg j)
  linarith only [hloss, he, h₁, h₂, h₃, h₄, hlj, hL]

theorem first_sizes (n : ℕ) (T F : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10 ^ 30 * Real.log n ≤ T) (ht : T ≤ 5 * Real.log n ^ 4)
    (hF : Real.log n ^ 20 ≤ F) (hf : F ≤ (n : ℝ) ^ ((999 : ℝ) / 1000)) :
    let L := Real.log n
    let k := ⌊T-1⌋₊ - ⌈10000 * Real.log F⌉₊
    let j := k-2
    19 * Real.log L ≤ (9999 / 10000 : ℝ) * Real.log F ∧
      (9999 / 10000 : ℝ) * T ≤ k ∧ (k : ℝ) ≤ F ^ ((1 : ℝ) / 3) ∧
      (T-(k : ℝ)) * L ≤ (1 / 10 ^ 8 : ℝ) * k * Real.log F ∧
      j + 2 ≤ k ∧ L ≤ j ∧ (j : ℝ) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) + 1 ∧
      (F = L ^ 20 → T * L + (1 / 10 ^ 8 : ℝ) * T * Real.log L ≤ (j : ℝ) * L + (1 / 1000 : ℝ) * j *
        Real.log j) := by
  have hn := base_pos hL
  intro L k j
  change 100000000 ≤ L at hL
  change 10 ^ 30 * L ≤ T at hT
  change T ≤ 5 * L ^ 4 at ht
  change L ^ 20 ≤ F at hF
  have hL0 : 0 < L := by linarith only [hL]
  have hll : 1 ≤ log L :=
    (le_log_iff_exp_le hL0).mpr (by linarith only [hL, exp_one_lt_three])
  have hF1 : 1 ≤ F := (one_le_pow₀ (by linarith only [hL] : 1 ≤ L)).trans hF
  have hF0 : 0 < F := lt_of_lt_of_le zero_lt_one hF1
  have hlog := log_le_log (by positivity : 0 < L ^ 20) hF
  rw [log_pow, Nat.cast_ofNat] at hlog
  have hhi : log F ≤ L := by
    have hu := log_le_log hF0 hf
    rw [rpow_def_of_pos hn, log_exp] at hu
    change log F ≤ L * (999 / 1000) at hu
    linarith only [hu, hL]
  obtain ⟨hk, hkt, hloss⟩ := first_round L T F hL hT (by linarith only [hlog, hll]) hhi
  change (9999 / 10000 : ℝ) * T ≤ k at hk
  have hroot : (k : ℝ) ≤ F ^ ((1 : ℝ) / 3) := by
    refine hkt.trans (ht.trans ?_)
    calc
      _ ≤ L * L ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = L ^ 5 := by ring
      _ = exp (5 * log L) := by
        rw [show (5 : ℝ) = (↑(5 : ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_log hL0]
      _ ≤ _ := by rw [rpow_def_of_pos hF0, exp_le_exp]; linarith only [hll, hlog]
  have hlk : L + 2 ≤ (k : ℝ) := by linarith only [hL, hT, hk]
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith only [hlk, hL])
  have hj : j + 2 = k := Nat.sub_add_cancel hk2
  have hj' : (j : ℝ) + 2 = k := by exact_mod_cast hj
  refine ⟨by linarith only [hlog, hll], hk, hroot, hloss, hj.le, by linarith only [hj', hlk],?_,?_⟩
  · have hroot' : F ^ ((1 : ℝ) / 3) ≤ F :=
      (rpow_le_rpow_of_exponent_le hF1 (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (rpow_one _)
    linarith only [hj', hroot, hroot', hf]
  · intro he
    refine first_gain L T k j hL hll hT hk hj' ?_
    rw [← he]
    exact hloss

end Sixteen

end

-- ExtendLaw.lean
section

/-!
# Extending an accurate law

One use of Proposition 9 increases the logarithm of the tuple length
by a fixed amount unless the target length is already within reach.
In that case the original law still suffices up to half the target length.
-/

open Finset WordBall Law Law.Prob
namespace Sixteen

/--
The existence condition `∃ σ : Prob V, σ.Supported S W ∧ (∀ g, σ.w g⁻¹ = σ.w g) ∧
Accuracy.Accurate D σ.w`.
-/
def Ready {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W D : ℕ) : Prop :=
  ∃ σ : Prob V, σ.Supported S W ∧ (∀ g, σ.w g⁻¹ = σ.w g) ∧ Accuracy.Accurate D σ.w

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W D R J : ℕ}

theorem Ready.mono (h : Ready S W D) (hW : W ≤ R) (hJ : J ≤ D)
    (hd : D ≤ Fintype.card V) : Ready S R J := by
  obtain ⟨σ, hσ, hinv, hmix⟩ := h
  refine ⟨σ, fun g hg => ball_mono hW (hσ g hg), hinv, (accurate_iff σ J).mpr ?_⟩
  have he := ((accurate_iff σ D).mp hmix).mono hJ hd
  intro x f hf
  refine (he x f hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Real.exp_le_exp]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hJ]

lemma radius_upgrade (W : ℕ) {L : ℝ} (hL : 100000000 ≤ L) :
    10 ^ 30 * (W : ℝ) * L ^ 2 ≤ ((W * ⌈L⌉₊ ^ 10 : ℕ) : ℝ) := by
  have hp : 0 ≤ L := by linarith only [hL]
  have h8 : (10 : ℝ) ^ 30 ≤ L ^ 8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
  push_cast
  calc
    _ ≤ L ^ 8 * W * L ^ 2 := by gcongr
    _ = (W : ℝ) * L ^ 10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (Nat.le_ceil _) 10)
      (Nat.cast_nonneg _)

lemma log_increment (D : ℕ) (hD : (10 : ℝ) ^ 27 ≤ D) :
    let d := ⌊(1 + alpha / 1000) * D⌋₊
    D < d ∧ Real.log D + 1 / 10 ^ 22 ≤ Real.log d := by
  intro d
  have hfloor : (1 + alpha / 1000) * D < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  norm_num [alpha, eta] at hfloor
  have hlt : (D : ℝ) < d := by linarith only [hfloor, hD]
  have hp : 0 < (D : ℝ) := by linarith only [hD]
  have hp' := hp.trans hlt
  have hratio : (D : ℝ) / d ≤ 1 - 1 / 10 ^ 22 :=
    (div_le_iff₀ hp').mpr (by linarith only [hfloor, hD])
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hp')
  rw [Real.log_div hp.ne' hp'.ne'] at hlog
  exact ⟨Nat.cast_lt.mp hlt, by linarith only [hlog, hratio]⟩

theorem extend_law (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hD : (100 / alpha) * Real.log (Fintype.card V) ≤ D)
    (hd : D ≤ Fintype.card V) (hJ : (J : ℝ) ≤ (1 - eta) * exponent S W)
    (hcap : (J : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 1000)) (hr : Ready S W D) :
    let L := Real.log (Fintype.card V)
    let R := W * ⌈L⌉₊ ^ 10
    (∃ d : ℕ, D < d ∧ d ≤ J ∧ Real.log D + 1 / 10 ^ 22 ≤ Real.log d ∧ Ready S R d) ∨
      (Ready S R J ∧ (∀ m : ℕ, 2 * m ≤ J → Ready S W m)) := by
  intro L R
  have hbig : (10 : ℝ) ^ 27 ≤ D := by
    have hd' := hD
    norm_num [alpha, eta] at hd'
    linarith only [hd', hL]
  have hn : 9 ≤ Fintype.card V :=
    le_trans (show 9 ≤ D by exact_mod_cast (show (9 : ℝ) ≤ D by linarith only [hbig])) hd
  have hW : W ≤ R := by
    have hc : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr (by unfold L; linarith only [hL])
    exact Nat.le_mul_of_pos_right W (pow_pos hc 10)
  have grow (k : ℕ) (hk : k ≤ J) (hu : (k : ℝ) ≤ (1 + alpha / 1000) * D) :
      Ready S R k := by
    rcases le_or_gt k D with hkD | hkD
    · exact hr.mono hW hkD hd
    obtain ⟨σ, hσ, hinv, hmix⟩ := hr
    have hk' : (k : ℝ) ≤ J := Nat.cast_le.mpr hk
    obtain ⟨T, ρ, hT, hρ, hi, ha⟩ := proposition_nine hs h hn hD hkD hu
      (hk'.trans hJ) (hk'.trans hcap) hσ hinv hmix
    have hTR : T ≤ R := Nat.cast_le.mp (hT.trans (radius_upgrade W hL))
    exact ⟨ρ, fun g hg => ball_mono hTR (hρ g hg), hi, ha⟩
  by_cases hu : (J : ℝ) ≤ (1 + alpha / 1000) * D
  · right
    refine ⟨grow J le_rfl hu, fun m hm => hr.mono le_rfl ?_ hd⟩
    have hm' : 2 * (m : ℝ) ≤ J := by exact_mod_cast hm
    norm_num [alpha, eta] at hu
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hm', hu, hbig])
  · left
    let d := ⌊(1 + alpha / 1000) * D⌋₊
    have hfloor : (d : ℝ) ≤ (1 + alpha / 1000) * D :=
      Nat.floor_le (by norm_num [alpha, eta])
    have hdJ : d ≤ J := Nat.cast_le.mp (hfloor.trans (le_of_not_ge hu))
    obtain ⟨hinc, hlog⟩ := log_increment D hbig
    exact ⟨d, hinc, hdJ, hlog, grow d hdJ hfloor⟩

end Sixteen

end

-- SelectLaw.lean
section

/-!
# Choosing a tuple length for the three ranges

Cap T at the threshold n^(1/10000) before applying the extension.
Below the threshold this gives the desired degree. Above it there
is still room for two blocks of length ⌈(log n)^4⌉.
-/

open Finset WordBall
namespace Sixteen

lemma base_one {n : ℕ} (hL : 100000000 ≤ Real.log n) : 1 ≤ (n : ℝ) := by
  by_contra! hn
  linarith only [hL, Real.log_nonpos (Nat.cast_nonneg n) hn.le]

lemma capped_degree (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 0 ≤ T) (ht : T ≤ (n : ℝ) ^ ((1 : ℝ) / 10000)) :
    (⌊(1-eta) * T⌋₊ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) ∧ ⌊(1-eta) * T⌋₊ ≤ n := by
  have hn := base_one hL
  have he : 0 ≤ 1 - eta := by norm_num [eta]
  have hf := Nat.floor_le (mul_nonneg he hT)
  have hcap : (⌊(1-eta) * T⌋₊ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := calc
    _ ≤ (1-eta) * T := hf
    _ ≤ T := mul_le_of_le_one_left hT (by norm_num [eta])
    _ ≤ _ := ht.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  refine ⟨hcap, Nat.cast_le (α := ℝ) |>.mp (hcap.trans ?_)⟩
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) / 1000 ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem target_degree (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10 ^ 30 * Real.log n ≤ T) (ht : T ≤ (n : ℝ) ^ ((1 : ℝ) / 10000)) :
    Real.log n ≤ (⌊(1-eta) * T⌋₊ : ℝ) ∧ ⌊(1-eta) * T⌋₊ ≤ n := by
  have hT0 : 0 ≤ T := by linarith only [hL, hT]
  refine ⟨?_, (capped_degree n T hL hT0 ht).2⟩
  have hf := Nat.lt_floor_add_one ((1-eta) * T)
  unfold eta at hf ⊢
  linarith only [hL, hT, hf]

end Sixteen

end

-- GlobalBounds.lean
section

/-! # Bounds on the initial scale and the cost of increasing the word radius -/

namespace Sixteen
open WordBall Finset

/-- A word ball has at most as many elements as the set of all maps V → V. -/
theorem exp_upper {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W : ℕ) (hn : 9 ≤ Fintype.card V) :
    exponent S W ≤ (Fintype.card V : ℝ) := by
  have hn' : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hcard : (ball S W).card ≤ Fintype.card V ^ Fintype.card V := by
    refine (card_le_univ _).trans ?_
    have he := Fintype.card_le_of_injective (fun g : Equiv.Perm V => (g : V → V))
      (fun _ _ h => Equiv.ext (congrFun h))
    rwa [Fintype.card_fun] at he
  have hreal : ((ball S W).card : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    exact_mod_cast hcard
  have hpos : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1, one_mem S W⟩)
  rw [exponent, div_le_iff₀ (Real.log_pos hn')]
  simpa only [Real.log_pow] using Real.log_le_log hpos hreal

theorem start_size (n : ℕ) (H T : ℝ) (hn : 9 ≤ n)
    (hH : Real.exp (Real.exp 100000) ≤ H) (ht : H * Real.log n ≤ T) (hu : T ≤ n) :
    100000000 ≤ Real.log n ∧ 100000 ≤ Real.log (Real.log n) ∧
      10 ^ 30 ≤ H ∧ 1 ≤ Real.log T ∧ 0 < T := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [Real.exp_one_lt_three, hn'])
  have hHp := (Real.exp_pos _).trans_le hH
  have hHT := (le_mul_of_one_le_right hHp.le hlog).trans ht
  have hTp := hHp.trans_le hHT
  have hlogT : Real.exp 100000 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hTp).mpr (hH.trans hHT)
  have hlogn := hlogT.trans (Real.log_le_log hTp hu)
  have hbig : (10 : ℝ) ^ 30 ≤ Real.exp 100000 := calc
    _ = (1000 : ℝ) ^ 10 := by norm_num
    _ ≤ Real.exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp 10000)) 10
    _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  exact ⟨by linarith only [hbig, hlogn],
    (Real.le_log_iff_exp_le (by linarith only [hlog])).mpr hlogn,
    by linarith only [hbig, Real.add_one_le_exp (Real.exp 100000), hH],
    by linarith only [hbig, hlogT], hTp⟩

theorem rad_cost (W a : ℕ) (L : ℝ) (hW : 1 ≤ W) (ha : a ≤ 100)
    (hL : 100000000 ≤ L) :
    Real.log (rad W L a) ≤ Real.log W + 200 * Real.log L := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have ha' : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have hc : (1 : ℝ) ≤ ⌈L⌉₊ := le_trans (by linarith only [hL]) (Nat.le_ceil L)
  have hc' : 0 < (⌈L⌉₊ : ℝ) := zero_lt_one.trans_le hc
  have hceil : (⌈L⌉₊ : ℝ) ≤ L ^ 2 := by
    have hf := Nat.ceil_lt_add_one (show 0 ≤ L by linarith only [hL])
    nlinarith only [hf, hL]
  have hlog := Real.log_le_log hc' hceil
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [rad, Nat.cast_mul, Nat.cast_pow, Real.log_mul hw.ne' (pow_pos hc' a).ne',
    Real.log_pow]
  have hmul := mul_le_mul ha' hlog (Real.log_nonneg hc) (by norm_num)
  linarith only [hmul]

theorem constant_cost (W : ℕ) (hW : 1 ≤ W) :
    Real.log (4000000 * W : ℕ) ≤ Real.log W + 100 := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hb : (4000000 : ℝ) ≤ Real.exp 100 := calc
    _ ≤ (11 : ℝ) ^ 10 := by norm_num
    _ ≤ Real.exp 10 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp 10)) 10
    _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have h := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4000000)).mpr hb
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hw.ne', add_comm]
  exact add_le_add le_rfl h

end Sixteen

end

-- FourCount.lean
section

/-!
# The count with four generators in the third range of Proposition 16

The four generators fix every entry of the tuple. Conjugating each by
a word permuting the entries again gives an element of the pointwise
stabilizer, at radius 6U. One further word realizes the tuple image.
-/

namespace Sixteen
open Finset WordBall BoundaryDecay LowDegree _root_.BabaiDiameter.Complement
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {U j : ℕ}

/-- The filtered set `(ball S (6 * U)).filter (fun g => onTuple j g x = x)` used by `Sixteen`. -/
def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (6 * U)).filter (fun g => onTuple j g x = x)

end
end Sixteen

end

-- InductionLift.lean
section

/-!
# Lifting words in an induced action

A letter on Y has a representative of length at most 2U on the
ambient set. Distinct permutations of Y have distinct lifts, so a
ball containing the alternating group gives a factorial lower bound.
-/

namespace Sixteen
open Finset WordBall Fourteen

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U : ℕ} {h : Equiv.Perm V} {X Y : Finset V}

theorem central_inverse (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {g : Equiv.Perm V} (hg : g ∈ central S U h X) : g⁻¹ ∈ central S U h X := by
  obtain ⟨hb, hc, hx⟩ := mem_central.mp hg
  refine mem_central.mpr ⟨inv_mem hs hb,?_,?_⟩
  · suffices g * (g⁻¹ * h) = g * (h * g⁻¹) from mul_left_cancel this
    rw [mul_inv_cancel_left,← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one]
  · exact fun z hz => g.symm_apply_eq.mpr (hx z hz).symm

theorem lift_list {P : Finset (Equiv.Perm ↥Y)}
    (hP : ∀ s, s ∈ P ↔ ∃ g ∈ central S U h X, ∀ y : ↥Y, (s y).val = g y.val)
    (l : List (Equiv.Perm ↥Y)) (hl : ∀ s ∈ l, s ∈ P) :
    ∃ g ∈ ball S (2 * U * l.length), ∀ y : ↥Y, (l.prod y).val = g y.val := by
  induction l with
  | nil => exact ⟨1, one_mem _ _, fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨g, hg, he⟩ := (hP s).mp (hl s List.mem_cons_self)
    obtain ⟨v, hv, hf⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem s ha))
    refine ⟨g * v,?_,?_⟩
    · rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      exact WordBall.mul_mem (mem_central.mp hg).1 hv
    · intro y
      change (s (l.prod y)).val = g (v y.val)
      rw [he, hf]

theorem lift_large (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (X Y : Finset V)
    (P : Finset (Equiv.Perm ↥Y))
    (hP : ∀ s, s ∈ P ↔ ∃ g ∈ central S U h X, ∀ y : ↥Y, (s y).val = g y.val) :
    (∀ s ∈ P, s⁻¹ ∈ P) ∧ ∀ R : ℕ, 2 ≤ Y.card →
      (∀ a ∈ alternatingGroup ↥Y, a ∈ ball P R) →
      Y.card.factorial ≤ 2 * (ball S (2 * U * R)).card := by
  constructor
  · intro s hs'
    obtain ⟨g, hg, he⟩ := (hP s).mp hs'
    refine (hP _).mpr ⟨g⁻¹, central_inverse hs hg,?_⟩
    intro y
    change (s.symm y).val = g.symm y.val
    apply g.injective
    rw [← he, s.apply_symm_apply, g.apply_symm_apply]
  intro R hY hall
  have hex (a : alternatingGroup ↥Y) : ∃ g ∈ ball S (2 * U * R),
      ∀ y : ↥Y, (a.val y).val = g y.val := by
    obtain ⟨l, hl, hR, he⟩ := mem_ball.mp (hall a.val a.property)
    obtain ⟨g, hg, hf⟩ := lift_list hP l hl
    rw [he] at hf
    exact ⟨g, ball_mono (Nat.mul_le_mul_left _ hR) hg, hf⟩
  choose v hv he using hex
  let code (a : alternatingGroup ↥Y) : ↥(ball S (2 * U * R)) := ⟨v a, hv a⟩
  have hinj : Function.Injective code := by
    intro a b hab
    have hval : v a = v b := congrArg Subtype.val hab
    apply Subtype.ext
    apply Equiv.ext
    intro y
    apply Subtype.ext
    rw [he, he, hval]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe] at hc
  let : Nontrivial ↥Y := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact hY)
  have hcard := Nat.mul_le_mul_left 2 hc
  rw [two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_coe] at hcard
  exact hcard

end Sixteen

end

-- ManyFixed.lean
section

/-!
# A word with many fixed points

If growth already accounts for the rounding loss, the first alternative
holds. Otherwise Lemma 14 gives an induced action of smaller degree.
The image size in that lemma keeps the same lower bound on the exponent
relative to the logarithm of the new degree.
-/

namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay Fourteen
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The uniform condition `∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)), ∀
i, g (p i) = q i`.
-/
def Nine (S : Finset (Equiv.Perm V)) : Prop :=
  ∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)),
    ∀ i, g (p i) = q i

/-- The existence condition on child used in the sixteen argument. -/
def Child (S : Finset (Equiv.Perm V)) (U : ℕ) (H lo : ℝ) : Prop :=
  ∃ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)),
    9 ≤ Y.card ∧ Y.card < Fintype.card V ∧ lo ≤ Real.log Y.card ∧
    Real.log Y.card ≤ (999 / 1000 : ℝ) * Real.log (Fintype.card V) ∧
    (∀ g ∈ P, g⁻¹ ∈ P) ∧ Nine P ∧ H * Real.log Y.card ≤ exponent P 1 ∧
    ∀ R : ℕ, (∀ g ∈ alternatingGroup ↥Y, g ∈ ball P R) →
      Y.card.factorial ≤ 2 * (ball S (2 * U * R)).card

theorem generator_exponent (P : Finset (Equiv.Perm V)) (a : ℝ)
    (hN : 0 < (Fintype.card V : ℝ)) (hL : 0 < Real.log (Fintype.card V))
    (ha : (Fintype.card V : ℝ) ^ a ≤ P.card) : a ≤ exponent P 1 := by
  have hp : P ⊆ ball P 1 := by
    intro g hg
    exact mem_ball.mpr ⟨[g], by simp [hg]⟩
  have hc := Real.log_le_log (Real.rpow_pos_of_pos hN a)
    (ha.trans (Nat.cast_le.mpr (card_le_card hp)))
  rw [Real.log_rpow hN] at hc
  exact (le_div_iff₀ hL).mpr hc

theorem absorb_loss {T L k F lo : ℝ} (ht : 0 ≤ T) (hF : 0 ≤ F)
    (hlo : lo ≤ (9999 / 10000 : ℝ) * F) (hk : (9999 / 10000 : ℝ) * T ≤ k)
    (hloss : (T - k) * L ≤ (1 / 10 ^ 8 : ℝ) * k * F) :
    T * L + (1 / 10 ^ 8 : ℝ) * T * lo ≤ k * L + (1 / 10000000 : ℝ) * k * F := by
  have ha := mul_le_mul_of_nonneg_left hlo ht
  have hb := mul_le_mul_of_nonneg_right hk hF
  linarith only [ha, hb, hloss, mul_nonneg ht hF]

theorem many_fixed {S : Finset (Equiv.Perm V)} {U k : ℕ} {H T lo : ℝ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hH : 10 ^ 30 ≤ H)
    (hT : H * Real.log (Fintype.card V) ≤ T) (hl : 10 ≤ lo)
    (hlo : lo ≤ (9999 / 10000 : ℝ) * Real.log (fixed h).card)
    (hf : ((fixed h).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000))
    (hk : (9999 / 10000 : ℝ) * T ≤ k) (hu : (k : ℝ) ≤ ((fixed h).card : ℝ) ^ ((1 : ℝ) / 3))
    (hloss : (T - (k : ℝ)) * Real.log (Fintype.card V) ≤ (1 / 10 ^ 8 : ℝ) * k * Real.log (fixed
      h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S U, ∀ i, g (p i) = q i) :
    T * Real.log (Fintype.card V) + (1 / 10 ^ 8 : ℝ) * T * lo ≤ Real.log (ball S (4 * U)).card ∨
      Child S U H lo := by
  have hL₀ : 0 ≤ Real.log (Fintype.card V) := by linarith only [hL]
  have hH₀ : 0 ≤ H := by linarith only [hH]
  have hT₀ := (mul_nonneg hH₀ hL₀).trans hT
  have hF₀ : 0 ≤ Real.log (fixed h).card := by linarith only [hl, hlo]
  have hlarge : 100000000 * Real.log (Fintype.card V) ≤ (k : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hH hL₀, hT, hk, hL]
  have hk' : 100000000 ≤ k := by
    exact_mod_cast (show (100000000 : ℝ) ≤ k by linarith only [hlarge, hL])
  have hcube := Fourteen.cube_bound _ _ hu
  have hfp : 0 < (fixed h).card := (pow_pos (by omega : 0 < k) 3).trans_le hcube
  have hfn := card_le_univ (fixed h)
  have hnp : 0 < Fintype.card V := hfp.trans_le hfn
  have hfk : 100000000 * Real.log (fixed h).card ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hfp) (Nat.cast_le.mpr hfn))
      (by norm_num : (0 : ℝ) ≤ 100000000)).trans hlarge
  by_cases hb : T * Real.log (Fintype.card V) + (1 / 10 ^ 8 : ℝ) * T * lo ≤
    Real.log (ball S (4 * U)).card
  · exact Or.inl hb
  right
  have hlog := (le_of_not_ge hb).trans (absorb_loss hT₀ hF₀ hlo hk hloss)
  obtain ⟨X, Y, _, hy, _, _, hbig, hky, _, _, P, hP, hcard, htrans⟩ :=
    lemma_fourteen_of_bounds hs h hh hk' hfk hcube ht hlog
  have hyp : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hylo : lo ≤ Real.log Y.card := by
    have he := Real.log_le_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hfp) _) hbig
    rw [Real.log_rpow (Nat.cast_pos.mpr hfp)] at he
    exact hlo.trans he
  have hyhi : Real.log Y.card ≤ (999 / 1000 : ℝ) * Real.log (Fintype.card V) := by
    have hyf : Y.card ≤ (fixed h).card := card_le_card (hy.trans sdiff_subset)
    have he := Real.log_le_log hyp ((Nat.cast_le.mpr hyf).trans hf)
    rw [Real.log_rpow (Nat.cast_pos.mpr hnp)] at he
    exact he
  have hylt : Y.card < Fintype.card V := by
    by_contra! hge
    have he := Real.log_le_log (Nat.cast_pos.mpr hnp) (Nat.cast_le.mpr hge)
    linarith only [hL, hyhi, he]
  obtain ⟨hsym, hlift⟩ := lift_large hs h X Y P hP
  refine ⟨Y, P, by omega, hylt, hylo, hyhi, hsym, htrans,?_, fun R => hlift R (by omega)⟩
  have hstart : H * Real.log Y.card ≤ (9998 / 10000 : ℝ) * k := by
    linarith only [mul_le_mul_of_nonneg_left hyhi hH₀, hT, hk, hT₀]
  refine hstart.trans (generator_exponent P _ ?_ ?_ ?_)
  · rw [Fintype.card_coe]; exact hyp
  · rw [Fintype.card_coe]; linarith only [hl, hylo]
  · rw [Fintype.card_coe]; exact hcard

end
end Sixteen

end

-- FirstGrowth.lean
section

/-! Use the original ball for collisions and a larger ball for the accurate law.
We test for exceptionally many fixed points at a single radius that also covers
the later application of Lemma 12. -/
namespace Sixteen
open Finset WordBall BoundaryDecay LowDegree
noncomputable section

lemma first_radius {W R b : ℕ} {L c : ℝ} (hL : 100000000 ≤ L)
    (hc' : c ≤ 10 ^ 7) (hb : b ≤ 6)
    (hr : (R : ℝ) ≤ c * ((W : ℝ) + rad W L 10) * L ^ b) : R ≤ rad W L 20 := by
  have hW : (W : ℝ) ≤ rad W L 10 := Nat.cast_le.mpr (rad_base W _ hL)
  have hp : 1 ≤ L := by linarith only [hL]
  have hh : c * ((W : ℝ) + rad W L 10) ≤ 20000000 * rad W L 10 := by
    have hu := mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ (W : ℝ) + rad W L 10 by positivity)
    linarith only [hu, hW]
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine hr.trans ((mul_le_mul hh (pow_le_pow_right₀ hp hb)
    (pow_nonneg (zero_le_one.trans hp) _) (by positivity)).trans ?_)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (rad_real W 10 6 hL) (by norm_num : (0 : ℝ) ≤
    20000000)).trans ?_
  exact_mod_cast rad_factor W hL (by decide : 20000000 ≤ 100000000) (by decide : 10 + 6 < 20)

lemma floor_cap (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    Real.log n ^ 20 ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := two_le n hL; omega)
  have hl := (threshold n hL).2.1
  have hlog : 0 ≤ Real.log n ^ 4 := by positivity
  calc
    _ = (Real.log n ^ 4) ^ 5 := by rw [← pow_mul]
    _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 10000)) ^ 5 :=
      pow_le_pow_left₀ hlog (by linarith only [hl, hlog]) _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W : ℕ} {H : ℝ}

/--
The uniform condition `∀ g ∈ ball S R, g ≠ 1 → ((fixed g).card : ℝ) ≤ (Fintype.card V : ℝ) ^
((999 : ℝ) / 1000)`.
-/
def Capped (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g ∈ ball S R, g ≠ 1 → ((fixed g).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000)

end
end Sixteen

end

-- HighGrowth.lean
section

/-! A single use of Lemma 15 covers exceptionally many fixed points in
both of the first two ranges. -/
namespace Sixteen
open WordBall BoundaryDecay Finset LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W : ℕ} {H : ℝ}

theorem high_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hH : 10 ^ 30 ≤ H) (hT : H * Real.log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10000))
    (h : NoSmall S (rad W (Real.log (Fintype.card V)) 100))
    (hr : Ready S (rad W (Real.log (Fintype.card V)) 10) ⌊(1 - eta) * exponent S W⌋₊)
    (hc : ¬ Capped S (rad W (Real.log (Fintype.card V)) 32)) :
    let L := Real.log (Fintype.card V)
    exponent S W * (1 + 1 / 10 ^ 10) ≤ exponent S (rad W L 100) ∨
      Child S (rad W L 40) H (9 / 10 * L) := by
  intro L
  let T := exponent S W
  let D := ⌊(1-eta) * T⌋₊
  have hL' : 100000000 ≤ L := hL
  have hl : 0 < L := by linarith only [hL']
  have hb : 10 ^ 30 * L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  obtain ⟨hd, hdn⟩ := target_degree _ _ hL hb ht
  have hd1 : 1 ≤ D := by
    exact_mod_cast (show (1 : ℝ) ≤ D from le_trans (by linarith only [hL'] : (1 : ℝ) ≤ L) hd)
  obtain ⟨p, hp, _, ha⟩ := hr
  unfold Capped at hc
  push Not at hc
  obtain ⟨g, hg, hne, hf⟩ := hc
  have hrs := rad_mono W hL (by decide : 32 ≤ 100)
  have hmov := h g (ball_mono (hrs.trans (by omega)) hg) hne
  obtain ⟨w, hw, hlo, hup⟩ := lemma_fifteen_of_accurate hs hL p hp
    (rad_mono W hL (by decide : 10 ≤ 32)) hd hdn ha g hg hf hmov
  obtain ⟨hlog, hk, hu, hloss⟩ := reduced_sizes _ T _ hL hb ht hlo
  have hm := many_fixed hs w (ball_mono (rad_product W hL) hw)
    hL hH hT (by linarith only [hL'] : 10 ≤ (9 / 10 : ℝ) * L) hlog hup hk hu hloss (by
      intro x y
      obtain ⟨a, hg', hxy⟩ := reach_accurate hs hd1 hp ha x y
      exact ⟨a, ball_mono (rad_factor W hL (by decide) (by decide)) hg', hxy⟩)
  refine hm.imp_left fun hgain => (le_div_iff₀ hl).mpr ?_
  have hpos : 0 ≤ T := by linarith only [hb, hl]
  refine le_trans ?_ (hgain.trans (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
  change T * _ * L ≤ T * L + _ * T * (_ * L)
  linarith only [mul_nonneg hpos hl.le]

end Sixteen

end

-- Potential.lean
section

/-!
# A bounded potential for the growth steps

Each of the four summands is nondecreasing. In the first range the
second one pays for the step, up to the cutoff at 5 log L. In the
middle range we apply the logarithmic estimate twice.
-/

namespace Sixteen
open Real

/-- The numerical fuel used in the sixteen estimate. -/
noncomputable def fuel (L T d : ℝ) : ℝ :=
  10 ^ 30 * (Real.log L * Real.log d + L * min (Real.log T) (5 * Real.log L) +
    L * Real.log (Real.log T) + Real.log L * Real.log T)

end Sixteen

end

-- Jump.lean
section

/-!
# Growth after lifting the alternating group

The factorial lower bound need only supply log B ≥ N/4. The two
thresholds on log N then give the required lower bounds on logₙ B.
-/

namespace Sixteen
open Real

theorem factorial_gain (N B : ℕ) (hn : 9 ≤ N) (hc : N.factorial ≤ 2 * B) :
    (N : ℝ) / 4 ≤ log B := by
  have hpow : 2 ^ (N-1) ≤ N.factorial := calc
    _ ≤ (N + 1-(N-1)) ^ (N-1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ N.descFactorial (N-1) := Nat.pow_sub_le_descFactorial N (N-1)
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_div (Nat.sub_le _ _)]
      exact Nat.div_le_self _ _
  have hb : 0 < B := by
    have hh := (Nat.factorial_pos N).trans_le hc
    omega
  have he : log ((2 : ℝ) ^ (N-1)) ≤ log (2 * (B : ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast hpow.trans hc)
  rw [log_pow, log_mul (by norm_num) (by positivity), Nat.cast_sub (by omega), Nat.cast_one] at he
  have hn' : (9 : ℝ) ≤ N := by exact_mod_cast hn
  have htwo : 1 / 2 ≤ log 2 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at hl
    linarith only [hl]
  linarith only [hn', he, mul_le_mul_of_nonneg_left htwo (show 0 ≤ (N : ℝ)-2 by linarith)]

theorem exp_room {L : ℝ} (hL : 100000000 ≤ L) :
    4 * L ≤ exp (L * (1 / 10000)) := by
  have hs : 4 * (30000 : ℝ) ^ 3 ≤ L ^ 2 :=
    (by norm_num : 4 * (30000 : ℝ) ^ 3 ≤ (100000000 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hL 2)
  calc
    _ = 4 * (30000 : ℝ) ^ 3 * L / (30000 : ℝ) ^ 3 := by ring
    _ ≤ L ^ 2 * L / (30000 : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by linarith)) (by norm_num)
    _ = (L / 30000) ^ 3 := by ring
    _ ≤ exp (L / 30000) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (L / 30000)]) 3
    _ = _ := by rw [← exp_natCast_mul]; congr 1; push_cast; ring

theorem jump (n N B : ℕ) (hL : 100000000 ≤ Real.log n) (hn : 9 ≤ N)
    (hN : 19 * Real.log (Real.log n) ≤ Real.log N) (hc : N.factorial ≤ 2 * B) :
    let L := Real.log n
    4 * (⌈L ^ 4⌉₊ : ℝ) ≤ Real.log B / L ∧
      ((2 / 10000 : ℝ) * L ≤ Real.log N → (n : ℝ) ^ ((1 : ℝ) / 10000) ≤ Real.log B / L) := by
  intro L
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < (N : ℝ) := by positivity
  have hg := factorial_gain N B hn hc
  constructor
  · have hpow : L ^ 19 ≤ (N : ℝ) := by
      apply (Real.log_le_log_iff (by positivity) hp).mp
      rw [log_pow, Nat.cast_ofNat]
      exact hN
    have h₄ : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL])
    have hceil : (⌈L ^ 4⌉₊ : ℝ) ≤ 2 * L ^ 4 :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h₄])
    have h₅ : 32 * L ^ 5 ≤ L ^ 6 := by
      rw [pow_succ L 5, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hL]) (by positivity)
    have h₆ : L ^ 6 ≤ L ^ 19 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
    apply (le_div_iff₀ hl).mpr
    linarith only [mul_le_mul_of_nonneg_right hceil hl.le, h₅, h₆, hpow, hg]
  · intro hlarge
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro hz; unfold L at hL; norm_num [hz] at hL)
    have hsq : exp (L * (1 / 10000)) * exp (L * (1 / 10000)) ≤ N := by
      rw [← exp_add, show L * (1 / 10000) + L * (1 / 10000) = (2 / 10000) * L by ring]
      exact (le_log_iff_exp_le hp).mp hlarge
    rw [rpow_def_of_pos (by positivity), le_div_iff₀ hl]
    change exp (L * (1 / 10000)) * L ≤ log B
    linarith only [hsq, hg, mul_le_mul_of_nonneg_left (exp_room hL) (exp_pos (L * (1 / 10000))).le]

end Sixteen

end

end BabaiDiameter

namespace BabaiDiameter

-- Bonus.lean
section

/-!
# Paying for a recursive call by passing a threshold

The two jumps are disjoint increments of one bounded function. A small
child needs only the first increment. A larger child takes the parent
past the second threshold, even if it began in the middle range.
-/

namespace Sixteen
open Real

/-- The numerical bonus used in the sixteen estimate. -/
noncomputable def bonus (n : ℕ) (A T : ℝ) : ℝ :=
  let L := Real.log n
  (if T < 4 * (⌈L ^ 4⌉₊:ℝ) then 0 else
    if T < (n : ℝ) ^ ((1 : ℝ) / 10000) then 25 / 100000 else 9996 / 10000) * A * L * Real.log L

end Sixteen

end

-- Budget.lean
section

/-! # The logarithmic budget for a recursive call -/

namespace Sixteen

/-- The allowance given by `let L := Real.log n C * L * Real.log L + fuel L T d + bonus n A T`. -/
noncomputable def allowance (n : ℕ) (A C T d : ℝ) : ℝ :=
  let L := Real.log n
  C * L * Real.log L + fuel L T d + bonus n A T

end Sixteen

end

-- ChildStep.lean
section

/-! # Lifting a diameter bound from a smaller permutation action -/

namespace Sixteen
open WordBall Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The existence condition on target used in the sixteen argument. -/
def Target (S : Finset (Equiv.Perm V)) (R : ℕ) (A : ℝ) : Prop :=
  ∃ X : ℕ, 1 ≤ X ∧
    Real.log X ≤ Real.log R + A * Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) ∧
    ∀ g ∈ alternatingGroup V, g ∈ ball S X

end Sixteen

end

-- GrowthIteration.lean
section

/-!
# Iteration by a maximal admissible radius

The invariant bounds the logarithm of the radius in terms of the *current*
ball and the tuple length of the law retained there. The bound is uniform
even if several applications of Proposition 9 intervene between growth steps.
-/
namespace Sixteen
open WordBall Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The initial law needed before the growth argument can start. -/
def Start (S : Finset (Equiv.Perm V)) (R : ℕ) (C : ℝ) : Prop :=
  let L := Real.log (Fintype.card V)
  ∃ W D : ℕ, R ≤ W ∧ Real.log W ≤ Real.log R + C * L * Real.log L ∧
    1 ≤ D ∧ (100 / alpha) * L ≤ D ∧ D ≤ Fintype.card V ∧ Ready S W D

/-- The numerical admissible used in the sixteen estimate. -/
def Admissible (S : Finset (Equiv.Perm V)) (R : ℕ) (A C : ℝ) (W : ℕ) : Prop :=
  let n := Fintype.card V
  R ≤ W ∧ ∃ D : ℕ, 1 ≤ D ∧ (100 / alpha) * Real.log n ≤ D ∧ D ≤ n ∧ Ready S W D ∧
    Real.log W ≤ Real.log R + allowance n A C (exponent S W) D

variable {S : Finset (Equiv.Perm V)} {R : ℕ} {A C H : ℝ}

end
end Sixteen

end

-- DegreeInduction.lean
section

/-! Strong induction on the degree, allowing the initial mixing argument
itself to end by producing a small-support word. -/
namespace Sixteen
open Finset WordBall
universe u

/-- The numerical entry used in the sixteen estimate. -/
def Entry {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
    (R : ℕ) (C : ℝ) : Prop :=
  Start S R C ∨ ∃ W : ℕ, 1 ≤ W ∧
    Real.log W ≤ Real.log R + C * Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) ∧
    ¬ NoSmall S W

end Sixteen

end

-- BootstrapNums.lean
section

/-! # The size and cost of the initial mixing step -/

namespace Sixteen
open WordBall Real

theorem start_degree (n : ℕ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) :
    let L := Real.log n
    let D := ⌈(100 / alpha) * L⌉₊
    6 ≤ D ∧ D ≤ n ∧ (D : ℝ) ≤ L ^ 3 ∧ (D : ℝ) ≤ 10 ^ 21 * L := by
  intro L D
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  have hn : 0 < (n : ℝ) := by
    have hl : 0 < log n := by change 0 < L; linarith only [hL]
    by_contra! hh
    exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
  have hL0 : 0 < L := by linarith only [hL]
  have hbig : (10 : ℝ) ^ 21 ≤ L := calc
    _ ≤ (1000 : ℝ) ^ 10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = exp 100000 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL0).mp hll
  have ha : (100 / alpha : ℝ) = 10 ^ 19 := by norm_num [alpha, eta]
  have hl : (100 / alpha) * L ≤ (D : ℝ) := Nat.le_ceil _
  have hu : (D : ℝ) < (100 / alpha) * L + 1 := Nat.ceil_lt_add_one (by rw [ha]; positivity)
  rw [ha] at hl hu
  have hD : (D : ℝ) ≤ 10 ^ 21 * L := by linarith only [hu, hL]
  have hD3 : (D : ℝ) ≤ L ^ 3 := calc
    _ ≤ 10 ^ 21 * L := hD
    _ ≤ L * L := mul_le_mul_of_nonneg_right hbig hL0.le
    _ = L ^ 2 := (sq _).symm
    _ ≤ L ^ 3 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  refine ⟨?_,?_, hD3, hD⟩
  · exact_mod_cast (show (6 : ℝ) ≤ D by linarith only [hl, hL])
  · have hlog := log_le_sub_one_of_pos (show 0 < L / 4 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hlog
    apply (Nat.cast_le (α := ℝ)).mp
    refine hD3.trans ((log_le_log_iff (by positivity) hn).mp ?_)
    rw [log_pow, Nat.cast_ofNat]
    change 3 * log L ≤ L
    linarith only [hlog, hL, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

end Sixteen

end

end BabaiDiameter
