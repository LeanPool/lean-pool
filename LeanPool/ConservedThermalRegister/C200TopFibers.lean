/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200Inner
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Native finite dyadic top-list construction -/

@[expose] public section

namespace C200.Coding
open U3 Finset
variable {d : ℕ}

/-- Merge-sort all scalar addresses in decreasing rational mass (ties are harmless). -/
def ranked (d : ℕ) (f : G d → ℚ) : List (G d) :=
  (residues d).dedup.mergeSort fun a b => decide (f b ≤ f a)

/-- The actual finite top cap list, with a fixed tie policy. -/
def topList (cap : ℕ) (f : G d → ℚ) : Finset (G d) := ((ranked d f).take cap).toFinset

/-- Sorting and clipping never use more than the prescribed fiber budget. -/
theorem top_card (cap : ℕ) (f : G d → ℚ) : (topList cap f).card ≤ cap := by
  unfold topList
  exact (List.toFinset_card_le _).trans (by simp)

/-- When a point is omitted, the top list is full and all retained masses dominate it. -/
theorem omitted (cap : ℕ) (f : G d → ℚ) {x : G d} (hx : x ∉ topList cap f) :
    (topList cap f).card = cap ∧ ∀ z ∈ topList cap f, f x ≤ f z := by
  let s := ranked d f
  have nd : s.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  have inall : x∈s := by simpa [s, ranked] using in_residues d x
  have notin : x∉s.take cap := by simpa [topList, s] using hx
  have xd : x∈s.drop cap := by
    have : x∈s.take cap ++ s.drop cap := by simpa using inall
    exact (List.mem_append.mp this).resolve_left notin
  have short : cap ≤ s.length := by
    by_contra! over; exact notin (by simpa [List.take_of_length_le over.le] using inall)
  have rt (a b c : G d) (h : decide (f b ≤ f a)) (g : decide (f c ≤ f b)) :
      decide (f c ≤ f a) := by
    simp_all only [decide_eq_true_eq]
    exact g.trans h
  have ro (a b : G d) : (decide (f b ≤ f a)||decide (f a ≤ f b)) := by simp [le_total]
  have ord : s.Pairwise (fun a b => (decide (f b ≤ f a)) = true) :=
    List.pairwise_mergeSort rt ro _
  rw [← List.take_append_drop cap s] at ord
  constructor
  · rw [topList, List.toFinset_card_of_nodup (nd.take (i := cap)), List.length_take,
    Nat.min_eq_left short]
  · intro z hz
    exact of_decide_eq_true ((List.pairwise_append.mp ord).2.2 z
      (List.mem_toFinset.mp hz) x xd)

/-- Rational top-list mass dominates any other set obeying the cap, even in
ties and at cap zero. -/
theorem top_optimal (cap : ℕ) (f : G d → ℚ) (hp : ∀ a, 0 ≤ f a)
    (B : Finset (G d)) (hb : B.card ≤ cap) :
    ∑ a∈B, f a ≤ ∑ a∈topList cap f, f a := by
  let T := topList cap f
  by_cases e : (B\T).Nonempty
  · obtain ⟨x, hx, maxi⟩ := exists_max_image _ f e
    have om := omitted cap f (mem_sdiff.mp hx).2
    have counts : (B\T).card ≤ (T\B).card := card_sdiff_le_card_sdiff_iff.mpr (hb.trans om.1.ge)
    have left : (∑ a∈B\T, f a) ≤ ∑ _a∈B\T, f x := sum_le_sum fun i hi => maxi i hi
    have rght : (∑ _a∈T\B, f x) ≤ ∑ a∈T\B, f a :=
      sum_le_sum fun i hi => om.2 i (mem_sdiff.mp hi).1
    have mid : (∑ _a∈B\T, f x) ≤ ∑ _a∈T\B, f x := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast counts) (hp _)
    have total := left.trans (mid.trans rght)
    have part (P Q : Finset (G d)) : (∑ a∈P, f a) = (∑ a∈P\Q, f a) + ∑ a∈P∩Q, f a := by
      calc _ = ∑ a∈(P\Q)∪(P∩Q), f a := by rw [sdiff_union_inter]
           _ = _ := sum_union (by
             exact disjoint_left.mpr (fun a h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2))
    change (∑ a∈B, f a) ≤ ∑ a∈T, f a
    rw [part B T, part T B, inter_comm T B]
    exact add_le_add_left total _
  · apply sum_le_sum_of_subset_of_nonneg
    · intro a ha; by_contra hh; exact e ⟨a, mem_sdiff.mpr ⟨ha, hh⟩⟩
    · intro a _ _; exact hp _

variable {S : Type*} [Fintype S]
noncomputable section
/-- Missed mass of a list of kept scalar output coordinates at every side label. -/
def missedTable (p : S → G d → ℝ) (A : S → Finset (G d)) : ℝ :=
  ∑ s, ∑ a, if a∈A s then 0 else p s a

/-- The best q list also minimizes missed q mass even after relabeling by the
native side coordinates. -/
theorem top_miss (q : S → G d → ℚ) (hq : ∀ s a, 0 ≤ q s a) (cap : ℕ)
    (A : S → Finset (G d)) (ha : ∀ s, (A s).card ≤ cap) :
    missedTable (fun s a => (q s a : ℝ)) (fun s => topList cap (q s)) ≤
      missedTable (fun s a => (q s a : ℝ)) A := by
  unfold missedTable; apply sum_le_sum; intro s _
  have row (T : Finset (G d)) :
      (∑ a, if a∈T then (0 : ℝ) else q s a) + ∑ a∈T, (q s a : ℝ) = ∑ a, (q s a : ℝ) := by
    have eq : (∑ a, if a∈T then (q s a : ℝ) else 0) = ∑ a∈T, (q s a : ℝ) := by simp
    rw [←eq, ←sum_add_distrib]
    apply sum_congr rfl; intro a _; split <;> simp
  have le := top_optimal cap (q s) (hq s) (A s) (ha s)
  have le' : (∑ a∈A s, (q s a : ℝ)) ≤ ∑ a∈topList cap (q s), (q s a : ℝ) := by exact_mod_cast le
  linarith [row (A s), row (topList cap (q s))]

/-- Perturbation of the mass of a *single whole list* is at most one L¹ table
error, even with many side values and correlated K-tuples. -/
theorem missed_perturb (p q : S → G d → ℝ) (A : S → Finset (G d)) :
    missedTable q A ≤ missedTable p A + ∑ s, ∑ a, |q s a - p s a| := by
  unfold missedTable
  rw [←sum_add_distrib]
  apply sum_le_sum; intro s _
  rw [←sum_add_distrib]; apply sum_le_sum; intro a _
  split <;> linarith [abs_nonneg (q s a - p s a), le_abs_self (q s a - p s a)]

/-- A genuine threshold fiber for the true distribution: keep only if the
whole side slice is not too heavy and the joint atom is not too light. -/
def goodFiber (p : S → G d → ℝ) (L U : ℝ) (s : S) : Finset (G d) :=
  if (∑ a, p s a) ≤ U then univ.filter (fun a => L ≤ p s a) else ∅

omit [Fintype S] in
/-- The cardinality budget follows from the true joint and side thresholds,
without an assumption on the conditional distribution. -/
theorem good_card (p : S → G d → ℝ) (hp : ∀ s a, 0 ≤ p s a) (L U : ℝ)
    (hL : 0 < L) (cap : ℕ) (fit : U ≤ (cap : ℝ) * L) (s : S) :
    (goodFiber p L U s).card ≤ cap := by
  unfold goodFiber; split
  · rename_i side
    let F := univ.filter (fun a => L ≤ p s a)
    have sm : (∑ a∈F, L) ≤ ∑ a, p s a :=
      (sum_le_sum (fun a ha => (mem_filter.mp ha).2)).trans (sum_le_univ_sum_of_nonneg (hp s))
    rw [sum_const, nsmul_eq_mul] at sm
    exact_mod_cast (le_of_mul_le_mul_right (sm.trans (side.trans fit)) hL)
  · simp

/-- Deterministic moment test: the q-top lists miss at most the two true
Rényi tails plus the discrepancy of the finite approximation, once, on their
joint law. No independence of the observations or the side labels. -/
theorem top_miss_moments (p : S → G d → ℝ) (q : S → G d → ℚ)
    (hp : ∀ s a, 0 ≤ p s a) (hq : ∀ s a, 0 ≤ q s a)
    (L U r : ℝ) (hL : 0 < L) (hU : 0 < U) (hr : 0 < r) (cap : ℕ)
    (fit : U ≤ (cap : ℝ) * L) :
    missedTable (fun s a => (q s a : ℝ)) (fun s => topList cap (q s)) ≤
      L ^ r * (∑ s, ∑ a, (p s a) ^ (1 - r)) +
      (∑ s, (∑ a, p s a) ^ (1 + r)) / U ^ r + ∑ s, ∑ a, |(q s a : ℝ) - p s a| := by
  have low (x : ℝ) (hx : 0 ≤ x) (hl : x < L) : x ≤ L ^ r * x ^ (1 - r) := by
    rcases hx.eq_or_lt with e|e
    · rw [←e]; positivity
    · have e' : x = x ^ r * x ^ (1 - r) := by rw [←Real.rpow_add e]; ring_nf; simp
      exact e'.le.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hl.le hr.le)
        (Real.rpow_nonneg hx _))
  have high (x : ℝ) (hx : U < x) : x ≤ x ^ (1 + r) / U ^ r := by
    have xp := hU.trans hx
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hU _), Real.rpow_add xp, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU.le hx.le hr.le) xp.le
  have tgt (s : S) : (∑ a, if a∈goodFiber p L U s then 0 else p s a) ≤
      L ^ r * (∑ a, (p s a) ^ (1 - r)) + (∑ a, p s a) ^ (1 + r) / U ^ r := by
    by_cases light : (∑ a, p s a) ≤ U
    · have one (a : G d) : (if a∈goodFiber p L U s then 0 else p s a) ≤
          L ^ r * (p s a) ^ (1 - r) := by
        simp only [goodFiber, light, ↓reduceIte, mem_filter, mem_univ, true_and]
        split
        · positivity [hp s a]
        · rename_i e; exact low _ (hp s a) (lt_of_not_ge e)
      have h := sum_le_sum (s := univ) (fun a _ => one a)
      rw [←mul_sum] at h
      exact h.trans (le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (sum_nonneg fun a _ =>
        hp s a) _) (Real.rpow_nonneg hU.le _)))
    · simp only [goodFiber, light, ↓reduceIte, Finset.notMem_empty]
      exact (high _ (lt_of_not_ge light)).trans (le_add_of_nonneg_left (mul_nonneg
        (Real.rpow_nonneg hL.le _) (sum_nonneg (fun a _ => Real.rpow_nonneg (hp s a) _))))
  have summed := sum_le_sum (s := univ) (fun s _ => tgt s)
  rw [sum_add_distrib, ←mul_sum, ←sum_div] at summed
  exact (top_miss q hq cap _ (good_card p hp L U hL cap fit)).trans
    ((missed_perturb p _ _).trans (add_le_add_left summed _))
end

end C200.Coding
