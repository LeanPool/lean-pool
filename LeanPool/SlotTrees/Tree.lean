/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Local
public import LeanPool.SlotTrees.Requests
public import LeanPool.SlotTrees.Width

/-!
# Slot trees (Sections 1, 2 and 5)

A level consists of b slots of length L with unit gaps. The right edge
below is exclusive, i.e. one more than the last slot endpoint. The
auxiliary forest also makes sense with zero slots. The two numbers passed
back by the children are the postorder maximum and Σ (width + 2).
-/
@[expose] public section

namespace SlotTree
noncomputable section

open scoped Classical in
/-- Specifications at a node. H is the hypothesized upper bound on the
number of active jobs. z is the budget already spent at ancestors. -/
structure Tree (t q H n z m a w : ℕ) (R : Rows) : Prop where
  range : ∀ x ∈ R, a ≤ x.start ∧ x.finish ≤ a + w ∧ m < x.duration
  overlap : ∀ y, count R (live y) ≤ n
  blocks : ∀ l, t ∣ count R (long l)
  requests : Complete t n R
  force : ∀ J : Rows, View t q J R m a (a + w) →
    (∀ y, count J (live y) ≤ H) → count J (before m a) ≤ z → peak J n a (a + w)

open scoped Classical in
/-- The right endpoint after concatenating the specified number of equal-width sibling
windows. -/
def endAt (a b L : ℕ) := a + b * (L + 1)

open scoped Classical in
/-- A sequence of sibling windows with the overlap and rounding bounds for the slot-tree
induction. -/
structure Forest (t q H n z m a b L W : ℕ) (R : Rows) : Prop where
  range : ∀ x ∈ R, a ≤ x.start ∧ x.finish < endAt a b L ∧ m < x.duration
  overlap : ∀ y, count R (live y) ≤ n + 1
  blocks : ∀ l, ∃ d, count R (long l) = (if l ≤ L then b else 0) + t * d
  requests : PartialRow t n L R
  ruler : ∀ J : Rows, View t q J R m a (endAt a b L - 1) →
    (∀ y, count J (live y) ≤ H) → count J (before m a) + b * (H + 1) ≤ z →
    ∀ s, a + W ≤ s + L → s + L < endAt a b L →
      ∃ c d, s ≤ c ∧ d < s + L ∧ peak J n c d

variable {t q H n z m a w L W b k : ℕ} {R S : Rows}

open scoped Classical in
theorem Forest.empty : Forest t q H n z m a 0 L 0 [] where
  range := by simp
  overlap := by simp
  blocks := by intro l; exact ⟨0, by simp⟩
  requests := fun ht => ⟨0, [], ht, no_requests _ _ _⟩
  ruler := by simp only [endAt, zero_mul, add_zero, exists_and_left]; intros; omega

open scoped Classical in
theorem endAt_succ : endAt a (b + 1) L = endAt (a + L + 1) b L := by
  simp only [endAt, Nat.succ_mul]
  omega

open scoped Classical in
/-- Prepend a slot and its child. W is the contribution of the siblings
to its right, so the child's offset is W+1, as in (3). -/
theorem Forest.prepend (child : Tree t q H n z m (a + W + 1) w R)
    (tail : Forest t q H n z (max m w) (a + L + 1) b L W S)
    (ml : m < L) (fit : W + w + 2 ≤ L) :
    Forest t q H n z m a (b + 1) L (W + w + 2) (slot a L :: (R ++ S)) := by
  have far : a + L < endAt (a + L + 1) b L := by unfold endAt; omega
  constructor
  · intro x hx
    rw [endAt_succ]
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨le_rfl, far, ml⟩
    · have := child.range x hx
      omega
    · have := tail.range x hx
      omega
  · intro y
    have left := child.overlap y
    have right := tail.overlap y
    simp only [count_cons, count_append]
    by_cases h : y ≤ a + L
    · have zero : count S (live y) = 0 := by
        apply count_zero
        intro x hx hy
        have := (tail.range x hx).1
        exact (by have := hy.1; omega)
      split_ifs <;> omega
    · have zero : count R (live y) = 0 := by
        apply count_zero
        intro x hx hy
        have := (child.range x hx).2.1
        exact (by have := hy.2; omega)
      have no : ¬live y (slot a L) := fun h' => h (Nat.le_of_lt h'.2)
      simp [zero, no, right]
  · intro l
    obtain ⟨u, hu⟩ := child.blocks l
    obtain ⟨v, hv⟩ := tail.blocks l
    refine ⟨u + v, ?_⟩
    rw [count_cons, count_append, hu, hv, Nat.mul_add]
    by_cases h : l ≤ L <;> simp [long, slot, h]; omega
  · apply prepend_row child.requests tail.requests
    · intro x hx
      have := child.range x hx
      omega
    · intro x hx
      exact (tail.range x hx).1
  · intro J V cap earlyJ s low high
    rw [endAt_succ] at V high
    rw [Nat.succ_mul] at earlyJ
    have single : count J (fun x => a ≤ x.start ∧ x.start < a + L + 1 ∧
        (x.start < a + W + 1 ∨ a + W + 1 + w < x.start)) ≤ 1 := by
      let p := fun i => a ≤ i ∧ i < a + L + 1 ∧ (i < a + W + 1 ∨ a + W + 1 + w < i)
      have bound := V.starts p (by unfold p; intros; omega)
      have left : count R (fun x => p x.start) = 0 := by
        apply count_zero
        intro x hx h
        have := child.range x hx
        have := x.fits
        unfold p at h
        omega
      have right : count S (fun x => p x.start) = 0 := by
        apply count_zero
        intro x hx h
        exact (tail.range x hx).1.not_gt h.2.1
      rw [count_cons, count_append, left, right] at bound
      exact bound.trans (by split_ifs <;> omega)
    by_cases h : s ≤ a + W + 1
    · refine ⟨a + W + 1, a + W + 1 + w, h, by omega, child.force J ?_ cap ?_⟩
      · apply V.restrict (E := slot a L :: S) (by omega) (by omega) le_rfl
        · intro p
          simp only [count_cons, count_append]
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only [slot]; omega
          · have := tail.range x hx
            omega
      · have ll : count J (before m (a + W + 1)) ≤ count J (before m a) +
            count J (fun x => a ≤ x.start ∧ x.start < a + L + 1 ∧
            (x.start < a + W + 1 ∨ a + W + 1 + w < x.start)) := by
          apply split_le
          unfold before
          intros; omega
        omega
    · refine tail.ruler J ?_ cap ?_ s (by omega) high
      · apply V.restrict (E := slot a L :: R) (by omega) le_rfl (le_max_left _ _)
        · intro p
          simp only [count_cons, count_append]
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only [slot]; omega
          · have := child.range x hx
            have := x.fits
            omega
      · have := pass (M := max m w) (by omega) (le_max_left _ _)
          (cap (a + W + 1 + w)) (le_refl (count J (before m a))) single
        omega

open scoped Classical in
/-- Width is chosen before the origin. The empty tree is a leaf point. -/
def Builds (t q H n z k : ℕ) := ∀ m : ℕ, ∃ w : ℕ,
  (t ≤ q + 1 → w + 2 ≤ 2 ^ (4 * (k / t)) * (m + 2)) ∧
  ∀ a : ℕ, ∃ R : Rows, R.length = k ∧ Tree t q H n z m a w R

open scoped Classical in
private theorem siblings (step : Builds t q H n z k) (b m : ℕ) :
    ∃ M W : ℕ, m ≤ M ∧ W ≤ b * (M + 2) ∧
      (t ≤ q + 1 → M + 2 ≤ 2 ^ (4 * (k / t) * b) * (m + 2)) ∧
      ∀ a L, M < L → W ≤ L → ∃ R : Rows,
      R.length = b * (k + 1) ∧ Forest t q H n z m a b L W R := by
  induction b generalizing m with
  | zero => exact ⟨m, 0, le_rfl, by simp, by simp, fun _ _ _ _ => ⟨[], by simp, Forest.empty⟩⟩
  | succ b ih =>
    obtain ⟨w, hwid, hw⟩ := step m
    obtain ⟨M, W, hm, hW, hM, hs⟩ := ih (max m w)
    have mm := (le_max_left _ _).trans hm
    refine ⟨M, W + w + 2, mm, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro large
      have top : max m w + 2 ≤ 2 ^ (4 * (k / t)) * (m + 2) := by
        have power_positive : 0 < 2 ^ (4 * (k / t)) := Nat.pow_pos (by decide)
        have := Nat.le_mul_of_pos_left (m + 2) power_positive
        have := hwid large
        omega
      rw [Nat.mul_succ (4 * (k / t)), pow_add, mul_assoc]
      exact (hM large).trans (Nat.mul_le_mul_left _ top)
    intro a L hL hW
    obtain ⟨R, hr, tr⟩ := hw (a + W + 1)
    obtain ⟨S, hS, ts⟩ := hs (a + L + 1) L hL (by omega)
    refine ⟨_, ?_, Forest.prepend tr ts (mm.trans_lt hL) hW⟩
    simp only [List.length_cons, List.length_append, hr, hS, Nat.succ_mul]
    omega

open scoped Classical in
theorem point : Builds t q H 0 z 0 := by
  intro m
  refine ⟨0, by simp, fun a => ⟨[], rfl, ?_, ?_, ?_, fun _ => ⟨[], no_requests _ _ _⟩, ?_⟩⟩
  · simp
  · simp
  · simp
  · exact fun _ _ _ _ => ⟨a, le_rfl, le_rfl, Nat.zero_le _⟩

open scoped Classical in
theorem node (pos : 0 < b) (mult : t ∣ b) (room : t * (z + q) ≤ b)
    (step : Builds t q H n (z + b * (H + 1)) k) :
    Builds t q H (n + 1) z (b * (k + 1)) := by
  intro m
  obtain ⟨M, W, hm, hW, hM, hs⟩ := siblings step b m
  let L := M + W + 1
  have big : M < L := by unfold L; omega
  have hb : L + 1 ≤ b * (L + 1) := Nat.le_mul_of_pos_left _ pos
  refine ⟨b * (L + 1) - 1, fun large => Width.vertex pos mult room hW large (hM large), ?_⟩
  intro a
  obtain ⟨R, hr, F⟩ := hs a L big (by unfold L; omega)
  have he : a + (b * (L + 1) - 1) = endAt a b L - 1 := by unfold endAt; omega
  have hrange (x) (hx : x ∈ R) := F.range x hx
  have complete := finish_row F.requests (by rw [hr]; exact dvd_mul_of_dvd_left mult _)
  refine ⟨R, hr, ?_, F.overlap, ?_, complete, ?_⟩
  · intro x hx
    have := hrange x hx
    omega
  · intro l
    obtain ⟨d, hd⟩ := F.blocks l
    rw [hd]
    exact dvd_add (by split <;> simp [mult]) (dvd_mul_right _ _)
  · intro J V cap left
    rw [he] at V ⊢
    obtain ⟨d, hd⟩ := F.blocks L
    simp only [le_refl, ↓reduceIte] at hd
    have endL : a + L < endAt a b L := by unfold endAt; omega
    obtain ⟨x, hx, ha, hl, hb'⟩ := V.localize (l := L) (by omega)
      (hm.trans_lt big) (by omega) (fun x hx => by have := hrange x hx; omega)
      (by omega) left
    have := x.fits
    obtain ⟨c, d, hc, hd, hit⟩ := F.ruler J V cap (by omega) x.start
      (by unfold L; omega) (by omega)
    exact peak.step hx ha hb' hc (by omega) hit

open scoped Classical in
/-- Slot count at an arbitrary depth. B is the common ratio of successive
branching factors. -/
def slots (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, b => b * (slots B n (b * B) + 1)

open scoped Classical in
theorem build (ht : 0 < t) (hq : 0 < q) (H n z : ℕ) :
    Builds t q H n z (slots (1 + t * (H + 1)) n (t * (z + q))) := by
  induction n generalizing z with
  | zero => exact point
  | succ n ih =>
    rw [slots]
    apply node (Nat.mul_pos ht (by omega)) (dvd_mul_right _ _) le_rfl
    rw [show t * (z + q) * (1 + t * (H + 1)) = t * (z + t * (z + q) * (H + 1) + q) by ring]
    exact ih _

end
end SlotTree
