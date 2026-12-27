/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Bonus

/-!
# Contributions from intermediate layers

Count new distinguishable queries in each intermediate layer.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound
variable {p k R r : ℕ}

theorem insert_credit {α : Type} {s t : Set α} {a b : α} {p : Prop}
    (fin : t.Finite) (incl : s ⊆ t) (at' : a ∈ t) (bt : b ∈ t)
    (a0 : a ∉ s) (b0 : b ∉ s) (ne : a ≠ b)
    (more : p → ∃ c ∈ t, c ∉ s ∧ c ≠ a ∧ c ≠ b) [Decidable p] :
    s.ncard + 2 + (if p then 1 else 0) ≤ t.ncard := by
  have i : insert a (insert b s) ⊆ t :=
    Set.insert_subset at' (Set.insert_subset bt incl)
  have q : a ∉ insert b s := by simp [ne, a0]
  have f := fin.subset incl
  have h : (insert a (insert b s)).ncard = s.ncard + 2 := by
    rw [Set.ncard_insert_of_notMem q (f.insert _), Set.ncard_insert_of_notMem b0 f]
  rw [← h]
  split
  · rename_i e
    obtain ⟨z, z1, z2, z3, z4⟩ := more e
    apply Set.ncard_lt_ncard _ fin
    exact ⟨i, fun sub => (by simpa only [Set.mem_insert_iff, z3, z4, false_or] using sub z1 :
      z ∈ s) |> z2⟩
  simpa using Set.ncard_le_ncard i fin

/-- Exceptional even-period binary case in the first intermediate layer. -/
abbrev common (p k : ℕ) := k = 2 ∧ 2 ∣ p

theorem right_gap (hk : 2 ≤ k) (r : ℕ) (e : ¬ (r = 0 ∧ common p k)) :
    2 < k ^ (r + 1) ∨ g p (k ^ (r + 1)) < k ^ (r + 1) := by
  have lo : k ≤ k^(r+1) := by
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  by_cases t : 2 < k^(r+1)
  · exact Or.inl t
  have u : r = 0 := by
    by_contra w
    have := Nat.pow_lt_pow_right hk (show 1 < r+1 by omega)
    rw [pow_one] at this
    omega
  have d := Nat.gcd_dvd_right p (k^(r+1))
  right
  change g p (k^(r+1)) ∣ _ at d
  have := Nat.le_of_dvd (show 0 < k^(r+1) by omega) d
  by_contra bad
  have q : g p (k^(r+1)) = 2 := by omega
  have dv : g p (k^(r+1)) ∣ p := Nat.gcd_dvd_left _ _
  rw [q] at dv
  exact e ⟨u, by omega, dv⟩

theorem growth (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R)
    (lo : k ^ (r + 1) + 2 ≤ p) :
    (levels p k r).ncard + 4 + (if ¬ (r = 0 ∧ common p k) then 1 else 0)
      ≤ (levels p k (r + 1)).ncard := by
  have he : 2 ≤ k^(r+1) := by
    rw [pow_succ']
    exact hk.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  obtain ⟨n, t, h⟩ := make_gap he lo
  obtain ⟨ch, ok, fail, bad⟩ := h.basePair
  have i := changes.included hk h
  let val (x y : ℕ) := residual k p (query x y n)
  obtain ⟨a, b, ex, yes, no, bit, z, lz, stop⟩ := h.second
  let U := insert (val a b) (insert (val b a) (levels p k r))
  have up : U ⊆ levels p k (r+1) :=
    Set.insert_subset (i _ _) (Set.insert_subset (i _ _) (levels_le hk _ _))
  have neq : val a b ≠ val b a := fun eq =>
    no (((residual_iff hk _ _).mp eq (r+1) 1 he 0 (by omega) 0 (by omega)).mp yes)
  have ua : val a b ∉ levels p k r := ex.new hp hk big h.pos
  have ub : val b a ∉ levels p k r := ex.mirror'.new hp hk big h.pos
  have notin : val a b ∉ insert (val b a) (levels p k r) := by simp [ua, neq]
  have count : U.ncard = (levels p k r).ncard + 2 := by
    have fin := levels_finite hp hk r
    unfold U
    rw [Set.ncard_insert_of_notMem notin (fin.insert _),
      Set.ncard_insert_of_notMem ub fin]
  have flipStart (x y) : starts p x y n ↔ starts p y x n := mirror _ _ _ _ _ _ _ _
  have out (x y) (hc : changes p (k^(r+1)) n x y)
      (u : ¬ starts p x y n) (v : ¬ans p (k^(r+1)) (query x y n) 0 0 0) :
      val x y ∉ U := by
    have test (c d) (e : val x y = val c d) :
        ¬(starts p c d n ∨ ans p (k^(r+1)) (query c d n) 0 0 0) := by
      have t := (residual_iff hk _ _).mp e
      have f : starts p x y n ↔ starts p c d n := by
        simpa only [pow_zero, starts] using t 0 0 (by simp) 0 (by simp) 0 (by simp)
      exact fun w => w.elim (fun q => u (f.mpr q))
        (fun q => v ((t (r+1) 0 (by omega) 0 (by omega) 0 (by omega)).mpr q))
    rintro (e|e|e)
    · exact test a b e bit
    · exact test b a e (bit.imp (flipStart _ _).mp (mirror _ _ _ _ _ _ _ _).mp)
    exact hc.new hp hk big h.pos e
  have left := out _ _ ch h.zeroFails fail
  have right := out _ _ ch.mirror' (fun u => h.zeroFails ((flipStart _ _).mpr u))
    (fun u => fail ((mirror _ _ _ _ _ _ _ _).mpr u))
  rw [show (levels p k r).ncard+4 = U.ncard+2 by omega]
  refine insert_credit (levels_finite hp hk _) up (i 0 (opp p n))
    (i (opp p n) 0) left right ?_ ?_
  · intro w
    exact bad (((residual_iff hk _ _).mp w (r+1) 1 he 0 (by omega) 0 (by omega)).mp ok)
  intro w
  obtain ⟨a, u⟩ := h.third (right_gap hk r w)
  have f : ans p (k^(r+1)) (query a a n) 0 0 0 := fun _ _ => rfl
  refine ⟨_, i a a, ?_, ?_, ?_⟩
  · have excludes (x y) (v : val a a = val x y) :
        ans p (k^(r+1)) (query x y n) 0 0 z :=
      ((residual_iff hk _ _).mp v (r+1) 0 (by omega) 0 (by omega) z lz).mp (fun _ _ => rfl)
    rintro (e|e|e)
    · exact stop (excludes _ _ e)
    · exact stop ((mirror _ _ _ _ _ _ _ _).mpr (excludes _ _ e))
    exact u.new hp hk big h.pos e
  · intro w'
    exact fail (((residual_iff hk _ _).mp w' (r+1) 0 (by omega) 0 (by omega) 0 (by omega)).mp f)
  intro w'
  exact fail ((mirror _ _ _ _ _ _ _ _).mpr
    (((residual_iff hk _ _).mp w' (r+1) 0 (by omega) 0 (by omega) 0 (by omega)).mp f))

end MarkerWindows
