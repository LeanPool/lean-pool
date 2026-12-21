/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted the connectivity proof from Lane4LadderDisproof.lean.
module

public import LeanPool.RainbowTournaments.Orientation
public import LeanPool.RainbowTournaments.RainbowPaths

/-! # Strong rainbow connectivity from two long walks -/

@[expose] public section

namespace RainbowTournaments

/-- The color labels of the ascending walk, before restricting them to `Fin n`. -/
def oddColNat (n j : ℕ) : ℕ :=
  if j = 0 then 4
  else if j = 1 then 2
  else if j = 2 then 5
  else if j = 3 then 6
  else if j = n - 3 then 3
  else j + 3

/-- The ascending walk through the vertices `1, …, n - 1`. -/
def oddVert {n : ℕ} (hn : 7 ≤ n) (k : Fin (n - 2 + 1)) : Fin n :=
  ⟨k.val + 1, by have := k.isLt; omega⟩

/-- The edge colors of the ascending walk, indexed by its steps. -/
def oddCol {n : ℕ} (hn : 7 ≤ n) (j : Fin (n - 2)) : Fin n :=
  ⟨oddColNat n j.val, by
    have hj : j.val < n - 2 := j.isLt
    dsimp [oddColNat]
    split_ifs <;> omega⟩

lemma oddCol_inj {n : ℕ} (hn : 7 ≤ n) : Function.Injective (oddCol hn) := by
  intro j₁ j₂ heq
  have hj₁ : j₁.val < n - 2 := j₁.isLt
  have hj₂ : j₂.val < n - 2 := j₂.isLt
  have hval : oddColNat n j₁.val = oddColNat n j₂.val := congrArg Fin.val heq
  dsimp [oddColNat] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

lemma oddSpine_step {n : ℕ} (hn : 7 ≤ n) (j : Fin (n - 2)) :
    ladderRel (oddCol hn j)
      (oddVert hn ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (oddVert hn ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  have hj : j.val < n - 2 := j.isLt
  apply ladderRel_of_lt
  · dsimp [oddVert]; omega
  · change ladderFlip n (oddColNat n j.val) (j.val + 1) (j.val + 2) = true
    dsimp [oddColNat]
    split_ifs with h0 h1 h2 h3 hn3
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl
    · rw [hn3]
      have hsub1 : n - 3 + 1 = n - 2 := by omega
      have hsub2 : n - 3 + 2 = n - 1 := by omega
      rw [hsub1, hsub2]
      unfold ladderFlip
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      rw [pairFlip_self (n - 2) (n - 1)]
      simp
    · unfold ladderFlip
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)]
      have hc1 : j.val + 3 - 2 = j.val + 1 := by omega
      have hc2 : j.val + 3 - 1 = j.val + 2 := by omega
      rw [hc1, hc2, pairFlip_self (j.val + 1) (j.val + 2)]
      simp

/-- The second walk starts at `0, 3, 2` and ends with `n - 1, n - 2`. -/
def evenVertNat (n k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k = 1 then 3
  else if k = 2 then 2
  else if k = n - 3 then n - 1
  else if k = n - 2 then n - 2
  else k + 1

/-- The color labels of the second walk, before restricting them to `Fin n`. -/
def evenColNat (n j : ℕ) : ℕ :=
  if j = 0 then 5
  else if j = 1 then 0
  else if j = 2 then 6
  else if j = n - 4 then 4
  else if j = n - 3 then 1
  else j + 4

/-- The walk through all vertices other than vertex `1`, starting at vertex `0`. -/
def evenVert {n : ℕ} (hn : 7 ≤ n) (k : Fin (n - 2 + 1)) : Fin n :=
  ⟨evenVertNat n k.val, by
    have hk : k.val < n - 2 + 1 := k.isLt
    dsimp [evenVertNat]
    split_ifs <;> omega⟩

/-- The edge colors of the walk starting at vertex `0`, indexed by its steps. -/
def evenCol {n : ℕ} (hn : 7 ≤ n) (j : Fin (n - 2)) : Fin n :=
  ⟨evenColNat n j.val, by
    have hj : j.val < n - 2 := j.isLt
    dsimp [evenColNat]
    split_ifs <;> omega⟩

lemma evenCol_inj {n : ℕ} (hn : 7 ≤ n) : Function.Injective (evenCol hn) := by
  intro j₁ j₂ heq
  have hj₁ : j₁.val < n - 2 := j₁.isLt
  have hj₂ : j₂.val < n - 2 := j₂.isLt
  have hval : evenColNat n j₁.val = evenColNat n j₂.val := congrArg Fin.val heq
  dsimp [evenColNat] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

lemma evenSpine_step {n : ℕ} (hn : 7 ≤ n) (j : Fin (n - 2)) :
    ladderRel (evenCol hn j)
      (evenVert hn ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (evenVert hn ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  have hj : j.val < n - 2 := j.isLt
  by_cases hj0 : j.val = 0
  · apply ladderRel_of_lt
    · change evenVertNat n j.val < evenVertNat n (j.val + 1)
      rw [hj0]; dsimp [evenVertNat]; omega
    · change ladderFlip n (evenColNat n j.val) (evenVertNat n j.val)
        (evenVertNat n (j.val + 1)) = true
      rw [hj0]
      have hv0 : evenVertNat n 0 = 0 := rfl
      have hv1 : evenVertNat n 1 = 3 := rfl
      have hc0 : evenColNat n 0 = 5 := rfl
      rw [hv0, hv1, hc0]; rfl
  · by_cases hj1 : j.val = 1
    · apply ladderRel_of_gt
      · change evenVertNat n (j.val + 1) < evenVertNat n j.val
        rw [hj1]; dsimp [evenVertNat]; omega
      · change ladderFlip n (evenColNat n j.val) (evenVertNat n j.val)
          (evenVertNat n (j.val + 1)) = false
        rw [hj1]
        have hc1 : evenColNat n 1 = 0 := rfl
        rw [hc1]; rfl
    · by_cases hj2 : j.val = 2
      · apply ladderRel_of_lt
        · change evenVertNat n j.val < evenVertNat n (j.val + 1)
          rw [hj2]; dsimp [evenVertNat]; split_ifs <;> omega
        · change ladderFlip n (evenColNat n j.val) (evenVertNat n j.val)
            (evenVertNat n (j.val + 1)) = true
          rw [hj2]
          have hv2 : evenVertNat n 2 = 2 := rfl
          have hv3 : evenVertNat n 3 = 4 := by dsimp [evenVertNat]; split_ifs <;> omega
          have hc2 : evenColNat n 2 = 6 := rfl
          rw [hv2, hv3, hc2]; rfl
      · by_cases hjn4 : j.val = n - 4
        · apply ladderRel_of_lt
          · change evenVertNat n j.val < evenVertNat n (j.val + 1)
            rw [hjn4]; dsimp [evenVertNat]; split_ifs <;> omega
          · change ladderFlip n (evenColNat n j.val) (evenVertNat n j.val)
              (evenVertNat n (j.val + 1)) = true
            rw [hjn4]
            have hvn4 : evenVertNat n (n - 4) = n - 3 := by dsimp [evenVertNat]; split_ifs <;> omega
            have hvn3 : evenVertNat n (n - 4 + 1) = n - 1 := by
              dsimp [evenVertNat]; split_ifs <;> omega
            have hcn4 : evenColNat n (n - 4) = 4 := by dsimp [evenColNat]; split_ifs <;> omega
            rw [hvn4, hvn3, hcn4]
            unfold ladderFlip
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_left_iff.mpr (by omega)]
            rw [pairFlip_self (n - 3) (n - 1)]
            simp
        · by_cases hjn3 : j.val = n - 3
          · apply ladderRel_of_gt
            · change evenVertNat n (j.val + 1) < evenVertNat n j.val
              rw [hjn3]; dsimp [evenVertNat]; split_ifs <;> omega
            · change ladderFlip n (evenColNat n j.val) (evenVertNat n j.val)
                (evenVertNat n (j.val + 1)) = false
              rw [hjn3]
              have hcn3 : evenColNat n (n - 3) = 1 := by dsimp [evenColNat]; split_ifs <;> omega
              rw [hcn3]; rfl
          · apply ladderRel_of_lt
            · change evenVertNat n j.val < evenVertNat n (j.val + 1)
              dsimp [evenVertNat]; split_ifs <;> omega
            · change ladderFlip n (evenColNat n j.val) (evenVertNat n j.val)
                (evenVertNat n (j.val + 1)) = true
              have hv_a : evenVertNat n j.val = j.val + 1 := by
                dsimp [evenVertNat]; split_ifs; all_goals omega
              have hv_b : evenVertNat n (j.val + 1) = j.val + 2 := by
                dsimp [evenVertNat]; split_ifs; all_goals omega
              have hc_m : evenColNat n j.val = j.val + 4 := by
                dsimp [evenColNat]; split_ifs; omega
              rw [hv_a, hv_b, hc_m]
              unfold ladderFlip
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (by omega)]
              have hc1 : j.val + 4 - 3 = j.val + 1 := by omega
              have hc2 : j.val + 4 - 2 = j.val + 2 := by omega
              rw [hc1, hc2, pairFlip_self (j.val + 1) (j.val + 2)]
              simp

theorem ladderRel_src {n : ℕ} (hn : 7 ≤ n) :
    IsStronglyRainbowConnected (ladderRel (n := n)) := by
  intro x y hxy
  have hx_lt : x.val < n := x.isLt
  have hy_lt : y.val < n := y.isLt
  have hval_ne : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · by_cases hx0 : x.val = 0
    · by_cases hy1 : y.val = 1
      · apply hasRainbowPath_one (c₀ := ⟨2, by omega⟩)
        apply ladderRel_of_lt hlt
        change ladderFlip n 2 x.val y.val = true
        rw [hx0, hy1]
        unfold ladderFlip
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), pairFlip_self 0 1]
        rfl
      · have hy2 : 2 ≤ y.val := by omega
        let qNat : ℕ :=
          if y.val = 2 then 2
          else if y.val = 3 then 1
          else if y.val = n - 1 then n - 3
          else if y.val = n - 2 then n - 2
          else y.val - 1
        let p : Fin (n - 2 + 1) := ⟨0, by omega⟩
        let q : Fin (n - 2 + 1) := ⟨qNat, by dsimp [qNat]; split_ifs <;> omega⟩
        have hp_eq : evenVert hn p = x := by
          apply Fin.ext; change evenVertNat n 0 = x.val; dsimp [evenVertNat]; omega
        have hq_eq : evenVert hn q = y := by
          apply Fin.ext
          change evenVertNat n qNat = y.val
          by_cases hy_2 : y.val = 2
          · have hq_v : qNat = 2 := by
              dsimp [qNat]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy_2))]
            rw [hq_v, hy_2]; rfl
          · by_cases hy_3 : y.val = 3
            · have hq_v : qNat = 1 := by
                dsimp [qNat]; split_ifs; omega
              rw [hq_v, hy_3]; rfl
            · by_cases hy_n1 : y.val = n - 1
              · have hq_v : qNat = n - 3 := by dsimp [qNat]; split_ifs; omega
                rw [hq_v, hy_n1]; dsimp [evenVertNat]; split_ifs; all_goals omega
              · by_cases hy_n2 : y.val = n - 2
                · have hq_v : qNat = n - 2 := by dsimp [qNat]; split_ifs; omega
                  rw [hq_v, hy_n2]; dsimp [evenVertNat]; split_ifs; all_goals omega
                · have hq_v : qNat = y.val - 1 := by dsimp [qNat]; split_ifs; omega
                  rw [hq_v]; dsimp [evenVertNat]; split_ifs; all_goals omega
        rw [← hp_eq, ← hq_eq]
        exact hasRainbowPath_of_subwalk (evenVert hn) (evenCol hn)
          (evenCol_inj hn) (evenSpine_step hn) p q (Nat.zero_le _)
    · have hx1 : 1 ≤ x.val := by omega
      let p : Fin (n - 2 + 1) := ⟨x.val - 1, by omega⟩
      let q : Fin (n - 2 + 1) := ⟨y.val - 1, by omega⟩
      have hp_eq : oddVert hn p = x := Fin.ext (by change (x.val - 1) + 1 = x.val; omega)
      have hq_eq : oddVert hn q = y := Fin.ext (by change (y.val - 1) + 1 = y.val; omega)
      rw [← hp_eq, ← hq_eq]
      exact hasRainbowPath_of_subwalk (oddVert hn) (oddCol hn)
        (oddCol_inj hn) (oddSpine_step hn) p q (by change x.val - 1 ≤ y.val - 1; omega)
  · apply hasRainbowPath_one (c₀ := ⟨0, by omega⟩)
    apply ladderRel_of_gt hgt
    change ladderFlip n 0 x.val y.val = false
    rfl

end RainbowTournaments

end
