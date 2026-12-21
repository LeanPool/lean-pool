/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Selection
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.CellSelection
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MidSelection

/-! # Matching the short-support intervals to the cycle bounds -/

public section

namespace Lieb.Tableau
namespace Machine

open LiebAll.Cycles.Bands

variable {n h : ℕ} (R : ℕ → Cell → Targets → Prop)


private theorem liftSmall {i j : ℕ} {x y : Cell} {t : Targets} {P : Prop} [Decidable P]
    (hx : P → R i x t) (hy : ¬P → R j y t) :
    R (if P then i else j) (if P then x else y) t := by
  split <;> [exact hx ‹_›; exact hy ‹_›]

private theorem liftMid {i j : ℕ} {x y : Mid} {P : Prop} [Decidable P]
    (hx : R i x.cell x.target) (hy : R j y.cell y.target) :
    R (if P then i else j) (if P then x else y).cell (if P then x else y).target := by
  split <;> assumption

theorem small_match (hn : n ≤ 219)
    (h0 : R 0 cell144h12 targets171)
    (h1 : R 1 cell145h12 targets171)
    (h2 : R 2 cell146h12 targets171)
    (h3 : R 3 cell147h12 targets171)
    (h4 : R 4 cell151h12 targets171)
    (h5 : R 5 cell155h12 targets171)
    (h6 : R 6 cell163h12 targets171)
    (h7 : R 7 cell171h12 targets171)
    (h8 : R 8 cell171h13 targets171)
    (h9 : R 9 cell179h12 targets203)
    (h10 : R 10 cell179h13 targets203)
    (h11 : R 11 cell187h12 targets203)
    (h12 : R 12 cell187h13 targets203)
    (h13 : R 13 cell195h12 targets203)
    (h14 : R 14 cell195h13 targets203)
    (h15 : R 15 cell203h12 targets203)
    (h16 : R 16 cell203h13 targets203)
    (h17 : R 17 cell203h14 targets203)
    (h18 : R 18 cell211h12 targets219)
    (h19 : R 19 cell211h13 targets219)
    (h20 : R 20 cell211h14 targets219)
    (h21 : R 21 cell219h12 targets219)
    (h22 : R 22 cell219h13 targets219)
    (h23 : R 23 cell219h14 targets219) :
    R (select n h) (cellFor n h) (targets n) := by
  simp only [select, ite_eq_left hn, cellFor]
  refine liftSmall R (fun hu => ?_) (fun hneg0 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h0
  refine liftSmall R (fun hu => ?_) (fun hneg1 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h1
  refine liftSmall R (fun hu => ?_) (fun hneg2 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h2
  refine liftSmall R (fun hu => ?_) (fun hneg3 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h3
  refine liftSmall R (fun hu => ?_) (fun hneg4 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h4
  refine liftSmall R (fun hu => ?_) (fun hneg5 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h5
  refine liftSmall R (fun hu => ?_) (fun hneg6 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact h6
  refine liftSmall R (fun hu => ?_) (fun hneg7 => ?_)
  · rw [targets, ite_eq_left (show n ≤ 171 from hu.trans (by decide))]
    exact liftSmall R (fun _ => h7) (fun _ => h8)
  refine liftSmall R (fun hu => ?_) (fun hneg8 => ?_)
  · rw [targets, ite_eq_right hneg7, ite_eq_left (show n ≤ 203 from hu.trans (by decide))]
    exact liftSmall R (fun _ => h9) (fun _ => h10)
  refine liftSmall R (fun hu => ?_) (fun hneg9 => ?_)
  · rw [targets, ite_eq_right hneg7, ite_eq_left (show n ≤ 203 from hu.trans (by decide))]
    exact liftSmall R (fun _ => h11) (fun _ => h12)
  refine liftSmall R (fun hu => ?_) (fun hneg10 => ?_)
  · rw [targets, ite_eq_right hneg7, ite_eq_left (show n ≤ 203 from hu.trans (by decide))]
    exact liftSmall R (fun _ => h13) (fun _ => h14)
  refine liftSmall R (fun hu => ?_) (fun hneg11 => ?_)
  · rw [targets, ite_eq_right hneg7, ite_eq_left (show n ≤ 203 from hu.trans (by decide))]
    exact liftSmall R (fun _ => h15) (fun _ => liftSmall R (fun _ => h16) (fun _ => h17))
  refine liftSmall R (fun hu => ?_) (fun hneg12 => ?_)
  · rw [targets, ite_eq_right hneg7, ite_eq_right hneg11]
    exact liftSmall R (fun _ => h18) (fun _ => liftSmall R (fun _ => h19) (fun _ => h20))
  rw [targets, ite_eq_right hneg7, ite_eq_right hneg11]
  exact liftSmall R (fun _ => h21) (fun _ => liftSmall R (fun _ => h22) (fun _ => h23))

private theorem choose {i j : ℕ} {x : Cell} {t : Targets} {P : Prop} [Decidable P]
    (hi : R i x t) (hj : R j x t) : R (if P then i else j) x t := by
  split <;> assumption

private theorem group4 (n h : ℕ)
    (h48 : R 48 cell288b4 targets323)
    (h49 : R 49 cell288b4 targets323)
    (h50 : R 50 cell288b4 targets323)
    (h51 : R 51 cell288b4 targets323)
    (h52 : R 52 cell288b6 targets323)
    (h53 : R 53 cell288b6 targets323) :
    let z := (if 100*h ≤ 81*n then ⟨cell288b4, to323, targets323⟩ else ⟨cell288b6, to323,
      targets323⟩ : Mid)
    R (if 2500*h ≤ 1521*n then 48 else
      if 2500*h ≤ 1681*n then 49 else
      if 2500*h ≤ 1849*n then 50 else
      if 100*h ≤ 81*n then 51 else
      if 2500*h ≤ 2209*n then 52 else
      53) z.cell z.target := by
  dsimp only
  split_ifs <;> first | assumption | omega

private theorem group5 (n h : ℕ)
    (h54 : R 54 cell323b4 targets323)
    (h55 : R 55 cell323b4 targets323)
    (h56 : R 56 cell323b4 targets323)
    (h57 : R 57 cell323b4 targets323)
    (h58 : R 58 cell323b7 targets323)
    (h59 : R 59 cell323b7 targets323)
    (h60 : R 60 cell323b7 targets323) :
    let z := (if 100*h ≤ 81*n then ⟨cell323b4, to323, targets323⟩ else ⟨cell323b7, to323,
      targets323⟩ : Mid)
    R (if 2500*h ≤ 1521*n then 54 else
      if 2500*h ≤ 1681*n then 55 else
      if 2500*h ≤ 1849*n then 56 else
      if 100*h ≤ 81*n then 57 else
      if 2500*h ≤ 2209*n then 58 else
      if 2500*h ≤ 2401*n then 59 else
      60) z.cell z.target := by
  dsimp only
  split_ifs <;> first | assumption | omega

private theorem group8 (n h : ℕ)
    (h77 : R 77 cell440b4 targets440)
    (h78 : R 78 cell440b4 targets440)
    (h79 : R 79 cell440b4 targets440)
    (h80 : R 80 cell440b4 targets440)
    (h81 : R 81 cell440b4 targets440)
    (h82 : R 82 cell440b7 targets440)
    (h83 : R 83 cell440b7 targets440)
    (h84 : R 84 cell440b7 targets440) :
    let z := (if 100*h ≤ 81*n then ⟨cell440b4, to440, targets440⟩ else ⟨cell440b7, to440,
      targets440⟩ : Mid)
    R (if 2500*h ≤ 1369*n then 77 else
      if 2500*h ≤ 1521*n then 78 else
      if 2500*h ≤ 1681*n then 79 else
      if 2500*h ≤ 1849*n then 80 else
      if 100*h ≤ 81*n then 81 else
      if 2500*h ≤ 2209*n then 82 else
      if 2500*h ≤ 2401*n then 83 else
      84) z.cell z.target := by
  dsimp only
  split_ifs <;> first | assumption | omega

private theorem group9 (n h : ℕ)
    (h85 : R 85 cell484b5 targets528)
    (h86 : R 86 cell484b5 targets528)
    (h87 : R 87 cell484b5 targets528)
    (h88 : R 88 cell484b5 targets528)
    (h89 : R 89 cell484b5 targets528)
    (h90 : R 90 cell484b5 targets528)
    (h91 : R 91 cell484b7 targets528)
    (h92 : R 92 cell484b7 targets528) :
    let z := (if 2500*h ≤ 2209*n then ⟨cell484b5, to528, targets528⟩ else ⟨cell484b7, to528,
      targets528⟩ : Mid)
    R (if 2500*h ≤ 1369*n then 85 else
      if 2500*h ≤ 1521*n then 86 else
      if 2500*h ≤ 1681*n then 87 else
      if 2500*h ≤ 1849*n then 88 else
      if 100*h ≤ 81*n then 89 else
      if 2500*h ≤ 2209*n then 90 else
      if 2500*h ≤ 2401*n then 91 else
      92) z.cell z.target := by
  dsimp only
  split_ifs <;> first | assumption | omega

private theorem group10 (n h : ℕ)
    (h93 : R 93 cell528b5 targets528)
    (h94 : R 94 cell528b5 targets528)
    (h95 : R 95 cell528b5 targets528)
    (h96 : R 96 cell528b5 targets528)
    (h97 : R 97 cell528b5 targets528)
    (h98 : R 98 cell528b5 targets528)
    (h99 : R 99 cell528b7 targets528)
    (h100 : R 100 cell528b7 targets528) :
    let z := (if 2500*h ≤ 2209*n then ⟨cell528b5, to528, targets528⟩ else ⟨cell528b7, to528,
      targets528⟩ : Mid)
    R (if 2500*h ≤ 1369*n then 93 else
      if 2500*h ≤ 1521*n then 94 else
      if 2500*h ≤ 1681*n then 95 else
      if 2500*h ≤ 1849*n then 96 else
      if 100*h ≤ 81*n then 97 else
      if 2500*h ≤ 2209*n then 98 else
      if 2500*h ≤ 2401*n then 99 else
      100) z.cell z.target := by
  dsimp only
  split_ifs <;> first | assumption | omega

theorem mid_match (hn : 220 ≤ n)
    (h24 : R 24 cell229b7 targets271)
    (h25 : R 25 cell229b7 targets271)
    (h26 : R 26 cell229b7 targets271)
    (h27 : R 27 cell229b7 targets271)
    (h28 : R 28 cell229b7 targets271)
    (h29 : R 29 cell229b7 targets271)
    (h30 : R 30 cell242b7 targets271)
    (h31 : R 31 cell242b7 targets271)
    (h32 : R 32 cell242b7 targets271)
    (h33 : R 33 cell242b7 targets271)
    (h34 : R 34 cell242b7 targets271)
    (h35 : R 35 cell242b7 targets271)
    (h36 : R 36 cell242b7 targets271)
    (h37 : R 37 cell255b6 targets271)
    (h38 : R 38 cell255b6 targets271)
    (h39 : R 39 cell255b6 targets271)
    (h40 : R 40 cell255b6 targets271)
    (h41 : R 41 cell255b6 targets271)
    (h42 : R 42 cell271b7 targets271)
    (h43 : R 43 cell271b7 targets271)
    (h44 : R 44 cell271b7 targets271)
    (h45 : R 45 cell271b7 targets271)
    (h46 : R 46 cell271b7 targets271)
    (h47 : R 47 cell271b7 targets271)
    (h48 : R 48 cell288b4 targets323)
    (h49 : R 49 cell288b4 targets323)
    (h50 : R 50 cell288b4 targets323)
    (h51 : R 51 cell288b4 targets323)
    (h52 : R 52 cell288b6 targets323)
    (h53 : R 53 cell288b6 targets323)
    (h54 : R 54 cell323b4 targets323)
    (h55 : R 55 cell323b4 targets323)
    (h56 : R 56 cell323b4 targets323)
    (h57 : R 57 cell323b4 targets323)
    (h58 : R 58 cell323b7 targets323)
    (h59 : R 59 cell323b7 targets323)
    (h60 : R 60 cell323b7 targets323)
    (h61 : R 61 cell360b7 targets400)
    (h62 : R 62 cell360b7 targets400)
    (h63 : R 63 cell360b7 targets400)
    (h64 : R 64 cell360b7 targets400)
    (h65 : R 65 cell360b7 targets400)
    (h66 : R 66 cell360b7 targets400)
    (h67 : R 67 cell360b7 targets400)
    (h68 : R 68 cell360b7 targets400)
    (h69 : R 69 cell400b7 targets400)
    (h70 : R 70 cell400b7 targets400)
    (h71 : R 71 cell400b7 targets400)
    (h72 : R 72 cell400b7 targets400)
    (h73 : R 73 cell400b7 targets400)
    (h74 : R 74 cell400b7 targets400)
    (h75 : R 75 cell400b7 targets400)
    (h76 : R 76 cell400b7 targets400)
    (h77 : R 77 cell440b4 targets440)
    (h78 : R 78 cell440b4 targets440)
    (h79 : R 79 cell440b4 targets440)
    (h80 : R 80 cell440b4 targets440)
    (h81 : R 81 cell440b4 targets440)
    (h82 : R 82 cell440b7 targets440)
    (h83 : R 83 cell440b7 targets440)
    (h84 : R 84 cell440b7 targets440)
    (h85 : R 85 cell484b5 targets528)
    (h86 : R 86 cell484b5 targets528)
    (h87 : R 87 cell484b5 targets528)
    (h88 : R 88 cell484b5 targets528)
    (h89 : R 89 cell484b5 targets528)
    (h90 : R 90 cell484b5 targets528)
    (h91 : R 91 cell484b7 targets528)
    (h92 : R 92 cell484b7 targets528)
    (h93 : R 93 cell528b5 targets528)
    (h94 : R 94 cell528b5 targets528)
    (h95 : R 95 cell528b5 targets528)
    (h96 : R 96 cell528b5 targets528)
    (h97 : R 97 cell528b5 targets528)
    (h98 : R 98 cell528b5 targets528)
    (h99 : R 99 cell528b7 targets528)
    (h100 : R 100 cell528b7 targets528) :
    R (select n h) (midFor n h).cell (midFor n h).target := by
  have neg (m : ℕ) (hm : m ≤ 219) : ¬n ≤ m := by omega
  simp only [select, midFor, mul_assoc,
    ite_eq_right (neg 144 (by decide)),
    ite_eq_right (neg 145 (by decide)),
    ite_eq_right (neg 146 (by decide)),
    ite_eq_right (neg 147 (by decide)),
    ite_eq_right (neg 151 (by decide)),
    ite_eq_right (neg 155 (by decide)),
    ite_eq_right (neg 163 (by decide)),
    ite_eq_right (neg 171 (by decide)),
    ite_eq_right (neg 179 (by decide)),
    ite_eq_right (neg 187 (by decide)),
    ite_eq_right (neg 195 (by decide)),
    ite_eq_right (neg 203 (by decide)),
    ite_eq_right (neg 211 (by decide)),
    ite_eq_right (neg 219 (by decide))]
  refine liftMid R ?_ ?_
  · exact choose R h24 (choose R h25 (choose R h26 (choose R h27 (choose R h28 (h29)))))
  refine liftMid R ?_ ?_
  · exact choose R h30 (choose R h31 (choose R h32 (choose R h33 (choose R h34 (choose R h35
      (h36))))))
  refine liftMid R ?_ ?_
  · exact choose R h37 (choose R h38 (choose R h39 (choose R h40 (h41))))
  refine liftMid R ?_ ?_
  · exact choose R h42 (choose R h43 (choose R h44 (choose R h45 (choose R h46 (h47)))))
  refine liftMid R ?_ ?_
  · exact group4 R n (h*h) h48 h49 h50 h51 h52 h53
  refine liftMid R ?_ ?_
  · exact group5 R n (h*h) h54 h55 h56 h57 h58 h59 h60
  refine liftMid R ?_ ?_
  · exact choose R h61 (choose R h62 (choose R h63 (choose R h64 (choose R h65 (choose R h66
      (choose R h67 (h68)))))))
  refine liftMid R ?_ ?_
  · exact choose R h69 (choose R h70 (choose R h71 (choose R h72 (choose R h73 (choose R h74
      (choose R h75 (h76)))))))
  refine liftMid R ?_ ?_
  · exact group8 R n (h*h) h77 h78 h79 h80 h81 h82 h83 h84
  refine liftMid R ?_ ?_
  · exact group9 R n (h*h) h85 h86 h87 h88 h89 h90 h91 h92
  exact group10 R n (h*h) h93 h94 h95 h96 h97 h98 h99 h100

end Machine

end Lieb.Tableau
