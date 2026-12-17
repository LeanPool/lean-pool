/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Schedule

/-! # Polynomial targets for orders 144 through 219 at heights at least twelve

Each band uses a single positive coefficient list for all its heights.
The entries are two-significant-digit upper targets chosen from the
coefficient calculation. A pair `(a,e)` denotes `a * 10^e`
in units of `10⁻¹³²`. The first entry is the coefficient of degree one.
The lists specify concrete polynomials. Their comparisons with the
exponential are proved here. Bounding the character coefficients by
these targets is a separate step.
-/

public section

namespace LiebAll.Cycles.Bands

/-- The common fixed-point denominator for the finite-cycle comparison tables. -/
@[expose] def units : ℕ := 10^132

/-- The coefficient data and covering lines for an interval of matrix orders. -/
structure Band where
  /-- The greatest matrix order covered by the band. -/
  top : ℕ
  /-- Integer mantissas and decimal exponents for the cycle coefficients. -/
  entries : List (ℕ × ℕ)
  /-- The starting grid position for the line-by-line comparison. -/
  start : ℕ
  /-- The bounding lines with the lengths of their respective grid intervals. -/
  blocks : List (Line × ℕ)

/-- Decodes the scaled integer coefficients from the mantissa and exponent pairs. -/
@[expose] def Band.coeffs (d : Band) : List ℕ :=
  d.entries.map (fun p => p.1 * 10^p.2)

/-- Checks coefficient coverage and every bounding-line interval of the band. -/
@[expose] def Band.check (d : Band) : Bool :=
  decide (d.coeffs.length = d.top / 2) && verify units d.coeffs d.top d.start d.blocks

/-- Bounds for the exponential comparison through order 171. -/
@[expose] def to171 : Band where
  top := 171
  entries :=
    [(25,129), (67,127), (29,126), (22,125), (23,124), (31,123), (45,122),
     (63,121), (78,120), (83,119), (78,118), (72,117), (67,116), (64,115),
     (62,114), (60,113), (60,112), (62,111), (64,110), (68,109), (74,108),
     (82,107), (94,106), (11,106), (14,105), (16,104), (20,103), (24,102),
     (28,101), (32,100), (36,99), (38,98), (38,97), (35,96), (30,95),
     (24,94), (19,93), (15,92), (16,91), (23,90), (40,89), (73,88),
     (14,88), (23,87), (39,86), (62,85), (94,84), (14,84), (19,83),
     (24,82), (30,81), (34,80), (37,79), (38,78), (35,77), (31,76),
     (25,75), (19,74), (13,73), (79,71), (45,70), (23,69), (11,68),
     (43,66), (16,65), (49,63), (14,62), (33,60), (69,58), (13,57),
     (22,55), (34,53), (49,51), (63,49), (74,47), (77,45), (69,43),
     (52,41), (32,39), (16,37), (53,34), (13,32), (17,29), (11,26),
     (18,22)]
  start := 35
  blocks :=
    [(.base, 64), (.mid, 74), (.mid, 100), (.mid, 156), (.mid, 281),
     (.high, 526), (.high, 800)]

theorem check171 : to171.check = true := by decide +kernel

/-- Bounds for the exponential comparison through order 203. -/
@[expose] def to203 : Band where
  top := 203
  entries :=
    [(29,129), (85,127), (32,126), (17,125), (15,124), (18,123), (25,122),
     (34,121), (42,120), (43,119), (39,118), (34,117), (30,116), (27,115),
     (24,114), (22,113), (21,112), (19,111), (19,110), (18,109), (18,108),
     (18,107), (19,106), (20,105), (21,104), (23,103), (26,102), (30,101),
     (35,100), (42,99), (50,98), (59,97), (69,96), (79,95), (88,94),
     (92,93), (92,92), (85,91), (73,90), (58,89), (41,88), (27,87),
     (16,86), (79,84), (38,83), (17,82), (67,80), (26,79), (11,78),
     (68,76), (79,75), (13,75), (23,74), (41,73), (69,72), (12,72),
     (18,71), (27,70), (39,69), (53,68), (68,67), (84,66), (99,65),
     (11,65), (12,64), (12,63), (11,62), (88,60), (71,59), (53,58),
     (36,57), (23,56), (14,55), (71,53), (34,52), (15,51), (58,49),
     (20,48), (62,46), (17,45), (41,43), (88,41), (17,40), (29,38),
     (46,36), (67,34), (91,32), (12,31), (14,29), (15,27), (14,25),
     (12,23), (84,20), (51,18), (25,16), (94,13), (26,11), (46,8),
     (48,5), (24,2), (5,0)]
  start := 33
  blocks :=
    [(.base, 71), (.low, 79), (.low, 83), (.mid, 97), (.mid, 140),
     (.mid, 249), (.mid, 488), (.high, 800)]

theorem check203 : to203.check = true := by decide +kernel

/-- Bounds for the exponential comparison through order 219. -/
@[expose] def to219 : Band where
  top := 219
  entries :=
    [(28,129), (79,127), (26,126), (11,125), (72,123), (75,122), (10,122),
     (14,121), (17,120), (17,119), (14,118), (12,117), (94,115), (78,114),
     (65,113), (55,112), (47,111), (40,110), (35,109), (30,108), (27,107),
     (24,106), (21,105), (20,104), (18,103), (17,102), (16,101), (15,100),
     (15,99), (15,98), (15,97), (15,96), (16,95), (17,94), (18,93),
     (19,92), (20,91), (21,90), (22,89), (23,88), (22,87), (21,86),
     (19,85), (16,84), (12,83), (83,81), (54,80), (32,79), (17,78),
     (84,76), (39,75), (17,74), (63,72), (23,71), (77,69), (26,68),
     (84,66), (27,65), (87,63), (30,62), (12,61), (51,59), (36,58),
     (41,57), (60,56), (92,55), (14,55), (21,54), (29,53), (38,52),
     (48,51), (59,50), (68,49), (75,48), (78,47), (77,46), (71,45),
     (63,44), (52,43), (40,42), (29,41), (20,40), (12,39), (69,37),
     (37,36), (18,35), (80,33), (33,32), (12,31), (40,29), (12,28),
     (31,26), (70,24), (15,23), (25,21), (38,19), (48,17), (53,15),
     (50,13), (40,11), (27,9), (15,7), (66,4), (23,2), (21,0),
     (17,0), (13,0), (9,0), (5,0)]
  start := 38
  blocks :=
    [(.base, 87), (.low, 151), (.mid, 306), (.mid, 683), (.high, 800)]

theorem check219 : to219.check = true := by decide +kernel

/-- Choose the band by order. Validity only requires that the order be
at most 219. The choice of targets is intended for heights at least 12. -/
@[expose] def select (n : ℕ) : Band :=
  if n ≤ 171 then to171 else if n ≤ 203 then to203 else to219

theorem select_check (n : ℕ) : (select n).check = true := by
  unfold select
  split
  · exact check171
  split
  · exact check203
  · exact check219

theorem le_top {n : ℕ} (hn : n ≤ 219) : n ≤ (select n).top := by
  unfold select
  split
  · assumption
  split
  · assumption
  · exact hn

theorem length_ge {n : ℕ} (hn : n ≤ 219) : n/2 ≤ (select n).coeffs.length := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (select_check n)).1
  rw [h]
  exact Nat.div_le_div_right (le_top hn)

theorem selected_verified (n : ℕ) :
    verify units (select n).coeffs (select n).top (select n).start (select n).blocks =
      true :=
  (Bool.and_eq_true_iff.mp (select_check n)).2

theorem selected_polynomial (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    egf (units :: (select n).coeffs) x ≤ units * Real.exp (envelope (select n).top x) :=
  verify_sound (selected_verified n) hx

end LiebAll.Cycles.Bands
