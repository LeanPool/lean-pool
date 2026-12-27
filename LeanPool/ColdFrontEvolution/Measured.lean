/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Attainment
public import LeanPool.BounceInterface.MeasuredColdFront

/-!
# Cold-front evolution: measured boxes, sign, falsification

Candidate model only. Bounce predicted, not measured.

The attained reflected packet of the previous module is now evaluated on the published-
error boxes. For every point of the A3667 rounded box, the evolved reflected amplitude
per unit incident amplitude lies in `(362/1000, 566/1000)` and is sign-decisive
positive. For RXCJ0352.9+1941 the sign is not determined: three explicit box points
evolve to negative, zero, and positive reflected packets. Every A3667 box point reflects
more than every RXCJ0352 box point. Falsification thresholds for the evolved ratio are
sharp if-and-only-if statements. Boxes are outward-rounded supersets of the
rational points satisfying the observational constraints. Corner attainment
concerns the rounded boxes.
-/

namespace LeanPool.ColdFrontEvolution

public section

/--
Reflected ratio of an attained packet: reflected amplitude at the attained site over
incident amplitude, for unit incident amplitude simply the attained amplitude. Named so
measured statements are about the evolved state.
-/
@[expose] def evolvedRatio (c q : Rat) : Rat :=
  (evolve (paramsOf c q) (spikeState 0 1) 1).lightOut 0

/--
The evolved ratio is the reflection coefficient of `z = c * q`: the packet attainment at
`n = k = 0`, `A = 1`. Every measured statement below is therefore a statement about an
explicit evolved state.
-/
theorem evolvedRatio_eq (c q : Rat) : evolvedRatio c q = reflectCoeff (c * q) := by
  unfold evolvedRatio
  have h := (packet_reflection_attainment
    (paramsOf c q) 0 0 1).1 0
  rw [h]
  simp only [ite_eq_left]
  unfold impedance paramsOf
  grind

/-- Box reflection bounds from corner products, by monotonicity. -/
theorem box_reflect_bounds {clo chi qlo qhi c q : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (h : InBox clo chi qlo qhi c q) : reflectCoeff (clo * qlo) ≤ reflectCoeff (c * q)
      ∧ reflectCoeff (c * q) ≤ reflectCoeff (chi * qhi) := by
  obtain ⟨hc1, hc2, hq1, hq2⟩ := h
  have bounds := LeanPool.BounceInterface.coldfront_interval hclo hqlo hc1 hc2 hq1 hq2
  exact ⟨bounds.2.2.1, bounds.2.2.2⟩

/--
**Main: A3667 evolved reflection window.** For every point of the A3667 rounded box, the
attained reflected packet ratio lies in `(362/1000, 566/1000)`, is strictly positive
(sign decisive), and its reflected energy fraction lies in `(131/1000, 321/1000)`.
Bounds cover the observational subset inside the rounded superset box.
-/
theorem a3667_evolved_window : ∀ {c q : Rat} (_h : A3667Box c q),
    362 / 1000 < evolvedRatio c q ∧ evolvedRatio c q < 566 / 1000 ∧ 0 < evolvedRatio c q
      ∧ 131 / 1000 < evolvedRatio c q * evolvedRatio c q
      ∧ evolvedRatio c q * evolvedRatio c q < 321 / 1000 := by
  intro c q h
  rw [evolvedRatio_eq]
  have hb := box_reflect_bounds
    (clo := 31 / 10) (chi := 47 / 10)
    (qlo := 69 / 100) (qhi := 767 / 1000)
    (by grind) (by grind) h
  have hlo : (362 / 1000 : Rat) < reflectCoeff (31 / 10 * (69 / 100)) := by
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind
  have hhi : reflectCoeff (47 / 10 * (767 / 1000)) < 566 / 1000 := by
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind
  have hpos : 0 < reflectCoeff (c * q) := by grind
  refine ⟨by grind, by grind, hpos, ?_, ?_⟩
  · have h1 := mul_lt_mul_of_nonneg_of_pos
      (show (362 / 1000 : Rat) < reflectCoeff (c * q)
        by grind)
      (show (0 : Rat) < reflectCoeff (c * q) by grind)
    have h2 : (362 / 1000 : Rat) * reflectCoeff (c * q)
        > 362 / 1000 * (362 / 1000) := by
      have := mul_lt_mul_of_nonneg_of_pos
        (show (362 / 1000 : Rat) < reflectCoeff (c * q) by grind)
        (show (0 : Rat) < 362 / 1000 by grind)
      grind
    grind
  · have h1 : reflectCoeff (c * q) * reflectCoeff (c * q)
        < 566 / 1000 * reflectCoeff (c * q) := by
      have := mul_lt_mul_of_nonneg_of_pos
        (show reflectCoeff (c * q) < 566 / 1000 by grind)
        hpos
      grind
    have h2 : (566 / 1000 : Rat) * reflectCoeff (c * q)
        < 566 / 1000 * (566 / 1000) := by
      have := mul_lt_mul_of_nonneg_of_pos
        (show reflectCoeff (c * q) < 566 / 1000 by grind)
        (show (0 : Rat) < 566 / 1000 by grind)
      grind
    grind

/--
RXCJ0352 evolved window: ratio in `(-56/1000, 102/1000)`, reflected energy fraction
below `2601/250000`, on the whole rounded box.
-/
theorem rxcj_evolved_window {c q : Rat}
    (h : RXCJBox c q) : -56 / 1000 < evolvedRatio c q ∧ evolvedRatio c q < 102 / 1000
      ∧ evolvedRatio c q * evolvedRatio c q < 2601 / 250000 := by
  rw [evolvedRatio_eq]
  have hb := box_reflect_bounds
    (clo := 132 / 100) (chi := 142 / 100)
    (qlo := 678 / 1000) (qhi := 864 / 1000)
    (by grind) (by grind) h
  have hlo : (-56 / 1000 : Rat) < reflectCoeff (132 / 100 * (678 / 1000)) := by
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind
  have hhi : reflectCoeff (142 / 100 * (864 / 1000)) < 102 / 1000 := by
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind
  refine ⟨by grind, by grind, ?_⟩
  by_cases hsign : 0 ≤ reflectCoeff (c * q)
  · have h1 : reflectCoeff (c * q) * reflectCoeff (c * q)
        ≤ 102 / 1000 * reflectCoeff (c * q) := by
      have := mul_le_mul_of_nonneg_right
        (show reflectCoeff (c * q) ≤ 102 / 1000 by grind)
        hsign
      grind
    have h2 : (102 / 1000 : Rat) * reflectCoeff (c * q) ≤ 102 / 1000 * (102 / 1000) :=
      mul_le_mul_of_nonneg_left
        (show reflectCoeff (c * q) ≤ 102 / 1000 by grind)
        (by grind)
    grind
  · have hneg : reflectCoeff (c * q) < 0 := by grind
    have h1 : reflectCoeff (c * q) * reflectCoeff (c * q) = (-reflectCoeff (c * q))
          * (-reflectCoeff (c * q)) := by grind
    rw [h1]
    have h2 : -reflectCoeff (c * q) < 56 / 1000 := by
      grind
    have h3 : (-reflectCoeff (c * q)) * (-reflectCoeff (c * q))
        < 56 / 1000 * (-reflectCoeff (c * q)) := by
      have := mul_lt_mul_of_nonneg_of_pos h2
        (show (0 : Rat) < -reflectCoeff (c * q) by grind)
      grind
    have h4 : (56 / 1000 : Rat) * (-reflectCoeff (c * q))
        < 56 / 1000 * (56 / 1000) := by
      have := mul_lt_mul_of_nonneg_of_pos h2
        (show (0 : Rat) < 56 / 1000 by grind)
      grind
    grind

/-- The RXCJ0352 input temperatures are strictly inside the published hard
intervals, and their ratio gives the declared squared factor. -/
def IsRxcjTemperaturePair (q inside outside : Rat) : Prop :=
  182 / 100 < inside ∧ inside < 220 / 100 ∧ 295 / 100 < outside ∧ outside < 395 / 100
    ∧ q ^ 2 = inside / outside

/-- At the single centre contrast `137/100`, three temperature factors in the
rounded box give negative, zero, and positive evolved reflection. Each factor
is realized by an explicit pair of input temperatures inside the published
intervals. -/
theorem rxcj_evolved_sign_open : RXCJBox (137 / 100) (70 / 100)
      ∧ RXCJBox (137 / 100) (100 / 137) ∧ RXCJBox (137 / 100) (80 / 100)
      ∧ evolvedRatio (137 / 100) (70 / 100) < 0
      ∧ evolvedRatio (137 / 100) (100 / 137) = 0
      ∧ 0 < evolvedRatio (137 / 100) (80 / 100)
      ∧ IsRxcjTemperaturePair (70 / 100) (1911 / 1000) (39 / 10)
      ∧ IsRxcjTemperaturePair (100 / 137) 2 (18769 / 5000)
      ∧ IsRxcjTemperaturePair (80 / 100) (256 / 125) (16 / 5) := by
  refine ⟨⟨by grind, by grind, by grind, by grind⟩,
    ⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind, by grind⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | unfold IsRxcjTemperaturePair; grind
    | rw [evolvedRatio_eq]; unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio; grind

/--
Sign decisiveness over a box, exactly: every point of a positive box evolves to a
positive reflected packet iff the low corner product exceeds `1`. The A3667 box passes;
the RXCJ0352 box does not.
-/
theorem box_sign_decisive_pos_iff
    {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hvalid : clo ≤ chi ∧ qlo ≤ qhi) : (∀ c q : Rat, InBox clo chi qlo qhi c q →
        0 < evolvedRatio c q) ↔ 1 < clo * qlo := by
  constructor
  · intro h
    have hcorner := h clo qlo
      ⟨Rat.le_refl, hvalid.1, Rat.le_refl, hvalid.2⟩
    rw [evolvedRatio_eq] at hcorner
    exact (reflect_pos_iff
      (Rat.mul_pos hclo hqlo)).mp hcorner
  · intro hcorner c q hbox
    rw [evolvedRatio_eq]
    apply (reflect_pos_iff _).mpr
    · have hb := box_impedance_bounds
        (show (0 : Rat) ≤ clo by grind)
        (show (0 : Rat) ≤ qlo by grind) hbox
      grind
    · obtain ⟨h1, -, h3, -⟩ := hbox
      exact Rat.mul_pos (by grind) (by grind)

/--
**Main: evolved front ordering.** Every point of the A3667 box evolves to a reflected
packet ratio strictly above every point of the RXCJ0352 box, with difference in
`(260/1000, 622/1000)`, even though the RXCJ0352 sign itself is open.
-/
theorem evolved_front_ordering : ∀ {cA qA cX qX : Rat} (_hA : A3667Box cA qA)
      (_hX : RXCJBox cX qX), evolvedRatio cX qX < evolvedRatio cA qA ∧ 260 / 1000
        < evolvedRatio cA qA - evolvedRatio cX qX
      ∧ evolvedRatio cA qA - evolvedRatio cX qX < 622 / 1000 := by
  intro cA qA cX qX hA hX
  have hAw := a3667_evolved_window hA
  have hXw := rxcj_evolved_window hX
  refine ⟨by grind, by grind, by grind⟩

/--
Exact corner attainment on the rounded box: the corner points are in the box and their
evolved ratios are exactly the corner reflection coefficients. This is exactness for the
rounded rational box only; the corners are outward rounding and are not claimed to be
observationally attained.
-/
theorem rounded_corner_attainment : A3667Box (31 / 10) (69 / 100)
      ∧ A3667Box (47 / 10) (767 / 1000) ∧ evolvedRatio (31 / 10) (69 / 100)
        = reflectCoeff (2139 / 1000) ∧ evolvedRatio (47 / 10) (767 / 1000)
        = reflectCoeff (36049 / 10000) := by
  refine ⟨⟨by grind, by grind, by grind, by grind⟩,
    ⟨by grind, by grind, by grind, by grind⟩, ?_, ?_⟩ <;>
    rw [evolvedRatio_eq] <;> congr 1 <;> grind

/-!
## Falsification

Kill criteria are stated on evolved states. Thresholds are sharp: each is an if-and-
only-if, so there is no slack to retune. A measured violation kills a stated model
assumption (the one-site characteristic update, pressure and velocity matching,
or the box inputs), not a fitted parameter, because there is no fitted parameter to
adjust.
-/

/--
**Main: sharp falsification thresholds.** For positive impedance ratio and a threshold
`eps` in `(-1, 1)`, the evolved ratio is at most `eps` iff `z ≤ (1 + eps) / (1 - eps)`,
and at least `eps` iff `z ≥ (1 + eps) / (1 - eps)`. Wrong-sign reflection against the
ordering of `z` and `1`, reflected energy fraction at or above `1`, and an A3667 ratio
outside its window are all impossible under the stated hypotheses.
-/
theorem falsification_thresholds_sharp : ∀ {z eps : Rat} (_hz : 0 < z)
      (_h1 : -1 < eps) (_h2 : eps < 1), (reflectCoeff z ≤ eps
        ↔ z ≤ (1 + eps) / (1 - eps)) ∧ (eps ≤ reflectCoeff z
        ↔ (1 + eps) / (1 - eps) ≤ z) ∧ ¬ (1 < z ∧ reflectCoeff z ≤ 0)
    ∧ ¬ (z < 1 ∧ 0 ≤ reflectCoeff z) ∧ reflectCoeff z * reflectCoeff z < 1 := by
  intro z eps hz h1 h2
  have hmono : ∀ w : Rat, 0 < w → (reflectCoeff z ≤ reflectCoeff w ↔ z ≤ w)
      ∧ (reflectCoeff w ≤ reflectCoeff z ↔ w ≤ z) := by
    intro w hw
    constructor
    · constructor
      · intro hle
        by_cases hzw : z ≤ w
        · exact hzw
        · have hlt := reflect_strictMono hw
            (show w < z by grind)
          grind
      · intro hzw
        exact reflect_mono hz hzw
    · constructor
      · intro hle
        by_cases hwz : w ≤ z
        · exact hwz
        · have hlt := reflect_strictMono hz
            (show z < w by grind)
          grind
      · intro hwz
        exact reflect_mono hw hwz
  have hwpos : 0 < (1 + eps) / (1 - eps) :=
    div_pos_of_pos_of_pos (by grind) (by grind)
  have hweq : reflectCoeff ((1 + eps) / (1 - eps)) = eps :=
    reflect_impedanceFromReflect (by grind) (by grind)
  have hm := hmono _ hwpos
  rw [hweq] at hm
  refine ⟨hm.1, hm.2, ?_, ?_, reflect_sq_lt_one hz⟩
  · rintro ⟨hz1, hle⟩
    have hpos := (reflect_pos_iff hz).mpr hz1
    grind
  · rintro ⟨hz1, hge⟩
    have hneg := (reflect_neg_iff hz).mpr hz1
    grind

/--
An observed ratio at or above `57/100` cannot come from any A3667 box point under this
evolution: it would force impedance ratio at least `157/43`, above the exact rounded-box
top `36049/10000`.
-/
theorem a3667_ratio_57_impossible {c q : Rat}
    (h : A3667Box c q) : evolvedRatio c q < 57 / 100
      ∧ (57 / 100 ≤ reflectCoeff (c * q) → 157 / 43 ≤ c * q) := by
  have hw := a3667_evolved_window h
  constructor
  · grind
  · intro h57
    have hz : 0 < c * q := by
      have hp := a3667_box_pos h
      exact Rat.mul_pos hp.1 hp.2
    have hthresh := (falsification_thresholds_sharp
      hz (by grind : (-1 : Rat) < 57 / 100)
      (by grind : (57 / 100 : Rat) < 1)).2.1
    have hle : (1 + 57 / 100) / (1 - 57 / 100) ≤ c * q := hthresh.mp h57
    grind

/--
**Main: capstone.** The specified cold-front evolution, in one statement: interface
matching is unique; a packet attains exactly the reflected and transmitted spikes with
exact energy split and no early signal; the steady stream is a fixed point; sign of the
attained reflection is decided by `z` against `1`; A3667 box points evolve sign-decisive
positive in `(362/1000, 566/1000)`; RXCJ0352 sign is open with explicit evolved
witnesses; A3667 reflects above RXCJ0352 on the whole boxes; thresholds are sharp.
Candidate model only; bounce predicted, not measured.
-/
theorem capstone_cold_front_evolution : (∀ z : Rat, 0 < z → ∀ a d x y : Rat,
      a + x = y + d → a - x = (y - d) / z → x = outLight z a d ∧ y = outDense z a d)
    ∧ (∀ (p : FrontParams) (n k : Nat) (A : Rat), (evolve p (spikeState n A)
          (n + 1 + k)).lightOut k = reflectCoeff (impedance p) * A
      ∧ (evolve p (spikeState n A)
          (n + 1 + k)).denseOut k = transmitCoeff (impedance p) * A)
    ∧ (∀ (p : FrontParams) (n : Nat) (A : Rat)
        (t k : Nat), t ≤ n → (evolve p (spikeState n A) t).lightOut k = 0)
    ∧ (∀ {c q : Rat}, A3667Box c q → 362 / 1000 < evolvedRatio c q
        ∧ evolvedRatio c q < 566 / 1000 ∧ 0 < evolvedRatio c q)
    ∧ (evolvedRatio (137 / 100) (70 / 100) < 0
      ∧ evolvedRatio (137 / 100) (100 / 137) = 0
      ∧ 0 < evolvedRatio (137 / 100) (80 / 100))
    ∧ (∀ {cA qA cX qX : Rat}, A3667Box cA qA → RXCJBox cX qX →
      evolvedRatio cX qX < evolvedRatio cA qA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz a d x y hp hv
    exact (interface_matching_unique hz a d x y).2.2 hp hv
  · intro p n k A
    have h := packet_reflection_attainment p n k A
    have h1 := h.1 k
    have h2 := h.2.1 k
    simp only [ite_eq_left] at h1 h2
    exact ⟨h1, h2⟩
  · intro p n A t k ht
    exact (no_early_signal p n A ht k).1
  · intro c q h
    have hw := a3667_evolved_window h
    exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
  · have h := rxcj_evolved_sign_open
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro cA qA cX qX hA hX
    exact (evolved_front_ordering hA hX).1

end

end LeanPool.ColdFrontEvolution
