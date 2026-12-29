/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLeAuxAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeInterpolationAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Pathwise bounds of the corrected costs and switch gauges by the auxiliary sum

On a configuration at which the covering-period bound of `coveringDefect_pathwise` holds
(`Covering`), the
interpolated gauge of an occurrence in the marked period `i` differs from `P(u)` by the anchor gap
`ψ_i - P(cut_i)` up to the period defect and the period slope `|C_i|`
(`gauge_sub_potential_abs_le`).
With the identity of the occurrence potentials at a common position this bounds the gauge difference
at a switch
and, through the additivity of the signed excess, the corrected cost between occurrences in
different periods.
Inside one period the corrected cost is `(t' - t) C_i`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.WindowQuantitiesLeAuxAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The conclusion of `coveringDefect_pathwise` at one configuration. -/
def Covering (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) : Prop :=
  ∀ (q : ParametrizedWalk) (i₀ i₁ : ℤ) (a b : ℝ),
    cutParameter q i₀ ≤ a → a ≤ b → b ≤ cutParameter q i₁ →
      0 ≤ occurrenceDefect h n ω q a b ∧
      occurrenceDefect h n ω q a b ≤
        ∑ i ∈ Finset.Ico i₀ i₁,
          occurrenceDefect h n ω q (cutParameter q i) (cutParameter q (i + 1))

/-- The defect of the period from the cut `i` to the cut `i + 1` of a copy. -/
noncomputable abbrev periodDefect (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) :
  ℝ :=
  occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1))

/-- The anchor gap `ψ_i - P(cut_i)` of a copy. -/
noncomputable abbrev anchorGap (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) : ℝ
  :=
  markedGauge π c x i - (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal

/-- The increment discrepancy between the anchors `(c, i)` and `(c', i')`. -/
noncomputable abbrev gaugeGap (π : RoadPair P g n) (c c' : RoadCopy Λ) (x : World π.U Λ) (i i' : ℤ)
  : ℝ :=
  markedGauge π c' x i' - markedGauge π c x i -
    ((occurrencePotential f.h n x.1 (copyWalk π c' x) (copyCut π c' x i')).toReal -
      (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)

/-- The auxiliary sum, as a real number. -/
noncomputable def Areal (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) : ℝ :=
  2 * ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, (|periodSlope π c x i| + periodDefect π c x i) +
    ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∑ c' ∈ S, ∑ i' ∈ Finset.Icc ⌊lo c'⌋ ⌊hi c'⌋,
      |gaugeGap π c c' x i i'|

/-! ### Sums -/

theorem ennreal_sum_eq (S : Finset (RoadCopy Λ)) (W : RoadCopy Λ → Finset ℤ)
    (C D : RoadCopy Λ → ℤ → ℝ) (G : RoadCopy Λ → ℤ → RoadCopy Λ → ℤ → ℝ) (hD : ∀ c i, 0 ≤ D c i) :
    2 * ∑ c ∈ S, ∑ i ∈ W c, (ENNReal.ofReal |C c i| + ENNReal.ofReal (D c i)) +
        ∑ c ∈ S, ∑ i ∈ W c, ∑ c' ∈ S, ∑ i' ∈ W c', ENNReal.ofReal |G c i c' i'| =
      ENNReal.ofReal (2 * ∑ c ∈ S, ∑ i ∈ W c, (|C c i| + D c i) +
        ∑ c ∈ S, ∑ i ∈ W c, ∑ c' ∈ S, ∑ i' ∈ W c', |G c i c' i'|) := by
  have hCD : ∀ c i, 0 ≤ |C c i| + D c i := fun c i => add_nonneg (abs_nonneg _) (hD c i)
  have h1 : ENNReal.ofReal (∑ c ∈ S, ∑ i ∈ W c, (|C c i| + D c i)) =
      ∑ c ∈ S, ∑ i ∈ W c, (ENNReal.ofReal |C c i| + ENNReal.ofReal (D c i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.sum_nonneg fun i _ => hCD c i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hCD c i)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_add (abs_nonneg _) (hD c i)
  have h2 : ENNReal.ofReal (∑ c ∈ S, ∑ i ∈ W c, ∑ c' ∈ S, ∑ i' ∈ W c', |G c i c' i'|) =
      ∑ c ∈ S, ∑ i ∈ W c, ∑ c' ∈ S, ∑ i' ∈ W c', ENNReal.ofReal |G c i c' i'| := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i' _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i' _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun c' _ => Finset.sum_nonneg fun i' _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i' _ => abs_nonneg _)]
  have h3 : 0 ≤ ∑ c ∈ S, ∑ i ∈ W c, (|C c i| + D c i) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => hCD c i
  have h4 : 0 ≤ ∑ c ∈ S, ∑ i ∈ W c, ∑ c' ∈ S, ∑ i' ∈ W c', |G c i c' i'| :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) h3) h4, ENNReal.ofReal_mul (by norm_num), h1, h2]
  simp

theorem le_sum_window (S : Finset (RoadCopy Λ)) (W : RoadCopy Λ → Finset ℤ)
    (F : RoadCopy Λ → ℤ → ℝ) (hF : ∀ c i, 0 ≤ F c i) {c : RoadCopy Λ} (hc : c ∈ S) {i : ℤ}
    (hi : i ∈ W c) : F c i ≤ ∑ c ∈ S, ∑ i ∈ W c, F c i :=
  (Finset.single_le_sum (fun i _ => hF c i) hi).trans
    (Finset.single_le_sum (f := fun c => ∑ i ∈ W c, F c i)
      (fun c _ => Finset.sum_nonneg fun i _ => hF c i) hc)

theorem sum_window_le (S : Finset (RoadCopy Λ)) (W : RoadCopy Λ → Finset ℤ)
    (F : RoadCopy Λ → ℤ → ℝ) (hF : ∀ c i, 0 ≤ F c i) {c : RoadCopy Λ} (hc : c ∈ S) :
    ∑ i ∈ W c, F c i ≤ ∑ c ∈ S, ∑ i ∈ W c, F c i :=
  Finset.single_le_sum (f := fun c => ∑ i ∈ W c, F c i)
    (fun c _ => Finset.sum_nonneg fun i _ => hF c i) hc

theorem le_sum_gap (S : Finset (RoadCopy Λ)) (W : RoadCopy Λ → Finset ℤ)
    (G : RoadCopy Λ → ℤ → RoadCopy Λ → ℤ → ℝ) (hG : ∀ c i c' i', 0 ≤ G c i c' i')
    {c c' : RoadCopy Λ} (hc : c ∈ S) (hc' : c' ∈ S) {i i' : ℤ} (hi : i ∈ W c) (hi' : i' ∈ W c') :
    G c i c' i' ≤ ∑ c ∈ S, ∑ i ∈ W c, ∑ c' ∈ S, ∑ i' ∈ W c', G c i c' i' := by
  have h1 := le_sum_window S W (fun c' i' => G c i c' i') (fun c' i' => hG c i c' i') hc' hi'
  have h2 := le_sum_window S W (fun c i => ∑ c' ∈ S, ∑ i' ∈ W c', G c i c' i')
    (fun c i => Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i' _ => hG c i c' i') hc hi
  exact h1.trans h2

/-! ### Defects and gauges -/

theorem Covering.defect_nonneg {h : Plane →L[ℝ] ℝ} {ω : Config} (hc : Covering h n ω)
    (q : ParametrizedWalk) (i : ℤ) :
    0 ≤ occurrenceDefect h n ω q (cutParameter q i) (cutParameter q (i + 1)) := by
  have hmono : cutParameter q i ≤ cutParameter q (i + 1) :=
    Roads.monotone_cutParameter q (by linarith)
  refine (hc q i (i + 1) _ _ le_rfl hmono ?_).1
  push_cast
  exact le_rfl

theorem lt_cutParameter_succ_of_floor_eq (q : ParametrizedWalk) {i : ℤ} {u : ℝ}
    (hu : ⌊q.val.2 u⌋ = i) : u < cutParameter q ((i + 1 : ℤ) : ℝ) := by
  by_contra hn
  have h1 := (Roads.cutParameter_le_iff q ((i + 1 : ℤ) : ℝ) u).1 (not_lt.1 hn)
  have h2 := Int.lt_floor_add_one (q.val.2 u)
  rw [hu] at h2
  push_cast at h1
  linarith

theorem defect_between {π : RoadPair P g n} {c : RoadCopy Λ} {x : World π.U Λ}
    (hc : Covering f.h n x.1) {i : ℤ} {u : ℝ} (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) :
    0 ≤ occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) u ∧
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) u ≤ periodDefect π c x i := by
  have h1 := GaugeInterpolationAux.copyCut_le_of_floor_eq π c x hu
  have h2 := (lt_cutParameter_succ_of_floor_eq (copyWalk π c x) hu).le
  have h := hc (copyWalk π c x) i (i + 1) (copyCut π c x i) u le_rfl h1 h2
  have hs : Finset.Ico i (i + 1) = {i} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hs, Finset.sum_singleton] at h
  exact h

theorem gauge_sub_potential_abs_le {π : RoadPair P g n} {c : RoadCopy Λ} {x : World π.U Λ}
    (hc : Covering f.h n x.1) {i : ℤ} {u : ℝ} (hu : ⌊(copyWalk π c x).val.2 u⌋ = i) :
    |gaugeAt π c x u - (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal -
        anchorGap π c x i| ≤ periodDefect π c x i + |periodSlope π c x i| := by
  have e := GaugeInterpolationAux.gauge_error_eq π c x hu
  obtain ⟨hD0, hD1⟩ := defect_between hc hu
  have e' : gaugeAt π c x u - (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal -
        anchorGap π c x i =
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) u -
        ((copyWalk π c x).val.2 u - i) * periodSlope π c x i := by
    unfold anchorGap
    linarith only [e]
  rw [e']
  have ht0 : 0 ≤ (copyWalk π c x).val.2 u - i := by
    have := Int.floor_le ((copyWalk π c x).val.2 u)
    rw [hu] at this
    linarith
  have ht1 : (copyWalk π c x).val.2 u - i < 1 := by
    have := Int.lt_floor_add_one ((copyWalk π c x).val.2 u)
    rw [hu] at this
    linarith
  calc _ ≤ |occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) u| +
        |((copyWalk π c x).val.2 u - i) * periodSlope π c x i| := abs_sub _ _
    _ ≤ periodDefect π c x i + |periodSlope π c x i| := by
      rw [abs_of_nonneg hD0, abs_mul, abs_of_nonneg ht0]
      have := abs_nonneg (periodSlope π c x i)
      nlinarith

theorem gaugeGap_eq (π : RoadPair P g n) (c c' : RoadCopy Λ) (x : World π.U Λ) (i i' : ℤ) :
    gaugeGap π c c' x i i' = anchorGap π c' x i' - anchorGap π c x i := by
  unfold gaugeGap anchorGap
  ring

/-- The gauges at two occurrences at the same position differ by at most the auxiliary sum. -/
theorem gauge_diff_le {π : RoadPair P g n} {S : Finset (RoadCopy Λ)} {lo hi : RoadCopy Λ → ℝ}
    {x : World π.U Λ} (hcov : Covering f.h n x.1) {c c' : RoadCopy Λ} (hc : c ∈ S) (hc' : c' ∈ S)
    {u u' : ℝ} (hu1 : lo c ≤ (copyWalk π c x).val.2 u) (hu2 : (copyWalk π c x).val.2 u ≤ hi c)
    (hu1' : lo c' ≤ (copyWalk π c' x).val.2 u') (hu2' : (copyWalk π c' x).val.2 u' ≤ hi c')
    (hpt : walkPoint (copyWalk π c x) u = walkPoint (copyWalk π c' x) u') :
    |gaugeAt π c x u - gaugeAt π c' x u'| ≤ Areal π S lo hi x := by
  have hD : ∀ c i, 0 ≤ periodDefect π c x i := fun c i => hcov.defect_nonneg _ i
  have hCD : ∀ c i, 0 ≤ |periodSlope π c x i| + periodDefect π c x i :=
    fun c i => add_nonneg (abs_nonneg _) (hD c i)
  have hm : ⌊(copyWalk π c x).val.2 u⌋ ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋ :=
    Finset.mem_Icc.2 ⟨Int.floor_mono hu1, Int.floor_mono hu2⟩
  have hm' : ⌊(copyWalk π c' x).val.2 u'⌋ ∈ Finset.Icc ⌊lo c'⌋ ⌊hi c'⌋ :=
    Finset.mem_Icc.2 ⟨Int.floor_mono hu1', Int.floor_mono hu2'⟩
  have b1 := gauge_sub_potential_abs_le hcov (c := c) (u := u) rfl
  have b2 := gauge_sub_potential_abs_le hcov (c := c') (u := u') rfl
  have hP := occurrencePotential_eq_of_walkPoint_eq f.h n x.1 _ _ u u' hpt
  have t1 := le_sum_window S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
    (fun c i => |periodSlope π c x i| + periodDefect π c x i) hCD hc hm
  have t2 := le_sum_window S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
    (fun c i => |periodSlope π c x i| + periodDefect π c x i) hCD hc' hm'
  have t3 := le_sum_gap S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
    (fun c i c' i' => |gaugeGap π c c' x i i'|) (fun _ _ _ _ => abs_nonneg _) hc hc' hm hm'
  have hG := gaugeGap_eq π c c' x ⌊(copyWalk π c x).val.2 u⌋ ⌊(copyWalk π c' x).val.2 u'⌋
  have key : gaugeAt π c x u - gaugeAt π c' x u' =
      (gaugeAt π c x u - (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal -
          anchorGap π c x ⌊(copyWalk π c x).val.2 u⌋) -
        (gaugeAt π c' x u' - (occurrencePotential f.h n x.1 (copyWalk π c' x) u').toReal -
          anchorGap π c' x ⌊(copyWalk π c' x).val.2 u'⌋) -
        gaugeGap π c c' x ⌊(copyWalk π c x).val.2 u⌋ ⌊(copyWalk π c' x).val.2 u'⌋ := by
    rw [hG, hP]
    ring
  have hg := abs_nonneg (gaugeGap π c c' x ⌊(copyWalk π c x).val.2 u⌋ ⌊(copyWalk π c' x).val.2 u'⌋)
  have habs := abs_le.1 b1
  have habs' := abs_le.1 b2
  unfold Areal
  have hA : 0 ≤ ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, (|periodSlope π c x i| + periodDefect π c
    x i) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => hCD c i
  rw [key]
  beta_reduce at t1 t2 t3
  have h3 := abs_le.1 t3
  have h4 := abs_le.1 b1
  have h5 := abs_le.1 b2
  rw [abs_le]
  constructor <;> linarith only [b1, b2, t1, t2, t3, hD, hA, h3, h4, h5, abs_nonneg (gaugeGap π c
    c' x ⌊(copyWalk π c x).val.2 u⌋ ⌊(copyWalk π c' x).val.2 u'⌋)]

/-- Two occurrences of one copy in the same marked period: the corrected cost is at most `|C_i|`. -/
theorem cost_le_of_floor_eq {π : RoadPair P g n} {S : Finset (RoadCopy Λ)} {lo hi : RoadCopy Λ → ℝ}
    {x : World π.U Λ} (hcov : Covering f.h n x.1) {c : RoadCopy Λ} (hc : c ∈ S)
    {u u' : ℝ} (hu1 : lo c ≤ (copyWalk π c x).val.2 u) (hu2 : (copyWalk π c x).val.2 u ≤ hi c)
    (heq : ⌊(copyWalk π c x).val.2 u⌋ = ⌊(copyWalk π c x).val.2 u'⌋) :
    |correctedCost π c x u u'| ≤ Areal π S lo hi x := by
  have hD : ∀ c i, 0 ≤ periodDefect π c x i := fun c i => hcov.defect_nonneg _ i
  have hCD : ∀ c i, 0 ≤ |periodSlope π c x i| + periodDefect π c x i :=
    fun c i => add_nonneg (abs_nonneg _) (hD c i)
  have hm : ⌊(copyWalk π c x).val.2 u⌋ ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋ :=
    Finset.mem_Icc.2 ⟨Int.floor_mono hu1, Int.floor_mono hu2⟩
  have t1 := le_sum_window S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
    (fun c i => |periodSlope π c x i| + periodDefect π c x i) hCD hc hm
  beta_reduce at t1
  have e := GaugeInterpolationAux.correctedCost_eq π c x (i := ⌊(copyWalk π c x).val.2 u⌋) rfl
    heq.symm
  have h0 := Int.floor_le ((copyWalk π c x).val.2 u)
  have h1 := Int.lt_floor_add_one ((copyWalk π c x).val.2 u)
  have h0' := Int.floor_le ((copyWalk π c x).val.2 u')
  have h1' := Int.lt_floor_add_one ((copyWalk π c x).val.2 u')
  rw [← heq] at h0' h1'
  have hd : |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hC := abs_nonneg (periodSlope π c x ⌊(copyWalk π c x).val.2 u⌋)
  have hDi := hD c ⌊(copyWalk π c x).val.2 u⌋
  have hA : 0 ≤ ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, (|periodSlope π c x i| + periodDefect π c
    x i) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => hCD c i
  have hΓ : 0 ≤ ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∑ c' ∈ S, ∑ i' ∈ Finset.Icc ⌊lo c'⌋ ⌊hi
    c'⌋,
      |gaugeGap π c c' x i i'| :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  unfold Areal
  rw [e, abs_mul]
  have : |(copyWalk π c x).val.2 u' - (copyWalk π c x).val.2 u| *
      |periodSlope π c x ⌊(copyWalk π c x).val.2 u⌋| ≤
      |periodSlope π c x ⌊(copyWalk π c x).val.2 u⌋| := by
    nlinarith
  linarith only [this, t1, hA, hΓ, hDi, hC]

/-- Two occurrences `u ≤ u'` of one copy in different marked periods. -/
theorem cost_le_of_le {π : RoadPair P g n} {S : Finset (RoadCopy Λ)} {lo hi : RoadCopy Λ → ℝ}
    {x : World π.U Λ} (hcov : Covering f.h n x.1) {c : RoadCopy Λ} (hc : c ∈ S)
    {u u' : ℝ} (huu : u ≤ u')
    (hu1 : lo c ≤ (copyWalk π c x).val.2 u) (hu2 : (copyWalk π c x).val.2 u ≤ hi c)
    (hu1' : lo c ≤ (copyWalk π c x).val.2 u') (hu2' : (copyWalk π c x).val.2 u' ≤ hi c)
    (hne : ⌊(copyWalk π c x).val.2 u⌋ ≠ ⌊(copyWalk π c x).val.2 u'⌋) :
    |correctedCost π c x u u'| ≤ Areal π S lo hi x := by
  have hD : ∀ c i, 0 ≤ periodDefect π c x i := fun c i => hcov.defect_nonneg _ i
  have hCD : ∀ c i, 0 ≤ |periodSlope π c x i| + periodDefect π c x i :=
    fun c i => add_nonneg (abs_nonneg _) (hD c i)
  set i := ⌊(copyWalk π c x).val.2 u⌋ with hi_def
  set i' := ⌊(copyWalk π c x).val.2 u'⌋ with hi'_def
  have hm : i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋ := Finset.mem_Icc.2 ⟨Int.floor_mono hu1, Int.floor_mono
    hu2⟩
  have hm' : i' ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋ :=
    Finset.mem_Icc.2 ⟨Int.floor_mono hu1', Int.floor_mono hu2'⟩
  have b1 := gauge_sub_potential_abs_le hcov (c := c) (u := u) hi_def.symm
  have b2 := gauge_sub_potential_abs_le hcov (c := c) (u := u') hi'_def.symm
  -- the defect between `u` and `u'`
  have hcut := GaugeInterpolationAux.copyCut_le_of_floor_eq π c x (u := u) hi_def.symm
  have hcut' := (lt_cutParameter_succ_of_floor_eq (copyWalk π c x) (u := u') hi'_def.symm).le
  have hdef := hcov (copyWalk π c x) i (i' + 1) u u' hcut huu hcut'
  have hsub : Finset.Ico i (i' + 1) ⊆ Finset.Icc ⌊lo c⌋ ⌊hi c⌋ := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at hm hm' ⊢
    omega
  have hsum1 : ∑ j ∈ Finset.Ico i (i' + 1), periodDefect π c x j ≤
      ∑ j ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, (|periodSlope π c x j| + periodDefect π c x j) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hD c j).trans
      (Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (abs_nonneg _))
  have hpair : (|periodSlope π c x i| + periodDefect π c x i) +
      (|periodSlope π c x i'| + periodDefect π c x i') ≤
      ∑ j ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, (|periodSlope π c x j| + periodDefect π c x j) := by
    have hsub2 : ({i, i'} : Finset ℤ) ⊆ Finset.Icc ⌊lo c⌋ ⌊hi c⌋ := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    have hp := Finset.sum_pair (f := fun j => |periodSlope π c x j| + periodDefect π c x j) hne
    beta_reduce at hp
    rw [← hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun j _ _ => hCD c j
  have hσ := sum_window_le S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
    (fun c i => |periodSlope π c x i| + periodDefect π c x i) hCD hc
  have hγ := le_sum_gap S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
    (fun c i c' i' => |gaugeGap π c c' x i i'|) (fun _ _ _ _ => abs_nonneg _) hc hc hm hm'
  beta_reduce at hσ hγ
  have hA : 0 ≤ ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, (|periodSlope π c x i| + periodDefect π c
    x i) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => hCD c i
  -- the corrected cost in terms of the defect and the gauge discrepancies
  have hP : (occurrencePotential f.h n x.1 (copyWalk π c x) u').toReal -
      (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal =
      forwardExcess f.h n x.1 (copyWalk π c x) u u' -
        occurrenceDefect f.h n x.1 (copyWalk π c x) u u' := by
    unfold occurrenceDefect
    ring
  have key : correctedCost π c x u u' =
      occurrenceDefect f.h n x.1 (copyWalk π c x) u u' +
        (gaugeAt π c x u - (occurrencePotential f.h n x.1 (copyWalk π c x) u).toReal -
            anchorGap π c x i) -
        (gaugeAt π c x u' - (occurrencePotential f.h n x.1 (copyWalk π c x) u').toReal -
            anchorGap π c x i') - gaugeGap π c c x i i' := by
    rw [gaugeGap_eq]
    unfold correctedCost signedExcess
    simp only [huu, ↓reduceIte]
    linarith only [hP]
  have hdef0 := hdef.1
  have hdef1 : occurrenceDefect f.h n x.1 (copyWalk π c x) u u' ≤
      ∑ j ∈ Finset.Ico i (i' + 1), periodDefect π c x j := hdef.2
  have hg := abs_nonneg (gaugeGap π c c x i i')
  have h3 := abs_le.1 hγ
  unfold Areal
  rw [key]
  rw [abs_le]
  have h4 := abs_le.1 b1
  have h5 := abs_le.1 b2
  have hDi := hD c i
  have hDi' := hD c i'
  have hCi := abs_nonneg (periodSlope π c x i)
  have hCi' := abs_nonneg (periodSlope π c x i')
  have hΓ : 0 ≤ ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∑ c' ∈ S, ∑ i' ∈ Finset.Icc ⌊lo c'⌋ ⌊hi
    c'⌋,
      |gaugeGap π c c' x i i'| :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i' _ => abs_nonneg _
  constructor <;> linarith only [hdef0, hdef1, hsum1, hpair, hσ, hγ, h3, h4, h5, hA, hΓ, hDi, hDi',
    hCi, hCi', hg]

/-- Two occurrences of one copy in its window. -/
theorem cost_le {π : RoadPair P g n} {S : Finset (RoadCopy Λ)} {lo hi : RoadCopy Λ → ℝ}
    {x : World π.U Λ} (hcov : Covering f.h n x.1) {c : RoadCopy Λ} (hc : c ∈ S)
    {u u' : ℝ} (hu1 : lo c ≤ (copyWalk π c x).val.2 u) (hu2 : (copyWalk π c x).val.2 u ≤ hi c)
    (hu1' : lo c ≤ (copyWalk π c x).val.2 u') (hu2' : (copyWalk π c x).val.2 u' ≤ hi c) :
    |correctedCost π c x u u'| ≤ Areal π S lo hi x := by
  by_cases heq : ⌊(copyWalk π c x).val.2 u⌋ = ⌊(copyWalk π c x).val.2 u'⌋
  · exact cost_le_of_floor_eq hcov hc hu1 hu2 heq
  · rcases le_or_gt u u' with huu | huu
    · exact cost_le_of_le hcov hc huu hu1 hu2 hu1' hu2' heq
    · rw [GaugeInterpolationAux.correctedCost_swap_of_lt π c x huu, abs_neg]
      exact cost_le_of_le hcov hc huu.le hu1' hu2' hu1 hu2 (Ne.symm heq)

/-- A property of the physical configuration that holds almost surely holds almost surely in the
world law.
-/
theorem ae_world (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) (Λ : Type)
    {Q : Config → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), Q x.1 := by
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hmp : MeasurePreserving Prod.fst (worldLaw P U Λ) P := measurePreserving_fst
  exact hmp.quasiMeasurePreserving.ae h

end AhlbergHoffman.Strict.Improvement.WindowQuantitiesLeAuxAux
