/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements

/-! Finiteness and integrability of the physical minima with finitely many
starts and an affine lower bound on the terminal offer. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

theorem int_nomeet_stripTime_ne_top {N : ℕ} (hN : 2 ≤ N) (ω : Config 1)
    (i j : ℤ) : stripTime 0 N ω (vtx 0 i) (vtx N j) ≠ ⊤ := by
  apply (stripTime_lt_top (a := 0) (b := (N : ℤ)) _ ω _ _).ne
  · exact_mod_cast hN
  · exact ⟨le_rfl, Int.natCast_nonneg N⟩
  · exact ⟨Int.natCast_nonneg N, le_rfl⟩

theorem int_nomeet_stripTime_coe {N : ℕ} (hN : 2 ≤ N) (ω : Config 1) (i j : ℤ) :
    ((stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal : EReal) =
      (stripTime 0 N ω (vtx 0 i) (vtx N j) : EReal) := by
  rw [← EReal.toReal_coe_ennreal]
  exact EReal.coe_toReal (by simpa using int_nomeet_stripTime_ne_top hN ω i j) (by simp)

theorem int_nomeet_famMin_le {N : ℕ} (hN : 2 ≤ N) (ω : Config 1)
    (D : Finset ℤ) (G H : ℤ → ℝ) {i : ℤ} (hi : i ∈ D) (j : ℤ) :
    famMin N ω D G H ≤ ((G i + (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal + H j : ℝ) :
      EReal) := by
  rw [EReal.coe_add, EReal.coe_add, int_nomeet_stripTime_coe hN]
  exact iInf_le_of_le i (iInf_le_of_le hi (iInf_le _ j))

theorem int_nomeet_le_famMin {N : ℕ} (hN : 2 ≤ N) (ω : Config 1)
    (D : Finset ℤ) (G H : ℤ → ℝ) (L : ℝ)
    (hL : ∀ i ∈ D, ∀ j, L ≤ G i + (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal + H j) :
    (L : EReal) ≤ famMin N ω D G H := by
  refine le_iInf fun i => le_iInf fun hi => le_iInf fun j => ?_
  simpa only [EReal.coe_add, int_nomeet_stripTime_coe hN] using EReal.coe_le_coe_iff.mpr (hL i hi j)

private theorem int_nomeet_famMin_finite_of_bounds {x : EReal} {l u : ℝ}
    (hl : (l : EReal) ≤ x) (hu : x ≤ (u : EReal)) : (x.toReal : EReal) = x :=
  EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hu)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl)

theorem int_nomeet_measure_lower_bad (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B A τ : ℝ, 0 < B ∧ 0 < A ∧ 0 < τ ∧
      ∀ (D : Finset ℤ) (N : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ i ∈ D, ∃ j : ℤ,
        (passageTime ω (vtx 0 i) (vtx N j) : ℝ) <
          μ.val (pt2 N ((j : ℝ) - i)) - ε * (N + |(j : ℝ) - i|) - B * (1 + u)} ≤
        ENNReal.ofReal ((D.card : ℝ) * A * Real.exp (-(τ * u))) := by
  obtain ⟨B, A, τ, hB, hA, hτ, hp⟩ := pow_measure_exists_lower_failure F hW P hP μ hμ ε hε
  refine ⟨B, A, τ, hB, hA, hτ, fun D N u hu => ?_⟩
  let E (i : ℤ) := {ω : Config 1 | ∃ z : ℤ × ℤ,
    (passageTime ω (vtx 0 i) (vtx z.1 (i + z.2)) : ℝ) <
      μ.val (pt2 (z.1 : ℝ) (z.2 : ℝ)) - ε * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) - B * (1 + u)}
  calc
    _ ≤ P (⋃ i ∈ D, E i) := by
      apply measure_mono
      rintro ω ⟨i, hi, j, hj⟩
      refine mem_iUnion₂.mpr ⟨i, hi, ⟨(N, j - i), ?_⟩⟩
      simpa only [Int.cast_natCast, Int.cast_sub, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)),
        show i + (j - i) = j by omega] using hj
    _ ≤ ∑ i ∈ D, P (E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ D, ENNReal.ofReal (A * Real.exp (-(τ * u))) :=
      Finset.sum_le_sum fun i _ => hp i u hu
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        positivity)]
      ring_nf

theorem int_nomeet_famMin_integrable_of_affine (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {N : ℕ} (hN : 2 ≤ N) (D : Finset ℤ) (hD : D.Nonempty) (G H : ℤ → ℝ)
    (b U : ℝ) (hb : |b| < μ.val (pt2 0 1)) (hH : ∀ j : ℤ, -b * j - U ≤ H j) :
    (∀ᵐ ω ∂P, ((famMin (N : ℤ) ω D G H).toReal : EReal) = famMin (N : ℤ) ω D G H) ∧
      Integrable (fun ω => (famMin (N : ℤ) ω D G H).toReal) P := by
  let ε := (μ.val (pt2 0 1) - |b|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨B, A, τ, hB, hA, hτ, hp⟩ := int_nomeet_measure_lower_bad F hW P hP μ hμ ε hε
  let C := (μ.val (pt2 1 0) + ε) * N + |U| +
    ∑ i ∈ D, (|G i| + |b| * |(i : ℝ)|) + B
  have hNorm : 0 ≤ μ.val (pt2 1 0) := apply_nonneg _ _
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (add_nonneg hNorm hε.le)
      (Nat.cast_nonneg N)) (abs_nonneg U)) (Finset.sum_nonneg fun _ _ => by positivity)) hB.le
  let E (s : ℕ) := {ω : Config 1 | ∃ i ∈ D, ∃ j : ℤ,
    (passageTime ω (vtx 0 i) (vtx N j) : ℝ) <
      μ.val (pt2 N ((j : ℝ) - i)) - ε * (N + |(j : ℝ) - i|) - B * (1 + s)}
  have hmE (s : ℕ) : MeasurableSet (E s) := by
    dsimp only [E]
    simp_rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    rw [Set.ofPred_and]
    refine (MeasurableSet.const _).inter ?_
    have hh := MeasurableSet.iUnion fun j : ℤ =>
      measurableSet_lt (measurable_passageTime (vtx 0 i) (vtx N j)).coe_nnreal_real
        (measurable_const (a := μ.val (pt2 N ((j : ℝ) - i)) -
          ε * (N + |(j : ℝ) - i|) - B * (1 + s)))
    rwa [← Set.ofPred_exists] at hh
  have hE (s : ℕ) : P (E s) ≤ ENNReal.ofReal ((D.card : ℝ) * A * Real.exp (-τ * s)) := by
    simpa only [neg_mul] using hp D N s (Nat.cast_nonneg _)
  let X (ω : Config 1) := famMin (N : ℤ) ω D G H
  have hlow (s : ℕ) (ω : Config 1) (hg : ω ∉ E s) : ((-C - B * s : ℝ) : EReal) ≤ X ω := by
    apply int_nomeet_le_famMin hN
    intro i hi j
    have hfree := reg_free_le_strip_real (a := 0) (a' := (N : ℤ)) (by
      rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg N)]
      exact_mod_cast hN) i j ω
    rw [min_eq_left (Int.natCast_nonneg N), max_eq_right (Int.natCast_nonneg N)] at hfree
    have hl := le_of_not_gt (fun hf => hg ⟨i, hi, j, hf⟩)
    have hnorm := pow_timeConstant_pt2_lower μ (N : ℝ) ((j : ℝ) - i)
    rw [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))] at hnorm
    have hcost : b * (j : ℝ) ≤ |b| * |(j : ℝ) - i| + |b| * |(i : ℝ)| := by
      calc
        _ ≤ |b * (j : ℝ)| := le_abs_self _
        _ = |b| * |(j : ℝ)| := abs_mul _ _
        _ ≤ _ := by
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa only [sub_add_cancel] using abs_add_le ((j : ℝ) - i) (i : ℝ)
    have hsum : |G i| + |b| * |(i : ℝ)| ≤ ∑ a ∈ D, (|G a| + |b| * |(a : ℝ)|) :=
      Finset.single_le_sum (f := fun a => |G a| + |b| * |(a : ℝ)|) (fun _ _ => by positivity) hi
    have he := mul_nonneg hε.le (abs_nonneg ((j : ℝ) - i))
    have heq : μ.val (pt2 0 1) = |b| + 2 * ε := by dsimp [ε]; ring
    rw [heq] at hnorm
    dsimp [C]
    linarith only [hfree, hl, hnorm, hcost, hsum, he, neg_le_abs (G i), le_abs_self U, hH j]
  obtain ⟨i, hi⟩ := hD
  let T (ω : Config 1) := (stripTime 0 N ω (vtx 0 i) (vtx N 0)).toReal
  have hT : Integrable T P := by
    obtain ⟨β, hβ, hm⟩ := hW.1
    exact pow_integrable_stripTime_toReal F (integrable_coe_of_exp hβ hm) P hP hN i 0
  have hup (ω) : X ω ≤ ((G i + T ω + H 0 : ℝ) : EReal) :=
    int_nomeet_famMin_le hN ω D G H hi 0
  have hae : ∀ᵐ ω ∂P, ((X ω).toReal : EReal) = X ω := by
    filter_upwards [reg_ae_exists_notMem_of_exp_bound P (mul_nonneg (Nat.cast_nonneg _) hA.le) hτ
      hE]
      with ω ⟨s, hs⟩
    exact int_nomeet_famMin_finite_of_bounds (hlow s ω hs) (hup ω)
  refine ⟨hae, ?_⟩
  have hmX : Measurable (fun ω => (X ω).toReal) :=
    (measurable_int_nomeet_famMin _ _ _ _).ereal_toReal
  let L (ω : Config 1) := max (-(X ω).toReal) 0
  have hmL : Measurable L := by
    dsimp only [L]
    exact (Measurable.neg hmX).max measurable_const
  have hL : Integrable L P := by
    simpa only [pow_one] using reg_integrable_pow_of_exp_exception P
      hmL (fun _ => le_max_right _ _) hmE
      (mul_nonneg (Nat.cast_nonneg _) hA.le) hτ hC hB.le hE (fun s ω hs => by
        have hf := int_nomeet_famMin_finite_of_bounds (hlow s ω hs) (hup ω)
        have hreal := hlow s ω hs
        rw [← hf, EReal.coe_le_coe_iff] at hreal
        change max (-(X ω).toReal) 0 ≤ _
        apply max_le (by linarith only [hreal])
        positivity) 1
  refine (hT.add (integrable_const (|G i + H 0|)) |>.add hL).mono' hmX.aestronglyMeasurable ?_
  filter_upwards [hae] with ω hf
  have hu := hup ω
  rw [← hf, EReal.coe_le_coe_iff] at hu
  change ‖(X ω).toReal‖ ≤ T ω + |G i + H 0| + max (-(X ω).toReal) 0
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [le_max_left (-(X ω).toReal) 0,
    ENNReal.toReal_nonneg (a := stripTime 0 N ω (vtx 0 i) (vtx N 0)), abs_nonneg (G i + H 0)],
    by linarith only [hu, le_abs_self (G i + H 0), le_max_right (-(X ω).toReal) 0]⟩

private theorem int_nomeet_min_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X Y : Ω → EReal) (c : ℝ)
    (hX : (∀ᵐ ω ∂P, ((X ω).toReal : EReal) = X ω) ∧ Integrable (fun ω => (X ω).toReal) P)
    (hY : (∀ᵐ ω ∂P, ((Y ω).toReal : EReal) = Y ω) ∧ Integrable (fun ω => (Y ω).toReal) P) :
    (∀ᵐ ω ∂P, ((min (X ω) (Y ω + (c : EReal))).toReal : EReal) = min (X ω) (Y ω + (c : EReal))) ∧
      Integrable (fun ω => (min (X ω) (Y ω + (c : EReal))).toReal) P := by
  have heq : ∀ᵐ ω ∂P, min (X ω) (Y ω + (c : EReal)) =
      ((min (X ω).toReal ((Y ω).toReal + c) : ℝ) : EReal) := by
    filter_upwards [hX.1, hY.1] with ω hx hy
    rw [← hx, ← hy, ← EReal.coe_add]
    exact (show Monotone (fun x : ℝ => (x : EReal)) from
      fun _ _ h => EReal.coe_le_coe_iff.mpr h).map_min .. |>.symm
  constructor
  · filter_upwards [heq] with ω hw
    rw [hw, EReal.toReal_coe]
  · refine (hX.2.inf (hY.2.add (integrable_const c))).congr ?_
    filter_upwards [heq] with ω hw
    rw [hw, EReal.toReal_coe]
    rfl

theorem int_nomeet_minima_integrable
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ+) (t γ h ξ M : ℝ) (m : ℕ) (I J Y : Set ℝ)
    (hN : 2 ≤ intNomeetLength n h) (hM : 0 ≤ M)
    (hb : |intNomeetTilt μ n t γ| < μ.val (pt2 0 1)) :
    let N := intNomeetLength n h
    let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
    let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
    let V := fun (c : ℝ) (ω : Config 1) => powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c
    ∀ c : ℝ,
      (∀ᵐ ω ∂P, ((K.U ω c).toReal : EReal) = K.U ω c ∧
        ((K'.U ω c).toReal : EReal) = K'.U ω c ∧ ((V c ω).toReal : EReal) = V c ω) ∧
      Integrable (fun ω => (K.U ω c).toReal) P ∧
      Integrable (fun ω => (K'.U ω c).toReal) P ∧
      Integrable (fun ω => (V c ω).toReal) P := by
  intro N K K' V c
  let β := intNomeetTilt μ n t γ
  let q := scaleR μ (n : ℕ) t
  have hq : 0 < q := (scaleR_spec μ (by exact_mod_cast n.pos) t).1
  let H (r : ℕ) := intNomeetCompetition μ n t γ h ξ M r I J Y
  let U := (N : ℝ) * slopeCost μ t - β * (t * N)
  have hF (r : ℕ) (j : ℤ) : -β * j - U ≤ (H r).F j := by
    change -β * j - U ≤ -(N : ℝ) * slopeCost μ t - β * ((j : ℝ) - t * N) +
      q * M * Metric.infDist (((j : ℝ) - t * N) / q ^ 2) Y
    dsimp only [U]
    linarith only [mul_nonneg (mul_nonneg hq.le hM)
      (Metric.infDist_nonneg (x := ((j : ℝ) - t * N) / q ^ 2) (s := Y))]
  have h₀ (r : ℕ) : 0 ∈ (H r).I₁ := by
    dsimp only [H, intNomeetCompetition, powCompetition]
    have hA : (0 : ℤ) ≤ (intNomeetCutoff n ξ : ℤ) + (r : ℤ) := by positivity
    exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hA, hA⟩
  have hI (r : ℕ) : (H r).I₂ = (H r).I₁ := rfl
  have hFam := int_nomeet_famMin_integrable_of_affine F
    (h_assumptionW F hexp hatom) P hP μ hμ hN
  have hK (r : ℕ) :
      (∀ᵐ ω ∂P, (((H r).U ω c).toReal : EReal) = (H r).U ω c) ∧
      Integrable (fun ω => ((H r).U ω c).toReal) P := by
    have hmin := int_nomeet_min_integrable P _ _ 0
      (hFam _ ⟨0, h₀ r⟩ (H r).G₁ (H r).F β U hb (hF r))
      (hFam _ ⟨0, hI r ▸ h₀ r⟩ (fun i => (H r).G₂ i + c) (H r).F β U hb (hF r))
    simpa only [StripCompetition.U, H, intNomeetCompetition, powCompetition, EReal.coe_zero,
      add_zero] using hmin
  have hshift (j : ℤ) : -β * j - (U + β * m) ≤ K.F (j + m) := by
    have hh := hF 0 (j + m)
    change -β * ((j + (m : ℤ) : ℤ) : ℝ) - U ≤ K.F (j + m) at hh
    push_cast at hh
    linarith only [hh]
  have hV :
      (∀ᵐ ω ∂P, ((V c ω).toReal : EReal) = V c ω) ∧
      Integrable (fun ω => (V c ω).toReal) P :=
    int_nomeet_min_integrable P _ _ c
      (hFam _ ((show K.I₁.Nonempty from ⟨0, h₀ 0⟩).image _) _ _ β (U + β * m) hb hshift)
      (hFam _ ⟨0, hI 0 ▸ h₀ 0⟩ K.G₂ K.F β U hb (hF 0))
  refine ⟨?_, (hK 0).2, (hK m).2, hV.2⟩
  filter_upwards [(hK 0).1, (hK m).1, hV.1] with ω h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end FPPLattice
