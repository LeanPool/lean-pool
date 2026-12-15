/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntSoft
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Secant
public import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.PNat.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone

/-!
# Physical costs and the lag witness

The physical offers in `intrinsic.tex`, lines 264–271 and 294–319, give the soft
minima after scaling by the fluctuation scale. On the meeting event the
interval of lags has unit Lebesgue length in each field.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

/-- The integer entrance cutoff in the soft-minimum proof. -/
@[expose] noncomputable def intNomeetCutoff (n : ℕ+) (ξ : ℝ) : ℕ :=
  ⌊((n : ℕ) : ℝ) ^ (1 - ξ / 2)⌋₊

/-- The physical length of the strip. -/
@[expose] noncomputable def intNomeetLength (n : ℕ+) (h : ℝ) : ℕ :=
  ⌊h * ((n : ℕ) : ℝ)⌋₊

/-- The signed entrance perturbation has magnitude `n⁻⁴`. -/
@[expose] noncomputable def intNomeetPerturbation (n : ℕ+) : ℝ :=
  ((((n : ℕ) : ℝ) ^ 4)⁻¹)

/-- The vertical coefficient after the additional linear subtraction. -/
@[expose] noncomputable def intNomeetTilt (μ : PtNorm 1) (n : ℕ+) (t γ : ℝ) : ℝ :=
  let q := scaleR μ (n : ℕ) t
  symmSecant μ t (q ^ 2 / (n : ℕ)) + γ / q

/-- The physical offers on the entrance domain widened by `m` on both sides. -/
@[expose] noncomputable def intNomeetCompetition (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M : ℝ) (m : ℕ) (I J Y : Set ℝ) : StripCompetition :=
  let q := scaleR μ (n : ℕ) t
  let w := q ^ 2
  let b := intNomeetTilt μ n t γ
  let N := intNomeetLength n h
  let A : ℤ := (intNomeetCutoff n ξ : ℤ) + (m : ℤ)
  let D := Finset.Icc (-A) A
  powCompetition N D D
    (fun i => b * i + q * M * Metric.infDist ((i : ℝ) / w) I + intNomeetPerturbation n * i)
    (fun i => b * i + q * M * Metric.infDist ((i : ℝ) / w) J - intNomeetPerturbation n * i)
    (fun j => -(N : ℝ) * slopeCost μ t - b * ((j : ℝ) - t * N) +
      q * M * Metric.infDist (((j : ℝ) - t * N) / w) Y)

/-- The interval event in Lemma nomeet with the positive integer reference length. -/
@[expose] noncomputable def intNomeetMeet (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M δ a b d e u v : ℝ) (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v) :
    Set (Config 1) :=
  let q := scaleR μ (n : ℕ) t
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : 0 < q := (scaleR_spec μ hn t).1
  intSoftMeet μ t (intNomeetTilt μ n t γ) q (q ^ 2) M (intNomeetPerturbation n) δ (d - b)
    hq (pow_pos hq 2) (intNomeetLength n h) (intNomeetCutoff n ξ)
    (Icc a b) (Icc d e) (Icc u v) (nonempty_Icc.mpr hab) (nonempty_Icc.mpr hde)
    (nonempty_Icc.mpr huv)

/-- The lag band on which the comparison is integrated. -/
@[expose]
def intNomeetLagWindow (q δ : ℝ) : Set ℝ := Icc (-3 * δ * q) (3 * δ * q)

/-- The unit lag interval above the difference of the two physical minima. -/
@[expose] noncomputable def intNomeetLagWitness (K : StripCompetition) (E : Set (Config 1)) :
    Set (ℝ × Config 1) :=
  {z | z.2 ∈ E ∧
    let f := famMin K.N z.2 K.I₁ K.G₁ K.F
    let g := famMin K.N z.2 K.I₂ K.G₂ K.F
    let Δ := f.toReal - g.toReal
    (f.toReal : EReal) = f ∧ (g.toReal : EReal) = g ∧ z.1 ∈ Ioo (Δ + 1) (Δ + 2)}

/-- The expectation of the combined physical minimum at a fixed lag. -/
@[expose] noncomputable def intNomeetMean (P : Measure (Config 1)) (K : StripCompetition) (c : ℝ) :
  ℝ :=
  ∫ ω, (K.U ω c).toReal ∂P

/-- The expectation when both offers of the first family are translated with it. -/
@[expose] noncomputable def intNomeetShiftedMean (P : Measure (Config 1)) (N m : ℕ)
    (K : StripCompetition) (c : ℝ) : ℝ :=
  ∫ ω, (powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c).toReal ∂P

private theorem int_nomeet_scale_cancel {q : ℝ} (hq : 0 < q) (x : EReal) :
    (q : EReal) * ((q⁻¹ : ℝ) : EReal) * x = x := by
  rw [← EReal.coe_mul, mul_inv_cancel₀ hq.ne', EReal.coe_one, one_mul]

/-- Multiplication by the positive scale preserves arbitrary infima of costs. -/
private noncomputable def intNomeetScaleIso (q : ℝ) (hq : 0 < q) : EReal ≃o EReal :=
  OrderIso.ofHomInv
    ⟨fun x => (q : EReal) * x,
      fun _ _ h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hq.le)⟩
    ⟨fun x => ((q⁻¹ : ℝ) : EReal) * x,
      fun _ _ h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hq.le))⟩
    (by ext x; change (q : EReal) * (((q⁻¹ : ℝ) : EReal) * x) = x
        rw [← mul_assoc, int_nomeet_scale_cancel hq])
    (by ext x; change ((q⁻¹ : ℝ) : EReal) * ((q : EReal) * x) = x
        rw [← mul_assoc, mul_comm ((q⁻¹ : ℝ) : EReal) (q : EReal), int_nomeet_scale_cancel hq])

private theorem int_nomeet_scale_iInf {ι : Sort*} (f : ι → EReal) {q : ℝ} (hq : 0 < q) :
    (q : EReal) * (⨅ i, f i) = ⨅ i, (q : EReal) * f i :=
  (intNomeetScaleIso q hq).map_iInf f

/-- Adding the two finite endpoint offers commutes with the passage-time infimum,
including when there is no walk. -/
private theorem int_nomeet_offers_iInf {ι : Sort*} (f : ι → ℝ≥0∞) (g F : ℝ) :
    (g : EReal) + ((⨅ i, f i : ℝ≥0∞) : EReal) + (F : EReal) =
      ⨅ i, (g : EReal) + (f i : EReal) + (F : EReal) := by
  let cost : ℝ≥0∞ → EReal := fun x => (g : EReal) + (x : EReal) + (F : EReal)
  change cost (⨅ i, f i) = ⨅ i, cost (f i)
  have hc : Continuous cost := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hstart : ContinuousAt (fun y : ℝ≥0∞ => (g : EReal) + (y : EReal)) x :=
      (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top g)) (Or.inl (EReal.coe_ne_bot g))).comp
        (continuousAt_const.prodMk continuous_coe_ennreal_ereal.continuousAt)
    exact
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot F)) (Or.inr (EReal.coe_ne_top F))).comp
        (hstart.prodMk continuousAt_const)
  have hm : Monotone cost := fun _ _ h =>
    add_le_add_left (add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) _) _
  have ht : cost ⊤ = ⊤ := by simp [cost]
  exact hm.map_iInf_of_continuousAt hc.continuousAt ht

private theorem int_nomeet_famMin_eq_iInf_walk (N : ℕ) (ω : Config 1)
    (D : Finset ℤ) (G F : ℤ → ℝ) :
    famMin N ω D G F =
      ⨅ (i : ℤ) (_ : i ∈ D) (j : ℤ)
        (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) (_ : IsStripWalk 0 N p),
        ((G i + (walkCost ω p : ℝ) + F j : ℝ) : EReal) := by
  unfold famMin
  refine iInf_congr fun i => iInf_congr fun _ => iInf_congr fun j => ?_
  unfold stripTime
  rw [int_nomeet_offers_iInf]
  refine iInf_congr fun p => ?_
  rw [int_nomeet_offers_iInf]
  exact iInf_congr fun _ => by
    rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_add, EReal.coe_add]

private theorem int_nomeet_famMin_eq_soft (μ : PtNorm 1) (t b q w M ε : ℝ)
    (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (ω : Config 1) :
    famMin N ω (Finset.Icc (-(A : ℤ)) (A : ℤ))
      (fun i => b * i + q * M * Metric.infDist ((i : ℝ) / w) I + ε * i)
      (fun j => -(N : ℝ) * slopeCost μ t - b * ((j : ℝ) - t * N) +
        q * M * Metric.infDist (((j : ℝ) - t * N) / w) Y) =
      (q : EReal) * intSoftMinimum μ t b q w M ε hq hw N A I Y hI hY ω := by
  have hmem (i : ℤ) : (i ∈ Finset.Icc (-(A : ℤ)) (A : ℤ)) = (|i| ≤ (A : ℤ)) :=
    propext (Finset.mem_Icc.trans abs_le.symm)
  rw [int_nomeet_famMin_eq_iInf_walk, intSoftMinimum_eq_iInf_intSoftPathCost]
  simp_rw [int_nomeet_scale_iInf _ hq, hmem]
  refine iInf_congr fun i => iInf_congr fun _ => iInf_congr fun j =>
    iInf_congr fun p => iInf_congr fun _ => ?_
  have hpath := intSoftPathCost_mul_eq_offers μ t b q w M ε hq hw N I Y hI hY ω p
  simp only [intSpace, scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast] at hpath
  rw [mul_comm _ q] at hpath
  rw [← EReal.coe_mul, EReal.coe_eq_coe_iff, hpath]
  ac_rfl

theorem int_nomeet_competition_minima_eq (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M : ℝ) (m : ℕ) (I J Y : Set ℝ)
    (hI : I.Nonempty) (hJ : J.Nonempty) (hY : Y.Nonempty) (ω : Config 1) :
    let q := scaleR μ (n : ℕ) t
    let w := q ^ 2
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    have hq : 0 < q := (scaleR_spec μ hn t).1
    let b := intNomeetTilt μ n t γ
    let ε := intNomeetPerturbation n
    let N := intNomeetLength n h
    let A := intNomeetCutoff n ξ + m
    let K := intNomeetCompetition μ n t γ h ξ M m I J Y
    famMin K.N ω K.I₁ K.G₁ K.F =
      (q : EReal) * intSoftMinimum μ t b q w M ε hq (pow_pos hq 2) N A I Y hI hY ω ∧
    famMin K.N ω K.I₂ K.G₂ K.F =
      (q : EReal) * intSoftMinimum μ t b q w M (-ε) hq (pow_pos hq 2) N A J Y hJ hY ω := by
  let q := scaleR μ (n : ℕ) t
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : 0 < q := (scaleR_spec μ hn t).1
  let b := intNomeetTilt μ n t γ
  let ε := intNomeetPerturbation n
  let N := intNomeetLength n h
  let A := intNomeetCutoff n ξ + m
  have h₁ := int_nomeet_famMin_eq_soft μ t b q (q ^ 2) M ε hq (pow_pos hq 2) N A I Y hI hY ω
  have h₂ := int_nomeet_famMin_eq_soft μ t b q (q ^ 2) M (-ε) hq (pow_pos hq 2) N A J Y hJ hY ω
  dsimp only [intNomeetCompetition, powCompetition]
  constructor
  · rw [← Int.natCast_add]
    exact h₁
  · rw [← Int.natCast_add]
    simpa only [neg_mul, ← sub_eq_add_neg] using h₂

/-- Each physical family minimum is measurable in the weight field. -/
theorem measurable_int_nomeet_famMin (N : ℤ) (D : Finset ℤ) (G F : ℤ → ℝ) :
    Measurable fun ω => famMin N ω D G F := by
  unfold famMin
  refine Measurable.iInf fun i => Measurable.iInf fun _ => Measurable.iInf fun j => ?_
  exact ((measurable_stripTime 0 N (vtx 0 i) (vtx N j)).coe_ereal_ennreal.const_add _).add_const _

/-! The two mean integrands use the same measurable family minima. -/

/-- The integrand for the unshifted mean is measurable at each fixed lag. -/
theorem measurable_int_nomeet_mean_integrand (K : StripCompetition) (c : ℝ) :
    Measurable fun ω => (K.U ω c).toReal := by
  unfold StripCompetition.U
  exact ((measurable_int_nomeet_famMin _ _ _ _).min
    (measurable_int_nomeet_famMin _ _ _ _)).ereal_toReal

/-- The integrand for the translated mean is measurable at each fixed lag. -/
theorem measurable_int_nomeet_shifted_mean_integrand (N m : ℕ) (K : StripCompetition) (c : ℝ) :
    Measurable fun ω => (powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c).toReal := by
  unfold powShiftedTwoMin
  exact ((measurable_int_nomeet_famMin _ _ _ _).min
    ((measurable_int_nomeet_famMin _ _ _ _).add_const _)).ereal_toReal

/-- Both finiteness tests and both lag inequalities are jointly measurable. -/
theorem measurableSet_intNomeetLagWitness (K : StripCompetition) {E : Set (Config 1)}
    (hE : MeasurableSet E) : MeasurableSet (intNomeetLagWitness K E) := by
  have hf : Measurable fun z : ℝ × Config 1 => famMin K.N z.2 K.I₁ K.G₁ K.F :=
    (measurable_int_nomeet_famMin _ _ _ _).comp measurable_snd
  have hg : Measurable fun z : ℝ × Config 1 => famMin K.N z.2 K.I₂ K.G₂ K.F :=
    (measurable_int_nomeet_famMin _ _ _ _).comp measurable_snd
  have hΔ := hf.ereal_toReal.sub hg.ereal_toReal
  exact (measurable_snd hE).inter
    ((measurableSet_eq_fun hf.ereal_toReal.coe_real_ereal hf).inter
      ((measurableSet_eq_fun hg.ereal_toReal.coe_real_ereal hg).inter
        ((measurableSet_lt (hΔ.add_const 1) measurable_fst).inter
          (measurableSet_lt measurable_fst (hΔ.add_const 2)))))

/-- The lag section in a field in the event is exactly the unit witness interval
when the two family minima are finite. -/
theorem int_nomeet_lagWitness_section_of_mem (K : StripCompetition) {E : Set (Config 1)}
    {ω : Config 1} (hω : ω ∈ E)
    (hf : ((famMin K.N ω K.I₁ K.G₁ K.F).toReal : EReal) = famMin K.N ω K.I₁ K.G₁ K.F)
    (hg : ((famMin K.N ω K.I₂ K.G₂ K.F).toReal : EReal) = famMin K.N ω K.I₂ K.G₂ K.F) :
    let Δ := (famMin K.N ω K.I₁ K.G₁ K.F).toReal - (famMin K.N ω K.I₂ K.G₂ K.F).toReal
    (fun c : ℝ => (c, ω)) ⁻¹' intNomeetLagWitness K E = Ioo (Δ + 1) (Δ + 2) := by
  ext c
  simp only [preimage, intNomeetLagWitness, mem_ofPred_eq, hω, hf, hg, true_and]

/-- The lag section is empty in a field outside the event. -/
theorem int_nomeet_lagWitness_section_of_notMem (K : StripCompetition) {E : Set (Config 1)}
    {ω : Config 1} (hω : ω ∉ E) :
    (fun c : ℝ => (c, ω)) ⁻¹' intNomeetLagWitness K E = ∅ := by
  ext c
  simp [intNomeetLagWitness, hω]

theorem int_nomeet_lagWitness_measure (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (K : StripCompetition) (E : Set (Config 1)) (hE : MeasurableSet E)
    (hfinite : ∀ ω ∈ E,
      let f := famMin K.N ω K.I₁ K.G₁ K.F
      let g := famMin K.N ω K.I₂ K.G₂ K.F
      (f.toReal : EReal) = f ∧ (g.toReal : EReal) = g) :
    MeasurableSet (intNomeetLagWitness K E) ∧ (volume.prod P) (intNomeetLagWitness K E) = P E := by
  have hmeas := measurableSet_intNomeetLagWitness K hE
  refine ⟨hmeas, ?_⟩
  rw [Measure.prod_apply_symm hmeas, ← lintegral_indicator_one hE]
  apply lintegral_congr
  intro ω
  by_cases hω : ω ∈ E
  · obtain ⟨hf, hg⟩ := hfinite ω hω
    let Δ := (famMin K.N ω K.I₁ K.G₁ K.F).toReal - (famMin K.N ω K.I₂ K.G₂ K.F).toReal
    rw [int_nomeet_lagWitness_section_of_mem K hω hf hg, Real.volume_Ioo, indicator_of_mem hω]
    change ENNReal.ofReal ((Δ + 2) - (Δ + 1)) = 1
    rw [show (Δ + 2) - (Δ + 1) = 1 by ring, ENNReal.ofReal_one]
  · rw [int_nomeet_lagWitness_section_of_notMem K hω, measure_empty, indicator_of_notMem hω]

/-- The concrete meeting event is measurable at every positive integer reference length. -/
theorem measurableSet_intNomeetMeet (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M δ a b d e u v : ℝ) (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v) :
    MeasurableSet (intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv) := by
  unfold intNomeetMeet
  exact measurableSet_intSoftMeet μ t _ _ _ M _ δ (d - b) _ _ _ _
    (Icc a b) (Icc d e) (Icc u v) (nonempty_Icc.mpr hab) (nonempty_Icc.mpr hde)
    (nonempty_Icc.mpr huv)

private theorem int_nomeet_scaled_window {q δ : ℝ} (hq : 0 < q) {f F : EReal}
    (hF : F = (q : EReal) * f) (hf : (f.toReal : EReal) = f)
    (hδ : f.toReal ∈ Icc (-δ) δ) :
    (F.toReal : EReal) = F ∧ F.toReal ∈ Icc (-(δ * q)) (δ * q) := by
  have heq : F = ((q * f.toReal : ℝ) : EReal) := by rw [hF, EReal.coe_mul, hf]
  rw [heq, EReal.toReal_coe]
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [mul_neg, mul_comm q δ] using mul_le_mul_of_nonneg_left hδ.1 hq.le
  · simpa only [mul_comm q δ] using mul_le_mul_of_nonneg_left hδ.2 hq.le

/-- On the meeting event the two physical minima are finite and their difference is
bounded by twice the physical window radius. The competition uses the original entrance domain. -/
theorem int_nomeet_meet_minima (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M δ a b d e u v : ℝ) (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v)
    {ω : Config 1} (hω : ω ∈ intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv) :
    let q := scaleR μ (n : ℕ) t
    let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
    let f := famMin K.N ω K.I₁ K.G₁ K.F
    let g := famMin K.N ω K.I₂ K.G₂ K.F
    (f.toReal : EReal) = f ∧ (g.toReal : EReal) = g ∧ |f.toReal - g.toReal| ≤ 2 * δ * q := by
  let q := scaleR μ (n : ℕ) t
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : 0 < q := (scaleR_spec μ hn t).1
  let N := intNomeetLength n h
  let A := intNomeetCutoff n ξ
  let tilt := intNomeetTilt μ n t γ
  let ε := intNomeetPerturbation n
  have hI := nonempty_Icc.mpr hab
  have hJ := nonempty_Icc.mpr hde
  have hY := nonempty_Icc.mpr huv
  let f := intSoftMinimum μ t tilt q (q ^ 2) M ε hq (pow_pos hq 2) N A
    (Icc a b) (Icc u v) hI hY ω
  let g := intSoftMinimum μ t tilt q (q ^ 2) M (-ε) hq (pow_pos hq 2) N A
    (Icc d e) (Icc u v) hJ hY ω
  have hwindows : f ∈ Icc ((-δ : ℝ) : EReal) (δ : EReal) ∧
                  g ∈ Icc ((-δ : ℝ) : EReal) (δ : EReal) := ⟨hω.1, hω.2.1⟩
  obtain ⟨hff, hfδ⟩ :=
    intSoftMinimum_toReal_of_mem_Icc μ t tilt q (q ^ 2) M ε δ hq (pow_pos hq 2) N A
      (Icc a b) (Icc u v) hI hY ω hwindows.1
  obtain ⟨hgg, hgδ⟩ :=
    intSoftMinimum_toReal_of_mem_Icc μ t tilt q (q ^ 2) M (-ε) δ hq (pow_pos hq 2) N A
      (Icc d e) (Icc u v) hJ hY ω hwindows.2
  let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
  have heqs :
      famMin K.N ω K.I₁ K.G₁ K.F = (q : EReal) * f ∧
      famMin K.N ω K.I₂ K.G₂ K.F = (q : EReal) * g := by
    simpa only [Nat.add_zero] using
      int_nomeet_competition_minima_eq μ n t γ h ξ M 0 _ _ _ hI hJ hY ω
  obtain ⟨hf, hflo, hfhi⟩ := int_nomeet_scaled_window hq heqs.1 hff hfδ
  obtain ⟨hg, hglo, hghi⟩ := int_nomeet_scaled_window hq heqs.2 hgg hgδ
  refine ⟨hf, hg, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hflo, hghi]
  · linarith only [hfhi, hglo]

/-- The concrete lag witness has product mass equal to the probability of meeting. -/
theorem int_nomeet_meet_lagWitness_measure (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n : ℕ+) (t γ h ξ M δ a b d e u v : ℝ)
    (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v) :
    let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
    let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
    MeasurableSet (intNomeetLagWitness K E) ∧ (volume.prod P) (intNomeetLagWitness K E) = P E := by
  refine int_nomeet_lagWitness_measure P _ _ (measurableSet_intNomeetMeet μ n t γ h ξ M δ
    a b d e u v hab hde huv) fun ω hω => ?_
  obtain ⟨hf, hg, _⟩ := int_nomeet_meet_minima μ n t γ h ξ M δ a b d e u v hab hde huv hω
  exact ⟨hf, hg⟩

/-- At physical window radius at least two, the whole unit witness lies in the lag band. -/
theorem int_nomeet_meet_lagWitness_subset (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M δ a b d e u v : ℝ) (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v)
    (hradius : 2 ≤ δ * scaleR μ (n : ℕ) t) :
    let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
    let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
    intNomeetLagWitness K E ⊆ Prod.fst ⁻¹' intNomeetLagWindow (scaleR μ (n : ℕ) t) δ := by
  intro K E z hz
  obtain ⟨_, _, hdiff⟩ :=
    int_nomeet_meet_minima μ n t γ h ξ M δ a b d e u v hab hde huv hz.1
  rcases abs_le.mp hdiff with ⟨hlo, hhi⟩
  have hlaglo := hz.2.2.2.1
  have hlaghi := hz.2.2.2.2
  change -3 * δ * scaleR μ (n : ℕ) t ≤ z.1 ∧ z.1 ≤ 3 * δ * scaleR μ (n : ℕ) t
  constructor
  · linarith only [hlo, hlaglo, hradius]
  · linarith only [hhi, hlaghi, hradius]

/-- In lag-first order, the integral of the witness sections over the comparison band
is the probability of the meeting event. -/
theorem int_nomeet_meet_lagWitness_lintegral (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n : ℕ+) (t γ h ξ M δ a b d e u v : ℝ)
    (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v) (hradius : 2 ≤ δ * scaleR μ (n : ℕ) t) :
    let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
    let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
    ∫⁻ c in intNomeetLagWindow (scaleR μ (n : ℕ) t) δ,
      P ((fun ω => (c, ω)) ⁻¹' intNomeetLagWitness K E) = P E := by
  let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
  let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
  let W := intNomeetLagWindow (scaleR μ (n : ℕ) t) δ
  obtain ⟨hm, hmass⟩ :=
    int_nomeet_meet_lagWitness_measure P μ n t γ h ξ M δ a b d e u v hab hde huv
  have hsub :=
    int_nomeet_meet_lagWitness_subset μ n t γ h ξ M δ a b d e u v hab hde huv hradius
  have hW : MeasurableSet W := measurableSet_Icc
  have hout (c : ℝ) (hc : c ∉ W) :
      (fun ω => (c, ω)) ⁻¹' intNomeetLagWitness K E = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hω => hc (hsub hω)
  change ∫⁻ c in W, P ((fun ω => (c, ω)) ⁻¹' intNomeetLagWitness K E) = P E
  rw [← hmass, Measure.prod_apply hm, ← lintegral_indicator hW]
  refine lintegral_congr fun c => ?_
  by_cases hc : c ∈ W
  · rw [indicator_of_mem hc]
  · rw [indicator_of_notMem hc, hout c hc, measure_empty]

end FPPLattice
