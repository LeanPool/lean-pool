/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RandomCocycle
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.BirkhoffL1
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.IdentDistribSublinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional drifts for a lattice action

An integrable shift-covariant cocycle has random directional drifts under a measure-preserving
lattice action. The proof of Lemma B.4 of arXiv:1810.03580v3 gives the almost sure limits
and shift invariance; the L¹ ergodic theorem also gives convergence in L¹.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set LPPDifferentiability
open scoped Topology

namespace LPP.Busemann

private theorem iterate_action
    {Ω : Type*} (T : Lattice → Ω → Ω)
    (hzero : ∀ s : Ω, T 0 s = s)
    (hadd : ∀ (z w : Lattice) (s : Ω), T (z + w) s = T z (T w s))
    (e : Lattice) (n : ℕ) (s : Ω) :
    (T e)^[n] s = T (n • e) s := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, zero_nsmul, hzero s]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa only [succ_nsmul, add_comm] using (hadd e (n • e) s).symm

private theorem exact_invariant_version
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Lattice → Ω → Ω)
    (hzero : ∀ s : Ω, T 0 s = s)
    (hadd : ∀ (z w : Lattice) (s : Ω), T (z + w) s = T z (T w s))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (v : Ω → ℝ) (hvm : Measurable v)
    (hinv : ∀ z : Lattice, ∀ᵐ s ∂P, v (T z s) = v s) :
    ∃ u : Ω → ℝ, Measurable u ∧ u =ᵐ[P] v ∧
      ∀ (z : Lattice) (s : Ω), u (T z s) = u s := by
  classical
  let C : Set Ω := {s | ∀ z w : Lattice, v (T z s) = v (T w s)}
  have hCm : MeasurableSet C := by
    simp only [C, Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun w =>
      measurableSet_eq_fun (hvm.comp (hShift z).measurable)
        (hvm.comp (hShift w).measurable)
  have hCae : ∀ᵐ s ∂P, s ∈ C := by
    filter_upwards [ae_all_iff.mpr hinv] with s hs
    exact fun z w => (hs z).trans (hs w).symm
  have hCforward (z : Lattice) (s : Ω) (hs : s ∈ C) : T z s ∈ C := by
    intro x y
    rw [← hadd x z s, ← hadd y z s]
    exact hs (x + z) (y + z)
  have hTinv (z : Lattice) (s : Ω) : T (-z) (T z s) = s := by
    rw [← hadd (-z) z s, neg_add_cancel, hzero s]
  have hCiff (z : Lattice) (s : Ω) : T z s ∈ C ↔ s ∈ C := by
    constructor
    · intro hs
      have hback := hCforward (-z) (T z s) hs
      rw [hTinv z s] at hback
      exact hback
    · exact hCforward z s
  let u : Ω → ℝ := C.indicator v
  have hueq : u =ᵐ[P] v := by
    filter_upwards [hCae] with s hs
    exact Set.indicator_of_mem hs v
  refine ⟨u, hvm.indicator hCm, hueq, ?_⟩
  intro z s
  change C.indicator v (T z s) = C.indicator v s
  by_cases hs : s ∈ C
  · rw [Set.indicator_of_mem ((hCiff z s).mpr hs), Set.indicator_of_mem hs]
    simpa only [hzero s] using hs z 0
  · have hnot : T z s ∉ C := fun h => hs ((hCiff z s).mp h)
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]

private theorem exists_directional_drift_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω)
    (hzero : ∀ s : Ω, T 0 s = s)
    (hadd : ∀ (z w : Lattice) (s : Ω), T (z + w) s = T z (T w s))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hInt : ∀ x y, Integrable (B x y) P) (e : Lattice) :
    ∃ v : Ω → ℝ, Measurable v ∧ Integrable v P ∧
      (∀ᵐ s ∂P, Tendsto (fun n : ℕ => B 0 (n • e) s / (n : ℝ))
        atTop (𝓝 (v s))) ∧
      (∫ s, v s ∂P) = ∫ s, B 0 e s ∂P ∧
      Tendsto (fun n : ℕ => ∫ s, |B 0 (n • e) s / (n : ℝ) - v s| ∂P)
        atTop (𝓝 0) ∧
      (∀ z : Lattice, ∀ᵐ s ∂P, v (T z s) = v s) := by
  have hmeas (x y : Lattice) : Measurable (B x y) := by
    have hmap : Measurable (fun s : Ω => ((x, y), s)) :=
      measurable_const.prodMk measurable_id
    exact hB.1.comp hmap
  -- Additivity expresses each ray increment as a Birkhoff sum.
  have htel : ∀ᵐ s ∂P, ∀ n : ℕ,
      B 0 (n • e) s = birkhoffSum (T e) (B 0 e) n s := by
    have hcov : ∀ᵐ s ∂P, ∀ n : ℕ,
        B (n • e) (n • e + e) s = B 0 e (T (n • e) s) := by
      apply ae_all_iff.mpr
      intro n
      simpa only [zero_add, add_comm e (n • e)] using hB.2.1 0 e (n • e)
    filter_upwards [hB.2.2, hcov] with s hs hc
    intro n
    induction n with
    | zero =>
      have hz := hs 0 0 0
      change B 0 0 s + B 0 0 s = B 0 0 s at hz
      simp only [zero_nsmul, birkhoffSum_zero_apply]
      linarith only [hz]
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ← ih, iterate_action T hzero hadd e n s]
      have hadd := hs 0 (n • e) (n • e + e)
      change B 0 (n • e) s + B (n • e) (n • e + e) s =
        B 0 (n • e + e) s at hadd
      rw [hc n] at hadd
      simpa only [succ_nsmul] using hadd.symm
  have heq (n : ℕ) : (fun s => B 0 (n • e) s / (n : ℝ)) =ᵐ[P]
      birkhoffAverage ℝ (T e) (B 0 e) n := by
    filter_upwards [htel] with s hs
    simp only [hs n, birkhoffAverage, smul_eq_mul, div_eq_mul_inv, mul_comm]
  obtain ⟨v, hvm, hvi, hvc, _, hvmean, hvL1⟩ :=
    exists_birkhoffL1 (hShift e) (hmeas 0 e) (hInt 0 e)
  have hvLiteral : ∀ᵐ s ∂P, Tendsto (fun n : ℕ => B 0 (n • e) s / (n : ℝ))
      atTop (𝓝 (v s)) := by
    filter_upwards [hvc, ae_all_iff.mpr heq] with s hc hs
    have hfun : (fun n : ℕ => B 0 (n • e) s / (n : ℝ)) =
        (fun n => birkhoffAverage ℝ (T e) (B 0 e) n s) := funext hs
    rw [hfun]
    exact hc
  have hIntegral (n : ℕ) :
      (∫ s, |B 0 (n • e) s / (n : ℝ) - v s| ∂P) =
        ∫ s, |birkhoffAverage ℝ (T e) (B 0 e) n s - v s| ∂P := by
    apply integral_congr_ae
    filter_upwards [heq n] with s hs
    rw [hs]
  have hvLiteralL1 : Tendsto (fun n : ℕ => ∫ s,
      |B 0 (n • e) s / (n : ℝ) - v s| ∂P) atTop (𝓝 0) := by
    simpa only [hIntegral] using hvL1
  refine ⟨v, hvm, hvi, hvLiteral, hvmean, hvLiteralL1, ?_⟩
  intro z
  -- Identically distributed shifted boundary increments vanish after division by n.
  have hboundary : ∀ᵐ s ∂P, Tendsto (fun n : ℕ =>
      B 0 z (T (n • e) s) / (n : ℝ)) atTop (𝓝 0) := by
    apply ae_tendsto_identDistrib_div_nat (hInt 0 z)
    intro n
    refine ⟨((hmeas 0 z).comp (hShift (n • e)).measurable).aemeasurable,
      (hmeas 0 z).aemeasurable, ?_⟩
    change P.map ((B 0 z) ∘ T (n • e)) = P.map (B 0 z)
    rw [← Measure.map_map (hmeas 0 z) (hShift (n • e)).measurable,
      (hShift (n • e)).map_eq]
  -- Additivity and covariance relate the translated ray limits by boundary terms.
  have hcomm (n : ℕ) : ∀ᵐ s ∂P,
      B 0 (n • e) (T z s) =
        B 0 (n • e) s + B 0 z (T (n • e) s) - B 0 z s := by
    filter_upwards [hB.2.2, hB.2.1 0 (n • e) z, hB.2.1 0 z (n • e)]
      with s hs hc₁ hc₂
    have ha := hs 0 z (z + n • e)
    have hb := hs 0 (n • e) (z + n • e)
    simp only [zero_add] at hc₁ hc₂
    rw [add_comm (n • e) z] at hc₁
    linarith only [ha, hb, hc₁, hc₂]
  have hshiftConv := (hShift z).quasiMeasurePreserving.ae hvLiteral
  filter_upwards [hvLiteral, hshiftConv, hboundary, ae_all_iff.mpr hcomm]
    with s hc hcs hbnd hcomms
  have hfixed : Tendsto (fun n : ℕ => B 0 z s / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (B 0 z s)
  have hrelation (n : ℕ) : B 0 (n • e) (T z s) / (n : ℝ) =
      B 0 (n • e) s / (n : ℝ) + B 0 z (T (n • e) s) / (n : ℝ) -
        B 0 z s / (n : ℝ) := by
    rw [hcomms n]
    ring
  have hsame : Tendsto (fun n : ℕ => B 0 (n • e) (T z s) / (n : ℝ))
      atTop (𝓝 (v s)) := by
    simpa only [← hrelation, add_zero, sub_zero] using (hc.add hbnd).sub hfixed
  exact tendsto_nhds_unique hcs hsame

/-- An integrable shift-covariant cocycle under a measure-preserving lattice action
has directional drifts. The limits along lattice displacements hold almost surely
and in L¹, and the drifts can be chosen invariant under every shift.
The almost sure limits and invariance follow the proof of Lemma B.4 in
Appendix B of arXiv:1810.03580v3; L¹ convergence is a further ergodic-theorem consequence. -/
theorem exists_full_action_directional_drifts_of_action
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω)
    (hzero : ∀ s : Ω, T 0 s = s)
    (hadd : ∀ (z w : Lattice) (s : Ω), T (z + w) s = T z (T w s))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hInt : ∀ x y, Integrable (B x y) P) :
    ∃ u : Fin 2 → Ω → ℝ,
      (∀ i : Fin 2, Measurable (u i) ∧ Integrable (u i) P ∧
        (∀ᵐ s ∂P, Tendsto (fun n : ℕ =>
          B 0 (n • finiteEdgeStep i) s / (n : ℝ)) atTop (𝓝 (u i s))) ∧
        (∫ s, u i s ∂P) = ∫ s, B 0 (finiteEdgeStep i) s ∂P ∧
        Tendsto (fun n : ℕ => ∫ s,
          |B 0 (n • finiteEdgeStep i) s / (n : ℝ) - u i s| ∂P)
          atTop (𝓝 0)) ∧
      ∀ (i : Fin 2) (z : Lattice) (s : Ω),
        u i (T z s) = u i s := by
  classical
  have hEach (i : Fin 2) : ∃ u : Ω → ℝ,
      (Measurable u ∧ Integrable u P ∧
        (∀ᵐ s ∂P, Tendsto (fun n : ℕ => B 0 (n • finiteEdgeStep i) s / (n : ℝ))
          atTop (𝓝 (u s))) ∧
        (∫ s, u s ∂P) = ∫ s, B 0 (finiteEdgeStep i) s ∂P ∧
        Tendsto (fun n : ℕ => ∫ s,
          |B 0 (n • finiteEdgeStep i) s / (n : ℝ) - u s| ∂P) atTop (𝓝 0)) ∧
      (∀ (z : Lattice) (s : Ω), u (T z s) = u s) := by
    obtain ⟨v, hvm, hvi, hvc, hvmean, hvL1, hvinv⟩ :=
      exists_directional_drift_ae P T hzero hadd hShift B hB hInt (finiteEdgeStep i)
    obtain ⟨u, hum, hueq, huinv⟩ :=
      exact_invariant_version P T hzero hadd hShift v hvm hvinv
    have huInt : Integrable u P := hvi.congr hueq.symm
    have huConv : ∀ᵐ s ∂P, Tendsto (fun n : ℕ =>
        B 0 (n • finiteEdgeStep i) s / (n : ℝ)) atTop (𝓝 (u s)) := by
      filter_upwards [hvc, hueq] with s hs heq
      rwa [heq]
    have huMean : (∫ s, u s ∂P) = ∫ s, B 0 (finiteEdgeStep i) s ∂P :=
      (integral_congr_ae hueq).trans hvmean
    have hIntegral (n : ℕ) :
        (∫ s, |B 0 (n • finiteEdgeStep i) s / (n : ℝ) - u s| ∂P) =
          ∫ s, |B 0 (n • finiteEdgeStep i) s / (n : ℝ) - v s| ∂P := by
      apply integral_congr_ae
      filter_upwards [hueq] with s hs
      rw [hs]
    have huL1 : Tendsto (fun n : ℕ => ∫ s,
        |B 0 (n • finiteEdgeStep i) s / (n : ℝ) - u s| ∂P) atTop (𝓝 0) := by
      simpa only [hIntegral] using hvL1
    exact ⟨u, ⟨hum, huInt, huConv, huMean, huL1⟩, huinv⟩
  let u : Fin 2 → Ω → ℝ := fun i => Classical.choose (hEach i)
  have hu (i : Fin 2) :
      (Measurable (u i) ∧ Integrable (u i) P ∧
        (∀ᵐ s ∂P, Tendsto (fun n : ℕ => B 0 (n • finiteEdgeStep i) s / (n : ℝ))
          atTop (𝓝 (u i s))) ∧
        (∫ s, u i s ∂P) = ∫ s, B 0 (finiteEdgeStep i) s ∂P ∧
        Tendsto (fun n : ℕ => ∫ s,
          |B 0 (n • finiteEdgeStep i) s / (n : ℝ) - u i s| ∂P) atTop (𝓝 0)) ∧
      (∀ (z : Lattice) (s : Ω), u i (T z s) = u i s) :=
    Classical.choose_spec (hEach i)
  exact ⟨u, fun i => (hu i).1, fun i => (hu i).2⟩

/-- The directional limit from every signed start along every nonnegative
integer ray is the linear combination of the same full-action axis drifts.
These ray limits supply the grid values for one-sided cocycle interpolation. -/
theorem ae_tendsto_cocycle_rays_of_full_action_axis_drifts
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Lattice → Ω → Ω)
    (hzero : ∀ s : Ω, T 0 s = s)
    (hadd : ∀ (z w : Lattice) (s : Ω), T (z + w) s = T z (T w s))
    (hShift : ∀ z : Lattice, MeasurePreserving (T z) P P)
    (B : Lattice → Lattice → Ω → ℝ)
    (hB : isShiftCovariantCocycle P T B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (u : Fin 2 → Ω → ℝ)
    (hu : ∀ i : Fin 2, ∀ᵐ s ∂P, Tendsto
      (fun n : ℕ => B 0 (n • finiteEdgeStep i) s / (n : ℝ)) atTop (𝓝 (u i s)))
    (huInv : ∀ (i : Fin 2) (z : Lattice) (s : Ω), u i (T z s) = u i s) :
    ∀ᵐ s ∂P, ∀ (z : Lattice) (d : ℕ × ℕ), Tendsto
      (fun n : ℕ => B z (z + n • ((d.1 : ℤ), (d.2 : ℤ))) s / (n : ℝ))
      atTop (𝓝 (u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ))) := by
  classical
  let A (e : Lattice) (n : ℕ) (s : Ω) := B 0 (n • e) s / (n : ℝ)
  have hAInt (e : Lattice) (n : ℕ) : Integrable (A e n) P :=
    (hInt 0 (n • e)).div_const (n : ℝ)
  have hDrift (e : Lattice) : ∃ v : Ω → ℝ, Integrable v P ∧
      (∀ᵐ s ∂P, Tendsto (fun n => A e n s) atTop (𝓝 (v s))) ∧
      Tendsto (fun n => ∫ s, |A e n s - v s| ∂P) atTop (𝓝 0) ∧
      (∀ z : Lattice, ∀ᵐ s ∂P, v (T z s) = v s) := by
    obtain ⟨v, _, hvi, hvc, _, hvL1, hvInv⟩ :=
      exists_directional_drift_ae P T hzero hadd hShift B hB hInt e
    exact ⟨v, hvi, hvc, hvL1, hvInv⟩
  choose v hvInt hvConv hvL1 hvInv using hDrift
  let D (e : Lattice) (n : ℕ) (s : Ω) := |A e n s - v e s|
  have hDInt (e : Lattice) (n : ℕ) : Integrable (D e n) P :=
    ((hAInt e n).sub (hvInt e)).abs
  have hTransport (e z : Lattice) (n : ℕ) :
      (∫ s, D e n (T z s) ∂P) = ∫ s, D e n s ∂P := by
    have hm : AEStronglyMeasurable (D e n) (P.map (T z)) := by
      rw [(hShift z).map_eq]
      exact (hDInt e n).aestronglyMeasurable
    have heq := integral_map (hShift z).aemeasurable hm
    rw [(hShift z).map_eq] at heq
    exact heq.symm
  -- Moving shifts preserve the L¹ error of the second increment.
  have hAdd (x y : Lattice) : ∀ᵐ s ∂P, v (x + y) s = v x s + v y s := by
    let E (s : Ω) := |v (x + y) s - (v x s + v y s)|
    have hEInt : Integrable E P := ((hvInt (x + y)).sub ((hvInt x).add (hvInt y))).abs
    have hBound (n : ℕ) : (∫ s, E s ∂P) ≤
        (∫ s, D (x + y) n s ∂P) + (∫ s, D x n s ∂P) + ∫ s, D y n s ∂P := by
      let q : Lattice := n • x
      have hShiftInt := (hShift q).integrable_comp_of_integrable (hDInt y n)
      calc
        _ ≤ ∫ s, D (x + y) n s + D x n s + D y n (T q s) ∂P := by
          apply integral_mono_ae hEInt (((hDInt (x + y) n).add (hDInt x n)).add hShiftInt)
          filter_upwards [hB.2.2, hB.2.1 0 (n • y) q, hvInv y q] with s ha hc hi
          have hc' : B q (q + n • y) s = B 0 (n • y) (T q s) := by
            simpa only [zero_add, add_comm (n • y) q] using hc
          have hSplit : A (x + y) n s = A x n s + A y n (T q s) := by
            change B 0 (n • (x + y)) s / (n : ℝ) =
              B 0 q s / (n : ℝ) + B 0 (n • y) (T q s) / (n : ℝ)
            have hAdditive := ha 0 q (q + n • y)
            change B 0 q s + B q (q + n • y) s = B 0 (q + n • y) s at hAdditive
            rw [nsmul_add]
            change B 0 (q + n • y) s / (n : ℝ) = _
            rw [← hAdditive, hc', add_div]
          have hError : v (x + y) s - (v x s + v y s) =
              (v (x + y) s - A (x + y) n s) + (A x n s - v x s) +
                (A y n (T q s) - v y (T q s)) := by
            rw [hSplit, hi]
            ring
          calc
            _ = |(v (x + y) s - A (x + y) n s) + (A x n s - v x s) +
                  (A y n (T q s) - v y (T q s))| := congrArg abs hError
            _ ≤ |v (x + y) s - A (x + y) n s| + |A x n s - v x s| +
                  |A y n (T q s) - v y (T q s)| :=
              (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
            _ = D (x + y) n s + D x n s + D y n (T q s) := by
              rw [abs_sub_comm (v (x + y) s)]
        _ = _ := by
          rw [integral_add (f := fun s => D (x + y) n s + D x n s)
            (g := fun s => D y n (T q s)) ((hDInt (x + y) n).add (hDInt x n)) hShiftInt,
            integral_add (hDInt (x + y) n) (hDInt x n), hTransport y q n]
    have hLim : Tendsto (fun n => (∫ s, D (x + y) n s ∂P) +
        (∫ s, D x n s ∂P) + ∫ s, D y n s ∂P) atTop (𝓝 0) := by
      simpa only [add_zero] using ((hvL1 (x + y)).add (hvL1 x)).add (hvL1 y)
    have hZero : (∫ s, E s ∂P) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall hBound))
        (integral_nonneg fun s => abs_nonneg _)
    have hAE :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun s => abs_nonneg _) hEInt).mp hZero
    filter_upwards [hAE] with s hs
    exact sub_eq_zero.mp (abs_eq_zero.mp hs)
  have hAxes (i : Fin 2) : ∀ᵐ s ∂P, v (finiteEdgeStep i) s = u i s := by
    filter_upwards [hvConv (finiteEdgeStep i), hu i] with s hv' hu'
    exact tendsto_nhds_unique hv' hu'
  have hOrigin : ∀ᵐ s ∂P, ∀ d : ℕ × ℕ, Tendsto
      (fun n : ℕ => A ((d.1 : ℤ), (d.2 : ℤ)) n s)
      atTop (𝓝 (u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ))) := by
    have hAddAE := ae_all_iff.mpr (fun x : Lattice => ae_all_iff.mpr (hAdd x))
    filter_upwards [ae_all_iff.mpr hvConv, hAddAE, ae_all_iff.mpr hAxes] with s hc ha he
    intro d
    let f : Lattice →+ ℝ :=
      { toFun := fun e => v e s
        map_zero' := by
          have hz := ha 0 0
          simp only [zero_add] at hz
          linarith only [hz]
        map_add' := ha }
    have hDecomp : ((d.1 : ℤ), (d.2 : ℤ)) =
        d.1 • finiteEdgeStep 0 + d.2 • finiteEdgeStep 1 := by
      rcases d with ⟨a, b⟩
      change ((a : ℤ), (b : ℤ)) = a • ((1 : ℤ), 0) + b • ((0 : ℤ), 1)
      simp
    have hLinear : v ((d.1 : ℤ), (d.2 : ℤ)) s =
        u 0 s * (d.1 : ℝ) + u 1 s * (d.2 : ℝ) := by
      change f ((d.1 : ℤ), (d.2 : ℤ)) = _
      rw [hDecomp, map_add, map_nsmul, map_nsmul]
      change d.1 • v (finiteEdgeStep 0) s + d.2 • v (finiteEdgeStep 1) s = _
      rw [he 0, he 1]
      simp only [nsmul_eq_mul, mul_comm]
    simpa only [hLinear] using hc ((d.1 : ℤ), (d.2 : ℤ))
  apply ae_all_iff.mpr
  intro z
  have hCov : ∀ᵐ s ∂P, ∀ e : Lattice, B z (z + e) s = B 0 e (T z s) := by
    apply ae_all_iff.mpr
    intro e
    simpa only [zero_add, add_comm e z] using hB.2.1 0 e z
  filter_upwards [(hShift z).quasiMeasurePreserving.ae hOrigin, hCov] with s hs hc
  intro d
  simpa only [A, ← hc, huInv] using hs d

end LPP.Busemann
