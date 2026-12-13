/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.JointConvergence.HeatStartLogFieldEstimates
import all LeanPool.CriticalKPZ.JointConvergence.HeatStartLogFieldEstimates
public import LeanPool.CriticalKPZ.JointConvergence.HeatStartLogFieldConvergence
public import LeanPool.CriticalKPZ.SHF.Positivity.HeatBoundedIntegrability
public import LeanPool.CriticalKPZ.SHF.Positivity.MeasurablePairing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure


/-! # Joint convergence of spatially tested heat-start logarithms -/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory Filter
open Critical2DKPZ.SHF.Limit Critical2DKPZ.SHF.Positivity
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace Critical2DKPZ.JointConvergence

private theorem abs_latticeSiteSum_le {Ω : Type*} (m : ℕ) (S : Finset Site)
    (G : Site → Ω → ℝ) {R : ℝ} (hR : 0 ≤ R) (hG : ∀ z ω, |G z ω| ≤ R)
    (q : Plane × Ω) :
    |∑ z : S.attach, if latticePoint m q.1 = z.1 then G z.1 q.2 else 0| ≤
      (Fintype.card (↥S.attach) : ℝ) * R := by
  classical
  calc
    _ ≤ ∑ z : S.attach, |if latticePoint m q.1 = z.1 then G z.1 q.2 else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : S.attach, R := by
      apply Finset.sum_le_sum
      intro z hz
      split_ifs
      · exact hG z.1 q.2
      · simpa only [abs_zero] using hR
    _ = _ := by simp [nsmul_eq_mul]

private theorem integral_abs_sub_tested_fields_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F G : Plane × Ω → ℝ} (φ : TestFn)
    (hF : Integrable (fun q => φ q.1 * F q) (volume.prod P))
    (hG : Integrable (fun q => φ q.1 * G q) (volume.prod P))
    (hsec : ∀ x, Integrable (fun ω => |F (x, ω) - G (x, ω)|) P)
    {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ x, φ x ≠ 0 → ∫ ω, |F (x, ω) - G (x, ω)| ∂P ≤ B) :
    let D : Ω → ℝ := fun ω => (∫ x, φ x * F (x, ω)) - (∫ x, φ x * G (x, ω))
    Integrable (fun ω => |D ω|) P ∧ ∫ ω, |D ω| ∂P ≤ B * ∫ x, |φ x| := by
  intro D
  have hdiff := integral_test_field_difference_l1_on_support_le P φ hF hG hsec hB hpoint
  have hEq : (fun ω => |D ω|) =ᵐ[P] fun ω => |∫ x, φ x * (F (x, ω) - G (x, ω))| := by
    filter_upwards [hF.prod_left_ae, hG.prod_left_ae] with ω hFω hGω
    change |(∫ x, φ x * F (x, ω)) - (∫ x, φ x * G (x, ω))| =
      |∫ x, φ x * (F (x, ω) - G (x, ω))|
    simp only [mul_sub]
    rw [integral_sub hFω hGω]
  exact ⟨hdiff.1.abs.congr hEq.symm, (integral_congr_ae hEq).trans_le hdiff.2⟩

private theorem integral_shf_log_cell_approximation (ϑ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (hZ : IsCriticalSHF ϑ P Z)
    (hpair : ∀ {s t δ : ℝ}, 0 ≤ s → s < t → 0 < δ → ∀ (x : Plane) (g : Plane →ᵇ ℝ),
      (∀ᵐ ω ∂P, Integrable (fun p : Plane × Plane =>
        heatKernel δ (p.1 - x) * g p.2) (Z s t ω)) ∧
      Integrable (shfPairing Z s t (fun y => heatKernel δ (y - x)) g) P ∧
      (∫ ω, |shfPairing Z s t (fun y => heatKernel δ (y - x)) g ω| ∂P ≤ ‖g‖) ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : Disorder) =>
          ∫ p, heatKernel δ (p.1 - x) * g p.2
            ∂(polymerMeasure ϑ N s t ω))
        atTop (shfPairing Z s t (fun y => heatKernel δ (y - x)) g)
        (fun _ => disorderLaw) P)
    (hjoint : ∀ (k : ℕ) (s t δ : Fin k → ℝ) (x : Fin k → Plane)
      (g : Fin k → (Plane →ᵇ ℝ)),
      (∀ i, 0 ≤ s i ∧ s i < t i ∧ 0 < δ i) →
      TendstoInDistribution
        (fun (N : ℕ) (ω : Disorder) (i : Fin k) =>
          ∫ p, heatKernel (δ i) (p.1 - x i) * g i p.2
            ∂(polymerMeasure ϑ N (s i) (t i) ω))
        atTop (fun ω i => shfPairing Z (s i) (t i)
          (fun y => heatKernel (δ i) (y - x i)) (g i) ω)
        (fun _ => disorderLaw) P)
    (hpos : ∀ (s t δ : ℝ) (x : Plane) (h₀ : Plane →ᵇ ℝ),
      0 ≤ s → s < t → 0 < δ →
      (∀ᵐ ω ∂P, 0 < shfPairing Z s t (fun y => heatKernel δ (y - x))
        (fun y => Real.exp (h₀ y)) ω) ∧
      AEMeasurable (fun ω => Real.log (shfPairing Z s t
        (fun y => heatKernel δ (y - x)) (fun y => Real.exp (h₀ y)) ω)) P)
    {s T δ : ℝ} (hs : 0 ≤ s) (hsT : s < T) (hδ : 0 < δ)
    (h₀ : Plane →ᵇ ℝ) (φ : TestFn) {R Ckernel Mlim : ℝ} (hR : 0 < R)
    (hCkernel : 0 ≤ Ckernel)
    (hKernel : ∀ u : ℝ, 0 < u → ∀ a b : Plane,
      ∫ y, |heatKernel u (y - a) - heatKernel u (y - b)| ≤
        Ckernel * ‖a - b‖ / Real.sqrt u)
    {m : ℕ} (hm : 0 < m) (S : Finset Site)
    (hS : ∀ x, φ x ≠ 0 → latticePoint m x ∈ S)
    (hMesh : (Real.exp R * (‖heatStartExpTerminal h₀‖ * (Ckernel / Real.sqrt δ)) *
      ∫ x, |φ x|) * (Real.sqrt ((m : ℝ) / 2))⁻¹ ≤ R⁻¹)
    (hMlim : 0 ≤ Mlim ∧ ∀ x : Plane,
      Integrable (fun ω => |Real.log (shfPairing Z s T
        (fun y => heatKernel δ (y - x))
        (fun y => Real.exp (h₀ y)) ω)| ^ 2) P ∧
      ∫ ω, |Real.log (shfPairing Z s T
        (fun y => heatKernel δ (y - x))
        (fun y => Real.exp (h₀ y)) ω)| ^ 2 ∂P ≤ Mlim) :
    let Fshf : Site → Ω → ℝ := fun z ω =>
      heatStartLogClamp R (shfPairing Z s T
        (fun y => heatKernel δ (y - latticeRepresentative m z)) (fun y => Real.exp (h₀ y)) ω)
    let Yl : Ω → ℝ := fun ω =>
      ∑ z : S.attach, (∫ x in cell m z.1, φ x) * Fshf z.1 ω
    let L : Ω → ℝ := fun ω =>
      ∫ x, φ x * Real.log (shfPairing Z s T
        (fun y => heatKernel δ (y - x)) (fun y => Real.exp (h₀ y)) ω)
    Integrable (fun ω => |Yl ω - L ω|) P ∧
      ∫ ω, |Yl ω - L ω| ∂P ≤ Mlim / R * (∫ x, |φ x|) + R⁻¹ := by
  classical
  intro Fshf Yl L
  let g : Plane →ᵇ ℝ := heatStartExpTerminal h₀
  have hgfun : (g : Plane → ℝ) = fun y => Real.exp (h₀ y) := rfl
  let F : Plane × Ω → ℝ := fun q => Real.log (shfPairing Z s T
    (fun y => heatKernel δ (y - q.1)) (fun y => Real.exp (h₀ y)) q.2)
  let H : Plane × Ω → ℝ := fun q =>
    ∑ z : S.attach, if latticePoint m q.1 = z.1 then Fshf z.1 q.2 else 0
  have hFjoint : AEMeasurable F (volume.prod P) := by
    simpa [F] using aemeasurable_shfLogField_joint ϑ P Z hZ
      s T δ hs hsT hδ h₀
  have hFsec (x : Plane) : AEMeasurable (fun ω => F (x, ω)) P := by
    simpa [F] using (hpos s T δ x h₀
      hs hsT hδ).2
  have hFsq (x : Plane) : Integrable (fun ω => |F (x, ω)| ^ 2) P ∧
      ∫ ω, |F (x, ω)| ^ 2 ∂P ≤ Mlim := by
    simpa [F] using hMlim.2 x
  have hFprod : Integrable (fun q => φ q.1 * F q) (volume.prod P) :=
    integrable_test_mul_joint P hFjoint
      (fun x => (hFsec x).aestronglyMeasurable) hMlim.1 hFsq φ
  have hSite (z : Site) : AEMeasurable (Fshf z) P := by
    simpa [Fshf] using aemeasurable_shf_heatPairing_clamp_at P Z hZ hpair
      s T δ hs hsT hδ
      (latticeRepresentative m z) h₀ R
  have hHjoint : AEMeasurable H (volume.prod P) := by
    exact aemeasurable_latticeSiteSum P m S
      Fshf hSite
  have hHsec (x : Plane) : AEMeasurable (fun ω => H (x, ω)) P := by
    exact aemeasurable_latticeSiteSum_section P m S
      Fshf hSite x
  let K : ℝ := (Fintype.card (↥S.attach) : ℝ) * R
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hHbound (q : Plane × Ω) : |H q| ≤ K :=
    abs_latticeSiteSum_le m S Fshf (by positivity)
      (fun z ω => abs_heatStartLogClamp_le R _ (by positivity)) q
  have hHprod : Integrable (fun q => φ q.1 * H q) (volume.prod P) :=
    integrable_test_mul_bounded_field P hHjoint hHsec hK hHbound φ
  have hFint (x : Plane) : Integrable (fun ω => F (x, ω)) P := by
    have habs := integrable_abs_of_integrable_sq (hFsec x).aestronglyMeasurable
      (hFsq x).1
    apply (integrable_norm_iff (hFsec x).aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using habs
  have hHint (x : Plane) : Integrable (fun ω => H (x, ω)) P := by
    apply Integrable.of_bound (hHsec x).aestronglyMeasurable K
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    exact hHbound (x, ω)
  have hsec (x : Plane) : Integrable (fun ω => |F (x, ω) - H (x, ω)|) P :=
    (hFint x).sub (hHint x) |>.norm
  let Tglobal : ℝ := Real.exp R *
    (‖g‖ * (Ckernel / Real.sqrt δ) *
      (Real.sqrt ((m : ℝ) / 2))⁻¹)
  have hshiftB : Tglobal * ∫ y, |φ y| ≤ R⁻¹ := by
    calc
      _ = (Real.exp R * (‖g‖ * (Ckernel / Real.sqrt δ)) *
        ∫ x, |φ x|) * (Real.sqrt ((m : ℝ) / 2))⁻¹ := by
        dsimp [Tglobal]
        ring
      _ ≤ R⁻¹ := hMesh
  have hpoint (x : Plane) (hφ : φ x ≠ 0) :
      ∫ ω, |F (x, ω) - H (x, ω)| ∂P ≤
        Mlim / R + Real.exp R *
          (‖g‖ * (Ckernel * (Real.sqrt ((m : ℝ) / 2))⁻¹ / Real.sqrt δ)) := by
    have hxS := hS x hφ
    have hsample (ω : Ω) : H (x, ω) = Fshf (latticePoint m x) ω := by
      dsimp [H]
      change (∑ z : S.attach,
        if latticePoint m x = z.1 then Fshf z.1 ω else 0) = _
      exact latticeSiteSum_eq_sample_of_mem m S Fshf
        (x := x) ω hxS
    have hposx := (hpos s T δ x h₀
      hs hsT hδ).1
    have hlogMeas := (hpos s T δ x h₀
      hs hsT hδ).2
    let A : Ω → ℝ := fun ω => shfPairing Z s T
      (fun y => heatKernel δ (y - x))
      (fun y => Real.exp (h₀ y)) ω
    have hAmeas : AEMeasurable A P := by
      have h := Real.measurable_exp.comp_aemeasurable hlogMeas
      refine h.congr ?_
      filter_upwards [hposx] with ω hω
      exact Real.exp_log hω
    have hlogSq := hMlim.2 x
    have htrunc := integrable_abs_log_sub_heatStartLogClamp_le
      (M := Mlim) (R := R) hAmeas hposx
      hlogSq.1 hMlim.1 hlogSq.2 (by positivity)
    have hshift := shf_heatPairing_clamp_translation_l1_le ϑ P Z hjoint
      hs hsT hδ R (by positivity) Ckernel hKernel
      x (cellSample m x) g
    have hmeshDist : ‖x - cellSample m x‖ ≤
        (Real.sqrt ((m : ℝ) / 2))⁻¹ := by
      calc
        ‖x - cellSample m x‖ = dist x (cellSample m x) :=
          (dist_eq_norm _ _).symm
        _ = dist (cellSample m x) x := dist_comm _ _
        _ ≤ (Real.sqrt ((m : ℝ) / 2))⁻¹ :=
          dist_cellSample_le hm x
    have hkernelMesh : Ckernel * ‖x - cellSample m x‖ /
        Real.sqrt δ ≤ Ckernel / Real.sqrt δ *
          (Real.sqrt ((m : ℝ) / 2))⁻¹ := by
      rw [show Ckernel * ‖x - cellSample m x‖ / Real.sqrt δ =
        (Ckernel / Real.sqrt δ) * ‖x - cellSample m x‖ by ring]
      exact mul_le_mul_of_nonneg_left hmeshDist
        (div_nonneg hCkernel (Real.sqrt_nonneg _))
    let A' : Ω → ℝ := fun ω => shfPairing Z s T
      (fun y => heatKernel δ (y - cellSample m x))
      (fun y => Real.exp (h₀ y)) ω
    have hshiftRaw : ∫ ω, |heatStartLogClamp R (A ω) -
        heatStartLogClamp R (A' ω)| ∂P ≤ Tglobal := by
      calc
        _ ≤ Real.exp R *
            (‖g‖ * (Ckernel * ‖x - cellSample m x‖ /
              Real.sqrt δ)) := by
          simpa only [A, A', hgfun] using hshift.2
        _ ≤ Real.exp R *
            (‖g‖ * (Ckernel / Real.sqrt δ *
              (Real.sqrt ((m : ℝ) / 2))⁻¹)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hkernelMesh (norm_nonneg _)
          · positivity
        _ = Tglobal := by dsimp [Tglobal]; ring
    have hsampleEq : ∀ ω,
        Fshf (latticePoint m x) ω = heatStartLogClamp R (A' ω) := by
      intro ω
      have hrep : latticeRepresentative m (latticePoint m x) =
          cellSample m x := rfl
      dsimp only [Fshf, A']
      rw [hrep]
    have htruncInt : Integrable (fun ω =>
        |Real.log (A ω) - heatStartLogClamp R (A ω)|) P := htrunc.1
    have hpointwise (ω : Ω) : |F (x, ω) - H (x, ω)| ≤
        |Real.log (A ω) - heatStartLogClamp R (A ω)| +
        |heatStartLogClamp R (A ω) - heatStartLogClamp R (A' ω)| := by
      rw [hsample ω, hsampleEq ω]
      dsimp only [F, A]
      exact abs_sub_le _ _ _
    have htruncBound := htrunc.2
    have hcombine : ∫ ω, |F (x, ω) - H (x, ω)| ∂P ≤
        Mlim / R + Tglobal := by
      have hDiff := hsec x
      have hsumInt : Integrable (fun ω =>
          |Real.log (A ω) - heatStartLogClamp R (A ω)| +
            |heatStartLogClamp R (A ω) - heatStartLogClamp R (A' ω)|) P := by
        simpa only [Pi.add_def, A, A', hgfun] using htrunc.1.add hshift.1
      calc
        _ ≤ ∫ ω, |Real.log (A ω) - heatStartLogClamp R (A ω)| +
            |heatStartLogClamp R (A ω) - heatStartLogClamp R (A' ω)| ∂P := by
              exact integral_mono hDiff hsumInt hpointwise
        _ = _ := by
          simpa only [A, A', hgfun] using (integral_add htrunc.1 hshift.1)
        _ ≤ Mlim / R + Tglobal := add_le_add htruncBound hshiftRaw
    calc
      _ ≤ Mlim / R + Tglobal := hcombine
      _ = Mlim / R + Real.exp R *
          (‖g‖ * (Ckernel * (Real.sqrt ((m : ℝ) / 2))⁻¹ / Real.sqrt δ)) := by
        dsimp [Tglobal]
        ring
  have hTglobal : 0 ≤ Tglobal := by
    dsimp [Tglobal]
    exact mul_nonneg (Real.exp_nonneg _) <| mul_nonneg
      (mul_nonneg (norm_nonneg _)
        (div_nonneg hCkernel (Real.sqrt_nonneg _)))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hBpoint : 0 ≤ Mlim / R + Tglobal :=
    add_nonneg (div_nonneg hMlim.1 hR.le) hTglobal
  have hdiff := integral_abs_sub_tested_fields_le P φ
    hFprod hHprod hsec hBpoint (fun x hx => by
        calc
          _ ≤ Mlim / R + Real.exp R *
              (‖g‖ * (Ckernel * (Real.sqrt ((m : ℝ) / 2))⁻¹ /
                Real.sqrt δ)) := hpoint x hx
          _ = Mlim / R + Tglobal := by dsimp [Tglobal]; ring)
  have hIntY (ω : Ω) : (∫ x, φ x * H (x, ω)) = Yl ω := by
    simpa only [Yl, H] using
      integral_test_latticeSiteSum_eq (φ := φ) m S
        (fun z => Fshf z ω) (fun x hx => hS x hx)
  have hBcomp : (Mlim / R + Tglobal) * (∫ x, |φ x|) ≤
      Mlim / R * (∫ x, |φ x|) + R⁻¹ := by
    calc
      _ = Mlim / R * (∫ x, |φ x|) +
          Tglobal * (∫ x, |φ x|) := by ring
      _ ≤ Mlim / R * (∫ x, |φ x|) + R⁻¹ :=
        add_le_add le_rfl hshiftB
  have hreadout (ω : Ω) :
      L ω - Yl ω = (∫ x, φ x * F (x, ω)) - (∫ x, φ x * H (x, ω)) := by
    rw [hIntY]
  simpa only [← hreadout, abs_sub_comm] using
    And.intro hdiff.1 (hdiff.2.trans hBcomp)

private theorem integral_polymer_log_cell_approximation (ϑ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) {s T δ : ℝ} (hs : 0 ≤ s) (hsT : s < T) (hδ : 0 < δ)
    (h₀ : Plane →ᵇ ℝ) (φ : TestFn) {R Ckernel Mprof : ℝ} (hR : 0 < R)
    (hCkernel : 0 ≤ Ckernel) (hMprof : 0 ≤ Mprof)
    (hKernel : ∀ u : ℝ, 0 < u → ∀ a b : Plane,
      ∫ y, |heatKernel u (y - a) - heatKernel u (y - b)| ≤
        Ckernel * ‖a - b‖ / Real.sqrt u)
    {m : ℕ} (hm : 0 < m) (S : Finset Site)
    (hS : ∀ x, φ x ≠ 0 → latticePoint m x ∈ S)
    (hMesh : (Real.exp R * (‖heatStartExpTerminal h₀‖ * (Ckernel / Real.sqrt δ)) *
      ∫ x, |φ x|) * (Real.sqrt ((m : ℝ) / 2))⁻¹ ≤ R⁻¹)
    (hKernelN : ∀ x : Plane, ∑' w : Site,
      |srwKernel (evenCeil ((N : ℝ) * δ)) (w - latticePoint N x) -
        ∫ y in cell N w, heatKernel δ (y - x)| ≤ Real.exp (-2 * R))
    (hSqN : ∀ x : Plane,
      Integrable (fun ω => |heatStartLogProfile ϑ N s T δ x h₀ ω| ^ 2) disorderLaw ∧
      ∫ ω, |heatStartLogProfile ϑ N s T δ x h₀ ω| ^ 2 ∂disorderLaw ≤ Mprof) :
    let Fpoly : Site → Disorder → ℝ := fun z ω =>
      heatStartLogClamp R
        (∫ p, heatKernel δ (p.1 - latticeRepresentative m z) *
          Real.exp (h₀ p.2) ∂polymerMeasure ϑ N s T ω)
    let Y : Disorder → ℝ := fun ω =>
      ∑ z : S.attach, (∫ x in cell m z.1, φ x) * Fpoly z.1 ω
    let X : Disorder → ℝ := fun ω =>
      ∫ x, φ x * heatStartLogProfile ϑ N s T δ x h₀ ω
    Integrable (fun ω => |X ω - Y ω|) disorderLaw ∧
      ∫ ω, |X ω - Y ω| ∂disorderLaw ≤
        (Mprof / R + Real.exp ‖h₀‖ * Real.exp (-R)) * (∫ x, |φ x|) + R⁻¹ := by
  classical
  intro Fpoly Y X
  let g : Plane →ᵇ ℝ := heatStartExpTerminal h₀
  let η : ℝ := Real.exp (-2 * R)
  let F : Plane × Disorder → ℝ := fun q =>
    heatStartLogProfile ϑ N s T δ q.1 h₀ q.2
  let H : Plane × Disorder → ℝ := fun q =>
    ∑ z : S.attach, if latticePoint m q.1 = z.1 then Fpoly z.1 q.2 else 0
  have hFjoint : AEMeasurable F (volume.prod disorderLaw) := by
    simpa [F] using aemeasurable_heatStartLogProfile_joint ϑ N
      s T δ h₀
  have hFsec (x : Plane) : AEMeasurable (fun ω => F (x, ω)) disorderLaw := by
    dsimp [F]
    exact (Polymer.measurable_profileP2Fun (criticalBeta ϑ N)
      (evenCeil (N * s)) (evenCeil (N * T))
      (fun w => srwKernel (evenCeil (N * δ)) (w - latticePoint N x))
      (cellAverage N fun y => Real.exp (h₀ y))).log.aemeasurable
  have hFsq (x : Plane) : Integrable (fun ω => |F (x, ω)| ^ 2) disorderLaw ∧
      ∫ ω, |F (x, ω)| ^ 2 ∂disorderLaw ≤ Mprof := by
    simpa [F, heatStartLogProfile] using hSqN x
  have hFprod : Integrable (fun q => φ q.1 * F q)
      (volume.prod disorderLaw) :=
    integrable_test_mul_joint disorderLaw hFjoint
      (fun x => (hFsec x).aestronglyMeasurable) hMprof hFsq φ
  have hSite (z : Site) : AEMeasurable (Fpoly z) disorderLaw := by
    simpa [Fpoly] using aemeasurable_polymer_heatPairing_clamp_at ϑ hN
      s T δ hδ (latticeRepresentative m z) h₀ R
  have hHjoint : AEMeasurable H (volume.prod disorderLaw) := by
    exact aemeasurable_latticeSiteSum disorderLaw m S
      Fpoly hSite
  have hHsec (x : Plane) : AEMeasurable (fun ω => H (x, ω)) disorderLaw := by
    exact aemeasurable_latticeSiteSum_section disorderLaw
      m S Fpoly hSite x
  let K : ℝ := (Fintype.card (↥S.attach) : ℝ) * R
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hHbound (q : Plane × Disorder) : |H q| ≤ K :=
    abs_latticeSiteSum_le m S Fpoly (by positivity)
      (fun z ω => abs_heatStartLogClamp_le R _ (by positivity)) q
  have hHprod : Integrable (fun q => φ q.1 * H q)
      (volume.prod disorderLaw) :=
    integrable_test_mul_bounded_field disorderLaw hHjoint hHsec hK hHbound φ
  have hFint (x : Plane) : Integrable (fun ω => F (x, ω)) disorderLaw := by
    have habs := integrable_abs_of_integrable_sq (hFsec x).aestronglyMeasurable
      (hFsq x).1
    apply (integrable_norm_iff (hFsec x).aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using habs
  have hHint (x : Plane) : Integrable (fun ω => H (x, ω)) disorderLaw := by
    apply Integrable.of_bound (hHsec x).aestronglyMeasurable K
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    exact hHbound (x, ω)
  have hsec (x : Plane) : Integrable (fun ω => |F (x, ω) - H (x, ω)|) disorderLaw :=
    (hFint x).sub (hHint x) |>.norm
  let Tglobal : ℝ := Real.exp R *
    (‖g‖ * (Ckernel / Real.sqrt δ) *
      (Real.sqrt ((m : ℝ) / 2))⁻¹)
  have hshiftB : Tglobal * ∫ y, |φ y| ≤ R⁻¹ := by
    calc
      _ = (Real.exp R * (‖g‖ * (Ckernel / Real.sqrt δ)) *
        ∫ x, |φ x|) * (Real.sqrt ((m : ℝ) / 2))⁻¹ := by
        dsimp [Tglobal]
        ring
      _ ≤ R⁻¹ := hMesh
  have hpoint (x : Plane) (hφ : φ x ≠ 0) :
      ∫ ω, |F (x, ω) - H (x, ω)| ∂disorderLaw ≤
        Mprof / R + Real.exp R *
          (Real.exp ‖h₀‖ * η) + Tglobal := by
    have hxS := hS x hφ
    have hsample (ω : Disorder) :
        H (x, ω) = Fpoly (latticePoint m x) ω := by
      dsimp [H]
      change (∑ z : S.attach,
        if latticePoint m x = z.1 then Fpoly z.1 ω else 0) = _
      exact latticeSiteSum_eq_sample_of_mem m S Fpoly
        (x := x) ω hxS
    have hsampleEq (ω : Disorder) :
        Fpoly (latticePoint m x) ω =
          heatStartLogClamp R
            (∫ p, heatKernel δ (p.1 - cellSample m x) *
              Real.exp (h₀ p.2) ∂polymerMeasure ϑ N s T ω) := by
      have hrep : latticeRepresentative m (latticePoint m x) =
          cellSample m x := rfl
      dsimp only [Fpoly]
      rw [hrep]
    have herr := polymer_log_profile_cellSample_error ϑ hN
      s T δ ⟨hs, hsT⟩ hδ h₀
      R η (Mprof) Ckernel (by positivity)
      (Real.exp_pos _ ) hMprof hCkernel hKernel (hKernelN) (hSqN)
      m hm x
    have hrewrite : (fun ω => |F (x, ω) - H (x, ω)|) =
        fun ω => |heatStartLogProfile ϑ N s T δ x h₀ ω -
          heatStartLogClamp R
            (∫ p, heatKernel δ (p.1 - cellSample m x) *
              Real.exp (h₀ p.2) ∂polymerMeasure ϑ N s T ω)| := by
      funext ω
      dsimp only [F]
      rw [hsample ω, hsampleEq ω]
    rw [hrewrite]
    calc
      _ ≤ Mprof / R + Real.exp R *
            (Real.exp ‖h₀‖ * η) +
            Real.exp R * (‖heatStartExpTerminal h₀‖ *
              (Ckernel / Real.sqrt δ *
                (Real.sqrt ((m : ℝ) / 2))⁻¹)) := herr.2
      _ = Mprof / R + Real.exp R *
            (Real.exp ‖h₀‖ * η) + Tglobal := by
        dsimp [Tglobal, g]
        ring
  have hEtaj : 0 ≤ η := (Real.exp_pos (-2 * R)).le
  have hExpErr : 0 ≤ Real.exp R * (Real.exp ‖h₀‖ * η) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) hEtaj)
  have hTglobal : 0 ≤ Tglobal := by
    dsimp [Tglobal]
    exact mul_nonneg (Real.exp_nonneg _) <| mul_nonneg
      (mul_nonneg (norm_nonneg _)
        (div_nonneg hCkernel (Real.sqrt_nonneg _)))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hBpoint : 0 ≤ Mprof / R + Real.exp R *
      (Real.exp ‖h₀‖ * η) + Tglobal :=
    add_nonneg (add_nonneg (div_nonneg hMprof hR.le) hExpErr) hTglobal
  have hdiff := integral_abs_sub_tested_fields_le disorderLaw φ
    hFprod hHprod hsec hBpoint (hpoint)
  have hIntY (ω : Disorder) :
      (∫ x, φ x * H (x, ω)) = Y ω := by
    simpa only [Y, H] using
      integral_test_latticeSiteSum_eq (φ := φ) m S
        (fun z => Fpoly z ω) (fun x hx => hS x hx)
  have hBcomp : (Mprof / R + Real.exp R *
      (Real.exp ‖h₀‖ * η) + Tglobal) * (∫ x, |φ x|) ≤
      (Mprof / R + Real.exp ‖h₀‖ * Real.exp (-R)) *
      (∫ x, |φ x|) + R⁻¹ := by
    have hEta : Real.exp R * (Real.exp ‖h₀‖ * η) =
      Real.exp ‖h₀‖ * Real.exp (-R) := by
      dsimp [η]
      calc
        _ = Real.exp ‖h₀‖ * (Real.exp R * Real.exp (-2 * R)) := by ring
        _ = Real.exp ‖h₀‖ * Real.exp (R + (-2 * R)) := by
          rw [← Real.exp_add]
        _ = _ := by congr 2; ring
    rw [hEta]
    calc
      _ = (Mprof / R + Real.exp ‖h₀‖ * Real.exp (-R)) *
          (∫ x, |φ x|) + Tglobal * (∫ x, |φ x|) := by ring
      _ ≤ (Mprof / R + Real.exp ‖h₀‖ * Real.exp (-R)) *
          (∫ x, |φ x|) + R⁻¹ := add_le_add le_rfl hshiftB
  have hreadout (ω : Disorder) :
      X ω - Y ω = (∫ x, φ x * F (x, ω)) - (∫ x, φ x * H (x, ω)) := by
    rw [hIntY]
  simpa only [← hreadout] using And.intro hdiff.1 (hdiff.2.trans hBcomp)

private theorem lintegral_norm_sub_le_of_component_errors
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    {F G : Ω → Fin k → ℝ} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    {B : Fin k → ℝ}
    (hB : ∀ i, Integrable (fun ω => |F ω i - G ω i|) P ∧
      ∫ ω, |F ω i - G ω i| ∂P ≤ B i) :
    ∫⁻ ω, ENNReal.ofReal ‖F ω - G ω‖ ∂P ≤ ENNReal.ofReal (∑ i, B i) :=
  lintegral_norm_pi_le_of_component_bounds P (fun ω => F ω - G ω) (hF.sub hG)
    (fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hB i).1)
    B (fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hB i).2)

private theorem tendsto_sum_heat_start_errors {k : ℕ}
    (M E L : Fin k → ℝ) :
    Tendsto (fun j : ℕ => ∑ i : Fin k,
      ((M i / ((j : ℝ) + 1) + E i * Real.exp (-((j : ℝ) + 1))) *
        L i + ((j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
  have hterm (i : Fin k) : Tendsto (fun j : ℕ =>
      (M i / ((j : ℝ) + 1) + E i * Real.exp (-((j : ℝ) + 1))) *
        L i + ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hRat := tendsto_const_div_nat_add_one (M i)
    have hExp := (tendsto_exp_neg_nat_add_one.const_mul (E i))
    have hInv := tendsto_const_div_nat_add_one 1
    simpa only [zero_add, add_zero, mul_zero, zero_mul, one_div] using
      (((hRat.add hExp).mul_const (L i)).add hInv)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (s := Finset.univ) (fun i _ => hterm i)

/-- Joint convergence of the spatially tested heat-start logarithm fields. -/
theorem heatStart_logField_tendsto_of (ϑ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → ℝ → Ω → Measure (Plane × Plane)) (hZ : IsCriticalSHF ϑ P Z)
    (hpair : ∀ {s t δ : ℝ}, 0 ≤ s → s < t → 0 < δ → ∀ (x : Plane) (g : Plane →ᵇ ℝ),
      (∀ᵐ ω ∂P, Integrable (fun p : Plane × Plane =>
        heatKernel δ (p.1 - x) * g p.2) (Z s t ω)) ∧
      Integrable (shfPairing Z s t (fun y => heatKernel δ (y - x)) g) P ∧
      (∫ ω, |shfPairing Z s t (fun y => heatKernel δ (y - x)) g ω| ∂P ≤ ‖g‖) ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : Disorder) =>
          ∫ p, heatKernel δ (p.1 - x) * g p.2
            ∂(polymerMeasure ϑ N s t ω))
        atTop (shfPairing Z s t (fun y => heatKernel δ (y - x)) g)
        (fun _ => disorderLaw) P)
    (hjoint : ∀ (k : ℕ) (s t δ : Fin k → ℝ) (x : Fin k → Plane)
      (g : Fin k → (Plane →ᵇ ℝ)),
      (∀ i, 0 ≤ s i ∧ s i < t i ∧ 0 < δ i) →
      TendstoInDistribution
        (fun (N : ℕ) (ω : Disorder) (i : Fin k) =>
          ∫ p, heatKernel (δ i) (p.1 - x i) * g i p.2
            ∂(polymerMeasure ϑ N (s i) (t i) ω))
        atTop (fun ω i => shfPairing Z (s i) (t i)
          (fun y => heatKernel (δ i) (y - x i)) (g i) ω)
        (fun _ => disorderLaw) P)
    (hpos : ∀ (s t δ : ℝ) (x : Plane) (h₀ : Plane →ᵇ ℝ),
      0 ≤ s → s < t → 0 < δ →
      (∀ᵐ ω ∂P, 0 < shfPairing Z s t (fun y => heatKernel δ (y - x))
        (fun y => Real.exp (h₀ y)) ω) ∧
      AEMeasurable (fun ω => Real.log (shfPairing Z s t
        (fun y => heatKernel δ (y - x)) (fun y => Real.exp (h₀ y)) ω)) P)
    (T : ℝ) (k : ℕ) (h₀ : Fin k → (Plane →ᵇ ℝ))
    (s δ : Fin k → ℝ) (φ : Fin k → TestFn)
    (hs : ∀ i, 0 ≤ s i ∧ s i < T ∧ 0 < δ i) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Disorder) (i : Fin k) =>
        ∫ x, φ i x * Real.log (profileP2Fun (criticalBeta ϑ N)
          (evenCeil (N * s i)) (evenCeil (N * T))
          (fun w => srwKernel (evenCeil (N * δ i)) (w - latticePoint N x))
          (cellAverage N fun y => Real.exp (h₀ i y)) ω))
      atTop
      (fun ω i => ∫ x, φ i x * Real.log (shfPairing Z (s i) T
        (fun y => heatKernel (δ i) (y - x))
        (fun y => Real.exp (h₀ i y)) ω))
      (fun _ => disorderLaw) P := by
  classical
  let X : ℕ → Disorder → Fin k → ℝ := fun N ω i =>
    ∫ x, φ i x * heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω
  let L : Ω → Fin k → ℝ := fun ω i =>
    ∫ x, φ i x * Real.log (shfPairing Z (s i) T
      (fun y => heatKernel (δ i) (y - x)) (fun y => Real.exp (h₀ i y)) ω)
  let g : Fin k → (Plane →ᵇ ℝ) := fun i => heatStartExpTerminal (h₀ i)
  let R : ℕ → ℝ := fun j => (j : ℝ) + 1
  let η : ℕ → ℝ := fun j => Real.exp (-2 * R j)
  obtain ⟨Craw, hKernelRaw⟩ := integral_abs_heatKernel_sub_le
  let Ckernel : ℝ := |Craw|
  have hKernel : ∀ u : ℝ, 0 < u → ∀ a b : Plane,
      ∫ y, |heatKernel u (y - a) - heatKernel u (y - b)| ≤
        Ckernel * ‖a - b‖ / Real.sqrt u := by
    intro u hu a b
    have h := hKernelRaw u hu a b
    dsimp [Ckernel]
    calc
      _ ≤ Craw * ‖a - b‖ / Real.sqrt u := h
      _ ≤ |Craw| * ‖a - b‖ / Real.sqrt u := by
        gcongr
        exact le_abs_self Craw
  have hCkernel : 0 ≤ Ckernel := abs_nonneg _
  let Cprof : Fin k → ℝ := fun i => Classical.choose
    (heatStartLogProfile_square_bound ϑ (hs i).1 (hs i).2.1 (hs i).2.2 (h₀ i))
  have hCprof (i : Fin k) : 0 ≤ Cprof i ∧ ∀ᶠ N : ℕ in atTop, ∀ x : Plane,
      Integrable (fun ω => |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2)
        disorderLaw ∧
      ∫ ω, |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2 ∂disorderLaw ≤
        Cprof i * 2 * Real.Gamma 2 := by
    exact Classical.choose_spec
      (heatStartLogProfile_square_bound ϑ (hs i).1 (hs i).2.1 (hs i).2.2 (h₀ i))
  let Mprof : Fin k → ℝ := fun i => Cprof i * 2 * Real.Gamma 2
  have hMprof (i : Fin k) : 0 ≤ Mprof i := by
    dsimp [Mprof]
    exact mul_nonneg (mul_nonneg (hCprof i).1 (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num)).le
  let Mlim : Fin k → ℝ := fun i => Classical.choose
    (shf_heatStartLogField_square_bound ϑ P Z hZ hpair hjoint hpos T (h₀ i)
      (hs i).1 (hs i).2.1 (hs i).2.2)
  have hMlim (i : Fin k) : 0 ≤ Mlim i ∧ ∀ x : Plane,
      Integrable (fun ω => |Real.log (shfPairing Z (s i) T
        (fun y => heatKernel (δ i) (y - x))
        (fun y => Real.exp (h₀ i y)) ω)| ^ 2) P ∧
      ∫ ω, |Real.log (shfPairing Z (s i) T
        (fun y => heatKernel (δ i) (y - x))
        (fun y => Real.exp (h₀ i y)) ω)| ^ 2 ∂P ≤ Mlim i := by
    exact Classical.choose_spec
      (shf_heatStartLogField_square_bound ϑ P Z hZ hpair hjoint hpos T (h₀ i)
        (hs i).1 (hs i).2.1 (hs i).2.2)
  let meshCoeff : ℕ → Fin k → ℝ := fun j i =>
    Real.exp (R j) * (‖g i‖ * (Ckernel / Real.sqrt (δ i))) *
      ∫ x, |φ i x|
  let m : ℕ → ℕ := fun j => Classical.choose
    (exists_lattice_mesh_for_finite_coefficients (meshCoeff j)
      (by positivity : 0 < (R j)⁻¹))
  have hm (j : ℕ) : 0 < m j ∧ ∀ i,
      meshCoeff j i * (Real.sqrt ((m j : ℝ) / 2))⁻¹ ≤ (R j)⁻¹ := by
    exact Classical.choose_spec
      (exists_lattice_mesh_for_finite_coefficients (meshCoeff j)
        (by positivity : 0 < (R j)⁻¹))
  let S : ℕ → Finset Site := fun j => Classical.choose (exists_finite_heatStartCells φ (m j))
  have hS (j : ℕ) : ∀ i x, φ i x ≠ 0 → latticePoint (m j) x ∈ S j :=
    Classical.choose_spec (exists_finite_heatStartCells φ (m j))
  let Fpoly : ℕ → ℕ → Fin k → Site → Disorder → ℝ := fun j N i z ω =>
    heatStartLogClamp (R j)
      (∫ p, heatKernel (δ i) (p.1 - latticeRepresentative (m j) z) *
        Real.exp (h₀ i p.2) ∂polymerMeasure ϑ N (s i) T ω)
  let Fshf : ℕ → Fin k → Site → Ω → ℝ := fun j i z ω =>
    heatStartLogClamp (R j)
      (shfPairing Z (s i) T
        (fun y => heatKernel (δ i) (y - latticeRepresentative (m j) z))
        (fun y => Real.exp (h₀ i y)) ω)
  let Y : ℕ → ℕ → Disorder → Fin k → ℝ := fun j N ω i =>
    ∑ z : (S j).attach,
      (∫ x in cell (m j) z.1, φ i x) * Fpoly j N i z.1 ω
  let Yl : ℕ → Ω → Fin k → ℝ := fun j ω i =>
    ∑ z : (S j).attach,
      (∫ x in cell (m j) z.1, φ i x) * Fshf j i z.1 ω
  have hXmeas : ∀ N, AEMeasurable (X N) disorderLaw := by
    intro N
    apply aemeasurable_pi_iff.mpr
    intro i
    simpa [X] using aemeasurable_integral_heatStartLogProfile ϑ N
      (s i) T (δ i) (h₀ i) (φ i)
  have hLmeas : AEMeasurable L P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    simpa [L] using aemeasurable_integral_shfLogField ϑ P Z hZ
      (s i) T (δ i) (hs i).1 (hs i).2.1 (hs i).2.2 (h₀ i) (φ i)
  have hY : ∀ j, TendstoInDistribution (fun N => Y j N) atTop (Yl j)
      (fun _ => disorderLaw) P := by
    intro j
    exact finiteMesh_clamped_pairing_tendsto ϑ P k Z hjoint T h₀ s δ φ
      (fun i => hs i) (m j) (R j) (S j)
  have hYlmeas : ∀ j, AEMeasurable (Yl j) P := by
    intro j
    apply aemeasurable_pi_iff.mpr
    intro i
    apply aemeasurable_sum_of_finite_index
    intro z
    have hz := aemeasurable_shf_heatPairing_clamp_at P Z hZ hpair
      (s i) T (δ i) (hs i).1 (hs i).2.1 (hs i).2.2
      (latticeRepresentative (m j) z.1) (h₀ i) (R j)
    have hz' : AEMeasurable (fun ω => Fshf j i z.1 ω *
        (∫ x in cell (m j) z.1, φ i x)) P := hz.mul_const _
    apply hz'.congr
    filter_upwards [] with ω
    ring
  let Bpoly : ℕ → ℝ := fun j => ∑ i : Fin k,
    (((Mprof i / R j + Real.exp ‖h₀ i‖ * Real.exp (-R j)) *
      (∫ x, |φ i x|)) + (R j)⁻¹)
  let Blim : ℕ → ℝ := fun j => ∑ i : Fin k,
    (Mlim i / R j * (∫ x, |φ i x|) + (R j)⁻¹)
  have hBpoly : Tendsto Bpoly atTop (𝓝 0) :=
    tendsto_sum_heat_start_errors Mprof (fun i => Real.exp ‖h₀ i‖) (fun i => ∫ x, |φ i x|)
  have hBlim : Tendsto Blim atTop (𝓝 0) := by
    simpa only [Blim, R, zero_mul, add_zero] using
      tendsto_sum_heat_start_errors Mlim (fun _ => 0) (fun i => ∫ x, |φ i x|)
  have hlimComp (j : ℕ) (i : Fin k) :
      Integrable (fun ω => |Yl j ω i - L ω i|) P ∧
      ∫ ω, |Yl j ω i - L ω i| ∂P ≤
        Mlim i / R j * (∫ x, |φ i x|) + (R j)⁻¹ :=
    integral_shf_log_cell_approximation ϑ P Z hZ hpair hjoint hpos
      (hs i).1 (hs i).2.1 (hs i).2.2 (h₀ i) (φ i) (by positivity) hCkernel hKernel
      (hm j).1 (S j) (hS j i) ((hm j).2 i) (hMlim i)
  have hpolyComp (j N : ℕ) (i : Fin k) :
      1 ≤ N →
      (∀ x : Plane, ∑' w : Site,
        |srwKernel (evenCeil ((N : ℝ) * δ i)) (w - latticePoint N x) -
          ∫ y in cell N w, heatKernel (δ i) (y - x)| ≤ η j) →
      (∀ x : Plane,
        Integrable (fun ω => |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2)
          disorderLaw ∧
        ∫ ω, |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2 ∂disorderLaw ≤
          Mprof i) →
      Integrable (fun ω => |X N ω i - Y j N ω i|) disorderLaw ∧
      ∫ ω, |X N ω i - Y j N ω i| ∂disorderLaw ≤
        (Mprof i / R j + Real.exp ‖h₀ i‖ * Real.exp (-R j)) *
          (∫ x, |φ i x|) + (R j)⁻¹ :=
    fun hN hKernelN hSqN =>
      integral_polymer_log_cell_approximation ϑ hN (hs i).1 (hs i).2.1 (hs i).2.2
        (h₀ i) (φ i) (by positivity) hCkernel (hMprof i) hKernel
        (hm j).1 (S j) (hS j i) ((hm j).2 i) hKernelN hSqN
  have hYlApprox : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∫⁻ ω, ENNReal.ofReal ‖Yl j ω - L ω‖ ∂P ≤ ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hBlim.eventually (Iio_mem_nhds hε)] with j hj
    exact (lintegral_norm_sub_le_of_component_errors P (hYlmeas j) hLmeas
      (hlimComp j)).trans (ENNReal.ofReal_le_ofReal hj.le)
  have hKernelEventual (j : ℕ) : ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin k, ∀ x : Plane,
        ∑' w : Site,
          |srwKernel (evenCeil ((N : ℝ) * δ i)) (w - latticePoint N x) -
            ∫ y in cell N w, heatKernel (δ i) (y - x)| ≤ η j := by
    apply Filter.eventually_all.mpr
    intro i
    have hη : 0 < η j := by dsimp [η]; positivity
    exact (srwKernel_sub_cellHeat_l1_le (δ i) (hs i).2.2 (η j) hη).mono
      fun N hN x => hN x
  have hMomentEventual : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k, ∀ x : Plane,
      Integrable (fun ω => |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2)
        disorderLaw ∧
      ∫ ω, |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2 ∂disorderLaw ≤
        Mprof i := by
    apply Filter.eventually_all.mpr
    intro i
    simpa only [Mprof] using (hCprof i).2
  have hGood (j : ℕ) : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ (∀ i x, ∑' w : Site,
        |srwKernel (evenCeil ((N : ℝ) * δ i)) (w - latticePoint N x) -
          ∫ y in cell N w, heatKernel (δ i) (y - x)| ≤ η j) ∧
      (∀ i x, Integrable (fun ω =>
        |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2) disorderLaw ∧
        ∫ ω, |heatStartLogProfile ϑ N (s i) T (δ i) x (h₀ i) ω| ^ 2 ∂disorderLaw ≤
          Mprof i) := by
    filter_upwards [eventually_ge_atTop 1, hKernelEventual j, hMomentEventual]
      with N hN hK hM
    exact ⟨hN, hK, hM⟩
  have hYmeas : ∀ j N, AEMeasurable (Y j N) disorderLaw := by
    intro j N
    exact (hY j).forall_aemeasurable N
  have hXY : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ∫⁻ ω, ENNReal.ofReal ‖X N ω - Y j N ω‖ ∂disorderLaw ≤ ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hBpoly.eventually (Iio_mem_nhds hε)] with j hj
    filter_upwards [hGood j] with N hN
    rcases hN with ⟨hN, hK, hM⟩
    exact (lintegral_norm_sub_le_of_component_errors disorderLaw (hXmeas N) (hYmeas j N)
      (fun i => hpolyComp j N i hN (hK i) (hM i))).trans (ENNReal.ofReal_le_ofReal hj.le)
  exact tendstoInDistribution_of_approx X Y Yl L hY hYlApprox hXY hXmeas hLmeas

end Critical2DKPZ.JointConvergence

end
