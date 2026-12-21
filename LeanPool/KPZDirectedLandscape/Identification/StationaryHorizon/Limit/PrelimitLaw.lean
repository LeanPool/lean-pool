/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.QueueLaw
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.Localize
public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.HorizonShift
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBackwardReadoutLimit
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux

/-! # Exact stationarity of the prelimit (memo SH8, SH9)

Let `s = N^{1/6}`, `N = n + 1`. Instead of rescaling DZ's tuple to unit diffusion coefficient we
rescale the rows: `hat(W)_j (u) = s W_j (2u/s²) - 2 s² u` is a Brownian motion with diffusion
coefficient `2` and drift `-2s²`, and for `x ≤ y + s²/2`

`S_N (x, y) = hat(W)[(x, 0) → (y + s²/2, n)] - s⁴`.

Hence the recentered prelimit composition of `R_i` is the increment process at `s²/2` of the
output of `N` queues with input `R_i`, whose law is that of `R` by SH5 and shift-stationarity. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL
open KPZDirectedLandscape.Brownian (reanchor measurable_reanchor)

/-- The rescaled row `u ↦ s f (2u/s²) - 2 s² u`. -/
@[expose] noncomputable def scaledRow (s : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  rescaleBrownianPath (2 / s ^ 2) s f + linearDriftPath (-2 * s ^ 2)

theorem scaledRow_apply (s : ℝ) (f : C(ℝ, ℝ)) (u : ℝ) :
    scaledRow s f u = s * f (2 / s ^ 2 * u) + -2 * s ^ 2 * u := rfl

theorem measurable_scaledRow (s : ℝ) : Measurable (scaledRow s) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ((ContinuousMap.measurable_eval (2 / s ^ 2 * t)).const_mul s).add measurable_const

theorem scaledRow_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → C(ℝ, ℝ)} (hX : IsTwoSidedBrownianReal X μ) {s : ℝ} (hs : 0 < s) :
    AEMeasurable (fun ω => scaledRow s (X ω)) μ ∧
      μ.map (fun ω => scaledRow s (X ω)) = bmLaw 2 (-2 * s ^ 2) := by
  have h0 : linearDriftPath 0 = 0 := by ext t; exact zero_mul t
  have h1 : is_two_sided_brownian_with_drift X μ 1 0 := by
    refine ⟨one_pos, ?_⟩
    simpa only [Real.sqrt_one, inv_one, one_smul, h0, sub_zero] using hX
  have h2 := (is_two_sided_brownian_with_drift_rescale_provider μ X 1 0 h1 (2 / s ^ 2) s
    (by positivity) hs.ne').2
  have he : s ^ 2 * |2 / s ^ 2| * 1 = 2 := by
    rw [abs_of_pos (by positivity)]; field_simp
  rw [he, mul_zero, h0] at h2
  refine (isBM_iff_map_eq (v := 2) two_pos).1 ⟨by norm_num, ?_⟩
  simpa only [scaledRow, add_sub_cancel_right, sub_zero, NNReal.coe_ofNat] using h2

/-- The preliminary Airy sheet as last passage in the rescaled rows. -/
theorem preliminaryAirySheet_eq_scaledRow {n : ℕ} (W : RowProfiles n) (x y : ℝ)
    (h : x ≤ y + rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 / 2)
    (hx : x ∈ sheetDomain n y) :
    preliminaryAirySheet W (x, y) =
      lastPassage (fun j => scaledRow (rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩) (W j))
        ⟨(x, y + rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 / 2), h⟩ -
      rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 4 := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hs, _, _, _, h5⟩ := rpow_sixth_facts hN
  have hp := preliminaryAirySheet_apply W x y hx
  simp only [PNat.mk_coe] at hp
  rw [h5, ← rescaledMelonScale_succ] at hp
  rw [← rescaledMelonScale_succ] at hs
  set s := rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ with hs_def
  have hL := brownian_fixed_slab_lastPassage_affine W
    (fun j => rescaleBrownianPath (2 / s ^ 2) s (W j)) 0 (2 / s ^ 2) x (y + s ^ 2 / 2) s⁻¹
    (by positivity) (by positivity) h (fun _ => 0) (fun i u => by
      change s * W i (2 / s ^ 2 * u) = _
      rw [zero_add, sub_zero, div_inv_eq_mul, mul_comm])
  have hA := lastPassage_common_affine (fun j => rescaleBrownianPath (2 / s ^ 2) s (W j))
    (fun j => scaledRow s (W j)) (-2 * s ^ 2) 0 ⟨(x, y + s ^ 2 / 2), h⟩
    (fun i u => by rw [add_zero]; rfl)
  have hI : (⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x,
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y), hx⟩ : TimeInterval) =
      ⟨(0 + 2 / s ^ 2 * x, 0 + 2 / s ^ 2 * (y + s ^ 2 / 2)), by
        have : (0 : ℝ) < 2 / s ^ 2 := by positivity
        nlinarith⟩ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change airySheetPhysicalStart _ x = _
      rw [airySheetPhysicalStart_eq_scale]; ring
    · have e := rescaledMelonTime_eq_scale n y
      change _ = 1 + 2 * y / s ^ 2 at e
      refine e.trans ?_
      change 1 + 2 * y / s ^ 2 = 0 + 2 / s ^ 2 * (y + s ^ 2 / 2)
      field_simp
      ring
  rw [hp, hI, hL, hA]
  simp only
  field_simp
  ring

theorem mem_sheetDomain_iff (n : ℕ) (x y : ℝ) :
    x ∈ sheetDomain n y ↔ x ≤ y + rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 / 2 := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs := (rpow_sixth_facts hN).1
  rw [← rescaledMelonScale_succ] at hs
  change _ ≤ _ ↔ _
  rw [airySheetPhysicalStart_eq_scale, rescaledMelonTime_eq_scale]
  set s := rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩
  have h2 : 0 < s ^ 2 := by positivity
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  constructor <;> intro h <;> linarith

/-- The recentered prelimit composition is an increment process of the iterated queue. -/
theorem prelimHorizon_sub_eq {n : ℕ} (W : RowProfiles n) (f : C(ℝ, ℝ))
    (hW : QueueOK (n + 1)
      (fun j => scaledRow (rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩) (W j)) f) (y : ℝ) :
    prelimHorizon n f W y - prelimHorizon n f W 0 =
      reanchor (rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 / 2)
        (queueIter (n + 1)
          (fun j => scaledRow (rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩) (W j)) f) y := by
  set s := rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ with hs
  obtain ⟨c, hc⟩ := isLUB_queueIter n (fun j => scaledRow s (W j)) f hW
  set g := queueIter (n + 1) (fun j => scaledRow s (W j)) f
  have key (z : ℝ) : prelimHorizon n f W z = g (z + s ^ 2 / 2) + c - s ^ 4 := by
    have hL := hc (z + s ^ 2 / 2)
    refine IsLUB.csSup_eq ?_ ⟨_, z, (mem_sheetDomain_iff n z z).2 (by
      have := sq_nonneg s; linarith), rfl⟩
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      have hx' := (mem_sheetDomain_iff n x z).1 hx
      have := hL.1 ⟨x, hx', rfl⟩
      simp only [convIntegrand, preliminaryAirySheet_eq_scaledRow W x z hx' hx]
      linarith
    · intro b hb
      have : g (z + s ^ 2 / 2) + c ≤ b + s ^ 4 := by
        refine hL.2 ?_
        rintro _ ⟨x, hx', rfl⟩
        have hx := (mem_sheetDomain_iff n x z).2 hx'
        have := hb ⟨x, hx, rfl⟩
        simp only [convIntegrand, preliminaryAirySheet_eq_scaledRow W x z hx' hx] at this
        linarith
      linarith
  rw [key, key, reanchor_apply, zero_add, add_comm y]
  ring

private theorem exists_outputMap {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {d : ℝ}
    (hd : ∀ i, d < a i) (m : ℕ) (c : ℝ) :
    ∃ Φ : (Fin m → C(ℝ, ℝ)) × (Fin k → C(ℝ, ℝ)) → Fin k → C(ℝ, ℝ),
      MeasurePreserving Φ ((Measure.pi fun _ : Fin m => bmLaw 2 d).prod (horizonLaw 2 a))
        (horizonLaw 2 a) ∧ ∀ q i, Φ q i = reanchor c (queueIter m q.1 (q.2 i)) := by
  have hSh : MeasurePreserving (fun (R : Fin k → C(ℝ, ℝ)) i => reanchor c (R i))
      (horizonLaw 2 a) (horizonLaw 2 a) :=
    ⟨measurable_pi_iff.2 fun i => (measurable_reanchor _).comp (measurable_pi_apply i),
      horizonLaw_reanchor ha c⟩
  exact ⟨_, hSh.comp (queueIter_measurePreserving ha hd m), fun _ _ => rfl⟩

/-- **Nodes SH7–SH9**: for `N` so large that `-2s² < a_i`, the recentered prelimit compositions
are almost surely given by a random tuple with the law of DZ's tuple. -/
theorem prelimHorizon_law {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → Fin k → C(ℝ, ℝ)}
    {n : ℕ} {W : Fin (n + 1) → Ω → C(ℝ, ℝ)} (hR : AEMeasurable R μ)
    (hlaw : μ.map R = horizonLaw 2 a) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : iIndepFun W μ) (hRW : IndepFun (fun ω i => W i ω) R μ)
    (hs : ∀ i, -2 * rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩ ^ 2 < a i) :
    ∃ G : Ω → Fin k → C(ℝ, ℝ), AEMeasurable G μ ∧ μ.map G = horizonLaw 2 a ∧
      ∀ᵐ ω ∂μ, ∀ i y, prelimHorizon n (R ω i) (fun j => W j ω) y -
        prelimHorizon n (R ω i) (fun j => W j ω) 0 = G ω i y := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs0 := (rpow_sixth_facts hN).1
  rw [← rescaledMelonScale_succ] at hs0
  set s := rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩
  set V : Ω → Fin (n + 1) → C(ℝ, ℝ) := fun ω j => scaledRow s (W j ω) with hV
  have hVm (j : Fin (n + 1)) := (scaledRow_law (hW j) hs0).1
  have hVlaw : μ.map V = Measure.pi fun _ => bmLaw 2 (-2 * s ^ 2) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map hVm).1
      (hind.comp (fun _ => scaledRow s) fun _ => measurable_scaledRow s)
    rw [hV, h]
    congr 1
    funext j
    exact (scaledRow_law (hW j) hs0).2
  have hVR : IndepFun V R μ :=
    hRW.comp (φ := fun w j => scaledRow s (w j)) (ψ := id)
      (measurable_pi_iff.2 fun j => (measurable_scaledRow s).comp (measurable_pi_apply j))
      measurable_id
  have hVa : AEMeasurable V μ := aemeasurable_pi_iff.2 hVm
  have hpair : μ.map (fun ω => (V ω, R ω)) =
      (Measure.pi fun _ => bmLaw 2 (-2 * s ^ 2)).prod (horizonLaw 2 a) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVa hR).1 hVR, hVlaw, hlaw]
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_outputMap ha hs (n + 1) (s ^ 2 / 2)
  have hVRa : AEMeasurable (fun ω => (V ω, R ω)) μ := hVa.prodMk hR
  refine ⟨fun ω => Φ (V ω, R ω), hΦ.measurable.comp_aemeasurable hVRa, ?_, ?_⟩
  · have h1 := AEMeasurable.map_map_of_aemeasurable hΦ.measurable.aemeasurable hVRa
    rw [hpair, hΦ.map_eq] at h1
    exact h1.symm
  · have hok := ae_queueOK ha hs (n + 1)
    rw [← hpair] at hok
    filter_upwards [ae_of_ae_map hVRa hok] with ω hω i y
    rw [hΦe]
    exact prelimHorizon_sub_eq (fun j => W j ω) (R ω i) (hω i) y

end KPZIdentification.StationaryHorizon
