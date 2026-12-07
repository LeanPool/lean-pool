/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.BandPointEvaluation
public import LeanPool.C182DirectionalRank.U22P.PocketOrthogonality

/-! Physical single-pocket trace upper bound: every finite orthonormal
system of full closed Paley–Wiener fields in a measurable cyclic pocket Ω
has total aperture mass at most |Ω||aperture|. No equality of an abstract
trace, diagonalization of an aperture Gram, or identifying map supplied. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set C182Rank
open scoped FourierTransform
theorem sector_point_rep {d : ℕ} {Ω : Set (TensorSpace (d + 1) × ℝ)} (hΩ : MeasurableSet Ω)
    (fin : capMeasure d Ω < ⊤) (v : pocketSector d Ω) :
    let Q := (WithLp.ofLp : capChart d → _) ⁻¹' Ω
    let H := (WithLp.volume_preserving_ofLp (TensorSpace (d+1)) ℝ)
    let hQ := H.measurable hΩ
    let hfin : volume Q<⊤ := (H.measure_preimage hΩ.nullMeasurableSet).trans_lt fin
    ⇑(v.val) =ᵐ[capMeasure d] fun x => inner ℂ (evaluationVec Q hQ hfin (WithLp.toLp 2
        x)) (chartFourier d v.val) := by
  let e := MeasurableEquiv.toLp 2 (TensorSpace (d+1) × ℝ)
  have H : MeasurePreserving e (capMeasure d) volume := WithLp.volume_preserving_toLp _ _
  have eq := (in_sector_iff hΩ v.val).mp v.property
  let H' := WithLp.volume_preserving_ofLp (TensorSpace (d+1)) ℝ
  have hp := point_rep (H'.measurable hΩ) ((H'.measure_preimage hΩ.nullMeasurableSet).trans_lt
      fin) (chartPhysical d v.val) eq
  have rev := Lp.coeFn_compMeasurePreserving v.val H'
  filter_upwards [H.quasiMeasurePreserving.tendsto_ae (rev.symm.trans hp)] with x hx
  exact hx

theorem sector_finite_trace {d : ℕ} {Ω B : Set (TensorSpace (d + 1) × ℝ)} (hΩ : MeasurableSet Ω)
    (fin : capMeasure d Ω < ⊤) (cap : capMeasure d B < ⊤) {ι : Type*} [Fintype ι]
    (u : ι → pocketSector d Ω) (ho : Orthonormal ℂ u) :
    ∑ i, ‖restrictL2 (capMeasure d) B (u i).val‖^2 ≤ (capMeasure d).real Ω * (capMeasure
        d).real B := by
  let Q := (WithLp.ofLp : capChart d → _) ⁻¹' Ω
  let H := WithLp.volume_preserving_ofLp (TensorSpace (d+1)) ℝ
  have hQ := H.measurable hΩ
  have mQ : volume Q=capMeasure d Ω := H.measure_preimage hΩ.nullMeasurableSet
  let P (x : TensorSpace (d+1) × ℝ) := evaluationVec Q hQ (mQ.trans_lt fin) (WithLp.toLp 2 x)
  let U (i : ι) := chartFourier d (u i).val
  have o : Orthonormal ℂ U := (ho.comp_linearIsometry (pocketSector d
      Ω).subtypeₗᵢ).comp_linearIsometry (chartFourier d)
  have bound : ∀ᵐ x ∂capMeasure d, ∑ i, ‖(u i).val x‖^2 ≤ (capMeasure d).real Ω := by
    have rep (i) := sector_point_rep hΩ fin (u i)
    filter_upwards [ae_all_iff.mpr rep] with x hx
    have h := o.sum_inner_products_le (s:=Finset.univ) (P x)
    have hmass : ‖P x‖^2=(capMeasure d).real Ω := (evaluationVec_norm ..).trans (congrArg
        ENNReal.toReal mQ)
    rw [hmass] at h
    change ∑ i, ‖(u i).val x‖^2 ≤ _
    refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans h
    rw [hx i]; exact congrArg (fun v : ℝ => v^2) (norm_inner_symm (𝕜:=ℂ) _ _)
  let μ := (capMeasure d).restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr cap.ne
  have h1 (i) : Integrable (fun x => ‖(u i).val x‖^2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u i).val).aestronglyMeasurable).mp (Lp.memLp (u
        i).val)).integrableOn
  have law (i) := normSq_of_rep _ (restrictL2_rep (capMeasure d) B (u i).val)
  simp_rw [law]
  rw [←integral_finsetSum Finset.univ (fun i _ => h1 i)]
  calc _ ≤ ∫ _x, (capMeasure d).real Ω ∂μ := integral_mono_ae (integrable_finsetSum _ (fun i _ =>
      h1 i)) (integrable_const _) (ae_restrict_of_ae bound)
       _ = _ := by simp [μ,mul_comm]

end U22P
