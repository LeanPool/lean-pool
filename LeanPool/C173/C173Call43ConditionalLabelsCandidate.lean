/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call43RealSeatCandidate
public import LeanPool.C173.C173NativeConditionalWick
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Literal finite conditional labels on the Rook–Shrikhande path kernel -/

@[expose] public section
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace C173.Call43
open C173.Call38 C173.Pathwise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Physical transformed row: no second spatial index is exposed as a Wick center. -/
def pairLegRow (G : PairGraph) (α κ : ℝ) (a : Fin 2) (i : Site) : Site → ℝ :=
  ((pairStiffness G α κ)^a.val) i

/-- One chosen list label, with its original center/date/flag retained. -/
def pairLabels {H : ℝ} {L : Type} (G : PairGraph) (α κ : ℝ)
    (a : L → Fin 2) (i : L → Site) (t : L → Horizon H) :
    StatePath Site H → L → ℝ :=
  nativePathLegs (fun q ↦ pairLegRow G α κ (a q) (i q)) t

private theorem pairLabels_measurable {H : ℝ} {L : Type} (G : PairGraph) (α κ : ℝ)
    (a : L → Fin 2) (i : L → Site) (t : L → Horizon H) :
    Measurable (pairLabels G α κ a i t) := by
  apply Measurable.of_eval
  intro j
  have hf : Measurable (Call27.linearMode (pairLegRow G α κ (a j) (i j))) :=
    Finset.univ.measurable_fun_sum fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  exact hf.comp (ContinuousMap.measurable_eval (t j))

/-- The observed shift has the literal factor alpha^a for either flag. -/
theorem pair_constant_leg (G : PairGraph) (α κ z : ℝ) (a : Fin 2) (i : Site) :
    Call27.linearMode (pairLegRow G α κ a i) (fun _ ↦ z) = α^a.val * z := by
  fin_cases a
  · change ((1 : Matrix Site Site ℝ) *ᵥ (fun _ ↦ z)) i = α^0 * z
    simp
  · simp [pairLegRow, Call27.linearMode, ← Finset.sum_mul, real_stiffness_rows]

private theorem native_column_centered (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (b : Bool) (i : Site) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (∫ w, Call27.linearMode (darkColumn G b i) (path.state t w) ∂P) = 0 := by
  have hr : 0 < darkRate α κ b := by
    cases b
    · change 0 < α + 8 * κ
      positivity
    · change 0 < α + 4 * κ
      positivity
  let hs := native_harmonic_mode_law _ hK hT path hind hH
    (fun _ : Bool ↦ darkColumn G b i) (fun _ ↦ darkRate α κ b) (fun _ ↦ t)
    (fun _ ↦ real_column_eigen G α κ b i) (fun _ ↦ hr) (fun _ ↦ ht)
  let f := EuclideanSpace.proj (𝕜 := ℝ) true
  have he := hs.integral_comp f.continuous.aestronglyMeasurable
  rw [f.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
    map_zero] at he
  exact he

private theorem native_dark_moments (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : Fin 2) (i : Site) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    MemLp (fun w ↦ literalDarkLeg G α κ a (path.state t w) i) 2 P ∧
    (∫ w, literalDarkLeg G α κ a (path.state t w) i ∂P) = 0 := by
  have hP := (native_column_memLp G hK hT path hind hH true i t ht).const_mul
    (darkRate α κ true ^ a.val)
  have hM := (native_column_memLp G hK hT path hind hH false i t ht).const_mul
    (darkRate α κ false ^ a.val)
  simp_rw [real_transformed_bind G α κ a i]
  refine ⟨hP.add hM, ?_⟩
  rw [integral_add (hP.integrable (by norm_num)) (hM.integrable (by norm_num))]
  simp only [integral_const_mul, native_column_centered G hK hα hκ hT path hind hH _ i t ht,
    mul_zero, add_zero]

private theorem covariance_congr_ae' {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f f' g g' : A → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    cov[f,g; μ] = cov[f',g'; μ] := by
  unfold ProbabilityTheory.covariance
  rw [integral_congr_ae hf, integral_congr_ae hg]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hfx hgx
  rw [hfx,hgx]

/-- Mean and covariance for any finite collection of actual conditional
path labels, including coincident dates, coincident sites and repeated flags. -/
theorem native_pair_label_moments {L : Type} [Finite L]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (a : L → Fin 2) (i : L → Site) (t : L → Horizon (H : ℝ)) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let V := pairLabels G α κ a i t
    (∀ p, (∫ x, V x p ∂μ) = α^(a p).val * (y (t p)/16)) ∧
    (∀ p q, cov[fun x ↦ V x p, fun x ↦ V x q; μ] =
      darkCovEntry G α κ T (t p).val (t q).val (a p) (a q) (i p) (i q)) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  dsimp only
  let X := path.stateSegment H
  let D := Call34.darkProject (ι := Site) (H := (H : ℝ)) ∘ X
  let V := pairLabels G α κ a i t
  let LIFT := Call34.brightLift (ι := Site) y
  let W (w : Ω) := D w + LIFT
  let z (p : L) (w : Ω) := literalDarkLeg G α κ (a p) (path.state (t p).val w) (i p)
  let m (p : L) := α^(a p).val * (y (t p)/16)
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hProj : Continuous (Call34.darkProject (ι := Site) (H := (H : ℝ))) := by
    have hlift : Continuous (Call34.brightLift (ι := Site) (H := (H : ℝ))) :=
      ContinuousMap.continuous_postcomp _
    have hobs : Continuous (Call34.observe (ι := Site) (H := (H : ℝ))) :=
      ContinuousMap.continuous_postcomp _
    exact continuous_id.sub (hlift.comp hobs)
  have hD : AEMeasurable D P := hProj.measurable.comp_aemeasurable
    (path.stateSegment_aemeasurable hHp)
  have hAdd : Measurable (fun v : StatePath Site H ↦ v + LIFT) := measurable_id.add_const _
  have hW : AEMeasurable W P := hAdd.comp_aemeasurable hD
  let : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hD).2 inferInstance
  have hμ : Call34.shiftedDarkKernel (P.map D) y = P.map W := by
    rw [Call34.shiftedDarkKernel_apply, AEMeasurable.map_map_of_aemeasurable hAdd.aemeasurable hD]
    rfl
  have hV (p : L) : Measurable (fun x ↦ V x p) :=
    (measurable_pi_apply p).comp (pairLabels_measurable G α κ a i t)
  have hRep (p : L) : (fun w ↦ V (W w) p) =ᵐ[P] fun w ↦ z p w + m p := by
    filter_upwards [path.stateSegment_ae_extend hHp] with w hw
    have he := hw (t p).val (t p).property
    simp only [extendPath, projIcc_of_mem hHp.le (t p).property] at he
    have hd : (D w) (t p) = darkState (path.state (t p).val w) := by
      funext j
      change X w (t p) j - (∑ k, X w (t p) k) / (Fintype.card Site : ℝ) = _
      rw [show X w (t p) = path.state (t p).val w from he]
      norm_num [darkState, Site]
    have hb : LIFT (t p) = fun _ ↦ y (t p)/16 := by
      funext j
      change y (t p) / (Fintype.card Site : ℝ) = y (t p) / 16
      norm_num [Site]
    change Call27.linearMode (pairLegRow G α κ (a p) (i p)) ((D w) (t p) + LIFT (t p)) = _
    rw [hd,hb]
    have hlin (r x u : Site → ℝ) : Call27.linearMode r (x+u) =
        Call27.linearMode r x + Call27.linearMode r u := by
      simp only [Call27.linearMode, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hlin, pair_constant_leg]
    rfl
  have hz (p : L) :=
    native_dark_moments G hK hα hκ hT path hind hH (a p) (i p)
      (t p).val (t p).property
  change (∀ p, (∫ x, V x p ∂Call34.shiftedDarkKernel (P.map D) y) = m p) ∧
    (∀ p q, cov[fun x ↦ V x p, fun x ↦ V x q; Call34.shiftedDarkKernel (P.map D) y] = _)
  rw [hμ]
  constructor
  · intro p
    rw [integral_map hW (hV p).aestronglyMeasurable, integral_congr_ae (hRep p),
      integral_add ((hz p).1.integrable (by norm_num)) (integrable_const _), (hz p).2]
    simp
  · intro p q
    rw [covariance_map_fun (hV p).aestronglyMeasurable (hV q).aestronglyMeasurable hW,
      covariance_congr_ae' (hRep p) (hRep q),
      covariance_add_const_left ((hz p).1.integrable (by norm_num)),
      covariance_add_const_right ((hz q).1.integrable (by norm_num))]
    exact native_pair_dark_covariance G hK hα hκ hT path hind hH
      (a p) (a q) (i p) (i q) (t p).property (t q).property

/-- Wick readback with the original label list, the explicit optical mean,
and the literal Rook or Shrikhande time covariance at every pair of labels. -/
theorem native_pair_conditional_occurrence {L : Type} [Finite L]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) (a : L → Fin 2) (i : L → Site) (t : L → Horizon (H : ℝ))
    (labels : List L) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    (∫ x, Call29.occurrenceProduct (pairLabels G α κ a i t x) labels ∂μ) =
      Call17.wickFuel (fun p ↦ α^(a p).val * (y (t p)/16))
        (fun p q ↦ darkCovEntry G α κ T (t p).val (t q).val (a p) (a q) (i p) (i q))
        labels.length labels := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have h := native_harmonic_conditional_occurrence _ hK hT path hind hH y
    (fun p ↦ pairLegRow G α κ (a p) (i p)) t labels
  have hm := native_pair_label_moments G hK hα hκ hT path hind hH y a i t
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let V := pairLabels G α κ a i t
  change (∫ x, Call29.occurrenceProduct (V x) labels ∂μ) =
    Call17.wickFuel (fun p ↦ ∫ x, V x p ∂μ) (fun p q ↦ cov[fun x ↦ V x p, fun x ↦ V x q; μ])
      labels.length labels at h
  rw [funext hm.1, funext (fun p ↦ funext (hm.2 p))] at h
  exact h

end C173.Call43
