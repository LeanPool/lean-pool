/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeGraphDecoding
public import LeanPool.C173.C173Call46NoExitPatching
public import LeanPool.C173.C173Call16GraphPushforward
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Remove the native stop and push the mixed B5 likelihood to the original observation -/
@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal BigOperators

namespace C173.Call46
open Pathwise
open RootDensity (harmonicGraphMatrix)

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- Integrate a scalar continuous path over its actual fixed horizon. -/
private def horizonIntegral {H : ℝ} (hH : 0 ≤ H) : C(Horizon H, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ s in 0..H, f (projIcc 0 H hH s)
      map_add' := by
        intro f g
        change (∫ s in 0..H, f (projIcc 0 H hH s) + g (projIcc 0 H hH s)) = _
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        change (∫ s in 0..H, r • f (projIcc 0 H hH s)) =
          r • ∫ s in 0..H, f (projIcc 0 H hH s)
        exact intervalIntegral.integral_smul _ _ }
    |H - 0|
    (fun f ↦ by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ ↦ f.norm_coe_le_norm (projIcc 0 H hH s)))

omit [Fintype ι] in
private theorem continuous_horizon_path_integral {H : ℝ} (hH : 0 ≤ H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun p : StatePath ι H ↦ ∫ s in 0..H, f (extendPath hH p s)) :=
  (horizonIntegral hH).continuous.comp
    (ContinuousMap.continuous_postcomp (⟨f,hf⟩ : C(ι → ℝ, ℝ)))

/-- The printed full action is continuous on the canonical physical state path. -/
theorem continuous_mixedFullAction {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) :
    Continuous (fun p : StatePath ι H ↦ mixedFullAction K₀ K T u H (extendPath hH p)) := by
  let W (v : ι → ℝ) := quarticPotential (fun _ ↦ u) 0 K v - quarticPotential 0 0 K₀ v
  have hW : Continuous W := by
    unfold W quarticPotential
    fun_prop
  have he (t : ℝ) : Continuous (fun p : StatePath ι H ↦ extendPath hH p t) :=
    continuous_eval_const (projIcc 0 H hH t)
  have hF (i : ι) : Continuous (fun v : ι → ℝ ↦ quarticForce K₀ 0 0 v i) :=
    (continuous_apply i).comp (continuous_quarticForce K₀ 0 0)
  have hD (i : ι) : Continuous (fun v : ι → ℝ ↦ extraForce K₀ K u v i) := by
    unfold extraForce Call33.deltaForce
    fun_prop
  have h2 : Continuous (fun v : ι → ℝ ↦ ∑ i, (v i)^2) := by fun_prop
  have hDF : Continuous (fun v : ι → ℝ ↦ ∑ i,
      extraForce K₀ K u v i * quarticForce K₀ 0 0 v i) :=
    continuous_finsetSum _ (fun i _ ↦ (hD i).mul (hF i))
  have hDD : Continuous (fun v : ι → ℝ ↦ ∑ i, (extraForce K₀ K u v i)^2) :=
    continuous_finsetSum _ (fun i _ ↦ (hD i).pow 2)
  exact (((((hW.comp (he 0)).add (hW.comp (he H))).neg.div_const (2*T)).add
    continuous_const).add ((continuous_horizon_path_integral hH h2).const_mul (3*u/2))).sub
      ((continuous_horizon_path_integral hH hDF).div_const (2*T)) |>.sub
        ((continuous_horizon_path_integral hH hDD).div_const (4*T))

/-- Borel measurability of the actual unrestricted ENNReal likelihood. -/
theorem measurable_mixedFullStatePathDensity {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) : Measurable (mixedFullStatePathDensity hH K₀ K T u) :=
  ENNReal.measurable_ofReal.comp
    (((Real.continuous_exp.comp (continuous_mixedFullAction hH K₀ K T u)).const_mul
      (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T)).measurable)

private theorem restrict_map_density_of_ae_seating {A : Type*} [MeasurableSpace A]
    {X : Ω → A} (hX : AEMeasurable X P) {E : Set A} (hE : MeasurableSet E)
    {q : Ω → ℝ≥0∞} {r : A → ℝ≥0∞} (hr : Measurable r)
    (hSeat : ∀ᵐ w ∂P, X w ∈ E → q w = r (X w)) :
    ((P.withDensity q).map X).restrict E = ((P.map X).withDensity r).restrict E := by
  rw [← Call16.map_density_of_state hX hr]
  ext s hs
  have ht : MeasurableSet (s ∩ E) := hs.inter hE
  have hpre := hX.nullMeasurableSet_preimage ht
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply_of_aemeasurable (hX.mono_ac (withDensity_absolutelyContinuous P q)) ht,
    Measure.map_apply_of_aemeasurable (hX.mono_ac (withDensity_absolutelyContinuous P (r ∘ X))) ht,
    withDensity_apply₀ _ hpre, withDensity_apply₀ _ hpre]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem₀ hpre, ae_restrict_of_ae hSeat] with w hw hSeatw
  exact hSeatw hw.2

/-- The full, unrestricted B5 change of measure on the actual physical graph
path. The signed stiffness neighborhood is exactly the stopped-grid one;
no uniform-in-radius estimate or solvability witness is an input. -/
theorem native_mixed_graph_full_likelihood [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ a k u : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G a k) (fun _ ↦ u) 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hnear : Call45.stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G a k) < α / 4) {H : ℝ≥0} (hH : 0 < H) :
    P'.map (target.stateSegment H) =
      (P.map (path.stateSegment H)).withDensity
        (mixedFullStatePathDensity H.coe_nonneg (harmonicGraphMatrix G α κ)
          (harmonicGraphMatrix G a k) T u) := by
  let K₀ := harmonicGraphMatrix G α κ
  let K := harmonicGraphMatrix G a k
  let μ := P.map (path.stateSegment H)
  let ν := P'.map (target.stateSegment H)
  let r := mixedFullStatePathDensity H.coe_nonneg K₀ K T u
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  let E (n : ℕ) := noExitStateSet (ι := ι) (R n) H
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_noExitStateSet (R n) H
  have hMono : Monotone E := by
    intro n m hnm p hp
    have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    change ‖p‖ < (n : ℝ) + 1 at hp
    change ‖p‖ < (m : ℝ) + 1
    exact hp.trans_le (add_le_add hcast (le_refl (1 : ℝ)))
  have hCover : ⋃ n, E n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p‖
    exact Set.mem_iUnion.mpr ⟨n, hn.trans (lt_add_one (n : ℝ))⟩
  apply withDensity_eq_of_no_exit_cover μ ν E r (fun _ ↦ r) hE hMono hCover (fun _ _ _ ↦ rfl)
  intro n
  have hR : 0 < R n := by dsimp [R]; positivity
  have hLaw := native_mixed_noExit_restricted_law G path target hα hκ hu hR hT hnear hH
  exact hLaw.symm.trans (restrict_map_density_of_ae_seating (path.stateSegment_aemeasurable hHp)
    (hE n) (measurable_mixedFullStatePathDensity H.coe_nonneg K₀ K T u)
    (native_mixed_weight_eq_full_ae_on_noExit path K hT u hR hHp))

/-- The unrestricted B5 likelihood descends to the original unweighted
observation, using the conditional kernel of the same harmonic law. -/
theorem native_mixed_graph_observed_likelihood [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ a k u : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G a k) (fun _ ↦ u) 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hnear : Call45.stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G a k) < α / 4) {H : ℝ≥0} (hH : 0 < H) :
    let μ := P.map (path.stateSegment H)
    let r := mixedFullStatePathDensity H.coe_nonneg (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G a k) T u
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    (P'.map (target.stateSegment H)).map obs =
      (μ.map obs).withDensity (fun v ↦ ∫⁻ x, r x ∂condDistrib id obs μ v) := by
  dsimp only
  let : IsFiniteMeasure (P.map (path.stateSegment H)) := Measure.isFiniteMeasure_map P _
  exact Call16.observed_of_full_likelihood (measurable_mixedFullStatePathDensity _ _ _ _ _)
    (native_mixed_graph_full_likelihood G path target hα hκ hu hT hnear hH)

end C173.Call46
