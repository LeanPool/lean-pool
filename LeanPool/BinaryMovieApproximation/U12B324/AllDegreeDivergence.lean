/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B321.NativeWeak
public import LeanPool.BinaryMovieApproximation.U12B314.Physical

/-! The complete native S2 entropy obstruction at every original
order, and the actual finite positive-word family realizing the limit. -/

@[expose] public section
namespace U12B324
open Set Filter Function MeasureTheory A62U12.Path
  U12B145 U12B206 U12B216 U12B220 U12B226 U12B229 U12B232 U12B303 U12B314 U12B316 U12B321
open A62U12.Ideal (rivalSkeleton)
open A62U12.Family (hi)
open scoped Topology ENNReal NNReal
noncomputable section



/-- Use the native time-change topology on Boolean films in the final comparison. -/
local instance : TopologicalSpace Film := nativeTopology
/-- Use the weak topology for probability measures on native Borel films in the final
comparison. -/
local instance : TopologicalSpace NativeBorelProbability := borelWeakTopology
/-- Use the coordinate weak topology for probability laws on films in the final comparison. -/
local instance : TopologicalSpace (ProbabilityMeasure Film) := coordinateWeakTopology

private theorem positive_mixture_has_no_hole {F : Measure ℝ} {r k cost a b : ℝ}
    (a0 : 0 ≤ a) (ab : a < b) (mass : 0 < F univ) (gap : F (Ioc a b) = 0)
    (overlap : originalOverlapConclusion F r k cost) : False := by
  obtain ⟨μ,H,hμ,posrates,dom,_,_,positive,law⟩:=overlap
  have pH := positive mass
  let _ : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have nonzero : μ≠0 := by
    intro z
    have h := law univ MeasurableSet.univ
    rw [z] at h
    simp only [lintegral_zero_measure,lintegral_zero] at h
    exact pH.ne' h
  have μpos : 0<μ (Ioi (0:ℝ)) := by
    have h := measure_add_measure_compl (μ:=μ) (measurableSet_Ioi (a:=(0:ℝ)))
    rw [posrates,add_zero] at h
    rw [h]
    exact pos_iff_ne_zero.mpr (fun z=>nonzero (Measure.measure_univ_eq_zero.mp z))
  let K (t lam : ℝ) := ENNReal.ofReal (lam*Real.exp (-lam*t))
  have mK : Measurable (Function.uncurry K) :=
    ENNReal.measurable_ofReal.comp
      (measurable_snd.mul ((measurable_snd.neg.mul measurable_fst).exp))
  have mono (t : ℝ) : Ioi (0:ℝ)⊆Function.support (K t) := by
    intro lam m
    exact (ENNReal.ofReal_pos.mpr (mul_pos m (Real.exp_pos _))).ne'
  let d (t : ℝ) := ∫⁻ lam,K t lam ∂μ
  have md : Measurable d := mK.lintegral_prod_right
  have pd (t : ℝ) : 0<d t :=
    (lintegral_pos_iff_support ((mK.comp measurable_prodMk_left) : Measurable (K t))).mpr
      (μpos.trans_le (measure_mono (mono t)))
  have supp : Function.support d=univ := by
    ext t
    exact iff_true_intro (pd t).ne'
  have er : Ioc a b ∩ Ioi (0:ℝ)=Ioc a b :=
    inter_eq_left.mpr (fun _ h=>a0.trans_lt h.1)
  have zero : H (Ioc a b)=0 := le_antisymm ((Measure.le_iff'.mp dom _).trans_eq gap) bot_le
  rw [law _ measurableSet_Ioc,er] at zero
  change (∫⁻ t in Ioc a b,d t)=0 at zero
  have vb : 0<volume (Ioc a b) := by
    rw [Real.volume_Ioc,ENNReal.ofReal_pos]
    exact sub_pos.mpr ab
  have strictly : 0<∫⁻ t in Ioc a b,d t :=
    (setLIntegral_pos_iff md).mpr (by rw [supp,univ_inter];exact vb)
  exact strictly.ne' zero

/-- Original S2, every physical outward order: any raw finite
stationary approximating family with canonical local-J1 convergence
to this exact target has extended entropy tending to infinity. No
irreducibility, reciprocal support or activity cap is imposed on it. -/
theorem native_all_degree_raw_J1_divergence {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, StationaryRates (S n)) (b : ∀ n, S n → Bool)
    (P : ∀ n, Measure (RegularPath (S n))) [∀ n, IsProbabilityMeasure (P n)]
    (pl : ∀ n, rawHiddenLaw (C n) ((P n).map Subtype.val))
    (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (weak : Tendsto (fun n => liftCanonical (rawObservedProbability (P n) (b n))) atTop
      (𝓝 (liftCanonical (⟨idealPath k c hc, inferInstance⟩ : ProbabilityMeasure Film)))) :
    liminf (fun n=>extendedEntropy (C n)) atTop=⊤ ∧
      Tendsto (fun n=>extendedEntropy (C n)) atTop (𝓝 ⊤) := by
  let V : ProbabilityMeasure Film := ⟨idealPath k c hc,inferInstance⟩
  let r := ∫ f,trueCount f ∂(V:Measure Film)
  let F := actualSelectedReal (V:Measure Film) (show 0<k+1 by omega) (evenOutward k) r
  let L := liminf (fun n=>extendedEntropy (C n)) atTop
  have p : L=⊤ := by
    by_contra bad
    have vfin : (⨅ _ : Unit,L)<∞ := by simpa using (lt_of_le_of_ne le_top bad)
    have w := (liftCanonical_weak (fun n=>rawObservedProbability (P n) (b n)) V).mp weak
    have rf := ideal_oriented_rate k c hc
    have fin : Integrable trueCount (V:Measure Film) := rf.1
    have rp : 0<r := by
      change 0<∫ f,trueCount f ∂idealPath k c hc
      rw [rf.2]
      norm_num
    have cc : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
    have wid : 0<Real.log 2 := Real.log_pos (by norm_num)
    have lo : c<hi c := lt_add_of_pos_right _ wid
    obtain ⟨left,right,_,_⟩ := native_cp54_all_degree_boundaries k c hc lo
    have h := original_coordinate_J1_overlap
      (S:=fun _ : Unit=>S) (fun _=>C) (fun _=>b) (fun _=>P) (fun _=>pl) V (fun _=>w)
      (ideal_native_stationary k c hc) fin rp (show 0<k+1 by omega)
      (ideal_proper_packets k c hc (flankDim k) (forwardDim k))
      (even_outward_meas k) left right vfin
    have ov : originalOverlapConclusion F r (k+1:ℕ) L.toReal := by simpa using h
    obtain ⟨fz,fp⟩ := native_cp54_all_degree_signal k c hc
    change observedBin (V:Measure Film) (show
      0<k+1 by omega) (evenOutward k) (Ioc c (hi c)) r=0 at fz
    change observedBin (V:Measure Film) (show 0<k+1 by omega) (evenOutward k)
      (Ioc (hi c) (hi c+Real.log 2)) r=Real.exp (-c)/16 at fp
    have zero : F (Ioc c (hi c))=0 := by
      rw [actualSelectedReal_apply _ _
        (even_outward_meas k) fin rp measurableSet_Ioc,fz,ENNReal.ofReal_zero]
    have pos : 0<F (Ioc (hi c) (hi c+Real.log 2)) := by
      rw [actualSelectedReal_apply _ _
        (even_outward_meas k) fin rp measurableSet_Ioc,fp,ENNReal.ofReal_pos]
      positivity
    exact positive_mixture_has_no_hole cc lo (pos.trans_le (measure_mono (subset_univ _))) zero ov
  exact ⟨p,tendsto_of_le_liminf_of_limsup_le p.ge le_top⟩

/-- The actual original all-degree approximants in CP65 are
nonvacuous even with the entropy diagnosis: their exact physical
finite tiers are all finite-cost while the sequence diverges. -/
theorem actual_dyadic_all_degree_entropy (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    let C (j : ℕ) := nativeRates (approximatingRival k c hc j)
    (∀ j,extendedEntropy (C j)<⊤) ∧
      Tendsto (fun j=>extendedEntropy (C j)) atTop (𝓝 ⊤) := by
  dsimp only
  obtain ⟨Q,prob,law,_,weak⟩ := native_dyadic_J1_example k c hc
  let _ (j : ℕ) : IsProbabilityMeasure (Q j) := prob j
  let R := approximatingRival k c hc
  let C (j : ℕ) := nativeRates (R j)
  have reciprocal (j : ℕ) : supportedReciprocal (C j) :=
    fun i z=>(R j).reciprocal i z
  have raw (j : ℕ) : rawHiddenLaw (C j) ((Q j).map Subtype.val) := by
    intro l ordered G
    rw [nativeRates_frames]
    exact law j l ordered G
  refine ⟨fun j=>?_,(native_all_degree_raw_J1_divergence C
    (approxLabel k c hc) Q raw k c hc weak).2⟩
  change extendedEntropy (C j)<⊤
  rw [extendedEntropy,ite_eq_left (reciprocal j)]
  exact ENNReal.ofReal_lt_top

end
end U12B324
