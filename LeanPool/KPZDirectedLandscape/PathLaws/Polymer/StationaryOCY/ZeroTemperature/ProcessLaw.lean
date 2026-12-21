/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.FiniteMeshLaw
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Process law -/

@[expose] public section

/-!
# Passing finite mesh laws to processes

The finite-cylinder step and the common continuity event in Z,
`cor:BLPP-Burke`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BLPP

/-- Independent finite restrictions give independence of the processes;
Z, `cor:BLPP-Burke`, passage from finite meshes to processes. -/
theorem independent_processes_of_finite {Ω ι : Type*} [MeasurableSpace Ω]
    {T : ι → Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (g : (i : ι) → Ω → T i → ℝ) (hg : ∀ i, Measurable (g i))
    (hfinite : ∀ (S : Finset ι) (t : (i : S) → Finset (T i)),
      iIndepFun (fun (i : S) ω => (t i).restrict (g i ω)) P) :
    iIndepFun g P := by
  classical
  let π (i : ι) : Set (Set Ω) :=
    {A | ∃ B ∈ measurableCylinders (fun _ : T i => ℝ), A = g i ⁻¹' B}
  have hpi (i : ι) : IsPiSystem (π i) := by
    rintro A ⟨B, hB, rfl⟩ C ⟨D, hD, rfl⟩ _
    exact ⟨B ∩ D, inter_mem_measurableCylinders hB hD, rfl⟩
  have hgen (i : ι) :
      MeasurableSpace.comap (g i) MeasurableSpace.pi = MeasurableSpace.generateFrom (π i) := by
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    congr 1
    ext A
    simp only [mem_image, π, mem_ofPred_eq, eq_comm]
  have hi : iIndepSets π P := by
    rw [iIndepSets_iff]
    intro S A hA
    choose B hB hAB using fun i : S => hA i i.property
    choose t C hC hBC using fun i : S => (mem_measurableCylinders _).mp (hB i)
    have h := (hfinite S t).measure_inter_preimage_eq_mul Finset.univ
      (sets := C) (fun i _ => hC i)
    have hpre (i : S) : A i = (fun ω => (t i).restrict (g i ω)) ⁻¹' C i := by
      rw [hAB i, hBC i]
      rfl
    calc
      _ = ∏ i : S, P (A i) := by
        simpa only [← hpre, Finset.mem_univ, iInter_true, iInter_subtype] using h
      _ = _ := Finset.prod_coe_sort S (fun i => P (A i))
  rw [iIndepFun_iff_iIndep]
  exact Kernel.iIndepSets.iIndep _ (fun i => (hg i).comap_le) π hpi hgen hi

/-- Pointwise probability limits of mutually independent processes remain
independent, by the finite-dimensional characteristic-function argument;
Z, `eq:BLPP-product-transform` and `cor:BLPP-Burke`. -/
theorem independent_process_limit {Ω ι : Type*} [MeasurableSpace Ω]
    {T : ι → Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → (i : ι) → Ω → T i → ℝ) (g : (i : ι) → Ω → T i → ℝ)
    (hf : ∀ a i, Measurable (f a i)) (hg : ∀ i, Measurable (g i))
    (hconv : ∀ i t, TendstoInMeasure P (fun a ω => f a i ω t) atTop
      (fun ω => g i ω t)) (hind : ∀ a, iIndepFun (f a) P) :
    iIndepFun g P := by
  apply independent_processes_of_finite P g hg
  intro S t
  -- Restrict every process to the finitely many selected times.
  have hm (a : ℕ) (i : S) : Measurable (fun ω => (t i).restrict (f a i ω)) :=
    Measurable.of_eval (fun s => (measurable_pi_apply s.val).comp (hf a i.val))
  have hm' (i : S) : Measurable (fun ω => (t i).restrict (g i ω)) :=
    Measurable.of_eval (fun s => (measurable_pi_apply s.val).comp (hg i.val))
  apply independent_limit P (fun a i => (hm a i).aemeasurable)
    (fun i => (hm' i).aemeasurable)
  · intro i
    exact pi_tendstoInMeasure P (fun s => hconv i s)
  · intro a
    exact ((hind a).precomp Subtype.val_injective).comp
      (fun i => (t i).restrict) (fun _ => by fun_prop)

/-- Compact-uniform errors with vanishing expectations have an almost-sure
subsequence tending to zero; Z, `cor:BLPP-Burke`, continuity step. -/
theorem exists_seq_error_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (e : ℕ → Ω → ℝ≥0∞) (he : ∀ a, AEMeasurable (e a) P)
    (hfinite : ∀ a, (∫⁻ ω, e a ω ∂P) < ∞)
    (hlim : Tendsto (fun a => ∫⁻ ω, e a ω ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun a => e (ns a) ω) atTop (𝓝 0) := by
  have hm (a : ℕ) : AEStronglyMeasurable (fun ω => (e a ω).toReal) P :=
    (he a).ennreal_toReal.aestronglyMeasurable
  have ht : TendstoInMeasure P (fun a ω => (e a ω).toReal) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simp only [Pi.sub_def, sub_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le)
    intro a
    change eLpNorm (fun ω => (e a ω).toReal) 1 P ≤ _
    rw [eLpNorm_one_eq_lintegral_eNorm (hm a)]
    apply lintegral_mono
    intro ω
    change ‖(e a ω).toReal‖ₑ ≤ _
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨ns, hns, hconv⟩ := ht.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  have hfin : ∀ᵐ ω ∂P, ∀ a, e a ω < ∞ :=
    ae_all_iff.mpr (fun a => ae_lt_top' (he a) (hfinite a).ne)
  filter_upwards [hfin, hconv] with ω hω hconvω
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconvω
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (hω _).ne,
    ENNReal.ofReal_zero] using h

/-- Uniform limits on a compact window give continuity of the actual
limiting profiles on one event; Z, `cor:BLPP-Burke`. -/
theorem ae_continuousOn_of_integral_error {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] (P : Measure Ω) [IsFiniteMeasure P]
    (K : Set T) (f : ℕ → Ω → T → ℝ) (g : Ω → T → ℝ)
    (e : ℕ → Ω → ℝ≥0∞) (he : ∀ a, AEMeasurable (e a) P)
    (hfinite : ∀ a, (∫⁻ ω, e a ω ∂P) < ∞)
    (hlim : Tendsto (fun a => ∫⁻ ω, e a ω ∂P) atTop (𝓝 0))
    (hcont : ∀ a, ∀ᵐ ω ∂P, ContinuousOn (f a ω) K)
    (hbound : ∀ a ω t, t ∈ K → edist (f a ω t) (g ω t) ≤ e a ω) :
    ∀ᵐ ω ∂P, ContinuousOn (g ω) K := by
  obtain ⟨ns, _, hconv⟩ := exists_seq_error_tendsto P e he hfinite hlim
  filter_upwards [hconv, ae_all_iff.mpr hcont] with ω hω hc
  have hu : TendstoUniformlyOn (fun a => f (ns a) ω) (g ω) atTop K := by
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp hω).2 ε hε] with a ha
    intro t ht
    rw [edist_comm]
    exact (hbound (ns a) ω t ht).trans_lt ha
  exact hu.continuousOn (Filter.Eventually.of_forall (fun a => hc (ns a))).frequently

/-- Brownian marginal and increment laws pass through the finite mesh
limit once continuity is known on one event; Z, `cor:BLPP-Burke`. -/
theorem standard_brownian_on_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (I : Set ℝ≥0)
    (f : ℕ → I → Ω → ℝ) (g : I → Ω → ℝ)
    (hf : ∀ a t, Measurable (f a t)) (hg : ∀ t, Measurable (g t))
    (hconv : ∀ t, TendstoInMeasure P (fun a => f a t) atTop (g t))
    (hb : ∀ a, is_standard_brownian_on I (f a) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω)) :
    is_standard_brownian_on I g P := by
  refine ⟨(hb 0).1, fun t => ?_, ?_, hc⟩
  · exact hasLaw_limit P (hg t).aemeasurable (hconv t) (fun a => (hb a).2.1 t)
  · intro m t ht
    have hm (a : ℕ) (j : Fin m) :
        Measurable (fun ω => f a (t j.succ) ω - f a (t j.castSucc) ω) :=
      (hf a _).sub (hf a _)
    have hm' (j : Fin m) :
        Measurable (fun ω => g (t j.succ) ω - g (t j.castSucc) ω) :=
      (hg _).sub (hg _)
    have hdiff (j : Fin m) := sub_tendstoInMeasure P
      (fun a => hf a (t j.succ)) (fun a => hf a (t j.castSucc))
      (hconv (t j.succ)) (hconv (t j.castSucc))
    exact ⟨independent_limit P (fun a j => (hm a j).aemeasurable)
      (fun j => (hm' j).aemeasurable) hdiff (fun a => ((hb a).2.2.1 m t ht).1),
      fun j => hasLaw_limit P (hm' j).aemeasurable (hdiff j)
        (fun a => ((hb a).2.2.1 m t ht).2 j)⟩

/-- The mixed horizontal-process and vertical-variable family is handled
by finite restrictions, viewing a scalar as a process on a singleton;
Z, `eq:BLPP-product-transform`. -/
theorem mixed_output_limit {Ω : Type*} [MeasurableSpace Ω] {n : ℕ+}
    (P : Measure Ω) [IsProbabilityMeasure P] (x : DownRightPath n)
    (f : ℕ → (j : Fin (n.val + 1) ⊕ Fin n.val) → Ω → OutputSpace x j)
    (g : (j : Fin (n.val + 1) ⊕ Fin n.val) → Ω → OutputSpace x j)
    (hf : ∀ a j, Measurable (f a j)) (hg : ∀ j, Measurable (g j))
    (hhor : ∀ k s, TendstoInMeasure P (fun a ω => f a (Sum.inl k) ω s)
      atTop (fun ω => g (Sum.inl k) ω s))
    (hver : ∀ i, @TendstoInMeasure Ω ℕ ℝ inferInstance inferInstance P
      (fun a ω => f a (Sum.inr i) ω)
      atTop (fun ω => (g (Sum.inr i) ω : ℝ))) (hi : ∀ a, iIndepFun (f a) P) :
    iIndepFun g P := by
  let T : Fin (n.val + 1) ⊕ Fin n.val → Type
    | Sum.inl k => horizontalInterval x k
    | Sum.inr _ => Unit
  let encode (j : Fin (n.val + 1) ⊕ Fin n.val) : OutputSpace x j → T j → ℝ :=
    match j with
    | Sum.inl _ => id
    | Sum.inr _ => fun r _ => r
  let decode (j : Fin (n.val + 1) ⊕ Fin n.val) : (T j → ℝ) → OutputSpace x j :=
    match j with
    | Sum.inl _ => id
    | Sum.inr _ => fun v => v ()
  have henc (j) : Measurable (encode j) := by cases j <;> fun_prop
  have hdec (j) : Measurable (decode j) := by cases j <;> fun_prop
  have hc (j) (s : T j) : TendstoInMeasure P
      (fun a ω => encode j (f a j ω) s) atTop (fun ω => encode j (g j ω) s) := by
    cases j with
    | inl k => exact hhor k s
    | inr i => exact hver i
  have h := independent_process_limit P
    (fun a j ω => encode j (f a j ω)) (fun j ω => encode j (g j ω))
    (fun a j => (henc j).comp (hf a j)) (fun j => (henc j).comp (hg j)) hc
    (fun a => (hi a).comp encode henc)
  have hout := h.comp decode hdec
  convert hout using 1
  funext j ω
  cases j <;> rfl

/-- Horizontal errors are bounded by twice the compact free-energy error;
Z, `eq:finite-mesh-zero-temperature` and its continuity argument. -/
theorem horizontal_error_le {n : ℕ+} (x : DownRightPath n)
    (k : Fin (n.val + 1)) (f g : Fin (n.val + 1) → ℝ → ℝ)
    (A N : ℝ) (hA : ∀ i, |x.val i| ≤ A) (hN : 0 ≤ N) (e : ℝ≥0∞)
    (herror : ∀ u ∈ Icc (-(A + N)) (A + N), edist (f k u) (g k u) ≤ e)
    (s : horizontalInterval x k) (hs : s.val.val ≤ N) :
    edist (horizontalAlong f x k s) (horizontalAlong g x k s) ≤ e + e := by
  have hpoint (i : Fin n.val) : -A ≤ x.val i ∧ x.val i ≤ A := abs_le.mp (hA i)
  have hs0 := s.val.property
  have hsub (a b c d : ℝ) : edist (a - b) (c - d) ≤ edist a c + edist b d := by
    simp only [eDist_eq_eNorm_sub]
    rw [show a - b - (c - d) = (a - c) - (b - d) by ring]
    exact enorm_sub_le
  unfold horizontalAlong
  split_ifs with hk htop
  · subst k
    exact (hsub _ _ _ _).trans (add_le_add
      (herror _ (by constructor <;> linarith only [(hpoint ⟨0, n.pos⟩).1,
        (hpoint ⟨0, n.pos⟩).2, hs0, hs, hN]))
      (herror _ (by constructor <;> linarith only [(hpoint ⟨0, n.pos⟩).1,
        (hpoint ⟨0, n.pos⟩).2, hN])))
  · exact (hsub _ _ _ _).trans (add_le_add
      (herror _ (by constructor <;> linarith only [(hpoint ⟨n.val - 1, by omega⟩).1,
        (hpoint ⟨n.val - 1, by omega⟩).2, hN]))
      (herror _ (by constructor <;> linarith only [(hpoint ⟨n.val - 1, by omega⟩).1,
        (hpoint ⟨n.val - 1, by omega⟩).2, hs0, hs, hN])))
  · exact (hsub _ _ _ _).trans (add_le_add
      (herror _ (by constructor <;> linarith only [(hpoint ⟨k.val, by omega⟩).1,
        (hpoint ⟨k.val, by omega⟩).2, hs0, hs, hN]))
      (herror _ (by constructor <;> linarith only [(hpoint ⟨k.val, by omega⟩).1,
        (hpoint ⟨k.val, by omega⟩).2, hN])))

/-- Equal subtype realizations transfer even events that are stated with
all spatial times at once; Z, `cor:BLPP-Burke`, final realization step. -/
theorem ae_transfer_subtype {E : Type*} [MeasurableSpace E] (s t : Set E)
    (P : Measure t) (ν : Measure s)
    (hs : ∀ᵐ z ∂P.map Subtype.val, z ∈ s)
    (hν : ν.map Subtype.val = P.map Subtype.val)
    (T : s → t) (hT : ∀ z, (T z).val = z.val) (q : t → Prop)
    (hq : ∀ᵐ z ∂ν, q (T z)) : ∀ᵐ z ∂P, q z := by
  let μ := P.map (Subtype.val : t → E)
  have hsn : NullMeasurableSet s μ := nullMeasurableSet_univ.congr
    (by filter_upwards [hs] with z hz; exact propext (iff_of_true trivial hz))
  have hc : ν = μ.comap (Subtype.val : s → E) := by
    ext A hA
    obtain ⟨B, hB, rfl⟩ := hA
    rw [← Measure.map_apply measurable_subtype_coe hB, hν,
      Measure.comap_preimage _ _ Subtype.val_injective measurable_subtype_coe
        (fun _ => Measure.MeasurableSet.nullMeasurableSet_subtype_coe hsn) hB,
      Subtype.range_coe]
    apply measure_congr
    filter_upwards [hs] with z hz
    simp only [mem_inter_iff, hz, and_true]
  have hg : {z : s | q (T z)} =ᵐ[μ.comap (Subtype.val : s → E)] univ := by
    rw [← hc]
    filter_upwards [hq] with z hz
    exact propext (iff_of_true hz trivial)
  have himg := Measure.ae_eq_image_of_ae_eq_comap (Subtype.val : s → E) μ
    Subtype.val_injective
    (fun _ => Measure.MeasurableSet.nullMeasurableSet_subtype_coe hsn) hg
  have hraw : ∀ᵐ z ∂μ, z ∈ (Subtype.val : s → E) '' {z : s | q (T z)} := by
    filter_upwards [himg, hs] with z hz hzs
    exact (Iff.of_eq hz).mpr ⟨⟨z, hzs⟩, mem_univ _, rfl⟩
  filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable hraw] with z hz
  obtain ⟨w, hw, heq⟩ := hz
  have hval : T w = z := Subtype.ext ((hT w).trans heq)
  exact hval ▸ hw

end PathLaws.StationaryOCY.BLPP

end
