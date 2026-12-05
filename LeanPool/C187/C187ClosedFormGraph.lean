/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalForm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Closed graph of the physical oscillator on the real antisymmetric sector. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace C187

variable {ι : Type*} [Fintype ι]

/-- Real square-integrable functions on the indexed Euclidean space. -/
noncomputable abbrev CoordinateL2 (ι : Type*) [Fintype ι] :=
  Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι))

private theorem integral_mul_eq_inner_toLp {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 volume) (u : CoordinateL2 ι) :
    (∫ x, u x * f x) = ⟪hf.toLp f, u⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx]

/-- The distributional testing identity persists under strong L² limits of the
state and each coordinate derivative. -/
theorem hasWeakPartials_of_tendsto_L2
    {u : ℕ → CoordinateL2 ι} {U : CoordinateL2 ι}
    {d : ℕ → ι → CoordinateL2 ι} {D : ι → CoordinateL2 ι}
    (hu : Tendsto u atTop (𝓝 U)) (hd : ∀ i, Tendsto (fun n ↦ d n i) atTop (𝓝 (D i)))
    (hw : ∀ n, HasWeakPartials (u n) (fun i ↦ d n i)) :
    HasWeakPartials U (fun i ↦ D i) := by
  intro i φ hφ hc
  let testDerivative : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hDLp : MemLp testDerivative 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  change (∫ x, U x * testDerivative x) = -(∫ x, D i x * φ x)
  rw [integral_mul_eq_inner_toLp hDLp, integral_mul_eq_inner_toLp hφLp]
  have hleft : Tendsto (fun n ↦ ⟪hDLp.toLp testDerivative, u n⟫_ℝ) atTop
      (𝓝 ⟪hDLp.toLp testDerivative, U⟫_ℝ) :=
    tendsto_const_nhds.inner hu
  have hright : Tendsto (fun n ↦ -⟪hφLp.toLp φ, d n i⟫_ℝ) atTop
      (𝓝 (-⟪hφLp.toLp φ, D i⟫_ℝ)) :=
    (tendsto_const_nhds.inner (hd i)).neg
  have heq (n : ℕ) : ⟪hDLp.toLp testDerivative, u n⟫_ℝ = -⟪hφLp.toLp φ, d n i⟫_ℝ := by
    rw [← integral_mul_eq_inner_toLp hDLp, ← integral_mul_eq_inner_toLp hφLp]
    exact hw n i φ hφ hc
  exact tendsto_nhds_unique hleft (hright.congr fun n ↦ (heq n).symm)

/-- The maximal multiplication graph of a finite real function is closed in L².
It is enough that the graph members have the displayed almost-everywhere representatives. -/
theorem ae_mul_of_tendsto_L2
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → ℝ}
    {u p : ℕ → Lp ℝ 2 μ} {U P : Lp ℝ 2 μ}
    (hu : Tendsto u atTop (𝓝 U)) (hp : Tendsto p atTop (𝓝 P))
    (hm : ∀ n, (p n : α → ℝ) =ᵐ[μ] fun x ↦ a x * u n x) :
    (P : α → ℝ) =ᵐ[μ] fun x ↦ a x * U x := by
  obtain ⟨s, hs, hsu⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨t, ht, htp⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hp.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have hmall : ∀ᵐ x ∂μ, ∀ n, p n x = a x * u n x := ae_all_iff.2 hm
  filter_upwards [hsu, htp, hmall] with x hx hy hm'
  have hux := (hx.comp ht.tendsto_atTop).const_mul (a x)
  exact tendsto_nhds_unique hy (hux.congr fun n ↦ (hm' (s (t n))).symm)

/-- Weighted quadratic integrability is exactly the domain of multiplication by
the square root of the absolute weight. -/
theorem weightFinite_iff_memLp_sqrt_mul {W f : EuclideanSpace ℝ ι → ℝ}
    (hW : AEMeasurable W volume) (hf : AEStronglyMeasurable f volume) :
    WeightFinite W f ↔ MemLp (fun x ↦ Real.sqrt |W x| * f x) 2 volume := by
  have hmul : AEStronglyMeasurable (fun x ↦ Real.sqrt |W x| * f x) volume :=
    ((Real.continuous_sqrt.comp continuous_abs).aestronglyMeasurable.comp_aemeasurable hW).mul hf
  rw [memLp_two_iff_integrable_sq hmul, WeightFinite]
  simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)]

end C187

namespace C187.PassB

variable {N M : ℕ}

/-- Separate antisymmetry is a closed constraint in the physical L² space. -/
theorem isClosed_antisymmetricSector :
    IsClosed {u : ConfigurationL2 N M | ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x} := by
  have heq (u : ConfigurationL2 N M) (p : SpeciesPermutations N M) :
      ((fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x) ↔
        Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u =
          permutationSign p • u := by
    have hs : ((permutationSign p • u : ConfigurationL2 N M) : Configuration N M → ℝ)
        =ᵐ[volume] (fun x ↦ permutationSign p * u x) := by
      filter_upwards [Lp.coeFn_smul (permutationSign p) u] with x hx
      exact hx
    rw [Lp.ext_iff]
    exact ⟨fun h ↦ (Lp.coeFn_compMeasurePreserving u (relabel p).measurePreserving).trans
        (h.trans hs.symm),
      fun h ↦ (Lp.coeFn_compMeasurePreserving u (relabel p).measurePreserving).symm.trans
        (h.trans hs)⟩
  simp_rw [heq]
  have hclosed (p : SpeciesPermutations N M) :
      IsClosed {u : ConfigurationL2 N M |
        Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u =
          permutationSign p • u} := by
    have hsm : Continuous (fun u : ConfigurationL2 N M ↦ permutationSign p • u) := by fun_prop
    exact isClosed_eq (Lp.isometry_compMeasurePreserving (relabel
        p).measurePreserving).continuous hsm
  convert isClosed_iInter hclosed using 1
  ext u
  simp

/-- The ambient space for the state, coordinate derivatives, and trap component. -/
noncomputable abbrev OscillatorGraphSpace (N M : ℕ) :=
  ConfigurationL2 N M × ((Fin (N + M) × Fin 2 → ConfigurationL2 N M) × ConfigurationL2 N M)

/-- Graph of the real antisymmetric physical oscillator, containing the actual
weak derivatives and the actual square-root trap potential. -/
def oscillatorGraph (ωx ωy : ℝ) : Set (OscillatorGraphSpace N M) :=
  {z | HasWeakPartials z.1 (fun i ↦ z.2.1 i) ∧
    (z.2.2 : Configuration N M → ℝ) =ᵐ[volume]
      (fun x ↦ Real.sqrt (oscillatorWeight ωx ωy x) * z.1 x) ∧
    ∀ p : SpeciesPermutations N M,
      (fun x ↦ z.1 (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * z.1 x}

/-- The physical form graph is a closed subset of the complete product of L² spaces. -/
theorem isClosed_oscillatorGraph (ωx ωy : ℝ) :
    IsClosed (oscillatorGraph (N := N) (M := M) ωx ωy) := by
  refine IsSeqClosed.isClosed fun z Z hz hZ ↦ ?_
  have hu := continuous_fst.continuousAt.tendsto.comp hZ
  have hd := continuous_fst.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp hZ)
  have hp := continuous_snd.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp hZ)
  exact ⟨hasWeakPartials_of_tendsto_L2 hu (tendsto_pi_nhds.mp hd) fun n ↦ (hz n).1,
    ae_mul_of_tendsto_L2 hu hp fun n ↦ (hz n).2.1,
    isClosed_antisymmetricSector.isSeqClosed (fun n ↦ (hz n).2.2) hu⟩

theorem isComplete_oscillatorGraph (ωx ωy : ℝ) :
    IsComplete (oscillatorGraph (N := N) (M := M) ωx ωy) :=
  (isClosed_oscillatorGraph ωx ωy).isComplete

/-- The oscillator form domain obtained before imposing any integrability
requirement for an interaction. -/
noncomputable def oscillatorFormDomain (ωx ωy : ℝ) : Set (ConfigurationL2 N M) :=
  antisymmetricFormDomain (oscillatorWeight ωx ωy) (fun _ ↦ 0)

/-- The first component of the physical graph determines membership in the form domain. -/
theorem mem_oscillatorFormDomain_iff
    {ωx ωy : ℝ} {u : ConfigurationL2 N M} :
    u ∈ oscillatorFormDomain ωx ωy ↔
      ∃ z ∈ oscillatorGraph ωx ωy, z.1 = u := by
  constructor
  · intro ⟨⟨D, hD, hD₂⟩, hw, _, ha⟩
    have hmul : MemLp (fun x ↦ Real.sqrt (oscillatorWeight ωx ωy x) * u x) 2 volume := by
      have := (weightFinite_iff_memLp_sqrt_mul (continuous_oscillatorWeight ωx ωy).aemeasurable
        (Lp.aestronglyMeasurable u)).mp hw
      simpa only [abs_of_nonneg (oscillatorWeight_nonneg ωx ωy _)] using this
    refine ⟨(u, (fun i ↦ (hD₂ i).toLp (D i)), hmul.toLp _), ⟨?_, hmul.coeFn_toLp, ha⟩, rfl⟩
    intro i φ hφ hc
    refine (hD i φ hφ hc).trans (congrArg Neg.neg ?_)
    apply integral_congr_ae
    filter_upwards [(hD₂ i).coeFn_toLp] with x hx
    rw [hx]
  · rintro ⟨z, hz, rfl⟩
    have hweighted := (memLp_congr_ae hz.2.1).mp (Lp.memLp z.2.2)
    have hw := (weightFinite_iff_memLp_sqrt_mul (continuous_oscillatorWeight ωx ωy).aemeasurable
      (Lp.aestronglyMeasurable z.1)).mpr (by
        simpa only [abs_of_nonneg (oscillatorWeight_nonneg ωx ωy _)] using hweighted)
    refine ⟨⟨fun i ↦ z.2.1 i, hz.1, fun i ↦ Lp.memLp (z.2.1 i)⟩, hw, ?_, hz.2.2⟩
    simp [WeightFinite]

/-- A graph point is uniquely determined by its state. -/
theorem oscillatorGraph_fst_injective {ωx ωy : ℝ} {z y : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) (hy : y ∈ oscillatorGraph ωx ωy)
    (h : z.1 = y.1) : z = y := by
  apply Prod.ext h
  apply Prod.ext
  · funext i
    apply Lp.ext
    have hy' : HasWeakPartials z.1 (fun j ↦ y.2.1 j) := by rw [h]; exact hy.1
    exact hz.1.ae_eq hy' (fun j ↦ Lp.memLp (z.2.1 j)) (fun j ↦ Lp.memLp (y.2.1 j)) i
  · apply Lp.ext
    exact hz.2.1.trans (by rw [h]; exact hy.2.1.symm)

/-- The oscillator graph is stable under subtraction, including the block sector constraint. -/
theorem sub_mem_oscillatorGraph {ωx ωy : ℝ} {z y : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) (hy : y ∈ oscillatorGraph ωx ωy) :
    z - y ∈ oscillatorGraph ωx ωy := by
  refine ⟨?_, ?_, ?_⟩
  · intro i φ hφ hc
    let testDerivative : Configuration N M → ℝ :=
      fun x ↦ fderiv ℝ φ x (EuclideanSpace.basisFun _ ℝ i)
    have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
    have hd₂ : MemLp testDerivative 2 volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply ℝ _)
    change (∫ x, (z.1 - y.1) x * testDerivative x) =
      -(∫ x, (z.2.1 i - y.2.1 i) x * φ x)
    simp only [integral_mul_eq_inner_toLp hd₂, integral_mul_eq_inner_toLp hφ₂, inner_sub_right]
    have hz' := hz.1 i φ hφ hc
    have hy' := hy.1 i φ hφ hc
    change (∫ x, z.1 x * testDerivative x) = -(∫ x, z.2.1 i x * φ x) at hz'
    change (∫ x, y.1 x * testDerivative x) = -(∫ x, y.2.1 i x * φ x) at hy'
    rw [integral_mul_eq_inner_toLp hd₂, integral_mul_eq_inner_toLp hφ₂] at hz' hy'
    rw [hz', hy']
    ring
  · change ((z.2.2 - y.2.2 : ConfigurationL2 N M) : Configuration N M → ℝ) =ᵐ[volume]
      (fun x ↦ Real.sqrt (oscillatorWeight ωx ωy x) * (z.1 - y.1) x)
    filter_upwards [Lp.coeFn_sub z.2.2 y.2.2, Lp.coeFn_sub z.1 y.1, hz.2.1, hy.2.1]
      with x hp hu hz' hy'
    simp only [Pi.sub_apply] at hp hu
    rw [hp, hu, hz', hy', mul_sub]
  · intro p
    have hsub := Lp.coeFn_sub z.1 y.1
    have hrel := (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hsub
    filter_upwards [hsub, hrel, hz.2.2 p, hy.2.2 p] with x hsub' hrel' hz' hy'
    change (z.1 - y.1) (relabel p x) = z.1 (relabel p x) - y.1 (relabel p x) at hrel'
    change (z.1 - y.1) x = z.1 x - y.1 x at hsub'
    change (z.1 - y.1) (relabel p x) = permutationSign p * (z.1 - y.1) x
    rw [hrel', hsub', hz', hy', mul_sub]

/-- The unshifted kinetic energy is exactly the manuscript's half-gradient integral. -/
noncomputable def physicalKinetic (u : ConfigurationL2 N M) : ℝ :=
  (1 / 2) * ∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials u i x * formPartials u i x

private theorem integral_coe_sq {u : ConfigurationL2 N M} :
    (∫ x, u x ^ 2) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

/-- On the physical graph the kinetic form is half the squared derivative norm. -/
theorem physicalKinetic_eq_graph {ωx ωy : ℝ} {z : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) :
    physicalKinetic z.1 = (1 / 2) * ∑ i, ‖z.2.1 i‖ ^ 2 := by
  unfold physicalKinetic
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_coe_sq]
  apply integral_congr_ae
  filter_upwards [formPartials_ae_eq (ae_eq_refl _) hz.1 (fun j ↦ Lp.memLp (z.2.1 j)) i]
    with x hx
  rw [hx, pow_two]

/-- The trap contribution on the physical graph is the squared norm of the
square-root oscillator multiplication. -/
theorem oscillatorWeight_integral_eq_graph {ωx ωy : ℝ} {z : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) :
    (∫ x, oscillatorWeight ωx ωy x * z.1 x * z.1 x) = ‖z.2.2‖ ^ 2 := by
  rw [← integral_coe_sq]
  apply integral_congr_ae
  filter_upwards [hz.2.1] with x hx
  rw [hx, mul_pow, Real.sq_sqrt (oscillatorWeight_nonneg ωx ωy x), pow_two, mul_assoc]

/-- The oscillator energy with the added L² mass, expressed on its closed graph. -/
noncomputable def oscillatorGraphEnergy (z : OscillatorGraphSpace N M) : ℝ :=
  ‖z.1‖ ^ 2 + (1 / 2) * (∑ i, ‖z.2.1 i‖ ^ 2) + ‖z.2.2‖ ^ 2

theorem continuous_oscillatorGraphEnergy :
    Continuous (oscillatorGraphEnergy (N := N) (M := M)) := by
  unfold oscillatorGraphEnergy
  exact ((continuous_fst.norm.pow 2).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).norm.pow 2))).add
    ((continuous_snd.comp continuous_snd).norm.pow 2)

theorem oscillatorGraphEnergy_zero : oscillatorGraphEnergy (0 : OscillatorGraphSpace N M) = 0 := by
  simp [oscillatorGraphEnergy]

/-- The physical unperturbed form norm controls the product L² graph norm. -/
theorem norm_sq_le_two_oscillatorGraphEnergy (z : OscillatorGraphSpace N M) :
    ‖z‖ ^ 2 ≤ 2 * oscillatorGraphEnergy z := by
  have hmass := sq_nonneg ‖z.1‖
  have htrap := sq_nonneg ‖z.2.2‖
  have hder : 0 ≤ ∑ i, ‖z.2.1 i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hq : 0 ≤ 2 * oscillatorGraphEnergy z := by
    unfold oscillatorGraphEnergy
    linarith
  apply (Real.le_sqrt (norm_nonneg _) hq).1
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_, Real.le_sqrt_of_sq_le ?_⟩
  · unfold oscillatorGraphEnergy
    linarith
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ Real.le_sqrt_of_sq_le ?_
    have hi : ‖z.2.1 i‖ ^ 2 ≤ ∑ j, ‖z.2.1 j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z.2.1 j‖) (Finset.mem_univ i)
    unfold oscillatorGraphEnergy
    linarith
  · unfold oscillatorGraphEnergy
    linarith

end C187.PassB

end
