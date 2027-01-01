/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeasurableLevel

/-! # Localizing the chain rule in the range of a measurable form function -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {φ φ' : ℝ → ℝ} {M N : ℝ}

theorem gamma_values_Icc (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ (φ ∘ f))
    {k : NNReal} (p : 0 < (k : ℝ)) (j : M ≤ N) (l : LipschitzOnWith k φ (Icc M N)) :
    ∀ᵐ x ∂μ, f x ∈ Icc M N → h.localGamma d (φ ∘ f) x ≤ (k:ℝ)^2 * h.localGamma d f x := by
  let w := fun x => min (N-M) (max (f x-M) 0) + M
  have r : D.LocalDomain univ w := by
    simpa [w] using ((h.localGamma_trunc d hf M (sub_nonneg.mpr j)).1).linear
      (h.local_const univ M) 1 1
  have i (x : X) : w x ∈ Icc M N := by
    unfold w
    exact ⟨le_add_of_nonneg_left (le_min (sub_nonneg.mpr j) (le_max_right _ _)),
      by linarith [min_le_left (N-M) (max (f x-M) 0)]⟩
  have b (x : X) (_ : x ∈ univ) : |w x| ≤ |M|+|N| := by
    have := i x
    rw [abs_le]
    constructor <;> linarith [this.1,this.2,neg_le_abs M,le_abs_self N,abs_nonneg M,abs_nonneg N]
  obtain ⟨a,q⟩ := h.localGamma_lipschitz d isOpen_univ r b l p (fun x _ => i x)
  rw [Measure.restrict_univ] at q
  filter_upwards [q,h.localGamma_values d r hf,h.localGamma_values d a hg] with x hx hy hz he
  have t : w x = f x := by
    unfold w
    rw [max_eq_left (sub_nonneg.mpr he.1),min_eq_right (sub_le_sub he.2 le_rfl),
      sub_add_cancel]
  rwa [← hy t,← hz (congrArg φ t)]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [μ.Regular] [SigmaFinite μ] [CompleteSpace F] in
theorem value_cover {P : X → Prop} (f : X → ℝ)
    (b : ∀ r : ℝ, ∃ U, IsOpen U ∧ r ∈ U ∧ ∀ᵐ x ∂μ, f x ∈ U → P x) : ∀ᵐ x ∂μ, P x := by
  choose U o i q using b
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable U o
  filter_upwards [(ae_ball_iff hs).mpr (fun r _ => q r)] with x hx
  have j : f x ∈ ⋃ r ∈ s, U r := by rw [he];exact mem_iUnion.mpr ⟨f x,i _⟩
  obtain ⟨r,hr,hx'⟩ := mem_iUnion₂.mp j
  exact hx r hr hx'

theorem gamma_values_eps (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ (φ ∘ f))
    (a : ∀ r, HasDerivAt φ (φ' r) r) (b : Continuous φ') {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂μ, h.localGamma d (φ ∘ f) x ≤ (|φ' (f x)| + 2*ε)^2 * h.localGamma d f x := by
  apply value_cover f
  intro r
  obtain ⟨δ,p,i⟩ := Metric.continuousAt_iff.mp (b.abs.continuousAt (x := r)) ε he
  let S := Icc (r-δ/2) (r+δ/2)
  have e (z) (hz : z ∈ S) : abs (|φ' z| - |φ' r|) < ε := by
    rw [← Real.dist_eq]
    apply i
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  let k : NNReal := ⟨|φ' r| + ε, by positivity⟩
  have l : LipschitzOnWith k φ S := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z _ => (a z).hasDerivWithinAt)
    intro z hz
    change |φ' z| ≤ |φ' r| + ε
    linarith [(abs_lt.mp (e z hz)).2]
  have q := h.gamma_values_Icc d hf hg (show 0 < (k:ℝ) by change 0 < |φ' r|+ε; positivity)
    (show r-δ/2 ≤ r+δ/2 by linarith) l
  refine ⟨Ioo (r-δ/2) (r+δ/2),isOpen_Ioo,⟨by linarith,by linarith⟩,?_⟩
  filter_upwards [q] with x hx j
  have t := Ioo_subset_Icc_self j
  apply (hx t).trans
  apply mul_le_mul_of_nonneg_right _ (h.localGamma_nonneg d f x)
  apply pow_le_pow_left₀ k.coe_nonneg
  change |φ' r| + ε ≤ _
  linarith [(abs_lt.mp (e (f x) t)).1]

theorem gamma_values_chain (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ (φ ∘ f))
    (a : ∀ r, HasDerivAt φ (φ' r) r) (b : Continuous φ') :
    ∀ᵐ x ∂μ, h.localGamma d (φ ∘ f) x ≤ (φ' (f x))^2 * h.localGamma d f x := by
  obtain ⟨ε,_,p,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  filter_upwards [ae_all_iff.mpr (fun n => h.gamma_values_eps d hf hg a b (p n))] with x hx
  have e := ((((tendsto_nhds_of_tendsto_nhdsWithin l).const_mul 2).const_add
    |φ' (f x)|).pow 2).mul_const (h.localGamma d f x)
  simpa only [mul_zero,add_zero,sq_abs] using ge_of_tendsto e (Eventually.of_forall hx)

end
end LiYau.FormData.IsDirichlet
