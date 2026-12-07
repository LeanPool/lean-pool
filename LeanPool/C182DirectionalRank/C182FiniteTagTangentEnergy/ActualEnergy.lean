/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import LeanPool.C182DirectionalRank.U22V.VisibleGramFloor
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! Exact physical visible-Gram inequality, with the same actual scalar Fourier
waves of the arbitrary tagged measured input; no collar or rank conclusion. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function U22P FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C182FiniteTag
open C182TriadOp
variable {d m k : ℕ}

/-- Actual selected labels whose physical probes are hit by the affine line. -/
def actualLineVisible (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (x v : Site d) : Finset S := by
  classical
  exact Finset.univ.filter fun i => ∃ r : ℝ, x+r • v ∈ Ω i.val

private theorem actualLineVisible_mem (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (x v : Site d) (i : S) :
    i ∈ actualLineVisible S Ω x v ↔ ∃ r : ℝ, x+r • v ∈ Ω i.val := by
  classical
  simp only [actualLineVisible,Finset.mem_filter,Finset.mem_univ,true_and]

/-- On the original physical half-space, the joint native whitened energy
dominates the sum of the actual scalar energies. The positive constant is
fixed before the radius, half-space and input vector, under only per-line
independence of the true visible subfamily. -/
theorem actual_visible_whitened_tangent_energy {D : ℕ}
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site (D + 2))) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (ind : ∀ x v : Site (D+2), ‖v‖=1 →
      LinearIndependent ℂ (fun i : actualLineVisible S Ω x v => u i.val.val)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : Set (Site (D+2))) (hA : volume A ≠ ⊤)
      (R : ℝ), 0<R → ∀ (J : ChartAxis D) (t₀ : ℝ) (f : H2 (probeMeasure S Ω)),
      let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u unit S Ω A bound hA R)
      let T := {x : Site (D+2) | t₀ < (J x).ofLp.2}
      γ * (∑ i : S, ∫ x in T, ‖actualScalarWave (W f) R i x‖^2) ≤
        ∑ s : Fin k, ∫ x in T, ‖fullTaggedWave (W f) R u s x‖^2 := by
  classical
  let tag : S → EuclideanSpace ℂ (Fin k) := fun i => u i.val
  let families : Finset (Finset S) := Finset.univ.filter fun q : Finset S =>
    LinearIndependent ℂ (fun i : q => tag i)
  have known : ∀ q ∈ families, LinearIndependent ℂ (fun i : q => tag i) :=
    fun q hq => (Finset.mem_filter.mp hq).2
  obtain ⟨γ,hγ,hGram⟩ := U22V.uniform_visible_complex_tag_floor tag families known
  refine ⟨γ,hγ,?_⟩
  intro A hA R hR J t₀ f
  dsimp only
  let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u unit S Ω A bound hA R)
  let T := {x : Site (D+2) | t₀ < (J x).ofLp.2}
  let τ := (volume : Measure (Site (D+2))).restrict T
  let wave (i : S) (x : Site (D+2)) := actualScalarWave (W f) R i x
  let row (s : Fin k) (x : Site (D+2)) := fullTaggedWave (W f) R u s x
  have hsynth (s : Fin k) (x : Site (D+2)) : row s x = ∑ i : S, tag i s * wave i x :=
    actual_tagged_wave_eq_sum_scalar meas bound (W f) hR u unit s x
  have hT : MeasurableSet T :=
    (measurableSet_Ioi : MeasurableSet (Ioi t₀)).preimage
      (measurable_snd.comp ((WithLp.volume_preserving_ofLp (HalfSpaceTransverse D)
          ℝ).measurable.comp
        J.continuous.measurable))
  have wLp (i : S) : MemLp (wave i) 2 (volume : Measure (Site (D+2))) := by
    obtain ⟨h₁,h₂⟩ := cycle_density_L1_L2 meas bound (W f) hR i
    exact C182Rank.inverse_memLp_of_L1_L2 h₁ h₂
  have iWave (i : S) : Integrable (fun x => ‖wave i x‖^2) τ :=
    ((wLp i).mono_measure Measure.restrict_le_self).integrable_norm_pow (p:=2) (by norm_num)
  have iRow (s : Fin k) : Integrable (fun x => ‖row s x‖^2) τ := by
    have h : MemLp (row s) 2 (volume : Measure (Site (D+2))) := by
      rw [funext (hsynth s)]
      exact memLp_finsetSum _ (fun i _ => (wLp i).const_mul (tag i s))
    exact (h.mono_measure Measure.restrict_le_self).integrable_norm_pow (p:=2) (by norm_num)
  let ν : Measure (HalfSpaceTransverse D) := volume
  let μ := (volume : Measure ℝ).restrict (Ioi t₀)
  let e := (MeasurableEquiv.toLp 2 (ChartCart D)).trans J.symm.toMeasurableEquiv
  have e0 : MeasurePreserving e (capMeasure D) (volume : Measure (Site (D+2))) :=
    J.symm.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  have e_def (z : ChartCart D) : e z=J.symm (WithLp.toLp 2 z) := rfl
  have e_pre : e ⁻¹' T = (univ : Set (HalfSpaceTransverse D)) ×ˢ Ioi t₀ := by
    ext z
    change (t₀ < (J (e z)).ofLp.2) ↔ z∈(univ : Set (HalfSpaceTransverse D)) ×ˢ Ioi t₀
    simp [e_def,WithLp.ofLp_toLp]
  have hνμ : (capMeasure D).restrict (e ⁻¹' T) = ν.prod μ := by
    rw [e_pre,← Measure.prod_restrict]
    simp [ν,μ]
  have eM : MeasurePreserving e (ν.prod μ) τ := by
    rw [← hνμ]
    exact e0.restrict_preimage hT
  have iComp {g : Site (D+2) → ℝ} (hg : Integrable g τ) :
      Integrable (fun z : ChartCart D => g (e z)) (ν.prod μ) :=
    (eM.integrable_comp_emb e.measurableEmbedding).mpr hg
  have e_int {g : Site (D+2) → ℝ} (hg : Integrable g τ) :
      (∫ x, g x ∂τ) = ∫ t, ∫ y, g (e (y,t)) ∂ν ∂μ :=
    (eM.integral_comp' (f:=e) g).symm.trans (integral_prod_symm _ (iComp hg))
  have hex (i : S) := actual_scalar_whitened_halfspace_slice u unit S Ω A meas bound hA hR f i t₀ J
  choose F hF using hex
  let c := R/(2*Real.pi)
  let n := J.symm (WithLp.toLp 2 (0,1))
  let atLine (z : HalfSpaceTransverse D) := c⁻¹ • J.symm (WithLp.toLp 2 (z,0))
  let visible (z : HalfSpaceTransverse D) := actualLineVisible S Ω (atLine z) n
  have direction : ‖n‖ = 1 := by
    change ‖J.symm (WithLp.toLp 2 (0,1))‖ = 1
    rw [J.symm.norm_map,WithLp.prod_norm_eq_of_L2]
    norm_num
  have visibleKnown (z : HalfSpaceTransverse D) : visible z ∈ families :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ind (atLine z) n direction⟩
  have hfrequency : ∀ᵐ z ∂ν, ∀ i ∉ visible z, ∀ t : ℝ,
      (𝓕⁻ (fun r : ℝ => F i (z,r)) : ℝ → ℂ) t = 0 := by
    filter_upwards [ae_all_iff.mpr (fun i => (hF i).2.2.2.2.1)] with z hz
    intro i hi
    exact hz i (fun h => hi ((actualLineVisible_mem S Ω (atLine z) n i).mpr h))
  have slice : ∀ᵐ t ∂μ,
      γ*(∑ i : S, ∫ y, ‖wave i (e (y,t))‖^2 ∂ν) ≤
        ∑ s : Fin k, ∫ y, ‖row s (e (y,t))‖^2 ∂ν := by
    filter_upwards [ae_all_iff.mpr (fun i => (hF i).2.2.2.2.2)] with t ht
    choose w hw using ht
    let g (s : Fin k) : Lp ℂ 2 ν := ∑ i : S, tag i s • w i
    let P (i : S) : Lp ℂ 2 ν := 𝓕 (w i)
    let Q (s : Fin k) : Lp ℂ 2 ν := 𝓕 (g s)
    have synthAE (c : S → ℂ) (v : S → Lp ℂ 2 ν) :
        ⇑(∑ i : S, c i • v i : Lp ℂ 2 ν) =ᵐ[ν] fun y => ∑ i : S, c i * v i y := by
      have hsmul : ∀ i, ∀ᵐ y ∂ν, (c i • v i : Lp ℂ 2 ν) y = (c i • ⇑(v i)) y :=
        fun i => Lp.coeFn_smul (c i) (v i)
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • v i),
        ae_all_iff.mpr hsmul] with y hy hsum
      simpa only [Finset.sum_apply,hsum,Pi.smul_apply,smul_eq_mul] using hy
    have gV (s : Fin k) : ⇑(g s) =ᵐ[ν] fun y => row s (e (y,t)) := by
      filter_upwards [synthAE (fun i => tag i s) w, ae_all_iff.mpr (fun i => (hw i).1)] with y hγ hy
      have hy' (i : S) : w i y = wave i (e (y,t)) := hy i
      rw [hγ]
      simp only [hy',hsynth]
    have QV (s : Fin k) : ⇑(Q s) =ᵐ[ν] fun z => ∑ i : S, tag i s * P i z := by
      have eQ : Q s = ∑ i : S, tag i s • P i := by
        simp only [Q,g,P,fourier_sum,fourier_smul]
      rw [eQ]
      exact synthAE (fun i => tag i s) P
    have hpoint : ∀ᵐ z ∂ν, γ*(∑ i : S, ‖P i z‖^2) ≤ ∑ s : Fin k, ‖Q s z‖^2 := by
      filter_upwards [hfrequency,ae_all_iff.mpr (fun i => (hw i).2),
          ae_all_iff.mpr QV] with z hZ hP hQ
      have h := hGram (visible z) (visibleKnown z) (fun i => P i z)
        (fun i hi => (hP i).trans (hZ i hi t))
      rw [EuclideanSpace.norm_sq_eq] at h
      have heval (s : Fin k) : (∑ i : S, P i z • tag i) s = Q s z := by
        rw [hQ]
        let ev := PiLp.proj (𝕜:=ℂ) (p:=2) (β:=fun _ : Fin k => ℂ) s
        change ev (∑ i : S, P i z • tag i) = _
        simp [map_sum,ev,smul_eq_mul,mul_comm]
      simpa only [heval] using h
    have iP (i : S) := (Lp.memLp (P i)).integrable_norm_pow (p:=2) (by norm_num)
    have iQ (s : Fin k) := (Lp.memLp (Q s)).integrable_norm_pow (p:=2) (by norm_num)
    have hcomp := integral_mono_ae
      ((integrable_finsetSum Finset.univ (fun i _ => iP i)).const_mul γ)
      (integrable_finsetSum Finset.univ (fun s _ => iQ s)) hpoint
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => iP i),
      integral_finsetSum _ (fun s _ => iQ s)] at hcomp
    have eP (i : S) :
        (∫ z, ‖P i z‖^2 ∂ν) = ∫ y, ‖wave i (e (y,t))‖^2 ∂ν := by
      have eF : ⇑(w i) =ᵐ[ν] fun y => wave i (e (y,t)) := (hw i).1
      rw [← C182TriadOp.normSq_of_rep (P i) EventuallyEq.rfl,←C182TriadOp.normSq_of_rep (w i) eF]
      exact congrArg (fun x : ℝ => x^2) (Lp.norm_fourier_eq (w i))
    have eQ (s : Fin k) :
        (∫ z, ‖Q s z‖^2 ∂ν) = ∫ y, ‖row s (e (y,t))‖^2 ∂ν := by
      rw [←C182TriadOp.normSq_of_rep (Q s) EventuallyEq.rfl,←C182TriadOp.normSq_of_rep (g s) (gV s)]
      exact congrArg (fun x : ℝ => x^2) (Lp.norm_fourier_eq (g s))
    simpa only [eP,eQ] using hcomp
  have iL (i : S) := (iComp (iWave i)).integral_prod_right
  have iU (s : Fin k) := (iComp (iRow s)).integral_prod_right
  have h := integral_mono_ae
    ((integrable_finsetSum Finset.univ (fun i _ => iL i)).const_mul γ)
    (integrable_finsetSum Finset.univ (fun s _ => iU s)) slice
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => iL i),
    integral_finsetSum _ (fun s _ => iU s)] at h
  simp_rw [←e_int (iWave _),←e_int (iRow _)] at h
  exact h

end C182FiniteTag
