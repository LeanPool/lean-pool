/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
import LeanPool.SolaUnique.Library.Common.ScalarComposition
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.DMOP.Products.Compact

/-! # Defsol: Diffuse Test -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace PLaplace.Paper

private theorem comp_trunc_of_tsupport_subset {f : ℝ → ℝ} (hf : Continuous f)
    {k : ℝ} (hk : 0 < k) (hs : tsupport f ⊆ Icc (-k) k) :
    ∀ t, f (trunc k hk t) = f t := by
  have hopen : IsOpen (Function.support f) := isClosed_singleton.isOpen_compl.preimage hf
  have hsub : Function.support f ⊆ Ioo (-k) k := by
    rw [← interior_Icc]
    exact hopen.subset_interior_iff.mpr (subset_closure.trans hs)
  have hz (t : ℝ) (ht : t ∉ Ioo (-k) k) : f t = 0 := by
    by_contra hn
    exact ht (hsub hn)
  refine comp_trunc_eq_of_constOutside hk (fun t ht => ?_) (fun t ht => ?_)
  · rw [hz t (fun h => (not_lt_of_ge ht) h.2), hz k (fun h => (lt_irrefl k) h.2)]
  · rw [hz t (fun h => (not_lt_of_ge ht) h.1), hz (-k) (fun h => (lt_irrefl (-k)) h.1)]

private theorem qe_on_subset {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {S T : Set (Fin n → ℝ)} {A : (Fin n → ℝ) → Prop}
    (hST : S ⊆ T) (hA : QuasiEverywhereOn p T A) : QuasiEverywhereOn p S A := by
  unfold QuasiEverywhereOn at hA ⊢
  refine isPolar_mono ?_ hA
  rintro x ⟨hxS, hxA⟩
  exact ⟨hST hxS, hxA⟩

private theorem qe_combine {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {S : Set (Fin n → ℝ)} {A B C : (Fin n → ℝ) → Prop}
    (hA : QuasiEverywhereOn p S A) (hB : QuasiEverywhereOn p S B)
    (hC : ∀ x, A x → B x → C x) : QuasiEverywhereOn p S C := by
  refine isPolar_mono ?_ (isPolar_union hp hA hB)
  rintro x ⟨hx, hxC⟩
  by_cases hxA : A x
  · exact Or.inr ⟨hx, fun hxB => hxC (hC x hxA hxB)⟩
  · exact Or.inl ⟨hx, hxA⟩

private theorem carrier_subset_closure {n : ℕ} (P : Problem) (Ω : Opens (Fin n → ℝ)) :
    P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
  cases P
  · exact subset_closure
  · exact Subset.rfl

private theorem restrict_neumann_rep {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (P : Problem) {Ω : Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {w : SobolevSpace Ω p} {F : (Fin n → ℝ) → ℝ}
    (hF : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w F) :
    IsQuasiRepOn p P Ω hΩb hΩL w F := by
  have hsub := carrier_subset_closure P Ω
  refine ⟨?_, hF.2.1, fun wExt FExt hwExt hFExt => qe_on_subset hsub (hF.2.2 wExt FExt hwExt hFExt)⟩
  intro ε hε
  obtain ⟨U, hU, hcap, hcont⟩ := hF.1 ε hε
  exact ⟨U, hU, hcap, hcont.mono (sdiff_subset_sdiff_left hsub)⟩

/-- `defsol#diffuse-test`: the compact-value test has quasi continuous
representative `f(ũ)η̃` on the carrier. It is bounded quasi everywhere, and its integral against
the diffuse part of the data exists and is invariant under quasi-everywhere changes. -/
theorem defsol.diffuse_test {n : ℕ} (P : Problem) (Ω : Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (μ μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hd : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (ut : (Fin n → ℝ) → ℝ)
    (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
    (htrunc : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (hut : ∀ (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p),
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL v (fun x => trunc k hk (ut x)))
    (f : ℝ → ℝ) (hf : ∃ K, LipschitzWith K f) (η : SobolevSpace Ω p)
    (hη : MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ηt : (Fin n → ℝ) → ℝ) (hηt : IsQuasiRepOn p P Ω hΩb hΩL η ηt)
    (k : ℝ) (hk : 0 < k) (hs : tsupport f ⊆ Icc (-k) k) :
    (∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (u x) * η.value x) ∧
      MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    (∀ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => f (u x) * η.value x) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => f (ut x) * ηt x)) ∧
    (∃ M : ℝ≥0, QuasiEverywhereOn p (P.carrier Ω) (fun x => |f (ut x) * ηt x| ≤ M)) ∧
    μd.Integrable (fun x => f (ut x) * ηt x) ∧
    ∀ b : ↥(P.carrier Ω) → ℝ,
      IsPolar p (Subtype.val '' {x : ↥(P.carrier Ω) | ¬ (b x = f (ut x) * ηt x)}) →
      μd.Integrable b ∧
        (∫ᵛ x, b x ∂<•μd) = ∫ᵛ x, f (ut x) * ηt x ∂<•μd := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp₁ : 1 < p := by linarith
  have hu₁ : 1 < sStar n p hp hpn :=
    (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  obtain ⟨K, hLip⟩ := hf
  have hCut := comp_trunc_of_tsupport_subset hLip.continuous hk hs
  have hCompact : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hs
  obtain ⟨C, hC⟩ := hLip.continuous.bounded_above_of_compact_support hCompact
  obtain ⟨v, hv⟩ := htrunc k hk
  have hvt := hut k hk v hv
  have hvBounded : MemLp v.value ⊤ m := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) k ?_
    filter_upwards [hv] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_trunc_le_height k hk (u x)
  have hBorel (Q : Problem) := lem_qc.borel_version p hp hpn Q Ω hΩb hΩc hΩL
  have hSub := carrier_subset_closure P Ω
  have agree (z : SobolevSpace Ω p) (hz : MemLp z.value ⊤ m)
      {g r : (Fin n → ℝ) → ℝ} (hg : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL z g)
      (hr : IsQuasiRepOn p P Ω hΩb hΩL z r) :
      QuasiEverywhereOn p (P.carrier Ω) (fun x => g x = r x) := by
    obtain ⟨_, _, _, _, hEq⟩ := hBorel P z hz
    exact qe_combine hp₁ (hEq g (restrict_neumann_rep P hg)) (hEq r hr)
      (fun _ e₁ e₂ => e₁.symm.trans e₂)
  obtain ⟨vB, _, _, hvB, _⟩ := hBorel Problem.neumann v hvBounded
  obtain ⟨ηB, _, _, hηB, _⟩ := hBorel Problem.neumann η hη
  have hAlgebra := (lem_qc p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL
  obtain ⟨⟨fv, hfv⟩, hComp⟩ := (hAlgebra v η vB ηB hvB hηB).2.1 K f hLip
  have hfvU : fv.value =ᵐ[m] (fun x => f (u x)) := by
    filter_upwards [hfv, hv] with x h₁ h₂
    rw [h₁, h₂, hCut]
  have huLp : MemLp u (ENNReal.ofReal 1) m := (hu 1 le_rfl hu₁).1
  have hfBounded : MemLp (fun x => f (u x)) ⊤ m :=
    memLp_top_of_bound (hLip.continuous.comp_aestronglyMeasurable huLp.aestronglyMeasurable) C
      (Eventually.of_forall fun x => hC (u x))
  have hfvBounded := hfBounded.ae_eq hfvU.symm
  obtain ⟨fvB, _, _, hfvB, _⟩ := hBorel Problem.neumann fv hfvBounded
  obtain ⟨⟨w, hw⟩, hMul⟩ := (hAlgebra fv η fvB ηB hfvB hηB).2.2.1 hfvBounded hη
  have hwU : w.value =ᵐ[m] fun x => f (u x) * η.value x := by
    filter_upwards [hw, hfvU] with x h₁ h₂
    rw [h₁, h₂]
  have hwBounded : MemLp w.value ⊤ m := (hfvBounded.mul hη).ae_eq hw.symm
  obtain ⟨wB, hwBm, hwBb, hwB, _⟩ := hBorel Problem.neumann w hwBounded
  let F : (Fin n → ℝ) → ℝ := fun x => f (ut x) * ηt x
  have hProduct : QuasiEverywhereOn p (P.carrier Ω) (fun x => wB x = F x) := by
    have hProd := qe_on_subset hSub (hMul w hw wB hwB)
    have hComp' := qe_on_subset hSub (hComp fv hfv fvB hfvB)
    have hvEq := agree v hvBounded hvB hvt
    have hηEq := agree η hη hηB hηt
    have h₁ : QuasiEverywhereOn p (P.carrier Ω) (fun x => wB x = f (vB x) * ηB x) :=
      qe_combine hp₁ hProd hComp' (fun _ hx hy => hx.trans (congrArg (· * _) hy))
    have h₂ : QuasiEverywhereOn p (P.carrier Ω) (fun x => f (vB x) * ηB x = F x) := by
      refine qe_combine hp₁ hvEq hηEq (fun x hx hy => ?_)
      change f (vB x) * ηB x = f (ut x) * ηt x
      rw [hx, hy, hCut]
    exact qe_combine hp₁ h₁ h₂ (fun _ hx hy => hx.trans hy)
  have hFqc : IsQuasiContinuousOn p (P.carrier Ω) F := by
    simpa only [F, hCut] using DMOP.DF2_isQuasiContinuousOn_comp_mul hvt.1 hLip.continuous hηt.1
  have hFval : F =ᵐ[m] fun x => f (u x) * η.value x := by
    filter_upwards [hvt.2.1, hv, hηt.2.1] with x h₁ h₂ h₃
    change f (ut x) * ηt x = f (u x) * η.value x
    rw [← hCut (ut x), h₁, h₂, hCut, h₃]
  have hS : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hae {A : (Fin n → ℝ) → Prop} (hq : QuasiEverywhereOn p (P.carrier Ω) A) :
      ∀ᵐ x : ↥(P.carrier Ω) ∂μd.totalVariation, A (x : Fin n → ℝ) :=
    Capacity.ae_of_qe_of_diffuse hp₁ _ hS hd.2.1
      (isPolar_mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩) hq)
  have hBInt : MeasureTheory.Integrable (fun x : ↥(P.carrier Ω) => wB x) μd.totalVariation :=
    (integrable_const ((eLpNorm w.value ⊤ m).toReal)).mono'
      (hwBm.comp measurable_subtype_coe).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hwBb x)
  have hFInt : μd.Integrable (fun x => F x) := by
    change MeasureTheory.Integrable (fun x : ↥(P.carrier Ω) => F x) μd.variation
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hBInt.congr (hae hProduct)
  refine ⟨⟨w, hwU, hwBounded⟩, ?_, ?_, hFInt, ?_⟩
  · intro w' hw'
    refine ⟨hFqc, hFval.trans hw'.symm, ?_⟩
    intro wExt FExt hwExt hFExt
    have he := (restrict_neumann_rep P hwB).2.2 wExt FExt
      (hwExt.trans (hw'.trans hwU.symm)) hFExt
    exact qe_combine hp₁ hProduct he (fun _ h₁ h₂ => h₁.symm.trans h₂)
  · refine ⟨⟨(eLpNorm w.value ⊤ m).toReal, ENNReal.toReal_nonneg⟩, ?_⟩
    refine isPolar_mono ?_ hProduct
    rintro x ⟨hx, hn⟩
    refine ⟨hx, fun he => hn ?_⟩
    change |F x| ≤ (eLpNorm w.value ⊤ m).toReal
    change wB x = F x at he
    rw [← he]
    exact hwBb x
  · intro b hb
    have he : b =ᵐ[μd.variation] (fun x => F x) := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact Capacity.ae_of_qe_of_diffuse hp₁ _ hS hd.2.1 hb
    exact ⟨hFInt.congr he.symm, VectorMeasure.integral_congr_ae he⟩

end PLaplace.Paper

end
