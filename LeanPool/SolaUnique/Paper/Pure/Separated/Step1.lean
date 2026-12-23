/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separated.Prelude
public import LeanPool.SolaUnique.Paper.Pure.Patch
public import LeanPool.SolaUnique.Paper.Ratio.Localprop
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Separated: Step1 -/

public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace PLaplace.Paper.propSeparated

private theorem on_larger_set {n : ℕ} {Q Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hQ : Q ≤ Ω) {a : (Fin n → ℝ) → ℝ} (ha : IntegrableOn a Q.1)
    (hzero : ∀ x ∉ Q.1, a x = 0) :
    IntegrableOn a Ω.1 ∧ (∫ x in Ω.1, a x) = ∫ x in Q.1, a x := by
  have hind : Q.1.indicator a = a := by
    funext x
    by_cases hx : x ∈ Q.1
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  refine ⟨?_, ?_⟩
  · have hi := ha.integrable_indicator Q.isOpen.measurableSet
    rw [hind] at hi
    exact hi.integrableOn
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q.1) hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω.1)
        (fun x hx => hzero x (fun hxQ => hx (hQ hxQ)))]

/-- `prop:separated#step1`. The local comparison inequality on an
interior patch is (eq:patch-ineq) integrated over `Ω`, since the cutoff and its gradient vanish
outside the patch. Both integrands are integrable. -/
theorem step1 {d : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (hΩb : Bornology.IsBounded Ω.1) (hΩc : IsConnected Ω.1) (hΩL : IsLipschitzDomain Ω.1)
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (f : Fin 2 → ℕ → (Fin (d + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (U : Fin 2 → ℕ → SobolevSpace Ω p) (hU : EnergyEquations P Ω hΩb hΩL p b f U)
    (g : PrescribedTrace P Ω hΩb hΩL p) (hbdry : BoundaryBehavior P Ω hΩb hΩL p g U)
    (u : Fin 2 → (Fin (d + 1) → ℝ) → ℝ) (G : Fin 2 → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hconv : StrongLimits Ω p hp hpn U u G)
    (x₀ : Fin (d + 1) → ℝ) (r : ℝ) (hr : 0 < r)
    (hQ : closure (euclidBall x₀ r).1 ⊆ Ω)
    (htype : PatchType P Ω K hsep.compact hsep.disjoint (euclidBall x₀ r).1)
    (η : (Fin (d + 1) → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (euclidBall x₀ r).1) (hη0 : ∀ x, 0 ≤ η x) :
    ∀ (k : ℝ) (hk : 0 < k),
      IntegrableOn (fun x => η x * bandIntegrand b u G k x) Ω.1 ∧
      IntegrableOn (cutoffIntegrand b u G k hk η) Ω.1 ∧
      (∫ x in Ω.1, η x * bandIntegrand b u G k x) +
        (∫ x in Ω.1, cutoffIntegrand b u G k hk η x) ≤ 0 := by
  let Q := euclidBall x₀ r
  let ms : Fin 2 → ℕ → Radon.LocalSigned Q := fun ι j =>
    localDatum Q ((volume.restrict Ω.1).withDensityᵥ (f ι j))
  let m := localDatum Q ((separatedCombination P Ω lam).map Subtype.val)
  obtain ⟨hL, hm, hu, htypes⟩ :=
    (lem_patch P Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep 2 (by decide)
      f hf U hU (by
        cases P
        · exact fun ι => Metric.isBounded_range_of_tendsto _ (hbdry ι)
        · exact hbdry) u G hconv).1 x₀ r hr hQ ms m (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
  have hsign := restrict_patch_sign Q p ms m (by
    have ht := htype
    rcases ht with ⟨i, hi, _hunique⟩ | hfree
    · exact Or.inl ⟨i, htypes.1 i hi⟩
    · exact Or.inr (htypes.2 (by cases P <;> exact hfree)))
  have hQΩ : Q ≤ Ω := subset_closure.trans hQ
  have hrec := restrict_recession hQΩ hb
  obtain ⟨L, hLη⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hηc hη (by simp)
  intro k hk
  obtain ⟨hI, hJ, hle, -⟩ := localprop Q p hp hpn b 2 (by decide) ms
    (fun ι j x => (U ι j).value x) hL hrec m hm (u 0) (u 1) (G 0) (G 1) (hu 0) (hu 1)
    hsign k hk η hη0 ⟨L, hLη⟩ hηc hηs
  obtain ⟨hIΩ, heI⟩ := on_larger_set hQΩ hI (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hηs h)), zero_mul])
  obtain ⟨hJΩ, heJ⟩ := on_larger_set hQΩ hJ (fun x hx => by
    have hz : WithLp.ofLp (smoothGradient η x) = 0 := by
      rw [ofLp_smoothGradient, fderiv_eq_zero_of_notMem subset_rfl (fun h => hx (hηs h))]
      rfl
    simp [hz, dot])
  exact ⟨hIΩ, hJΩ, by rw [heI, heJ]; exact hle⟩

end PLaplace.Paper.propSeparated

end
