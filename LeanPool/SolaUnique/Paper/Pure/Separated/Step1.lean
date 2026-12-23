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

namespace PLaplace.Paper.prop_separated

private theorem restrict_recession {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hQ : Q ≤ Ω) {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b) :
    IsCenteredFieldWithRecessionRate Q p hp hpn b := by
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Fin n → ℝ))) hQ le_rfl
  have carat : ∀ a, IsCaratheodory Ω a → IsCaratheodory Q a :=
    fun _ ha => ⟨fun z => (ha.1 z).mono_measure hμ, ae_mono hμ ha.2⟩
  obtain ⟨ν, Λ, hν, hνΛ, ⟨hbM, hbν, hbν1, hbΛ1, hbstr⟩,
    A, E, rate, heq, hA, hE, hAhom, hbdd, hant, hnon, herr, hint⟩ := hb
  exact ⟨ν, Λ, hν, hνΛ, ⟨carat _ hbM, hbν, hbν1, hbΛ1, ae_mono hμ hbstr⟩,
    A, E, rate, fun x hx => heq x (hQ hx), carat _ hA, carat _ hE, ae_mono hμ hAhom,
    hbdd, hant, hnon, ae_mono hμ herr, hint⟩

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

private theorem restrict_patch_sign {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (ms : Fin 2 → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q)
    (htype : (∃ i : Fin 4,
      (∀ ι j, (if i = 0 ∨ i = 2 then (ms ι j).neg else (ms ι j).pos) = 0) ∧
      (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
      ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
        IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
      ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
        IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∨
      (m.pos = 0 ∧ m.neg = 0 ∧ ∀ᶠ j in atTop, ∀ ι, (ms ι j).pos = 0 ∧ (ms ι j).neg = 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure D.1) → closure D.1 ⊆ Q →
        ∃ jD : ℕ, ∀ i : Fin 2, i.val < 2 → ∀ j : ℕ, jD ≤ j →
          (σ = 1 → (ms i j).neg (Subtype.val ⁻¹' D.1) = 0) ∧
          (σ = -1 → (ms i j).pos (Subtype.val ⁻¹' D.1) = 0)) ∧
      ((∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
          m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) ∨
        (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          m.pos E = 0 ∧ m.neg E = 0)) := by
  rcases htype with ⟨i, hs, hzero, hd, hc⟩ | ⟨hpos, hneg, hev⟩
  · refine ⟨separationSign i, ?_, ?_, ?_⟩
    · unfold separationSign
      split <;> simp
    · intro D _ _
      refine ⟨0, fun ι _ j _ => ?_⟩
      have hz := hs ι j
      by_cases hi : i = 0 ∨ i = 2
      · rw [ite_eq_left hi] at hz
        norm_num [separationSign, hi, hz]
      · rw [ite_eq_right hi] at hz
        norm_num [separationSign, hi, hz]
    · fin_cases i
      · have hd₀ := hd (by decide)
        right
        norm_num at hzero hd₀
        exact fun E hE hpE => ⟨hd₀ E hE hpE, by simp [hzero]⟩
      · have hd₁ := hd (by decide)
        right
        norm_num at hzero hd₁
        exact fun E hE hpE => ⟨by simp [hzero], hd₁ E hE hpE⟩
      · obtain ⟨E, hE, hpE, hz⟩ := hc (by decide)
        left
        norm_num at hzero hz
        exact ⟨E, hE, hpE, hz, by simp [hzero]⟩
      · obtain ⟨E, hE, hpE, hz⟩ := hc (by decide)
        left
        norm_num at hzero hz
        exact ⟨E, hE, hpE, by simp [hzero], hz⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨1, Or.inl rfl, fun D _ _ => ⟨N, fun ι _ j hj => ?_⟩, Or.inr ?_⟩
    · norm_num [(hN j hj ι).2]
    · intro E _ _
      simp [hpos, hneg]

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

end PLaplace.Paper.prop_separated

end
