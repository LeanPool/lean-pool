/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Trunc: Reflection -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

private theorem reflective_trunc_neg (k : ℝ) (hk : 0 < k) (t : ℝ) :
    trunc k hk (-t) = -trunc k hk t := by
  unfold trunc
  rcases le_total t (-k) with h | h
  · rw [min_eq_left (by linarith : t ≤ k), max_eq_left h,
      min_eq_right (by linarith : k ≤ -t), max_eq_right (by linarith : -k ≤ k)]
    simp
  · rcases le_total t k with ht | ht
    · rw [min_eq_left ht, max_eq_right h, min_eq_left (by linarith : -t ≤ k),
        max_eq_right (by linarith : -k ≤ -t)]
    · rw [min_eq_right ht, max_eq_right (by linarith : -k ≤ k),
        min_eq_left (by linarith : -t ≤ k), max_eq_left (by linarith : -t ≤ -k)]

private theorem reflective_value_neg {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (w : SobolevSpace Ω p) :
    (⇑(-w).value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => -w.value x :=
  Lp.coeFn_neg w.value

private theorem reflective_grad_neg {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (w : SobolevSpace Ω p) :
    (fun x => WithLp.ofLp ((-w).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => -WithLp.ofLp (w.grad x) := by
  filter_upwards [Lp.coeFn_neg w.grad] with x hx
  change WithLp.ofLp ((-w.grad) x) = _
  rw [hx, Pi.neg_apply]
  rfl

private theorem reflective_rep_neg {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {w : SobolevSpace Ω p} {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiRepOn p P Ω hb hL w f) :
    IsQuasiRepOn p P Ω hb hL (-w) (fun x => -f x) := by
  have negQC {S : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
      (hg : IsQuasiContinuousOn p S g) : IsQuasiContinuousOn p S (fun x => -g x) := by
    intro ε hε
    obtain ⟨O, hO, hcap, hgc⟩ := hg ε hε
    exact ⟨O, hO, hcap, hgc.neg⟩
  refine ⟨negQC hf.1, ?_, ?_⟩
  · filter_upwards [hf.2.1, reflective_value_neg w] with x hx hneg
    rw [hx, hneg]
  · intro W F hW hF
    have hnegW : (⇑(-W).value : (Fin n → ℝ) → ℝ) =ᵐ[volume] fun x => -W.value x := by
      simpa using reflective_value_neg W
    have hW' : (-W).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
      filter_upwards [hW, hnegW.filter_mono (ae_mono Measure.restrict_le_self),
        reflective_value_neg w] with x hw hw' hw''
      rw [hw', hw, hw'', neg_neg]
    have hF' : IsQuasiContinuousRep p (-W) (fun x => -F x) := by
      refine ⟨negQC hF.1, ?_⟩
      filter_upwards [hF.2, hnegW] with x hx hneg
      rw [hx, hneg]
    have h := hf.2.2 (-W) (fun x => -F x) hW' hF'
    unfold QuasiEverywhereOn at h ⊢
    refine isPolar_mono ?_ h
    rintro x ⟨hx, hne⟩
    refine ⟨hx, fun he => hne ?_⟩
    change f x = -F x at he
    change -f x = F x
    rw [he, neg_neg]

private theorem reflective_flux {n : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x z ξ : Fin n → ℝ) : dot (conjugateField a x (-z)) ξ = -dot (a x z) ξ := by
  simp [conjugateField, dot, Finset.sum_neg_distrib]

/-- `lem:trunc#reflection`: the same bound, negated data and exchanged sources for the reflected
pair. -/
theorem lem_trunc.reflection {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) :
    IsCaratheodory Ω (conjugateField a) ∧
    SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (conjugateField a) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), conjugateField a x 0 = 0) ∧
    -- (ts5): `(a⁻, -ū)` satisfies (T) with the same `M₀`
    (Integrable (fun x => -u x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk (-u x)) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
          Integrable (fun x => dot
              (conjugateField a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          |∫ x in (Ω : Set (Fin n → ℝ)), dot
              (conjugateField a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
            M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) ∧
    -- (ts5): its measures are `-m_k`
    (∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (-(m k)).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (-u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (conjugateField a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(-(m k))) ∧
    -- (ts5): `-μ` in `(eq:T-mu)` for the pair
    (∀ (G : (Fin n → ℝ) → Fin n → ℝ) (μ : SignedMeasure ↥(P.carrier Ω)),
      (∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) →
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (conjugateField a x (-G x))
            (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (-μ).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (conjugateField a x (-G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(-μ)) ∧
    -- (ts5): the representative `-ū̃`, `-m_*` and `β_k^∓`
    (∀ ut : (Fin n → ℝ) → ℝ, Measurable ut →
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (-u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (-ut x))) ∧
      ∀ mstar : SignedMeasure ↥(P.carrier Ω),
        (∀ k : ℝ, 0 < k →
          (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
            mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) →
      ∀ k : ℝ, 0 < k →
        (-(m k)).restrict {x | |-ut (x : Fin n → ℝ)| < k} =
          (-mstar).restrict {x | |-ut (x : Fin n → ℝ)| < k} ∧
        (-(m k)).restrict {x | k ≤ -ut (x : Fin n → ℝ)} =
          -(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k} ∧
        -(-(m k)).restrict {x | -ut (x : Fin n → ℝ) ≤ -k} =
          (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}) := by
  obtain ⟨ha', hgrowth', ha0'⟩ :=
    (eq_a0.calculus Ω p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0).2.2
  refine ⟨ha', hgrowth', ha0', ⟨_hu.neg, ?_⟩, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨w, hw, hbound⟩ := _hT k hk
    refine ⟨-w, ?_, ?_⟩
    · change (-(w : SobolevSpace Ω p)).value =ᵐ[_] _
      filter_upwards [hw, reflective_value_neg (w : SobolevSpace Ω p)] with x hx hneg
      rw [hneg, hx, reflective_trunc_neg]
    · intro φ hφ
      obtain ⟨hi, h⟩ := hbound φ hφ
      have heq : (fun x => dot (conjugateField a x
            (WithLp.ofLp ((-(w : SobolevSpace Ω p)).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => -dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
        filter_upwards [reflective_grad_neg (w : SobolevSpace Ω p)] with x hx
        rw [hx, reflective_flux]
      refine ⟨hi.neg.congr heq.symm, ?_⟩
      calc
        _ = |-(∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)))| := by
          congr 1
          exact (integral_congr_ae heq).trans (integral_neg _)
        _ ≤ _ := by rwa [abs_neg]
  · intro k hk φ hφ
    obtain ⟨hi, h⟩ := _hm k hk φ hφ
    refine ⟨?_, ?_⟩
    · simpa only [VectorMeasure.Integrable, VectorMeasure.variation_neg] using hi
    · intro w hw
      have hw' : (-w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => trunc k hk (u x) := by
        filter_upwards [hw, reflective_value_neg w] with x hx hneg
        rw [hneg, hx, reflective_trunc_neg, neg_neg]
      have heq : (fun x => dot (conjugateField a x (WithLp.ofLp (w.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => -dot (a x (WithLp.ofLp ((-w).grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
        filter_upwards [reflective_grad_neg w] with x hx
        rw [hx, ← reflective_flux, neg_neg]
      rw [integral_congr_ae heq, integral_neg, h (-w) hw']
      exact VectorMeasure.integral_neg_vectorMeasure.symm
  · intro G μ hμ φ hφ
    obtain ⟨hi, hμi, he⟩ := hμ φ hφ
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [reflective_flux]
      exact hi.neg
    · simpa only [VectorMeasure.Integrable, VectorMeasure.variation_neg] using hμi
    · simp_rw [reflective_flux, integral_neg, he]
      exact VectorMeasure.integral_neg_vectorMeasure.symm
  · intro ut _ hrep
    refine ⟨?_, ?_⟩
    · intro k hk w hw
      have hw' : (-w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => trunc k hk (u x) := by
        filter_upwards [hw, reflective_value_neg w] with x hx hneg
        rw [hneg, hx, reflective_trunc_neg, neg_neg]
      simpa only [neg_neg, reflective_trunc_neg] using reflective_rep_neg (hrep k hk (-w) hw')
    · intro mstar hstar k hk
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [abs_neg, VectorMeasure.restrict_neg, hstar k hk]
      · rw [VectorMeasure.restrict_neg]
        congr 2
        ext x
        change k ≤ -ut x ↔ ut x ≤ -k
        constructor <;> intro h <;> linarith
      · rw [VectorMeasure.restrict_neg, neg_neg]
        congr 1
        ext x
        change -ut x ≤ -k ↔ k ≤ ut x
        constructor <;> intro h <;> linarith

end PLaplace.Paper

end
