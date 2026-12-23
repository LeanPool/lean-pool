/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.Trunc
public import LeanPool.SolaUnique.Frozen.Solution.HasTruncatedTraces

import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace

/-! # Tcor: Regularity -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `Tcor#regularity`: under (T),
`ū` satisfies (R1) and (R2), and its truncations have zero Dirichlet trace. -/
theorem Tcor.regularity {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (u : (Fin n → ℝ) → ℝ)
    (hT : HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    (μ : SignedMeasure ↥(P.carrier Ω))
    (_hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) :
    AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) ∧
    (∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
    (∃ ut : (Fin n → ℝ) → ℝ, Measurable ut ∧
      ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) ∧
    (P = Problem.dirichlet → HasTruncatedTraces Ω hΩb hΩL p u 0) := by
  obtain ⟨hu, M₀, hT⟩ := hT
  obtain ⟨⟨m, hm⟩, _, _⟩ :=
    eq_T_eq P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u hu M₀ hT
  obtain ⟨_, H, hSob, _, hH, _, hrep, _⟩ :=
    lem_trunc P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u hu M₀ hT m hm
  have hGH : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
    have hh (j : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        |u x| < (j : ℝ) + 1 → G x = H x := by
      have hj : 0 < (j : ℝ) + 1 := by positivity
      obtain ⟨w, hw, _⟩ := hT ((j : ℝ) + 1) hj
      filter_upwards [(hG _ hj w hw).symm.trans (hH _ hj w hw)] with x he hx
      simpa only [ite_eq_left hx] using he
    filter_upwards [ae_all_iff.2 hh] with x hx
    obtain ⟨j, hj⟩ := exists_nat_gt |u x|
    exact hx j (by linarith)
  refine ⟨hu.aemeasurable, ?_, ?_, hrep, ?_⟩
  · intro s hs hss
    obtain ⟨hv, hMem, hWeak⟩ := hSob s hs hss
    exact ⟨hv, hMem.ae_eq hGH.symm, hasWeakGradient_congr_ae hWeak Filter.EventuallyEq.rfl hGH.symm⟩
  · intro k hk
    obtain ⟨w, hw, _⟩ := hT k hk
    exact ⟨w, hw⟩
  · rintro rfl k hk W hW
    obtain ⟨w, hw, _⟩ := hT k hk
    obtain ⟨z, hz⟩ := (exists_truncation k hk W).exists
    have hz0 : z ∈ zeroTraceSubspace Ω p :=
      truncW_mem_zero k hk ((Submodule.Quotient.mk_eq_zero _).1 hW) hz
    let w₀ : zeroTraceSubspace Ω p := ⟨w, w.property⟩
    refine ⟨w₀ - ⟨z, hz0⟩, ?_⟩
    change ⇑((w : SobolevSpace Ω p) - z).value =ᵐ[_] _
    change ⇑((w : SobolevSpace Ω p).value - z.value) =ᵐ[_] _
    filter_upwards [Lp.coeFn_sub (w : SobolevSpace Ω p).value z.value, hw, hz.1]
      with x hsub hx hzx
    rw [hsub, Pi.sub_apply, hx, hzx]

end PLaplace.Paper

end
