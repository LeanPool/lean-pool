/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Lift2
public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual

/-! # Shifted: Energy -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

local notation "vol[" Ω "]" => volume.restrict (Ω : Set (Fin _ → ℝ))

private theorem shifted_gradient_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : ∀ (k : ℝ) (hk : 0 < k), ∃ T : SobolevSpace Ω p,
      T.value =ᵐ[vol[Ω]] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (T.grad x)) =ᵐ[vol[Ω]] {x | |v x| < k}.indicator G)
    (hH : ∀ (k : ℝ) (hk : 0 < k), ∃ T : SobolevSpace Ω p,
      T.value =ᵐ[vol[Ω]] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (T.grad x)) =ᵐ[vol[Ω]] {x | |v x| < k}.indicator H) :
    G =ᵐ[vol[Ω]] H := by
  let k : ℕ → ℝ := fun j => (j : ℝ) + 1
  have heq (j : ℕ) : {x | |v x| < k j}.indicator G =ᵐ[vol[Ω]]
      {x | |v x| < k j}.indicator H := by
    have hj : 0 < k j := Nat.cast_add_one_pos j
    obtain ⟨T, hTv, hTg⟩ := hG _ hj
    obtain ⟨W, hWv, hWg⟩ := hH _ hj
    exact hTg.symm.trans ((sobolev_ofLp_grad_ae_eq (hTv.trans hWv.symm)).trans hWg)
  filter_upwards [ae_all_iff.2 heq] with x hx
  obtain ⟨j, hj⟩ := exists_nat_gt |v x|
  have hm : x ∈ {y | |v y| < k j} := by dsimp [k]; linarith
  simpa only [Set.indicator_of_mem hm] using hx j

/-- `lem:shifted#energy`. At each positive integer
height, the shifted truncation equation holds for bounded zero-trace tests and every quasi
continuous representative. The level datum is an energy measure, its pairing gives the shifted
equation for all zero-trace tests, and adding the lift gives the original energy equation with
trace `g`. -/
theorem lem_shifted.energy {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (u₀ : SobolevSpace Ω p) (hu₀g : Submodule.Quotient.mk u₀ = g)
    (hu₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) vol[Ω] ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = ℒ φ)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hshift : IsEnergyLiftShift a u₀ a₀)
    (v : (Fin n → ℝ) → ℝ) (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (vt : (Fin n → ℝ) → EReal)
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hdec : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hrep : DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
      Ω hΩb p (by linarith) v G vt)
    (βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hlaws : DMOP.LevelLaws (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
      Ω hΩb p (by linarith) a₀ μd μp μm v G vt βp βm)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : ∀ m : ℕ, α m =
      μd.restrict {x | ((-(m : ℝ) : ℝ) : EReal) < vt (x : Fin n → ℝ) ∧
        vt (x : Fin n → ℝ) < ((m : ℝ) : EReal)} +
      (βp (m : ℝ) : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
      (βm (m : ℝ) : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure)
    (Us : ℕ → SobolevSpace Ω p)
    (hUs : ∀ (m : ℕ) (hm : 0 < m), (Us m).value =ᵐ[vol[Ω]]
      fun x => u₀.value x + trunc (m : ℝ) (Nat.cast_pos.mpr hm) (v x)) :
    ∀ m : ℕ, 0 < m →
      let T := Us m - u₀
      (∀ w : ↥(Problem.dirichlet.testSubmodule Ω p),
        MemLp (w : SobolevSpace Ω p).value ⊤ vol[Ω] →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[vol[Ω]] (w : SobolevSpace Ω p).value →
          Integrable (fun x => dot (a₀ x (WithLp.ofLp (T.grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) vol[Ω] ∧
          (α m).Integrable (fun x => wt (x : Fin n → ℝ)) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (a₀ x (WithLp.ofLp (T.grad x))) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
            ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(α m)) ∧
      IsEnergyMeasure Problem.dirichlet Ω hΩb p (α m) ∧
      (∃ L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p (α m) L ∧
        ∀ w : ↥(Problem.dirichlet.testSubmodule Ω p),
          Integrable (fun x => dot (a₀ x (WithLp.ofLp (T.grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) vol[Ω] ∧
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a₀ x (WithLp.ofLp (T.grad x))) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
              L w) ∧
      IsEnergyDirichletSolution Ω hΩb hΩL p a (α m) ℒ g (Us m) := by
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp₁ : 1 < p := by linarith
  obtain ⟨ha₀, ⟨ν, Λ, κ, hν, hνΛ, hκ, hfield⟩, -, G₀, _, _, _, _, htr₀, hmom₀, -⟩ := hv
  have htr := hrep.2.2.2.2
  have hGG₀ : G =ᵐ[vol[Ω]] G₀ := shifted_gradient_ae_eq
    (fun k hk => by
      obtain ⟨T, -, hval, hgrad, -⟩ := htr k hk
      exact ⟨T, hval, hgrad⟩)
    (fun k hk => by
      obtain ⟨T, -, hval, hgrad⟩ := htr₀ k hk
      exact ⟨T, hval, hgrad⟩)
  have hmom (q : ℝ) (hq : 1 ≤ q) (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) :
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q) vol[Ω] :=
    (hmom₀ q hq hqn).ae_eq (hGG₀.symm.mono fun _ hx => by rw [hx])
  intro m hm
  let k : ℝ := m
  have hk : 0 < k := Nat.cast_pos.mpr hm
  obtain ⟨T, hT, hTv, -, -⟩ := htr k hk
  have hUv : (Us m).value =ᵐ[vol[Ω]] (u₀ + T).value := by
    have hadd : (u₀ + T).value = u₀.value + T.value := rfl
    filter_upwards [hUs m hm, hTv, hadd ▸ Lp.coeFn_add u₀.value T.value] with x hx ht haddx
    rw [hx, haddx, Pi.add_apply, ht]
  have hU : Us m = u₀ + T := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    exact Prod.ext (Lp.ext hUv) (Lp.ext (sobolev_grad_ae_eq hUv))
  have hsub : Us m - u₀ = T := by rw [hU]; abel
  dsimp only
  rw [hsub]
  obtain ⟨L, _, hL, hbounded⟩ := DMOP.levelDatum_in_dual hn Ω hΩb p hp₁ hpn.le a₀ ν Λ κ
    ha₀ hν (hν.trans_le hνΛ) hκ hfield μ μd μp μm hdec hrep hmom βp βm hlaws k hk T hT hTv
  have hbounded' (w : zeroTraceSubspace Ω p)
      (hw : MemLp (w : SobolevSpace Ω p).value ⊤ vol[Ω])
      (wt : (Fin n → ℝ) → ℝ) (hwt : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt)
      (hwtae : wt =ᵐ[vol[Ω]] (w : SobolevSpace Ω p).value) :
      (α m).Integrable (fun x => wt (x : Fin n → ℝ)) ∧
      L w = ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(α m) := by
    rw [hα m]
    exact hbounded w hw wt hwt hwtae
  have hpair : IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p (α m) L := by
    intro φ hφ
    obtain ⟨hdiff, hcomp, hsupp⟩ := hφ
    obtain ⟨w, hw, -⟩ := exists_zeroTrace_test (Ω := Ω) (p := p) hdiff hcomp hsupp
    have hφb : MemLp φ ⊤ vol[Ω] := (hdiff.continuous.memLp_of_hasCompactSupport hcomp).restrict _
    obtain ⟨hi, heq⟩ := hbounded' w (hφb.ae_eq hw.symm) φ
      (isQuasiContinuousOn_of_continuous hp₁ _ hdiff.continuous) hw.symm
    exact ⟨w, hw, hi, heq⟩
  refine ⟨?_, ?_, ⟨L, hpair, fun w => ⟨(hL w).1, (hL w).2.symm⟩⟩, ?_⟩
  · intro w hw wt hwt hwtae
    obtain ⟨hint, heq⟩ := hbounded' w hw wt hwt hwtae
    exact ⟨(hL w).1, hint, (hL w).2.symm.trans heq⟩
  · let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
    let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
    have hbound : ∃ C : ℝ, 0 < C ∧ ∀ w : zeroTraceSubspace Ω p, ‖L w‖ ≤ C * ‖w‖ :=
      @ContinuousLinearMap.bound ℝ ℝ ↥(zeroTraceSubspace Ω p) ℝ
        iN.toSeminormedAddCommGroup _ _ _ iS _ _ _ L
    obtain ⟨C, -, hC⟩ := hbound
    refine ⟨C, fun φ hφ => ?_⟩
    obtain ⟨w, hw, hint, heq⟩ := hpair φ hφ
    refine ⟨w, hw, hint, ?_⟩
    rw [← heq, ← Real.norm_eq_abs]
    exact hC w
  · have hTzero : Submodule.Quotient.mk T = (0 : TraceSpace Ω hΩb hΩL p) :=
      (Submodule.Quotient.mk_eq_zero (zeroTraceSubspace Ω p)).mpr hT
    refine ⟨⟨L, hpair, fun w => ?_⟩, by rw [hU, Submodule.Quotient.mk_add, hu₀g, hTzero, add_zero]⟩
    have hadd : (Us m).grad = u₀.grad + T.grad := hU ▸ rfl
    have hs := hshift (fun x => WithLp.ofLp (u₀.grad x)) EventuallyEq.rfl
    have heq : (fun x => dot (a x (WithLp.ofLp ((Us m).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) =ᵐ[vol[Ω]]
        (fun x => dot (a₀ x (WithLp.ofLp (T.grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) +
          dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) := by
      rw [hadd]
      filter_upwards [Lp.coeFn_add u₀.grad T.grad, hs] with x hx hxs
      rw [hx, Pi.add_apply, WithLp.ofLp_add, hxs, dot_sub_left, sub_add_cancel]
    refine ⟨((hL w).1.add (hu₀ w).1).congr heq.symm, ?_⟩
    exact (integral_congr_ae heq).trans
      ((integral_add (hL w).1 (hu₀ w).1).trans (congrArg₂ (· + ·) (hL w).2.symm (hu₀ w).2))

end PLaplace.Paper
