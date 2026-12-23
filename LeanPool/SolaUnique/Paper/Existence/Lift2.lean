/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergySolutions

/-!
# lift2: the Dirichlet energy lift and shifted field

The measure is decomposed on the interior carrier. The lift solves the energy problem with the
prescribed trace and dual load. Its gradient determines the shifted field almost everywhere,
simultaneously for all gradient arguments.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- The shift of Section 8.3, simultaneously in every gradient argument and for every representative
of the lift gradient. -/
@[expose] def IsEnergyLiftShift {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : SobolevSpace Ω p)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ D₀ : (Fin n → ℝ) → (Fin n → ℝ),
    D₀ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => WithLp.ofLp (u₀.grad x)) →
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      a₀ x z = a x (D₀ x + z) - a x (D₀ x)

private theorem existsUnique_energyLift {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (g : TraceSpace Ω hΩb hΩL p) (L : StrongDual ℝ (zeroTraceSubspace Ω p)) :
    ∃! u₀ : SobolevSpace Ω p, Submodule.Quotient.mk u₀ = g ∧
      ∀ φ : zeroTraceSubspace Ω p,
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          L φ := by
  classical
  have hp₁ : 1 < p := by linarith
  have hn : 1 ≤ n := by
    have hn' : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast hn'
  have hΛ : 0 < Λ := hν.trans hνΛ
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hconst : MemLp (fun _ : Fin n → ℝ => Λ) (ENNReal.ofReal (p / (p - 1))) m :=
    memLp_const Λ
  have hgrow : ∀ᵐ x ∂m, 0 ≤ Λ ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * len z ^ (p - 1) + Λ := by
    filter_upwards [hgrowth] with x hx
    refine ⟨hΛ.le, fun z => ?_⟩
    simpa only [mul_add, mul_one, add_comm] using (hx z z z).1
  obtain ⟨G, hG⟩ := Submodule.Quotient.mk_surjective _ g
  choose B hB using fun T : SobolevSpace Ω p =>
    exists_dual_of_flux hp₁ ha hΛ hconst hgrow T
  -- Subtract the flux of the trace representative to obtain coercivity on zero-trace functions.
  let DG : (Fin n → ℝ) → (Fin n → ℝ) := fun x => WithLp.ofLp (G.grad x)
  let b := fun x (z : Fin n → ℝ) => a x (DG x + z) - a x (DG x)
  let A := fun w : zeroTraceSubspace Ω p => B (G + (w : SobolevSpace Ω p)) - B G
  have hA (w φ : zeroTraceSubspace Ω p) :
      Integrable (fun x => dot (b x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) m ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (b x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = A w φ := by
    have hgrad : (G + (w : SobolevSpace Ω p)).grad = G.grad + (w : SobolevSpace Ω p).grad :=
      rfl
    have heq : (fun x => dot (a x (WithLp.ofLp ((G + (w : SobolevSpace Ω p)).grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) -
          dot (a x (DG x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        =ᵐ[m] (fun x => dot (b x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) := by
      filter_upwards [Lp.coeFn_add G.grad (w : SobolevSpace Ω p).grad] with x hx
      rw [hgrad, hx, Pi.add_apply, WithLp.ofLp_add, ← dot_sub_left]
    obtain ⟨hi, hI⟩ := hB (G + (w : SobolevSpace Ω p)) φ
    obtain ⟨hj, hJ⟩ := hB G φ
    refine ⟨(hi.sub hj).congr heq, ?_⟩
    rw [integral_congr_ae heq.symm, integral_sub hi hj, hI, hJ]
    rfl
  have hmono : ∀ᵐ x ∂m, ∀ z y : Fin n → ℝ, z ≠ y →
      0 < dot (b x z - b x y) (z - y) := by
    filter_upwards [hgrowth] with x hx z y hzy
    have hlen : 0 < len (z - y) := by
      rw [len_eq_euclideanNorm, norm_pos_iff]
      exact fun he => (sub_ne_zero.mpr hzy) (WithLp.toLp_injective 2 he)
    have h := (hx 0 (DG x + z) (DG x + y)).2
    rw [show DG x + z - (DG x + y) = z - y by abel] at h
    have hb : b x z - b x y = a x (DG x + z) - a x (DG x + y) :=
      sub_sub_sub_cancel_right _ _ _
    rw [hb]
    exact (mul_pos hν (Real.rpow_pos_of_pos hlen _)).trans_le h
  have hhemi (u v w : zeroTraceSubspace Ω p) :
      Continuous fun t : ℝ => A (u + t • v) w := by
    have hc := continuous_flux_pairing_along_line hp₁ ha hΛ hconst hgrow
      (G + (u : SobolevSpace Ω p)).grad (v : SobolevSpace Ω p).grad
      (w : SobolevSpace Ω p).grad
    convert hc.sub (continuous_const (y := B G w)) using 1
    funext t
    change B (G + ((u + t • v : zeroTraceSubspace Ω p) : SobolevSpace Ω p)) w -
      B G w = _
    rw [← (hB _ w).2]
    congr 1
    apply integral_congr_ae
    have hgrad : (G + ((u + t • v : zeroTraceSubspace Ω p) : SobolevSpace Ω p)).grad =
        (G + (u : SobolevSpace Ω p)).grad + t • (v : SobolevSpace Ω p).grad := by
      change G.grad + ((u : SobolevSpace Ω p).grad + t • (v : SobolevSpace Ω p).grad) = _
      exact (add_assoc _ _ _).symm
    rw [hgrad]
    filter_upwards [Lp.coeFn_add (G + (u : SobolevSpace Ω p)).grad
        (t • (v : SobolevSpace Ω p).grad), Lp.coeFn_smul t (v : SobolevSpace Ω p).grad]
      with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  have hcoer : ∀ᵐ x ∂m, ∀ z : Fin n → ℝ,
      ν * len z ^ p - (fun _ => (0 : ℝ)) x ≤ dot (b x z) z := by
    filter_upwards [hgrowth] with x hx z
    have h := (hx 0 (DG x + z) (DG x)).2
    rw [show DG x + z - DG x = z by abel] at h
    simpa only [sub_zero, b] using h
  obtain ⟨K, hK₀, hK⟩ := DMOP.DE1_norm_le_grad hn Ω hΩb p
  have hcoercive := exists_coercive_radius hp₁ hK₀ hν
    (le_of_eq (integral_zero _ _).symm) (fun w => A w w)
    (fun w : zeroTraceSubspace Ω p => ‖(w : SobolevSpace Ω p).grad‖) hK
    (flux_dual_apply_self_lower_bound A hA (integrable_zero _ _ _) hcoer)
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  obtain ⟨w, hw, huniq⟩ := existsUnique_of_strict_monotone_hemicontinuous
    (reflexive_w1pZero Ω p hp₁) A (DMOP.DE1_strictMono A hA hmono hn hΩb)
    hhemi hcoercive (L - B G)
  have heq : B (G + (w : SobolevSpace Ω p)) = L := sub_left_inj.mp hw
  have hw₀ : Submodule.Quotient.mk (w : SobolevSpace Ω p) = (0 : TraceSpace Ω hΩb hΩL p) :=
    (Submodule.Quotient.mk_eq_zero (zeroTraceSubspace Ω p)).mpr w.property
  refine ⟨G + (w : SobolevSpace Ω p), ⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.Quotient.mk_add, hG, hw₀, add_zero]
  · intro φ
    exact ⟨(hB _ φ).1, (hB _ φ).2.trans (DFunLike.congr_fun heq φ)⟩
  rintro U ⟨hU, hEq⟩
  let v : zeroTraceSubspace Ω p :=
    ⟨U - G, (Submodule.Quotient.eq (zeroTraceSubspace Ω p)).mp (hU.trans hG.symm)⟩
  have hv : G + (v : SobolevSpace Ω p) = U := by
    change G + (U - G) = U
    abel
  have hBU : B U = L := ContinuousLinearMap.ext fun φ => (hB U φ).2.symm.trans (hEq φ).2
  have hvEq : A v = L - B G :=
    congrArg (fun F : StrongDual ℝ (zeroTraceSubspace Ω p) => F - B G)
      ((congrArg B hv).trans hBU)
  have hvw := huniq v hvEq
  exact hv.symm.trans (congrArg (fun z : zeroTraceSubspace Ω p => G + (z : SobolevSpace Ω p)) hvw)

/-- `lift2`. The Dirichlet data determine the capacitary decomposition and the
unique energy lift. The lift admits the shifted field of Section 8.3. -/
theorem exists_dirichletEnergyLiftShift {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) :
    (∃! d : SignedMeasure ↥(Problem.dirichlet.carrier Ω) ×
        FiniteMeasure ↥(Problem.dirichlet.carrier Ω) × FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
      IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ d.1 d.2.1 d.2.2) ∧
    ∃! u₀ : SobolevSpace Ω p, Submodule.Quotient.mk u₀ = g ∧
      (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          ℒ φ) ∧
      ∃ a₀, IsEnergyLiftShift a u₀ a₀ := by
  have hn : 2 ≤ n := by
    have hn' : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast hn'
  refine ⟨DMOP.existsUnique_capSplit hn Ω hΩb p (by linarith) μ, ?_⟩
  obtain ⟨u₀, ⟨htr, heq⟩, huniq⟩ := existsUnique_energyLift Ω hΩb hΩL p hp hpn ν Λ hν hνΛ
    a ha hgrowth g ℒ
  refine ⟨u₀, ⟨htr, heq, ?_⟩, fun U hU => huniq U ⟨hU.1, hU.2.1⟩⟩
  refine ⟨fun x z => a x (WithLp.ofLp (u₀.grad x) + z) - a x (WithLp.ofLp (u₀.grad x)), ?_⟩
  intro D₀ hD₀
  filter_upwards [hD₀] with x hx z
  rw [hx]

end PLaplace.Paper

end
