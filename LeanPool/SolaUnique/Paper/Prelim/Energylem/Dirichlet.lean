/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import Mathlib.Analysis.Normed.Module.Dual
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergySolutions
import LeanPool.SolaUnique.Paper.Prelim.Coercive.FluxContinuity
import Mathlib.MeasureTheory.Function.Holder

/-! # Energylem: Dirichlet -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace Ω p
local notation "V" => ((zeroTraceSubspace Ω p) : Type _)
local notation "mΩ" => volume.restrict (Ω : Set (Fin n → ℝ))
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => ENNReal.ofReal p
local notation "Q" => ENNReal.ofReal (p / (p - 1))

/-- The Hölder pairing after composition with the test gradient gives a dual-valued
continuous operator once the flux has been constructed in the conjugate Lebesgue space. -/
private theorem exists_energy_operator
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) :
    ∃ B : W → StrongDual ℝ V, Continuous B ∧
      (∀ R : ℝ, ∃ M : ℝ, ∀ U : W, ‖U‖ ≤ R → ‖B U‖ ≤ M) ∧
      ∀ (U : W) (φ : V),
        let f := fun x => dot (a x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mΩ ∧ ∫ x, f x ∂mΩ = B U φ := by
  have hp₁ : 1 < p := by linarith
  have hs : 0 < p - 1 := by linarith
  have hΛ : 0 ≤ Λ := (hν.trans hνΛ).le
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.2 ((one_le_div hs).2 (by linarith))⟩
  let : ENNReal.HolderConjugate Q P := (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let grad : W →L[ℝ] Lp E P mΩ :=
    (WithLp.sndL P ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL
  let grad₀ : V →L[ℝ] Lp E P mΩ := grad.comp (zeroTraceSubspace Ω p).subtypeL
  let flux (U : W) := fun x => WithLp.toLp 2 (a x (WithLp.ofLp (U.grad x)))
  have hgrow : ∀ᵐ x ∂mΩ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hg] with x hx z
    exact (hx z z z).1
  have hflux (U : W) : MemLp (flux U) Q mΩ :=
    memLp_flux hp₁ ha.1 ha.2 (memLp_const (1 : ℝ)) hgrow (Lp.memLp U.grad)
  let N (U : W) : Lp E Q mΩ := (hflux U).toLp (flux U)
  have hN : Continuous N := by
    rw [continuous_iff_seqContinuous]
    intro Uj U hU
    let ξj := fun j x => WithLp.ofLp ((Uj j).grad x)
    let ξ := fun x => WithLp.ofLp (U.grad x)
    have hgrad : Tendsto (fun j => (Uj j).grad) atTop (𝓝 U.grad) :=
      (grad.continuous.tendsto U).comp hU
    have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hgrad
    have h := (lem_coercive.flux_continuity p hp hpn ν Λ hν hνΛ Ω a ha hg p
      (by linarith) Ω Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet
      hΩb.measure_lt_top ξj ξ (fun j => Lp.memLp (Uj j).grad)
      (Lp.memLp U.grad) hconv).2.2
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun j => hflux (Uj j)) _ (hflux U)).2 h
  let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hip (x y : E) : ip x y = dot (WithLp.ofLp x) (WithLp.ofLp y) := by
    rw [show ip x y = inner ℝ x y from rfl, PiLp.inner_apply]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  let iV : NormedAddCommGroup V := inferInstance
  let iS : NormedSpace ℝ V := inferInstance
  let iP : NormedAddCommGroup (Lp E P mΩ) := inferInstance
  let iPS : NormedSpace ℝ (Lp E P mΩ) := inferInstance
  let iD : NormedAddCommGroup (StrongDual ℝ V) := inferInstanceAs (NormedAddCommGroup (V →L[ℝ] ℝ))
  let iDS : NormedSpace ℝ (StrongDual ℝ V) := inferInstanceAs (NormedSpace ℝ (V →L[ℝ] ℝ))
  let precompose : (Lp E P mΩ →L[ℝ] ℝ) →L[ℝ] StrongDual ℝ V :=
    (ContinuousLinearMap.compL ℝ V (Lp E P mΩ) ℝ).flip grad₀
  let pairing : Lp E Q mΩ →L[ℝ] StrongDual ℝ V :=
    precompose.comp (ip.lpPairing mΩ Q P)
  refine ⟨fun U => pairing (N U), pairing.continuous.comp hN, ?_, ?_⟩
  · intro R
    let c := eLpNorm (fun _ : Fin n → ℝ => (1 : ℝ)) Q mΩ
    let d := ENNReal.ofReal Λ * (c + ENNReal.ofReal (‖grad‖ * max R 0) ^ (p - 1))
    have hc : c ≠ ⊤ := (memLp_const (μ := mΩ) (p := Q) (1 : ℝ)).eLpNorm_ne_top
    have hd : d ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hc, (ENNReal.rpow_lt_top_of_nonneg hs.le
          ENNReal.ofReal_ne_top).ne⟩)
    have hQprod : Q * ENNReal.ofReal (p - 1) = P := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hs.ne']
    refine ⟨‖pairing‖ * d.toReal, fun U hU => ?_⟩
    change ‖pairing (N U)‖ ≤ _
    have hPair := @ContinuousLinearMap.le_opNorm ℝ ℝ (Lp E Q mΩ) (StrongDual ℝ V)
      _ _ _ _ _ iDS _ _ pairing (N U)
    refine hPair.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (@ContinuousLinearMap.opNorm_nonneg ℝ ℝ (Lp E Q mΩ)
        (StrongDual ℝ V) _ _ _ _ _ iDS _ pairing)
    rw [Lp.norm_def, eLpNorm_congr_ae (hflux U).coeFn_toLp]
    apply ENNReal.toReal_mono hd
    have hpoint : ∀ᵐ x ∂mΩ, ‖flux U x‖ ≤ ‖Λ * (1 + ‖U.grad x‖ ^ (p - 1))‖ := by
      filter_upwards [hgrow] with x hx
      rw [show ‖flux U x‖ = len (a x (WithLp.ofLp (U.grad x))) from norm_ofLp_eq_len _,
        Real.norm_of_nonneg (by positivity)]
      simpa only [← norm_ofLp_eq_len] using hx (WithLp.ofLp (U.grad x))
    calc
      eLpNorm (flux U) Q mΩ ≤
          eLpNorm (Λ • ((fun _ => (1 : ℝ)) + fun x => ‖U.grad x‖ ^ (p - 1))) Q mΩ :=
        eLpNorm_mono_ae (hflux U).aestronglyMeasurable hpoint
      _ ≤ ENNReal.ofReal Λ * (c + (eLpNorm (⇑U.grad) P mΩ) ^ (p - 1)) := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hΛ]
        gcongr
        have h := eLpNorm_add_le (f := fun _ => (1 : ℝ))
          (g := fun x => ‖U.grad x‖ ^ (p - 1)) (μ := mΩ) (p := Q) Fact.out
        rwa [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable _) hs, hQprod] at h
      _ ≤ d := by
        have hDU : ‖U.grad‖ ≤ ‖grad‖ * max R 0 :=
          (grad.le_opNorm U).trans (mul_le_mul_of_nonneg_left
            (hU.trans (le_max_left _ _)) (ContinuousLinearMap.opNorm_nonneg grad))
        rw [← Lp.eNorm_def, ← ofReal_norm]
        unfold d
        gcongr
  · intro U φ
    have heq : (fun x => ip (flux U x) (grad₀ φ x)) =
        fun x => dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : W).grad x)) := by
      funext x
      exact hip _ _
    constructor
    · rw [← heq]
      exact memLp_one_iff_integrable.1 (ip.memLp_of_bilin 1 (hflux U) (Lp.memLp (grad₀ φ)))
    · change _ = ip.lpPairing mΩ Q P (N U) (grad₀ φ)
      rw [ip.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [(hflux U).coeFn_toLp] with x hx
      change _ = ip (N U x) (grad₀ φ x)
      rw [hx, hip]
      rfl

/-- Strong monotonicity controls both the difference pairing and the radial growth.
Subtracting the functional at zero gives the coercive lower bound for the difference. -/
private theorem lifted_monotone_surjective
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp₁ : 1 < p) (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} (hν : 0 < ν)
    (hνΛ : ν < Λ) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (G : W) (A : V → StrongDual ℝ V) (F : StrongDual ℝ V)
    (hA : ∀ w φ : V,
      let f := fun x => dot
        (a x (WithLp.ofLp (G.grad x) + WithLp.ofLp ((w : W).grad x)))
        (WithLp.ofLp ((φ : W).grad x))
      Integrable f mΩ ∧ ∫ x, f x ∂mΩ = A w φ)
    (hc : Continuous A) :
    (∀ u v : V, u ≠ v → 0 < (A u - A v) (u - v)) ∧
    (∀ b : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ w : V, R ≤ ‖w‖ → b ≤ A w w / ‖w‖) ∧
    (∃! w : V, A w = F) := by
  let iV : NormedAddCommGroup V := inferInstance
  let iS : NormedSpace ℝ V := inferInstance
  have hn : 1 ≤ n := by
    exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  obtain ⟨K, hK₀, hK⟩ := DMOP.DE1_norm_le_grad hn Ω hΩb p
  have hmono (u v : V) :
      ν * ‖((u - v : V) : W).grad‖ ^ p ≤ (A u - A v) (u - v) := by
    let z : V := u - v
    let b := fun x (ξ : Fin n → ℝ) => a x (WithLp.ofLp (G.grad x) + ξ)
    obtain ⟨hi, hI⟩ := integral_fluxDefect_eq_dual_sub b (A v) (A u) v u
      (hA v) (hA u)
    rw [← hI, ← integral_Lp_norm_rpow, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_rpow _).const_mul ν) hi ?_
    have hd : (z : W).grad = (u : W).grad - (v : W).grad := rfl
    have hdz : ⇑(z : W).grad =ᵐ[mΩ] fun x => (u : W).grad x - (v : W).grad x := by
      rw [hd]
      exact Lp.coeFn_sub _ _
    filter_upwards [hdz, hg] with x hx hgx
    let ξ := WithLp.ofLp ((u : W).grad x)
    let η := WithLp.ofLp ((v : W).grad x)
    let γ := WithLp.ofLp (G.grad x)
    have hh := (hgx 0 (γ + ξ) (γ + η)).2
    rw [show γ + ξ - (γ + η) = ξ - η by abel] at hh
    change ν * ‖(z : W).grad x‖ ^ p ≤ dot (b x ξ - b x η) (ξ - η)
    rw [norm_ofLp_eq_len, hx, WithLp.ofLp_sub]
    exact hh
  have hstrict (u v : V) (hne : u ≠ v) : 0 < (A u - A v) (u - v) := by
    have hz : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hgrad : 0 < ‖((u - v : V) : W).grad‖ := by
      have h := hK (u - v)
      by_contra! hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hK₀.le hle]
    exact (mul_pos hν (Real.rpow_pos_of_pos hgrad _)).trans_le (hmono u v)
  have hlow (w : V) : ν * ‖(w : W).grad‖ ^ p - 0 ≤ (A w - A 0) w := by
    simpa only [sub_zero] using hmono w 0
  have hco (b : ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ w : V, R ≤ ‖w‖ → b ≤ A w w / ‖w‖ := by
    obtain ⟨R, hR, hRb⟩ := exists_coercive_radius hp₁ hK₀ hν (le_refl (0 : ℝ))
      (fun w => (A w - A 0) w) (fun w => ‖(w : W).grad‖) hK hlow (b + ‖A 0‖)
    refine ⟨R, hR, fun w hw => ?_⟩
    have hnw := hR.trans_le hw
    have h := (le_div_iff₀ hnw).mp (hRb w hw)
    have hnorm := @ContinuousLinearMap.le_opNorm ℝ ℝ V ℝ _ _ _ _ iS _ _ _ (A 0) w
    rw [Real.norm_eq_abs] at hnorm
    have h₀ : -(‖A 0‖ * ‖w‖) ≤ A 0 w := (neg_le_neg hnorm).trans (neg_abs_le (A 0 w))
    rw [sub_apply] at h
    apply (le_div_iff₀ hnw).2
    linarith [add_mul b ‖A 0‖ ‖w‖]
  have hhemi (u v w : V) : Continuous fun t : ℝ => A (u + t • v) w :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      (hc.comp (continuous_const.add (continuous_id.smul continuous_const)))
  exact ⟨hstrict, hco, existsUnique_of_strict_monotone_hemicontinuous
    (reflexive_w1pZero Ω p hp₁) A hstrict hhemi hco F⟩

/-- The pointwise sum of gradients represents the gradient of the translated Sobolev element. -/
private theorem lifted_pairing
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (B : W → StrongDual ℝ V)
    (hB : ∀ (U : W) (φ : V),
      let f := fun x => dot (a x (WithLp.ofLp (U.grad x)))
        (WithLp.ofLp ((φ : W).grad x))
      Integrable f mΩ ∧ ∫ x, f x ∂mΩ = B U φ)
    (G : W) (w φ : V) :
    let f := fun x => dot
      (a x (WithLp.ofLp (G.grad x) + WithLp.ofLp ((w : W).grad x)))
      (WithLp.ofLp ((φ : W).grad x))
    Integrable f mΩ ∧ ∫ x, f x ∂mΩ = B (G + (w : W)) φ := by
  let f := fun x => dot
    (a x (WithLp.ofLp (G.grad x) + WithLp.ofLp ((w : W).grad x)))
    (WithLp.ofLp ((φ : W).grad x))
  have hf : (fun x => dot (a x (WithLp.ofLp ((G + (w : W)).grad x)))
      (WithLp.ofLp ((φ : W).grad x))) =ᵐ[mΩ] f := by
    change (fun x => dot (a x (WithLp.ofLp ((G.grad + (w : W).grad) x)))
      (WithLp.ofLp ((φ : W).grad x))) =ᵐ[mΩ] f
    filter_upwards [Lp.coeFn_add G.grad (w : W).grad] with x hx
    rw [hx, Pi.add_apply, WithLp.ofLp_add]
  exact ⟨(hB _ φ).1.congr hf, (integral_congr_ae hf.symm).trans (hB _ φ).2⟩

/-- All functions with a given quotient trace are translates of the zero-trace space. -/
private theorem unique_of_trace_lift {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    (B : W → StrongDual ℝ V) (F : StrongDual ℝ V) (g : TraceSpace Ω hΩb hΩL p)
    (solves : W → Prop) (hSolve : ∀ U, solves U ↔ B U = F)
    (hLift : ∀ G : W, ∃! w : V, B (G + (w : W)) = F) :
    ∃! U : W, Submodule.Quotient.mk U = g ∧ solves U := by
  obtain ⟨G, hG⟩ := Submodule.Quotient.mk_surjective _ g
  obtain ⟨w, hw, huniq⟩ := hLift G
  have hw₀ : Submodule.Quotient.mk (w : W) = (0 : TraceSpace Ω hΩb hΩL p) :=
    (Submodule.Quotient.mk_eq_zero _).2 w.property
  refine ⟨G + (w : W), ⟨?_, (hSolve _).2 hw⟩, ?_⟩
  · rw [Submodule.Quotient.mk_add, hG, hw₀, add_zero]
  · rintro U ⟨hU, heq⟩
    let v : V := ⟨U - G, (Submodule.Quotient.eq _).1 (hU.trans hG.symm)⟩
    have hv : G + (v : W) = U := by
      change G + (U - G) = U
      abel
    have hvEq : B (G + (v : W)) = F := (congrArg B hv).trans ((hSolve U).1 heq)
    rw [← hv, huniq v hvEq]

omit [Fact (1 ≤ p)] in
variable (Ω p) in
/-- `energylem#dirichlet`.
For every lift of the prescribed trace, the lifted operator is bounded on bounded sets,
norm-continuous, strictly monotone and coercive. Its solution gives the unique Dirichlet energy
solution. The trace is represented by the quotient by the zero-trace subspace. -/
theorem energylem.dirichlet
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    ∀ (F : StrongDual ℝ V) (g : TraceSpace Ω hΩb hΩL p),
      let solves (U : W) : Prop :=
        ∀ φ : V,
          let f := fun x => dot (a x (WithLp.ofLp (U.grad x)))
            (WithLp.ofLp ((φ : W).grad x))
          Integrable f mΩ ∧ ∫ x, f x ∂mΩ = F φ
      (∀ G : W, Submodule.Quotient.mk G = g →
        ∃ A : V → StrongDual ℝ V,
          (∀ w φ : V,
            let f := fun x => dot
              (a x (WithLp.ofLp (G.grad x) + WithLp.ofLp ((w : W).grad x)))
              (WithLp.ofLp ((φ : W).grad x))
            Integrable f mΩ ∧ ∫ x, f x ∂mΩ = A w φ) ∧
          (∀ R : ℝ, ∃ M : ℝ, ∀ w : V, ‖w‖ ≤ R → ‖A w‖ ≤ M) ∧
          Continuous A ∧
          (∀ u v : V, u ≠ v → 0 < (A u - A v) (u - v)) ∧
          (∀ b : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ w : V, R ≤ ‖w‖ → b ≤ A w w / ‖w‖) ∧
          (∃! w : V, (∀ φ : V, A w φ = F φ) ∧ solves (G + (w : W)))) ∧
      (∃! U : W, Submodule.Quotient.mk U = g ∧ solves U) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  intro F g solves
  let iV : NormedAddCommGroup V := inferInstance
  let iS : NormedSpace ℝ V := inferInstance
  obtain ⟨B, hBc, hBb, hB⟩ := @exists_energy_operator n Ω p _ hΩb hp hpn ν Λ hν hνΛ a ha hg
  let A (G : W) (w : V) : StrongDual ℝ V := B (G + (w : W))
  have hA := lifted_pairing B hB
  have hc (G : W) : Continuous (A G) := hBc.comp (continuous_const.add
    (zeroTraceSubspace Ω p).subtypeL.continuous)
  have hLift (G : W) := lifted_monotone_surjective hΩb (one_lt_two.trans hp)
    hp hpn hν hνΛ hg G (A G) F (hA G) (hc G)
  have hSolve (U : W) : solves U ↔ B U = F := by
    constructor
    · intro h
      exact ContinuousLinearMap.ext fun φ => (hB U φ).2.symm.trans (h φ).2
    · intro h φ
      exact ⟨(hB U φ).1, (hB U φ).2.trans (DFunLike.congr_fun h φ)⟩
  constructor
  · intro G _
    have hb (R : ℝ) : ∃ M : ℝ, ∀ w : V, ‖w‖ ≤ R → ‖A G w‖ ≤ M := by
      obtain ⟨M, hM⟩ := hBb (‖G‖ + R)
      exact ⟨M, fun w hw => hM _ ((norm_add_le _ _).trans (add_le_add le_rfl hw))⟩
    refine ⟨A G, hA G, hb, hc G, (hLift G).1, (hLift G).2.1, ?_⟩
    refine (existsUnique_congr fun w => ?_).1 (hLift G).2.2
    constructor
    · intro hw
      exact ⟨DFunLike.congr_fun hw, (hSolve _).2 hw⟩
    · exact fun h => ContinuousLinearMap.ext h.1
  · exact unique_of_trace_lift B F g solves hSolve (fun G => (hLift G).2.2)


end PLaplace.Paper

end
