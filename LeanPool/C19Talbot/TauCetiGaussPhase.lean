/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19Talbot.GaussSupport
public import LeanPool.C19Talbot.SpatialRate
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum

/- Source: https://github.com/gpartin/LeanTalbotDerivation/blob/49c785344937f093cf95a6f200635c255921f57e/LeanTalbotDerivation/TauCetiGaussPhase.lean (MIT upstream; new pool contribution under Apache 2.0). -/

/-! The native odd-denominator complex phase uses the accepted provider and
TauCeti's Gauss-sign invariant. Both actual native one-dimensional and spatial
packet limits preserve the original finite-band conditions and error controls. -/

open C19Wigner C19SpeedLimit Complex
open TauCeti.FiniteQuadraticModule
@[expose] public section

namespace C19Talbot
noncomputable section

/-- Every shift label has a completed-square centre, uniquely because twice
the numerator is a unit in the same residue ring. -/
theorem tau_completed_square_center {p : ℤ} {q : ℕ}
    (hp : IsCoprime p (q : ℤ)) (hq : Odd q) (r : ZMod q) :
    ∃! b : ZMod q, (2 : ZMod q) * (p : ZMod q) * b = r := by
  have h2 : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 hq.coprime_two_left
  have hpu := (ZMod.isUnit_intCast_iff_isCoprime p q).2 hp.symm
  have hu := h2.mul hpu
  obtain ⟨u, huval⟩ := hu
  refine ⟨(↑u⁻¹ : ZMod q) * r, ?_, fun c hc => ?_⟩
  · change (2 : ZMod q) * (p : ZMod q) * ((↑u⁻¹ : ZMod q) * r) = r
    rw [← huval, ← mul_assoc]
    simp
  · have hb : (2 : ZMod q) * (p : ZMod q) * ((↑u⁻¹ : ZMod q) * r) = r := by
      rw [← huval, ← mul_assoc]
      simp
    exact (h2.mul hpu).mul_right_inj.mp (hc.trans hb.symm)

/-- A nontrivial reduced third revival has an explicitly identified complex
shift coefficient with strictly positive intensity. -/
theorem tau_third_native_phase :
    gaussWeight 1 3 1 = (3 : ℂ)⁻¹ *
      ((Real.sqrt 3 : ℂ) * TauCeti.expCircle
        (ZMod.toRatAddCircle 8 (oddCyclic 3 (by decide) 2).gaussSign) *
          ZMod.stdAddChar (-(1 : ZMod 3)*(2 : ZMod 3)^2)) ∧
    0 < normSq (gaussWeight 1 3 1) := by
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have hc : IsCoprime (1 : ℤ) 3 := ⟨1, 0, by norm_num⟩
  have ho : Odd (3 : ℕ) := by decide
  have hb : (2 : ZMod 3)*(1 : ZMod 3)*2 = 1 := by decide
  refine ⟨tau_odd_native_weight_phase hc ho 1 2 hb, ?_⟩
  rw [gaussWeight_odd_normSq hc ho]
  norm_num

/-- Native committed-tick revival with externally evaluated complex weights,
not merely a continuum packet equality or magnitude comparison. The same finite
band, stable time step, forward time and all fine-grid observations are retained. -/
theorem native_tau_odd_gauss_revival {ι : Type*} [Fintype ι] {h : ℝ}
    (hs : StableBand h) (m : ι → ℤ) (a : ι → ℂ) (p : ℤ) (hp : 0 ≤ p)
    (q : ℕ) [NeZero q] (hc : IsCoprime p (q : ℤ)) (hq : Odd q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ZMod q → ZMod q, (∀ r, (2 : ZMod q)*(p : ZMod q)*b r = r) ∧
      ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : ℤ),
        ‖nativeEnvelope L h m a
          (atTick h (gridSpacing L) ((p : ℝ) / q * revivalTime h)) j x -
          (∑ r : ZMod q, ((q : ℂ)⁻¹ *
            ((Real.sqrt q : ℂ) * TauCeti.expCircle
              (ZMod.toRatAddCircle 8 (oddCyclic q hq (2*p)).gaussSign) *
                ZMod.stdAddChar (-(p : ZMod q)*(b r)^2))) *
            initialPacket m a (gridSpacing L * x + translateBy q r))‖ < ε := by
  classical
  choose b hb using fun r : ZMod q => (tau_completed_square_center hc hq r).exists
  refine ⟨b, hb, ?_⟩
  obtain ⟨N, hN⟩ := native_rational_revival hs m a p hp q hε
  refine ⟨N, fun L _ hL j x => ?_⟩
  have hw := hN L hL j x
  simp_rw [tau_odd_native_weight_phase hc hq _ _ (hb _)] at hw
  exact hw


/-- The actual three-dimensional native packet at committed ticks obeys the
same quadratic grid error with the product of independently evaluated complex
Gauss-sign weights along all three directions. -/
theorem native_tau_odd_spatial_revival {ι : Type*} [Fintype ι] {h : ℝ}
    (hs : StableBand h) (m : ι → IntegerMode) (a : ι → ℂ) (p : ℤ) (hp : 0 ≤ p)
    (q : ℕ) [NeZero q] (hc : IsCoprime p (q : ℤ)) (hq : Odd q) :
    let T := (p : ℝ) / q * revivalTime h
    ∃ b : ZMod q → ZMod q, (∀ r, (2 : ZMod q)*(p : ZMod q)*b r = r) ∧
      ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : IntegerMode),
        ‖spatialEnvelope L h m a (atTick h (gridSpacing L) T) j x -
          (∑ r : Fin 3 → ZMod q, (∏ d, (q : ℂ)⁻¹ *
            ((Real.sqrt q : ℂ) * TauCeti.expCircle
              (ZMod.toRatAddCircle 8 (oddCyclic q hq (2*p)).gaussSign) *
                ZMod.stdAddChar (-(p : ZMod q)*(b (r d))^2))) *
            spatialInitial m a (spatialSample L x + fun d => translateBy q (r d)))‖ ≤
          packetRateCap h T m a * gridSpacing L^2 := by
  classical
  choose b hb using fun r : ZMod q => (tau_completed_square_center hc hq r).exists
  refine ⟨b, hb, ?_⟩
  obtain ⟨N, hN⟩ := native_spatial_rational_revival hs m a p hp q
  refine ⟨N, fun L _ hL j x => ?_⟩
  have hw := hN L hL j x
  simp_rw [tau_odd_native_weight_phase hc hq _ _ (hb _)] at hw
  exact hw

end
end C19Talbot
