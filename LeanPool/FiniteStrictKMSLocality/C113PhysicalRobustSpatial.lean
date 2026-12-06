/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalLocalizedGenerator
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalSiteWitness
public import LeanPool.FiniteStrictKMSLocality.C113ThermalSharpStability

/-! DRE13 Theorem C: actual whole-generator error and forward spatial mixing
obstruction on finite heterogeneous physical chains. All source errors are
actual full diamond norms; no thermal, support or KMS stability bound is assumed. -/

@[expose] public section

noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.ChainGeometry
variable {N : ℕ} {L : Fin N → Type*}
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] [∀ i, Nonempty (L i)]
variable {κ ν : Type*} [Fintype κ] [Fintype ν]
/-- Membership in a site set is classically decidable. -/
local instance decidableMemRobustSpatialSiteSet (S : Set (Fin N)) : DecidablePred (· ∈ S) :=
  Classical.decPred _
/-- A site subset of the finite chain is finite. -/
local instance fintypeRobustSpatialSiteSet (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
/-- Restricted configurations admit classical decidable equality. -/
local instance decidableEqCoordsRobustSpatialSiteSet (S : Set (Fin N)) : DecidableEq (Coords L S) :=
  Classical.decEq _

/-- Arithmetic distance from a literal site to a nonempty half-open interval.
This equals distance to its nearest site, with the source integer convention. -/
def intervalDistance (l u : ℕ) (x : Fin N) : ℕ :=
  if x.val < l then l-x.val else if u ≤ x.val then x.val-(u-1) else 0

lemma intervalDistance_excludes {l u R : ℕ} {x : Fin N} (hlu : l < u)
    (hR : 1 ≤ R) (hd : R ≤ intervalDistance l u x) :
    x ∉ interval (l-(R-1)) (u+(R-1)) := by
  intro hx
  change l-(R-1) ≤ x.val ∧ x.val < u+(R-1) at hx
  unfold intervalDistance at hd
  split_ifs at hd <;> omega

/-- Exact DRE13 denominator: 5delta/2 + 2(1+g(beta W))e_CP + 2E_x. -/
def LocalData.robustSpatialDenominator (D : LocalData L) (β J : ℝ)
    (B : Matrix (Config L) (Config L) ℂ) (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ) : ℝ :=
  (5/2 : ℝ) * C113.SchattenOne.diamondNorm
    (C113.SchattenOne.generatorMap B Lnoise -
      C113.SchattenOne.generatorSharpMap
        (NormedSpace.exp ((-β/2 : ℂ) • D.restrictedH 0 N)) B Lnoise) +
  2*(1+C113.ThermalNormBound.g
    (β*C113.ThermalNormBound.energyWidth (D.restrictedH_hermitian 0 N).eigenvalues)) *
      C113.SchattenOne.diamondNorm (C113.SchattenOne.noiseDifference Lnoise K) +
  2*D.spatialTailError β J R K

/-- Literal source entire-generator bound, with actual Gibbs reversal delta,
actual CP-map error and the proved physical source thermal tail E_x. -/
theorem LocalData.robust_physical_generator_error (D : LocalData L)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    {B : Matrix (Config L) (Config L) ℂ} (hB : B.IsHermitian)
    (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (hcentered : ∀ a, Matrix.trace (Lnoise a) = 0)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a)) :
    C113.SchattenOne.diamondNorm (C113.SchattenOne.generatorMap B Lnoise -
      C113.SchattenOne.generatorMap (D.localizedCompletion β l u R K) K) ≤
      D.robustSpatialDenominator β J B Lnoise R K := by
  have h := D.physical_generator_error hβ hJ hbound B Lnoise l u R K hlu huN hR hK
  have hs := C113.CoherentStability.thermal_centered_fixed_noise_stability
    (D.restrictedH_hermitian 0 N) β hB Lnoise hcentered
  dsimp only [LocalData.robustSpatialDenominator]
  exact h.trans (by linarith)

/-- Pointwise forward source obstruction for any common output matrix sigma.
The actual comparison Hamiltonian and jumps omit x by the source windows. -/
theorem LocalData.robust_spatial_obstruction (D : LocalData L)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    {B : Matrix (Config L) (Config L) ℂ} (hB : B.IsHermitian)
    (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (hcentered : ∀ a, Matrix.trace (Lnoise a) = 0)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a))
    {x : Fin N} (hx : ∀ a, x ∉ interval (l a - (R a - 1)) (u a + (R a - 1)))
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {us vs : L x} (huv : us ≠ vs) {t ε : ℝ} (ht : 0 ≤ t)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      C113.SchattenOne.norm (C113.gkslChannel B Lnoise t X - σ) ≤ ε) :
    1-ε ≤ t * D.robustSpatialDenominator β J B Lnoise R K := by
  obtain ⟨hBx,hKx⟩ := D.localized_omits_site hβ l u R K hK hx
  have ho := physical_common_state_obstruction L hB
    (D.localizedCompletion_hermitian β l u R K) Lnoise hBx K hKx
    (by simp [rest] : x ∉ rest x) hρ htrace huv ht σ hmix
  exact ho.trans (mul_le_mul_of_nonneg_left
    (D.robust_physical_generator_error hβ hJ hbound hB Lnoise hcentered
      l u R K hlu huN hR hK) ht)

/-- Exact positive-denominator version of DRE13 (17)–(18), in full trace norm. -/
theorem LocalData.robust_spatial_time_lower_bound (D : LocalData L)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    {B : Matrix (Config L) (Config L) ℂ} (hB : B.IsHermitian)
    (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (hcentered : ∀ a, Matrix.trace (Lnoise a) = 0)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a))
    {x : Fin N} (hx : ∀ a, x ∉ interval (l a - (R a - 1)) (u a + (R a - 1)))
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {us vs : L x} (huv : us ≠ vs) {t ε : ℝ} (ht : 0 ≤ t)
    (hden : 0 < D.robustSpatialDenominator β J B Lnoise R K)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      C113.SchattenOne.norm (C113.gkslChannel B Lnoise t X - σ) ≤ ε) :
    (1-ε) / D.robustSpatialDenominator β J B Lnoise R K ≤ t := by
  apply (div_le_iff₀ hden).mpr
  exact D.robust_spatial_obstruction hβ hJ hbound hB Lnoise hcentered l u R K
    hlu huN hR hK hx hρ htrace huv ht σ hmix

/-- Source-facing form needs only a nontrivial excluded local spin: the rest
state and distinct site states are explicitly constructed, not assumptions. -/
theorem LocalData.source_spatial_time_lower_bound (D : LocalData L)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    {B : Matrix (Config L) (Config L) ℂ} (hB : B.IsHermitian)
    (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (hcentered : ∀ a, Matrix.trace (Lnoise a) = 0)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a))
    (x : Fin N) [Nontrivial (L x)]
    (hdistance : ∀ a, R a ≤ intervalDistance (l a) (u a) x)
    {t ε : ℝ} (ht : 0 ≤ t)
    (hden : 0 < D.robustSpatialDenominator β J B Lnoise R K)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      C113.SchattenOne.norm (C113.gkslChannel B Lnoise t X - σ) ≤ ε) :
    (1-ε) / D.robustSpatialDenominator β J B Lnoise R K ≤ t := by
  classical
  let z : Coords L (rest x) := Classical.arbitrary _
  obtain ⟨us,vs,huv⟩ := exists_pair_ne (L x)
  exact D.robust_spatial_time_lower_bound hβ hJ hbound hB Lnoise hcentered
    l u R K hlu huN hR hK
    (fun a => intervalDistance_excludes (hlu a) (hR a) (hdistance a))
    (C113.UntouchedSite.sitePure_posSemidef z) (C113.UntouchedSite.sitePure_trace z)
    huv ht hden σ hmix

/-- With source denominator zero, epsilon<1 common convergence is impossible
at every finite nonnegative time, making the source infinite-time case explicit. -/
theorem LocalData.robust_spatial_zero_no_convergence (D : LocalData L)
    {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    {B : Matrix (Config L) (Config L) ℂ} (hB : B.IsHermitian)
    (Lnoise : ν → Matrix (Config L) (Config L) ℂ)
    (hcentered : ∀ a, Matrix.trace (Lnoise a) = 0)
    (l u R : κ → ℕ) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hlu : ∀ a, l a < u a) (huN : ∀ a, u a ≤ N)
    (hR : ∀ a, 1 ≤ R a) (hK : ∀ a, Supports L (interval (l a) (u a)) (K a))
    {x : Fin N} (hx : ∀ a, x ∉ interval (l a - (R a - 1)) (u a + (R a - 1)))
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {us vs : L x} (huv : us ≠ vs) {t ε : ℝ} (ht : 0 ≤ t) (hε : ε < 1)
    (hden : D.robustSpatialDenominator β J B Lnoise R K = 0)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ, X.PosSemidef → Matrix.trace X = 1 →
      C113.SchattenOne.norm (C113.gkslChannel B Lnoise t X - σ) ≤ ε) : False := by
  have h := D.robust_spatial_obstruction hβ hJ hbound hB Lnoise hcentered l u R K
    hlu huN hR hK hx hρ htrace huv ht σ hmix
  rw [hden,mul_zero] at h
  linarith

end C113.ChainGeometry
