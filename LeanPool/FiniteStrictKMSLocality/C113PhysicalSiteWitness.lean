/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SiteFactorGeometry
public import LeanPool.FiniteStrictKMSLocality.C113ReindexDynamics

/-! The untouched-site forward obstruction on a literal heterogeneous finite
spin product. The comparison dynamics are the actual supported GKSL generator;
factorization and distance-two density witnesses are derived from support. -/

@[expose] public section

noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise
namespace C113.ChainGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L : ι → Type*) [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i, Nonempty (L i)]
/-- Membership in a site set is classically decidable. -/
local instance decidableMemWitnessSiteSet (S : Set ι) : DecidablePred (· ∈ S) := Classical.decPred _
/-- A site subset of the finite chain is finite. -/
local instance fintypeWitnessSiteSet (S : Set ι) : Fintype S := Fintype.ofFinite S
/-- Restricted configurations admit classical decidable equality. -/
local instance decidableEqCoordsWitnessSiteSet (S : Set ι) : DecidableEq (Coords L S) :=
  Classical.decEq _

/-- An arbitrary rest density and a pure state at the excluded literal site,
written directly in the original chain configuration basis. -/
def physicalSiteState (x : ι)
    (ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ) (u : L x) :
    Matrix (Config L) (Config L) ℂ :=
  (C113.UntouchedSite.siteState ρ u).submatrix (siteSplit L x) (siteSplit L x)

omit [∀ i, Nonempty (L i)] in
lemma physicalSiteState_density (x : ι)
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1) (u : L x) :
    (physicalSiteState L x ρ u).PosSemidef ∧
      Matrix.trace (physicalSiteState L x ρ u) = 1 := by
  obtain ⟨hp,ht⟩ := C113.UntouchedSite.siteState_density hρ htrace u
  refine ⟨hp.submatrix (siteSplit L x), ?_⟩
  calc
    Matrix.trace (physicalSiteState L x ρ u) =
        Matrix.trace (C113.UntouchedSite.siteState ρ u) :=
      Fintype.sum_equiv (siteSplit L x) _ _ (fun i => rfl)
    _ = 1 := ht

/-- Actual supported comparison evolution keeps two literal site-basis states
at full trace-norm distance two. No output-separation premise is required. -/
theorem physical_site_separation {κ : Type*} [Fintype κ] {S : Set ι}
    {C : Matrix (Config L) (Config L) ℂ} (hC : C.IsHermitian)
    (hCS : Supports L S C) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hK : ∀ a, Supports L S (K a)) {x : ι} (hx : x ∉ S)
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : L x} (huv : u ≠ v) {t : ℝ} (ht : 0 ≤ t) :
    SchattenOne.norm
      (gkslChannel C K t (physicalSiteState L x ρ u) -
        gkslChannel C K t (physicalSiteState L x ρ v)) = 2 := by
  obtain ⟨c,J,hc,hcf,hkf⟩ := factor_hamiltonian_jumps L hC hCS K hK hx
  change C.submatrix (siteSplit L x).symm (siteSplit L x).symm =
    C113.UntouchedSite.lift c at hcf
  have hJ : (fun a => (K a).submatrix (siteSplit L x).symm (siteSplit L x).symm) =
      (fun a => C113.UntouchedSite.lift (J a)) := by
    funext a
    exact hkf a
  calc
    _ = SchattenOne.norm
        ((gkslChannel C K t (physicalSiteState L x ρ u) -
          gkslChannel C K t (physicalSiteState L x ρ v)).submatrix
          (siteSplit L x).symm (siteSplit L x).symm) :=
      (SchattenOne.norm_submatrix_equiv (siteSplit L x).symm _).symm
    _ = SchattenOne.norm
        (gkslChannel (C113.UntouchedSite.lift c)
          (fun a => C113.UntouchedSite.lift (J a)) t
          (C113.UntouchedSite.siteState ρ u) -
        gkslChannel (C113.UntouchedSite.lift c)
          (fun a => C113.UntouchedSite.lift (J a)) t
          (C113.UntouchedSite.siteState ρ v)) := by
      change SchattenOne.norm
        ((gkslChannel C K t (physicalSiteState L x ρ u)).submatrix
          (siteSplit L x).symm (siteSplit L x).symm -
        (gkslChannel C K t (physicalSiteState L x ρ v)).submatrix
          (siteSplit L x).symm (siteSplit L x).symm) = _
      rw [← C113.ReindexDynamics.channel_submatrix,
        ← C113.ReindexDynamics.channel_submatrix, hcf, hJ]
      simp only [physicalSiteState, Matrix.submatrix_submatrix,
        Equiv.self_comp_symm, Matrix.submatrix_id_id]
    _ = 2 := C113.UntouchedSite.untouched_site_separation hc J hρ htrace huv ht

/-- Forward common-state obstruction for the actual original-chain generators.
Both the comparison identity factor and the two density witnesses are derived. -/
theorem physical_common_state_obstruction {κ ν : Type*} [Fintype κ] [Fintype ν]
    {S : Set ι} {B C : Matrix (Config L) (Config L) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (N : ν → Matrix (Config L) (Config L) ℂ)
    (hCS : Supports L S C) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hK : ∀ a, Supports L S (K a)) {x : ι} (hx : x ∉ S)
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : L x} (huv : u ≠ v) {t ε : ℝ} (ht : 0 ≤ t)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ,
      X.PosSemidef → Matrix.trace X = 1 →
        SchattenOne.norm (gkslChannel B N t X - σ) ≤ ε) :
    1 - ε ≤ t * SchattenOne.diamondNorm
      (SchattenOne.generatorMap B N - SchattenOne.generatorMap C K) := by
  obtain ⟨hXu,htu⟩ := physicalSiteState_density L x hρ htrace u
  obtain ⟨hXv,htv⟩ := physicalSiteState_density L x hρ htrace v
  exact SchattenOne.gksl_density_common_state_obstruction hB hC N K ht
    (physicalSiteState L x ρ u) (physicalSiteState L x ρ v) σ hXu htu hXv htv
    (physical_site_separation L hC hCS K hK hx hρ htrace huv ht)
    (hmix _ hXu htu) (hmix _ hXv htv)

/-- The denominator-form source conclusion uses any proved upper bound on the
actual entire original-chain generator diamond error. -/
theorem physical_convergence_time_lower_bound {κ ν : Type*} [Fintype κ] [Fintype ν]
    {S : Set ι} {B C : Matrix (Config L) (Config L) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (N : ν → Matrix (Config L) (Config L) ℂ)
    (hCS : Supports L S C) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hK : ∀ a, Supports L S (K a)) {x : ι} (hx : x ∉ S)
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : L x} (huv : u ≠ v) {t ε D : ℝ} (ht : 0 ≤ t) (hD : 0 < D)
    (herror : SchattenOne.diamondNorm
      (SchattenOne.generatorMap B N - SchattenOne.generatorMap C K) ≤ D)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ,
      X.PosSemidef → Matrix.trace X = 1 →
        SchattenOne.norm (gkslChannel B N t X - σ) ≤ ε) :
    (1 - ε) / D ≤ t := by
  have h := physical_common_state_obstruction L hB hC N hCS K hK hx hρ htrace
    huv ht σ hmix
  exact (div_le_iff₀ hD).mpr (h.trans (mul_le_mul_of_nonneg_left herror ht))

/-- A literal excluded site precludes epsilon-less-than-one finite-time common
convergence when the actual original-chain generator diamond error vanishes. -/
theorem physical_zero_error_no_common_convergence {κ ν : Type*}
    [Fintype κ] [Fintype ν] {S : Set ι}
    {B C : Matrix (Config L) (Config L) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian)
    (N : ν → Matrix (Config L) (Config L) ℂ)
    (hCS : Supports L S C) (K : κ → Matrix (Config L) (Config L) ℂ)
    (hK : ∀ a, Supports L S (K a)) {x : ι} (hx : x ∉ S)
    {ρ : Matrix (Coords L (rest x)) (Coords L (rest x)) ℂ}
    (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    {u v : L x} (huv : u ≠ v) {t ε : ℝ} (ht : 0 ≤ t) (hε : ε < 1)
    (hzero : SchattenOne.diamondNorm
      (SchattenOne.generatorMap B N - SchattenOne.generatorMap C K) = 0)
    (σ : Matrix (Config L) (Config L) ℂ)
    (hmix : ∀ X : Matrix (Config L) (Config L) ℂ,
      X.PosSemidef → Matrix.trace X = 1 →
        SchattenOne.norm (gkslChannel B N t X - σ) ≤ ε) : False := by
  have h := physical_common_state_obstruction L hB hC N hCS K hK hx hρ htrace
    huv ht σ hmix
  rw [hzero, mul_zero] at h
  linarith

end C113.ChainGeometry
