/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Stationary
public import LeanPool.DiscreteSoliton.Tail

/-!
# Norm and energy in the stationary equation

The dimer identity and its finite-window counterpart follow by multiplying
the stationary equation by the amplitude and summing. At fixed total
weight, prescribed site and bond profiles have an exact energy difference.
The empty-site equation separately constrains whether the site profile is
stationary. The slope calculation concerns the defined branch norm expression.
-/

namespace LeanPool.DiscreteSoliton

public section

/-! ## Dimer norm and energy identities -/

/-- Main: dimer norm-energy identities. On any dimer
solution, `mu * N = -2 * C * (u * v) + gamma * Q`
and `mu * N = 2 * H + (gamma / 2) * Q`, where `N`
is the norm, `Q` the quartic sum, and `H` the
Hamiltonian. The second identity audits the first:
hopping enters `H` once per bond and `mu * N`
twice, nonlinearity enters at `gamma / 4` in `H`
and `gamma` in `mu * N`. -/
theorem norm_energy_identity_dimer
    {C gamma mu u v : Rat}
    (h : dimerEq C gamma mu u v) :
    mu * normSq2 u v
        = -2 * C * (u * v) + gamma * quartic2 u v
      ∧ mu * normSq2 u v
        = 2 * hamDimer C gamma u v
          + (gamma / 2) * quartic2 u v
      ∧ hamDimer C gamma u v
        = (mu * normSq2 u v) / 2
          - (gamma / 4) * quartic2 u v := by
  obtain ⟨h1, h2⟩ := h
  have hm1 : (mu * u) * u
      = (-C * v + gamma * cube u) * u := by rw [h1]
  have hm2 : (mu * v) * v
      = (-C * u + gamma * cube v) * v := by rw [h2]
  unfold cube at hm1 hm2
  have hsum : mu * (u * u + v * v)
      = -2 * C * (u * v)
        + gamma * ((u * u) * (u * u)
          + (v * v) * (v * v)) := by grind
  have hmain : mu * normSq2 u v
      = -2 * C * (u * v) + gamma * quartic2 u v := by
    unfold normSq2 quartic2 sq
    grind
  refine ⟨hmain, by unfold hamDimer; grind,
    by unfold hamDimer; grind⟩

theorem ham_sym_branch {C gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq C gamma mu A A) :
    hamDimer C gamma A A = ((mu - C) / 2) * sq A := by
  have hrel := sym_relation hA h
  unfold sq at hrel
  unfold hamDimer quartic2 sq
  grind

theorem ham_anti_branch {C gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq C gamma mu A (-A)) :
    hamDimer C gamma A (-A)
      = ((mu + C) / 2) * sq A := by
  have hrel := anti_relation hA h
  unfold sq at hrel
  unfold hamDimer quartic2 sq
  grind

/-- At fixed amplitude the antisymmetric branch
carries more energy than the symmetric profile by
exactly `2 * C * A^2`: the bond term flips sign and
the quartic term is unchanged. -/
theorem ham_branch_gap {C gamma A : Rat} :
    hamDimer C gamma A (-A) - hamDimer C gamma A A
      = 2 * C * sq A := by
  unfold hamDimer quartic2 sq
  grind

/-! ## Finite-window identity on the half-line -/

/-- Hamiltonian over a finite window: hopping over
the window's bonds plus quartic over its sites. -/
@[expose] def hamUpTo (C gamma : Rat)
    (u : Nat -> Rat) (N : Nat) : Rat :=
  -C * bondUpTo u N + (gamma / 4) * quarticUpTo u N

/-- Main: finite-chain norm-energy identity. On any
stationary solution, for every window length `N`,
`mu` times the interior norm equals `-C` times the
two bond sums touching the interior sites plus
`gamma` times the interior quartic sum. Proved by
induction on the window; the boundary bonds are
kept explicit, so nothing is hidden in a limit. -/
theorem finite_chain_identity
    {C gamma mu : Rat} {u : Nat -> Rat}
    (h : statEq C gamma mu u) :
    ∀ N, mu * normUpTo (fun n => u (n + 1)) N
      = -C * (bondUpTo u N
          + bondUpTo (fun n => u (n + 1)) N)
        + gamma * quarticUpTo (fun n => u (n + 1)) N := by
  intro N
  induction N with
  | zero =>
    show mu * 0 = -C * (0 + 0) + gamma * 0
    grind
  | succ N ih =>
    have hN := h N
    have hmul : (mu * u (N + 1)) * u (N + 1)
        = (-C * (u (N + 2) + u N)
          + gamma * cube (u (N + 1))) * u (N + 1) := by
      rw [hN]
    show mu * (normUpTo (fun n => u (n + 1)) N
          + sq (u (N + 1)))
        = -C * ((bondUpTo u N + u N * u (N + 1))
          + (bondUpTo (fun n => u (n + 1)) N
            + u (N + 1) * u (N + 1 + 1)))
        + gamma * (quarticUpTo (fun n => u (n + 1)) N
          + sq (sq (u (N + 1))))
    have e : N + 1 + 1 = N + 2 := by omega
    rw [e]
    unfold cube at hmul
    unfold sq
    grind

theorem bondUpTo_nonneg_of_nonneg {u : Nat -> Rat}
    (hu : ∀ n, 0 ≤ u n) :
    ∀ N, 0 ≤ bondUpTo u N := by
  intro N
  induction N with
  | zero => show (0:Rat) ≤ 0; grind
  | succ N ih =>
    show 0 ≤ bondUpTo u N + u N * u (N + 1)
    have := Rat.mul_nonneg (hu N) (hu (N + 1))
    grind

/-- Focusing energy is bounded below on a window by
the hopping term alone, since the quartic term is
nonnegative: `hamUpTo` cannot run away downward
through the nonlinearity in the focusing regime. -/
theorem hamUpTo_lower_bound {C gamma : Rat}
    (hgamma : 0 ≤ gamma) (u : Nat -> Rat) (N : Nat) :
    -C * bondUpTo u N ≤ hamUpTo C gamma u N := by
  unfold hamUpTo
  have hq := quarticUpTo_nonneg u N
  have hg4 : (0:Rat) ≤ gamma / 4 :=
    le_div_of_mul_le (by grind) (by grind)
  have h := Rat.mul_nonneg hg4 hq
  grind

/-! ## Prescribed profile energies at fixed total weight -/

/-- The energy assigned to a prescribed site profile of total squared weight. -/
@[expose] def siteWeightEnergy (gamma weight : Rat) : Rat :=
  (gamma / 4) * sq weight

/-- The energy assigned to an equal-amplitude bond with squared weight per site. -/
@[expose] def bondWeightEnergy (C gamma weight : Rat) : Rat :=
  -C * weight + (gamma / 2) * sq weight

/-- The two prescribed profiles have the same total squared weight. Their
energy comparison is an identity on a positive weight parameter. -/
theorem prescribed_profile_energy_difference
    {C gamma weight : Rat} (hWeight : 0 < weight) :
    siteWeightEnergy gamma (2 * weight) - bondWeightEnergy C gamma weight
        = weight * (C + gamma * weight / 2)
      ∧ (0 < C → 0 ≤ gamma →
          bondWeightEnergy C gamma weight < siteWeightEnergy gamma (2 * weight))
      ∧ (bondWeightEnergy C gamma weight < siteWeightEnergy gamma (2 * weight)
          ↔ -2 * C < gamma * weight)
      ∧ (siteWeightEnergy gamma (2 * weight) = bondWeightEnergy C gamma weight
          ↔ gamma * weight = -2 * C) := by
  have hDifference : siteWeightEnergy gamma (2 * weight) -
      bondWeightEnergy C gamma weight = weight * (C + gamma * weight / 2) := by
    unfold siteWeightEnergy bondWeightEnergy sq
    grind
  have hOrder :
      bondWeightEnergy C gamma weight < siteWeightEnergy gamma (2 * weight) ↔
        -2 * C < gamma * weight := by
    constructor
    · intro hEnergy
      by_cases hCut : -2 * C < gamma * weight
      · exact hCut
      · exfalso
        have hFactor : C + gamma * weight / 2 ≤ 0 := by grind
        have := mul_nonpos_of_nonpos_of_nonneg hFactor (Rat.le_of_lt hWeight)
        grind
    · intro hCut
      have hFactor : 0 < C + gamma * weight / 2 := by grind
      have := Rat.mul_pos hWeight hFactor
      grind
  refine ⟨hDifference, ?_, hOrder, ?_⟩
  · intro hC hGamma
    apply hOrder.mpr
    have := Rat.mul_nonneg hGamma (Rat.le_of_lt hWeight)
    grind
  · constructor
    · intro hEqual
      have hProduct : weight * (C + gamma * weight / 2) = 0 := by grind
      rw [Rat.mul_eq_zero] at hProduct
      grind
    · intro hCut
      have hFactor : C + gamma * weight / 2 = 0 := by grind
      grind

/-- For a stationary site profile the equation at the empty site forces
the product of the coupling and the occupied amplitude to vanish. -/
theorem stationary_site_coupling_obstruction {C gamma mu A : Rat}
    (h : dimerEq C gamma mu A 0) : C * A = 0 := by
  have hEmpty := h.2
  unfold cube at hEmpty
  grind

/-- A coupled dimer cannot have a stationary profile with just one site occupied. -/
theorem nonzero_site_profile_not_stationary {C gamma mu A : Rat}
    (hC : C ≠ 0) (hA : A ≠ 0) : ¬ dimerEq C gamma mu A 0 := by
  intro h
  have hProduct := stationary_site_coupling_obstruction h
  exact (Rat.mul_eq_zero.mp hProduct).elim hC hA

/-- The amplitude-level identity when two prescribed amplitudes satisfy the
equal-weight relation. The weight formulation also applies directly to
positive rational weights. -/
theorem peierls_pinning_difference
    {C gamma A B : Rat} (hB : B ≠ 0)
    (hnorm : sq A = 2 * sq B) :
    hamSite gamma A - hamBond C gamma B
        = sq B * (C + gamma * sq B / 2)
      ∧ (0 < C -> 0 ≤ gamma ->
          hamBond C gamma B < hamSite gamma A)
      ∧ (hamBond C gamma B < hamSite gamma A
          ↔ -2 * C < gamma * sq B)
      ∧ (hamSite gamma A = hamBond C gamma B
          ↔ gamma * sq B = -2 * C) := by
  simp only [hamSite_eq, hamBond_eq, hnorm]
  exact prescribed_profile_energy_difference (sq_pos_of_ne hB)

theorem peierls_defocusing_flip
    {C gamma A B : Rat} (hB : B ≠ 0)
    (hnorm : sq A = 2 * sq B)
    (hflip : gamma * sq B < -2 * C) :
    hamSite gamma A < hamBond C gamma B := by
  have h := peierls_pinning_difference (C := C) (gamma := gamma) hB hnorm
  obtain ⟨hdiff, -, -, -⟩ := h
  have hBpos := sq_pos_of_ne hB
  have h1 : C + gamma * sq B / 2 < 0 := by grind
  have h2 := mul_neg_of_pos_of_neg hBpos h1
  grind

/-! ## Slope of the branch norm expression -/

/-- Twice the symmetric squared-amplitude parameter as a function of frequency. -/
@[expose] def branchNorm (C gamma mu : Rat) : Rat :=
  2 * symSq C gamma mu

/-- The affine branch norm expression has slope 2/gamma. -/
theorem stability_slope_criterion
    {C gamma mu1 mu2 : Rat} (hgamma : gamma ≠ 0) :
    gamma * (branchNorm C gamma mu2
        - branchNorm C gamma mu1)
        = 2 * (mu2 - mu1)
      ∧ (0 < gamma -> mu1 < mu2 ->
          branchNorm C gamma mu1
            < branchNorm C gamma mu2)
      ∧ (gamma < 0 -> mu1 < mu2 ->
          branchNorm C gamma mu2
            < branchNorm C gamma mu1)
      ∧ (mu1 ≠ mu2 ->
          (branchNorm C gamma mu2
            - branchNorm C gamma mu1) / (mu2 - mu1)
          = 2 / gamma) := by
  have hslope : gamma * (branchNorm C gamma mu2
        - branchNorm C gamma mu1)
        = 2 * (mu2 - mu1) := by
    unfold branchNorm symSq
    grind
  refine ⟨hslope, ?_, ?_, ?_⟩
  · intro hg hmu
    by_cases hlt : branchNorm C gamma mu1
        < branchNorm C gamma mu2
    · exact hlt
    · exfalso
      have hle : branchNorm C gamma mu2
          - branchNorm C gamma mu1 ≤ 0 := by grind
      have := mul_nonpos_of_nonpos_of_nonneg hle
        (Rat.le_of_lt hg)
      grind
  · intro hg hmu
    by_cases hlt : branchNorm C gamma mu2
        < branchNorm C gamma mu1
    · exact hlt
    · exfalso
      have hge : 0 ≤ branchNorm C gamma mu2
          - branchNorm C gamma mu1 := by grind
      have := Rat.mul_nonneg (show (0:Rat) ≤ -gamma by
        grind) hge
      grind
  · intro hmu
    unfold branchNorm symSq
    grind

theorem branchNorm_pos_iff {C gamma mu : Rat}
    (hgamma : gamma ≠ 0) :
    0 < branchNorm C gamma mu
      ↔ (0 < gamma ∧ -C < mu)
        ∨ (gamma < 0 ∧ mu < -C) := by
  unfold branchNorm symSq
  constructor
  · intro h
    by_cases hg : 0 < gamma
    · left
      refine ⟨hg, ?_⟩
      have h2 : 0 < (mu + C) / gamma := by grind
      rw [Rat.lt_div_iff hg] at h2
      grind
    · right
      have hg2 : gamma < 0 := by grind
      refine ⟨hg2, ?_⟩
      by_cases hlt : mu < -C
      · exact hlt
      · exfalso
        have hge : 0 ≤ mu + C := by grind
        have h2 : (mu + C) / gamma ≤ 0 := by
          by_cases hpos : 0 < (mu + C) / gamma
          · exfalso
            have hmul := mul_neg_of_neg_of_pos hg2 hpos
            have heq : gamma * ((mu + C) / gamma)
                = mu + C := by grind
            grind
          · grind
        grind
  · rintro (⟨hg, hmu⟩ | ⟨hg, hmu⟩)
    · have h2 := div_pos_of_pos_of_pos
        (show (0:Rat) < mu + C by grind) hg
      grind
    · have e : (mu + C) / gamma
          = (-(mu + C)) / (-gamma) := by grind
      have h2 : 0 < (mu + C) / gamma := by
        rw [e]
        exact div_pos_of_pos_of_pos (by grind) (by grind)
      grind

end

end LeanPool.DiscreteSoliton
