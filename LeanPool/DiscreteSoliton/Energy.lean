/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Stationary
public import LeanPool.DiscreteSoliton.Tail

/-!
# Discrete soliton: norm, energy, pinning, stability sign

Candidate model only. Claims only what Lean proves.

Multiplying the stationary equation by the amplitude
and summing is where norm and energy stop being
independent: on the dimer
`mu * N = -2 * C * (u * v) + gamma * Q` and
`mu * N = 2 * H + (gamma / 2) * Q` exactly, and the
same identity holds on every finite window of the
half-line by induction, boundary bonds included.
These identities are the audit trail for the
Hamiltonian factors: a wrong `1 / 4` or a wrong bond
sign breaks them, so they pin the conventions down.

Pinning is the Peierls comparison at fixed norm:
site-centred `(A, 0)` against bond-centred `(B, B)`
with `A^2 = 2 * B^2`. The energy difference is
exactly `B^2 * (C + gamma * B^2 / 2)`, so in the
focusing regime the bond-centred profile is lower,
and the sign flips only past the explicit
defocusing threshold `gamma * B^2 = -2 * C`. Which
centre wins is a theorem with a threshold, not a
numerical observation.

Stability is stated only as a reduced-model sign
criterion: the symmetric branch norm
`N(mu) = 2 * (mu + C) / gamma` has exact slope
`2 / gamma`, so norm grows with frequency exactly
in the focusing regime. That is the
Vakhitov-Kolokolov sign in this reduced model; full
spectral stability of the half-line equation is not
claimed and would need the linearized operator,
which is not formalized here.

Background: Joseph Bolle, Zenodo
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's (c19-core), credited distinctly, not a
coauthor. Overlap fence: PreparedStability proves
prepared-state relaxation stability, a different
dynamics; the slope sign here is a property of the
nonlinear stationary branch, and no
PreparedStability or StringModes main is re-proved.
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

/-! ## Peierls pinning: site versus bond centre -/

/-- Main: Peierls-type pinning energy difference at
fixed norm. Site-centred `(A, 0)` and bond-centred
`(B, B)` with `sq A = 2 * sq B` (same norm) differ
by exactly `sq B * (C + gamma * sq B / 2)`. For
`C > 0` and focusing `gamma ≥ 0` the site-centred
profile is strictly higher: the bond centre wins.
The sign flips exactly at the defocusing threshold
`gamma * sq B = -2 * C`, proved as an iff, so
pinning to a site requires defocusing past that
explicit strength at that amplitude. -/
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
  have hdiff : hamSite gamma A - hamBond C gamma B
      = sq B * (C + gamma * sq B / 2) := by
    rw [hamBond_eq]
    unfold sq at hnorm
    unfold hamSite sq
    grind
  have hBpos := sq_pos_of_ne hB
  refine ⟨hdiff, ?_, ?_, ?_⟩
  · intro hC hgamma
    have h1 : 0 < C + gamma * sq B / 2 := by
      have h2 := Rat.mul_nonneg hgamma
        (Rat.le_of_lt hBpos)
      grind
    have h3 := Rat.mul_pos hBpos h1
    grind
  · constructor
    · intro hlt
      by_cases hle : -2 * C < gamma * sq B
      · exact hle
      · exfalso
        have h1 : C + gamma * sq B / 2 ≤ 0 := by grind
        have h2 := mul_nonpos_of_nonpos_of_nonneg h1
          (Rat.le_of_lt hBpos)
        grind
    · intro hlt
      have h1 : 0 < C + gamma * sq B / 2 := by grind
      have h3 := Rat.mul_pos hBpos h1
      grind
  · constructor
    · intro heq
      have h1 : sq B * (C + gamma * sq B / 2) = 0 := by
        grind
      rw [Rat.mul_eq_zero] at h1
      rcases h1 with h1 | h1
      · rw [sq_eq_zero_iff] at h1
        exact absurd h1 hB
      · grind
    · intro heq
      have h1 : C + gamma * sq B / 2 = 0 := by grind
      grind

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

/-! ## Reduced-model stability sign criterion -/

/-- Norm of the symmetric dimer branch at frequency
`mu`: two sites at squared amplitude `symSq`. -/
@[expose] def branchNorm (C gamma mu : Rat) : Rat :=
  2 * symSq C gamma mu

/-- Main: stability sign criterion in the reduced
model. The symmetric branch norm has exact slope
`2 / gamma`: `gamma * (N(mu2) - N(mu1)) =
2 * (mu2 - mu1)`. Hence norm strictly increases
with frequency exactly in the focusing regime and
strictly decreases in the defocusing regime. This
is the Vakhitov-Kolokolov sign for the dimer
reduction; it is not a spectral stability proof for
the half-line equation, and is not stated as one. -/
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
