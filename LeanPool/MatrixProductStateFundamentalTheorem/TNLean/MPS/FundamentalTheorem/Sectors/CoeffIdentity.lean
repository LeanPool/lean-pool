/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical

/-!
# Coefficient identity for full BNT basis matching

This module contains the CPSV16 Appendix MPV proof, lines 1187–1188, coefficient
comparison in the full-basis bijection form.  The full basis bijection
`β : Fin Q.basisCount ≃ Fin P.basisCount` (from `StrongMatch`) together with
`IsLeftCanonicalBNTPresentation`'s CPSV21 Section IV.A / Definition 4.2 BNT input and
per-block spectral-radius-one normalization ensure the substitution has no
residual unmatched terms.  BNT linear independence of the `P`-basis
(`hP.eventually_li`) then yields eventual **exact** coefficient identities.

Paper anchors:

* CPSV16 Appendix MPV proof, line 1182: match every BNT basis tensor.
* CPSV16 Appendix MPV proof, lines 1187–1188: substitute the gauge-phase
  identities and compare the coefficients of the BNT basis.
* CPSV21 Definition 4.2 lines 1846–1850 and the two-layer display at
  lines 1864–1884: per-block BNT normalization that makes every sector
  participate in the full-basis matching.

The argument is a direct full-basis coefficient comparison: after the BNT
basis tensors have been matched, all remaining terms are expressed in the
same BNT basis tensor family and separated by its eventual linear independence.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

variable {d : ℕ}

/-- **Unit phase from matched normalized BNT blocks.**

If two normalized BNT basis tensors have MPV families related by a scalar
power `ζ^N`, then `ζ` has norm one. This is the self-overlap normalization
closure used after the equal-MPS lemma of CPSV16 (lines 1080–1097) in the
non-periodic BNT setting. -/
theorem IsLeftCanonicalBNTPresentation.norm_phase_of_matched_mpv
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    {j : Fin P.basisCount} {k : Fin Q.basisCount} {ζ : ℂ}
    (hmpv : ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → Fin d,
      mpv (Q.basis k) σ = ζ ^ N * mpv (P.basis j) σ) :
    ‖ζ‖ = 1 := by
  have hAA : Tendsto (fun N => ‖mpvOverlap (α := Fin d) (P.basis j) (P.basis j) N‖)
      atTop (𝓝 (1 : ℝ)) := by
    have h1 := (hP.basis_normalized_self_overlap j).norm
    simpa using h1
  have hBB : Tendsto (fun N => ‖mpvOverlap (α := Fin d) (Q.basis k) (Q.basis k) N‖)
      atTop (𝓝 (1 : ℝ)) := by
    have h1 := (hQ.basis_normalized_self_overlap k).norm
    simpa using h1
  exact norm_eq_one_of_selfOverlap_scale_pos (ζ := ζ) hAA hBB
    (mpvOverlap_self_scale_of_mpv_eq_pow_mul_pos (A := P.basis j) (B := Q.basis k)
      (ζ := ζ) hmpv)

/-- **Auxiliary lemma: gauge-phase data gives an MPV-level scalar-power identity with unit phase.**

Given a matched bond-dimension equality `h : P.basisDim j = Q.basisDim k`
and a cast-left gauge-phase equivalence between `P.basis j` and `Q.basis k`,
extract a phase `ζ` with `‖ζ‖ = 1` and
`mpv (Q.basis k) σ = ζ^N * mpv (P.basis j) σ` for all positive lengths and words.

This is CPSV16's Lemma `equalMPS` (lines 1080–1097) plus the normalized
self-overlap/unit-phase closure used in the non-periodic setting. -/
private lemma extract_unit_gauge_phase_mpv
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    {j : Fin P.basisCount} {k : Fin Q.basisCount}
    (h : P.basisDim j = Q.basisDim k)
    (hGPE : GaugePhaseEquiv
        (cast (congr_arg (MPSTensor d) h) (P.basis j)) (Q.basis k)) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → Fin d,
        mpv (Q.basis k) σ = ζ ^ N * mpv (P.basis j) σ := by
  classical
  obtain ⟨ζ, _hζne, hmpv⟩ :=
    MPVBlockPhaseEquiv.of_gaugePhaseEquiv_cast (P.basis j) (Q.basis k) h hGPE
  refine ⟨ζ, ?_, hmpv⟩
  exact hP.norm_phase_of_matched_mpv hQ hmpv

/-- The eventual coefficient-comparison argument with an arbitrary length-dependent scalar.

This is the common kernel for equal and proportional MPV families. It substitutes the full
matched `Q`-basis into the full `P`-basis and compares coefficients using `hP.eventually_li`. -/
private lemma coeff_identity_via_matched_mpv_phase_scalar
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P)
    (c : ℕ → ℂ)
    (hc_mpv : ∀ᶠ N in atTop, ∀ σ : Fin N → Fin d,
      mpv P.toTensor σ = c N * mpv Q.toTensor σ)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (ζ : Fin Q.basisCount → ℂ)
    (hζ_mpv : ∀ᶠ N in atTop, ∀ (k : Fin Q.basisCount) (σ : Fin N → Fin d),
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) :
    ∀ᶠ N in atTop, ∀ k : Fin Q.basisCount,
      P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  classical
  let a : ℕ → Fin P.basisCount → ℂ := fun N j => P.coeff N j
  let b : ℕ → Fin P.basisCount → ℂ := fun N j =>
    c N * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)
  have hLI : ∀ᶠ N in atTop,
      LinearIndependent ℂ (fun j : Fin P.basisCount => mpvState (α := Fin d) (P.basis j) N) := by
    obtain ⟨N₀, hN₀⟩ := hP.eventually_li
    rw [Filter.eventually_atTop]
    refine ⟨N₀ + 1, ?_⟩
    intro N hN
    exact hN₀ N (Nat.lt_of_succ_le hN)
  have hEq : ∀ᶠ N in atTop,
      ∑ j : Fin P.basisCount, a N j • mpvState (α := Fin d) (P.basis j) N =
        ∑ j : Fin P.basisCount, b N j • mpvState (α := Fin d) (P.basis j) N := by
    filter_upwards [hc_mpv, hζ_mpv] with N hNscalar hNphase
    have hPstate := P.mpvState_toTensor_eq_sum_coeff N
    have hQstate := Q.mpvState_toTensor_eq_sum_coeff N
    have hStateEq :
        mpvState (α := Fin d) P.toTensor N = c N • mpvState (α := Fin d) Q.toTensor N := by
      apply PiLp.ext
      intro σ
      simpa [mpvState_apply, mpv, Pi.smul_apply, smul_eq_mul] using hNscalar σ
    have hQsubst :
        c N • (∑ k : Fin Q.basisCount, Q.coeff N k •
            mpvState (α := Fin d) (Q.basis k) N) =
          ∑ k : Fin Q.basisCount,
            (c N * (ζ k) ^ N * Q.coeff N k) •
              mpvState (α := Fin d) (P.basis (β k)) N := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hState_k : mpvState (α := Fin d) (Q.basis k) N =
          ((ζ k) ^ N) • mpvState (α := Fin d) (P.basis (β k)) N := by
        apply PiLp.ext
        intro σ
        simpa [mpvState_apply, smul_eq_mul] using hNphase k σ
      rw [hState_k, smul_smul, smul_smul]
      congr 1
      ring
    have hReindex :
        (∑ k : Fin Q.basisCount,
            (c N * (ζ k) ^ N * Q.coeff N k) •
              mpvState (α := Fin d) (P.basis (β k)) N) =
          ∑ j : Fin P.basisCount,
            ((c N * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)) •
              mpvState (α := Fin d) (P.basis j) N) := by
      let f : Fin Q.basisCount → MPVSpace (Fin d) N := fun k =>
        (c N * (ζ k) ^ N * Q.coeff N k) • mpvState (α := Fin d) (P.basis (β k)) N
      let g : Fin P.basisCount → MPVSpace (Fin d) N := fun j =>
        (c N * (ζ (β.symm j)) ^ N * Q.coeff N (β.symm j)) •
          mpvState (α := Fin d) (P.basis j) N
      have hfg : ∀ k, f k = g (β k) := by
        intro k
        simp [f, g]
      simpa [f, g] using (Fintype.sum_equiv β f g hfg)
    calc
      ∑ j : Fin P.basisCount, a N j • mpvState (α := Fin d) (P.basis j) N
          = mpvState (α := Fin d) P.toTensor N := by
              simpa [a] using hPstate.symm
      _ = c N • mpvState (α := Fin d) Q.toTensor N := hStateEq
      _ = c N • ∑ k : Fin Q.basisCount, Q.coeff N k •
            mpvState (α := Fin d) (Q.basis k) N := by rw [hQstate]
      _ = ∑ k : Fin Q.basisCount,
            (c N * (ζ k) ^ N * Q.coeff N k) •
              mpvState (α := Fin d) (P.basis (β k)) N := hQsubst
      _ = ∑ j : Fin P.basisCount, b N j •
            mpvState (α := Fin d) (P.basis j) N := by
              simpa [b] using hReindex
  have hCoeff : ∀ᶠ N in atTop, ∀ j : Fin P.basisCount, a N j = b N j := by
    exact coefficient_eventually_eq_of_eventually_linearIndependent
      (v := fun N j => mpvState (α := Fin d) (P.basis j) N) (a := a) (b := b) hLI hEq
  filter_upwards [hCoeff] with N hN k
  have h := hN (β k)
  simpa [a, b] using h

/-- **Coefficient identity from fixed MPV phases.**

This auxiliary lemma isolates the linear-independence part of the global-gauge
substitution.  If a full basis bijection `β` has already been equipped with
specific phases `ζ k` satisfying

`mpv (Q.basis k) σ = (ζ k)^N * mpv (P.basis (β k)) σ`,

then positive-length equality of the two total MPV families and BNT linear independence of the
`P`-basis force the eventual exact coefficient identities

`P.coeff N (β k) = (ζ k)^N * Q.coeff N k`.

Unlike `coeff_identity_via_global_gauge`, this statement keeps the phase
function explicit.  The coefficient/weight comparison is the CPSV16 Appendix
MPV proof, lines 1187--1188, part of the equal-MPV corollary; the per-block
gauge matrices are combined afterwards into `X = ⊕_k (𝟙_{r_k} ⊗ X_k)` in
lines 1189--1192. -/
theorem coeff_identity_via_matched_mpv_phase
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (ζ : Fin Q.basisCount → ℂ)
    (hζ_mpv : ∀ (k : Fin Q.basisCount) (N : ℕ), 0 < N → ∀ σ : Fin N → Fin d,
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) :
    ∀ k : Fin Q.basisCount, ∃ N₀, ∀ N > N₀,
      P.coeff N (β k) = (ζ k) ^ N * Q.coeff N k := by
  have hc_mpv : ∀ᶠ N in atTop, ∀ σ : Fin N → Fin d,
      mpv P.toTensor σ = (1 : ℂ) * mpv Q.toTensor σ := by
    refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
    intro N hN σ
    simpa using hEqual N hN σ
  have hζ_mpv' : ∀ᶠ N in atTop,
      ∀ (k : Fin Q.basisCount) (σ : Fin N → Fin d),
        mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ := by
    refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
    intro N hN k σ
    exact hζ_mpv k N hN σ
  have hCoeff := coeff_identity_via_matched_mpv_phase_scalar
    (P := P) (Q := Q) hP (fun _ => 1) hc_mpv β ζ hζ_mpv'
  rw [Filter.eventually_atTop] at hCoeff
  obtain ⟨N₀, hN₀⟩ := hCoeff
  intro k
  refine ⟨N₀, ?_⟩
  intro N hN
  simpa using hN₀ N (le_of_lt hN) k

/-- **Proportional matched-phase coefficient identity (scalar-threaded).**

This is the proportional analogue of `coeff_identity_via_matched_mpv_phase`.
Assume a full matched-basis bijection `β` equipped with phases `ζ k` satisfying

`mpv (Q.basis k) σ = (ζ k)^N * mpv (P.basis (β k)) σ`,

as produced by `ft_sector_bnt_proportional_sector_match_witnesses`.  Substituting
these per-sector phase relations into `EventuallyNonzeroProportionalMPV₂` and
applying the BNT linear independence of the `P`-basis (`hP.eventually_li`) forces, for
a single eventually-nonzero length-dependent scalar `c N`, the eventual
coefficient identities

`P.coeff N (β k) = c N * (ζ k)^N * Q.coeff N k`

for every matched sector `k`.

The scalar `c N` is the global proportionality constant of CPSV16 Theorem `thm1`
(arXiv:1606.00608, lines 1167--1170) at length `N`: it is the *same* scalar for
every sector `k`, because it comes from the single MPV proportionality of
`P.toTensor` and `Q.toTensor`.  Because every sector is matched (not only the
leading one), the off-diagonal contributions that obstructed the one-copy
peeling argument vanish exactly here, and the comparison is the clean
full-basis linear-independence identity.

This scalar-threaded identity is the complete coefficient conclusion under the
proportional hypotheses.  In general `c N` need not equal `ξ^N` for any fixed
phase `ξ`: if `C` is a normalized normal tensor, then
`P = C ⊕ (1/2) C` and `Q = C ⊕ (1/3) C` have proportional positive-length MPV
families with

`c N = (1 + 2⁻ᴺ) / (1 + 3⁻ᴺ)`,

which is not geometric.  The counterexample and its consequences are recorded
in `docs/paper-gaps/cpsv16_proportional_length_scalar_gap.tex`.

The scalar-free identity required by
`SectorBNTCopyWeightMatching.ofCoeffIdentity`, and hence copy-weight matching
or a global gauge, therefore needs an extra hypothesis.  It holds in the
equal-MPV case, where the global scalar is `1`.  The theorem
`ft_sector_bnt_proportional_global_gauge_of_coeff_identity` records the valid
conditional implication rather than a residual step of the proportional
fundamental theorem. -/
theorem coeff_identity_via_matched_mpv_phase_proportional
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (ζ : Fin Q.basisCount → ℂ)
    (hζ_mpv : ∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → Fin d),
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) :
    ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
      ∃ N₀, ∀ N > N₀, ∀ k : Fin Q.basisCount,
        P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  classical
  -- The global proportionality scalar at each length, with an arbitrary value outside the
  -- eventual range where proportionality is known.
  obtain ⟨c, hc_ne, hc_prop⟩ :
      ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
        (∀ᶠ N in atTop, ∀ σ : Fin N → Fin d,
          mpv P.toTensor σ = c N * mpv Q.toTensor σ) := by
    refine ⟨fun N => if h : ∃ c : ℂ, c ≠ 0 ∧ ∀ σ : Fin N → Fin d,
        mpv P.toTensor σ = c * mpv Q.toTensor σ then h.choose else 1, ?_, ?_⟩
    · refine hProp.mono ?_
      intro N hN
      simp only [dite_eq_left hN]
      exact hN.choose_spec.1
    · refine hProp.mono ?_
      intro N hN
      simp only [dite_eq_left hN]
      exact hN.choose_spec.2
  refine ⟨c, hc_ne, ?_⟩
  have hζ_mpv' : ∀ᶠ N in atTop,
      ∀ (k : Fin Q.basisCount) (σ : Fin N → Fin d),
        mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ :=
    Filter.Eventually.of_forall fun N k σ => hζ_mpv k N σ
  have hCoeff := coeff_identity_via_matched_mpv_phase_scalar
    (P := P) (Q := Q) hP c hc_prop β ζ hζ_mpv'
  rw [Filter.eventually_atTop] at hCoeff
  obtain ⟨N₀, hN₀⟩ := hCoeff
  exact ⟨N₀, fun N hN k => hN₀ N (le_of_lt hN) k⟩

/-- **Full-basis coefficient identity.**

Assume a full matched-basis equivalence `β : Fin Q.basisCount ≃
Fin P.basisCount`, with every `Q`-block gauge-phase equivalent to the
corresponding `P`-block.  Substituting the MPV phase relation for each
matched pair into `SameMPV₂Pos P.toTensor Q.toTensor`, reindexing the `Q`-sum
by `β`, and applying A-only BNT linear independence (`hP.eventually_li`) gives
an eventual exact coefficient identity.  Equality of the total MPV families
is required at every positive length.

`P.coeff N (β k) = ζ_k^N * Q.coeff N k`.

This is the formal counterpart of CPSV16 Appendix MPV proof, line 1188's exact
power-sum comparison.  The finite power-sum recovery of copy weights is a
separate algebraic step, applied after these eventual coefficient identities
have been obtained. -/
theorem coeff_identity_via_global_gauge
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor)
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (hMatch : ∀ k : Fin Q.basisCount, ∃ h : P.basisDim (β k) = Q.basisDim k,
      GaugePhaseEquiv
        (cast (congr_arg (MPSTensor d) h) (P.basis (β k))) (Q.basis k)) :
    ∀ k : Fin Q.basisCount, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ N₀, ∀ N > N₀,
      P.coeff N (β k) = ζ ^ N * Q.coeff N k := by
  classical
  -- Extract a per-block unit-modulus phase ζ with the MPV scalar-power
  -- relation `mpv (Q.basis k) σ = ζ ^ N * mpv (P.basis (β k)) σ`.
  let phaseData : (k : Fin Q.basisCount) →
      { ζ : ℂ // ‖ζ‖ = 1 ∧
        ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → Fin d,
          mpv (Q.basis k) σ = ζ ^ N * mpv (P.basis (β k)) σ } := fun k =>
    let hm := hMatch k
    let hdim : P.basisDim (β k) = Q.basisDim k := hm.choose
    let hGPE : GaugePhaseEquiv
        (cast (congr_arg (MPSTensor d) hdim) (P.basis (β k))) (Q.basis k) :=
      hm.choose_spec
    let res := extract_unit_gauge_phase_mpv hP hQ hdim hGPE
    ⟨res.choose, res.choose_spec⟩
  let ζ : Fin Q.basisCount → ℂ := fun k => (phaseData k).val
  have hζ_norm : ∀ k : Fin Q.basisCount, ‖ζ k‖ = 1 := fun k =>
    (phaseData k).property.1
  have hζ_mpv : ∀ (k : Fin Q.basisCount) (N : ℕ), 0 < N → ∀ σ : Fin N → Fin d,
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ := fun k =>
    (phaseData k).property.2
  -- Feed the matched MPV phases into the fixed-phase identity.
  have hCoeff := coeff_identity_via_matched_mpv_phase
    (P := P) (Q := Q) hP hEqual β ζ hζ_mpv
  intro k
  obtain ⟨N₀, hN₀⟩ := hCoeff k
  exact ⟨ζ k, hζ_norm k, N₀, hN₀⟩

end MPSTensor
