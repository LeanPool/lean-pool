/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Energy

/-!
# Discrete soliton: falsification and capstone

Candidate model only. Claims only what Lean proves.

Kill criteria are stated as implications with no
fitting freedom: a defocusing symmetric branch at
`mu ≥ -C`, an exact geometric nonlinear profile, a
decaying unstaggered tail at in-band frequency, an
asymmetric focusing dimer at `mu ≤ 2 * C`, site
pinning without defocusing past
`gamma * B^2 = -2 * C`, or branch norm falling with
frequency in the focusing regime each contradict the
specified model outright. Any one observation, at
the stated signs, kills the model as specified;
none can be absorbed by choosing an amplitude,
because amplitude is what the relations fix.

Background: Joseph Bolle, Zenodo
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's (c19-core), credited distinctly, not a
coauthor. Overlap fence: PreparedStability and
StringModes prove different dynamics and linear
modes; no main of theirs is re-proved here.
-/

namespace LeanPool.DiscreteSoliton

public section

/-- Main: falsification criteria for the specified
DNLS model, as exact implications. -/
theorem falsification_criteria :
    (∀ C gamma mu A : Rat, gamma < 0 -> -C ≤ mu ->
        dimerEq C gamma mu A A -> A = 0)
      ∧ (∀ C gamma mu A r : Rat, gamma ≠ 0 -> A ≠ 0 ->
          r ≠ 0 -> sq r ≠ 1 ->
          ¬ statEq C gamma mu (geom A r))
      ∧ (∀ C mu r : Rat, 0 < C -> 0 < r -> r < 1 ->
          mu * r = -C * (1 + sq r) -> mu < -2 * C)
      ∧ (∀ C gamma mu u v : Rat, 0 < C -> 0 < gamma ->
          u ≠ v -> u + v ≠ 0 ->
          dimerEq C gamma mu u v -> 2 * C < mu)
      ∧ (∀ C gamma A B : Rat, B ≠ 0 ->
          sq A = 2 * sq B ->
          hamSite gamma A < hamBond C gamma B ->
          gamma * sq B < -2 * C)
      ∧ (∀ C gamma mu1 mu2 : Rat, gamma ≠ 0 ->
          0 < gamma -> mu1 < mu2 ->
          branchNorm C gamma mu1
            < branchNorm C gamma mu2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C gamma mu A hg hmu h
    exact defocusing_obstruction hg hmu h
  · intro C gamma mu A r hg hA hr hr2
    exact nonlinear_geometric_obstruction hg hA hr hr2
  · intro C mu r hC hr0 hr1 hrel
    exact (tail_band_exclusion hC hrel).1 hr0 hr1
  · intro C gamma mu u v hC hg huv hsum h
    exact ((asymmetric_dimer_characterization
      huv hsum h).2.2.2.2 hC hg).2.2
  · intro C gamma A B hB hnorm hlt
    by_cases hle : gamma * sq B < -2 * C
    · exact hle
    · exfalso
      have h := peierls_pinning_difference
        (C := C) (gamma := gamma) hB hnorm
      have hiff := h.2.2.1
      have hge : -2 * C ≤ gamma * sq B := by grind
      have hbond : hamBond C gamma B
          ≤ hamSite gamma A := by
        by_cases hb : hamBond C gamma B
            < hamSite gamma A
        · exact Rat.le_of_lt hb
        · have heq := h.2.2.2
          by_cases hgamma_eq : gamma * sq B = -2 * C
          · have hsite := heq.2 hgamma_eq
            grind
          · exfalso
            exact hb (hiff.2 (by grind))
      grind
  · intro C gamma mu1 mu2 hg hgpos hmu
    exact (stability_slope_criterion hg).2.1 hgpos hmu

/-- Main: capstone. Amplitude-width relation and
existence regime, asymmetric characterization, band
exclusion and geometric obstruction, tail decay norm
control, dimer norm-energy identity, Peierls
pinning difference, and reduced-model stability
slope sign, in one statement. Candidate model only:
that a physical excitation obeys this DNLS equation
with particular `C`, `gamma`, `mu` is not claimed. -/
theorem capstone_discrete_soliton :
    (∀ C gamma mu A : Rat, A ≠ 0 ->
        dimerEq C gamma mu A A ->
        gamma * sq A = mu + C)
      ∧ (∀ C gamma mu : Rat, gamma ≠ 0 ->
          ((∃ s : Rat, 0 < s ∧ gamma * s = mu + C)
            ↔ (0 < gamma ∧ -C < mu)
              ∨ (gamma < 0 ∧ mu < -C)))
      ∧ (∀ C gamma mu u v : Rat, u ≠ v -> u + v ≠ 0 ->
          dimerEq C gamma mu u v ->
          gamma * (u * v) = -C
            ∧ gamma * (sq u + sq v) = mu)
      ∧ (∀ C mu r : Rat, 0 < C -> 0 < r -> r < 1 ->
          mu * r = -C * (1 + sq r) -> mu < -2 * C)
      ∧ (∀ C gamma mu A r : Rat, gamma ≠ 0 -> A ≠ 0 ->
          r ≠ 0 -> sq r ≠ 1 ->
          ¬ statEq C gamma mu (geom A r))
      ∧ (∀ (u : Nat -> Rat) (q : Rat), 0 ≤ q -> q ≤ 1 ->
          (∀ n, sq (u (n + 1)) ≤ q * sq (u n)) ->
          ∀ N, (1 - q) * normUpTo u N ≤ sq (u 0))
      ∧ (∀ C gamma mu u v : Rat,
          dimerEq C gamma mu u v ->
          mu * normSq2 u v
            = 2 * hamDimer C gamma u v
              + (gamma / 2) * quartic2 u v)
      ∧ (∀ C gamma A B : Rat, B ≠ 0 ->
          sq A = 2 * sq B ->
          hamSite gamma A - hamBond C gamma B
            = sq B * (C + gamma * sq B / 2))
      ∧ (∀ C gamma mu1 mu2 : Rat, gamma ≠ 0 ->
          gamma * (branchNorm C gamma mu2
            - branchNorm C gamma mu1)
            = 2 * (mu2 - mu1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C gamma mu A hA h
    exact sym_relation hA h
  · intro C gamma mu hg
    exact focusing_existence_regime hg
  · intro C gamma mu u v huv hsum h
    have hchar := asymmetric_dimer_characterization
      huv hsum h
    exact ⟨hchar.1, hchar.2.1⟩
  · intro C mu r hC hr0 hr1 hrel
    exact (tail_band_exclusion hC hrel).1 hr0 hr1
  · intro C gamma mu A r hg hA hr hr2
    exact nonlinear_geometric_obstruction hg hA hr hr2
  · intro u q hq0 hq1 hstep N
    exact (tail_decay_induction hq0 hq1 hstep).2.2 N
  · intro C gamma mu u v h
    exact (norm_energy_identity_dimer h).2.1
  · intro C gamma A B hB hnorm
    exact (peierls_pinning_difference
      (C := C) (gamma := gamma) hB hnorm).1
  · intro C gamma mu1 mu2 hg
    exact (stability_slope_criterion hg).1

end

end LeanPool.DiscreteSoliton
