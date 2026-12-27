/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WignerMassCompanion.Tradeoff

/-!
# Infimum versus attainment, in the finite proxy model

Issue #1546 proposes Fierthraix's result that, for the true
absolute Wigner mass at fixed `M > 1` under a positive
energy cap, the infimum of the relevant quantity is one
and is not attained.  That theorem is Fierthraix's, in the
analytic Wigner model of `Fierthraix/wigner-mass-energy`
v1.0.0 (MIT, OpenAI Codex for Fierthraix), and it is not
restated or claimed here.

What this module does is separate the two logical notions
that such a statement combines, in exact rational form,
and then locate both behaviors inside the finite diagonal
proxy model.  Abstractly: an infimum is a greatest lower
bound, characterized by epsilon-approximation from above;
attainment is the infimum belonging to the set; endless
descent inside a set forbids a minimum while saying
nothing against an infimum.  Concretely, in the proxy
model both outcomes occur, at exactly computable places:

* at fixed parity deficit `c` in `[0, 1]`, the mean photon
  number has infimum `(1 + c) / 2`, and it is attained, by
  the level-one two-level distribution;
* for the strict sign flip, parity proxy below zero, the
  mean has infimum `1 / 2`, and it is not attained: every
  negative-proxy distribution has mean above `1 / 2`, and
  means arbitrarily close to `1 / 2` occur;
* at deficit `c > 1` the feasible set is empty, every
  rational is vacuously a lower bound, and there is no
  infimum at all.

The middle item is the finite shadow of the infimum /
nonattainment pattern, with the mechanism fully visible:
strictness of the sign condition is what removes the
minimizer.  It is a statement about the proxy only.  The
context from issue #1546, Arnhem et al., Eqs. (130)-(132)
and the mixed-state refutation of the unrestricted
conjecture, remains background and is not formalized.
-/

namespace LeanPool.WignerMassCompanion

public section

/-! ## Abstract lower bounds over `Rat` -/

/-- `L` is a lower bound for the set of rationals `S`. -/
@[expose] def LowerBoundRat (S : Rat → Prop) (L : Rat) : Prop :=
  ∀ x, S x → L ≤ x

/-- `L` is the infimum of `S`: a lower bound at least as
large as every other lower bound. -/
@[expose] def IsInfimumRat (S : Rat → Prop) (L : Rat) : Prop :=
  LowerBoundRat S L
    ∧ ∀ L', LowerBoundRat S L' → L' ≤ L

/-- `S` has a minimum: an element of `S` that is also a
lower bound.  Attainment of an infimum is exactly this,
when an infimum exists. -/
@[expose] def HasMinimumRat (S : Rat → Prop) : Prop :=
  ∃ L, S L ∧ LowerBoundRat S L

theorem infimum_lowerBound {S : Rat → Prop} {L : Rat}
    (h : IsInfimumRat S L) : LowerBoundRat S L := h.1

theorem infimum_le_of_mem {S : Rat → Prop} {L x : Rat}
    (h : IsInfimumRat S L) (hx : S x) : L ≤ x := h.1 x hx

theorem le_infimum_of_lowerBound {S : Rat → Prop}
    {L L' : Rat} (h : IsInfimumRat S L)
    (h' : LowerBoundRat S L') : L' ≤ L := h.2 L' h'

/-- Infima are unique when they exist: two greatest lower
bounds bound each other. -/
theorem infimum_unique {S : Rat → Prop} {L₁ L₂ : Rat}
    (h₁ : IsInfimumRat S L₁) (h₂ : IsInfimumRat S L₂) :
    L₁ = L₂ := by
  have ha := h₁.2 L₂ h₂.1
  have hb := h₂.2 L₁ h₁.1
  grind

/-- Headline characterization: `L` is the infimum of `S`
exactly when `L` is a lower bound and elements of `S`
come within every positive epsilon above `L`.  This is
the form in which infimum claims are checked in practice,
and it needs no completeness: the epsilon condition is
the content. -/
theorem infimum_epsilon_characterization
    {S : Rat → Prop} {L : Rat} :
    IsInfimumRat S L ↔ LowerBoundRat S L
      ∧ ∀ eps : Rat, 0 < eps →
          ∃ x, S x ∧ x < L + eps := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro eps heps
    by_cases hex : ∃ x, S x ∧ x < L + eps
    · exact hex
    · exfalso
      have hlb : LowerBoundRat S (L + eps) := by
        intro x hx
        by_cases hle : L + eps ≤ x
        · exact hle
        · exfalso
          exact hex ⟨x, hx, by grind⟩
      have hle := h.2 (L + eps) hlb
      grind
  · intro h
    refine ⟨h.1, ?_⟩
    intro L' hL'
    by_cases hle : L' ≤ L
    · exact hle
    · exfalso
      obtain ⟨x, hx, hlt⟩ := h.2 (L' - L) (by grind)
      have hge := hL' x hx
      grind

theorem infimum_approx {S : Rat → Prop} {L : Rat}
    (h : IsInfimumRat S L) {eps : Rat} (heps : 0 < eps) :
    ∃ x, S x ∧ x < L + eps :=
  (infimum_epsilon_characterization.mp h).2 eps heps

/-- Approximation at the explicit scales `1 / (k + 1)`:
an infimum is approached by elements of the set at every
rational scale, with no sequence machinery needed. -/
theorem infimum_approx_scale {S : Rat → Prop} {L : Rat}
    (h : IsInfimumRat S L) (k : Nat) :
    ∃ x, S x ∧ x < L + 1 / ((k : Rat) + 1) := by
  apply infimum_approx h
  have h1 : (0 : Rat) < (k : Rat) + 1 := by
    have h2 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
    grind
  have h3 : 0 < ((k : Rat) + 1)⁻¹ := Rat.inv_pos.mpr h1
  grind

/-- Endless descent forbids a minimum: if every element of
`S` has a strictly smaller element of `S` below it, no
element can be the minimum.  This says nothing about the
infimum, which may still exist; separating the two is the
logical point. -/
theorem no_minimum_of_descent {S : Rat → Prop}
    (h : ∀ x, S x → ∃ y, S y ∧ y < x) :
    ¬ HasMinimumRat S := by
  intro hmin
  obtain ⟨L, hL, hlb⟩ := hmin
  obtain ⟨y, hy, hlt⟩ := h L hL
  have hge := hlb y hy
  grind

/-- A minimum is always the infimum: attainment plus the
lower-bound property is the strongest form of the
infimum statement. -/
theorem minimum_is_infimum {S : Rat → Prop} {L : Rat}
    (hL : S L) (hlb : LowerBoundRat S L) :
    IsInfimumRat S L := by
  refine ⟨hlb, ?_⟩
  intro L' hL'
  exact hL' L hL

/-- Given an infimum, attainment and having a minimum are
the same statement.  Nonattainment is therefore exactly
the failure of the infimum to belong to the set. -/
theorem attainment_iff_hasMinimum {S : Rat → Prop}
    {L : Rat} (h : IsInfimumRat S L) :
    S L ↔ HasMinimumRat S := by
  constructor
  · intro hL
    exact ⟨L, hL, h.1⟩
  · intro hmin
    obtain ⟨L', hL', hlb'⟩ := hmin
    have h1 : L' ≤ L := h.2 L' hlb'
    have h2 : L ≤ L' := h.1 L' hL'
    have h3 : L = L' := by grind
    rw [h3]
    exact hL'

theorem lowerBound_mono_subset {S T : Rat → Prop}
    (hsub : ∀ x, S x → T x) {L : Rat}
    (h : LowerBoundRat T L) : LowerBoundRat S L :=
  fun x hx => h x (hsub x hx)

theorem infimum_singleton (a : Rat) :
    IsInfimumRat (fun x => x = a) a := by
  apply minimum_is_infimum (S := fun x => x = a) rfl
  intro x hx
  rw [hx]; grind

theorem hasMinimum_singleton (a : Rat) :
    HasMinimumRat (fun x => x = a) :=
  ⟨a, rfl, fun x hx => by rw [hx]; grind⟩

/-- The empty set has every rational as a lower bound and
therefore no infimum: a greatest lower bound would be
beaten by itself plus one.  Infeasibility is not an
infimum statement. -/
theorem empty_no_infimum :
    ¬ ∃ L, IsInfimumRat (fun _ => False) L := by
  intro h
  obtain ⟨L, hL⟩ := h
  have hlb : LowerBoundRat (fun _ => False) (L + 1) :=
    fun x hx => False.elim hx
  have hle := hL.2 (L + 1) hlb
  grind

theorem empty_every_lowerBound (L : Rat) :
    LowerBoundRat (fun _ => False) L :=
  fun _x hx => False.elim hx

/-! ## Feasible mean sets for the proxy -/

/-- Means of normalized truncations whose parity proxy is
at most `-c`: the feasible energy set at fixed deficit. -/
@[expose] def deficitMeans (c : Rat) (y : Rat) : Prop :=
  ∃ w n, Normalized w n ∧ parityProxy w n ≤ -c
    ∧ meanPhoton w n = y

/-- Means of normalized truncations with strictly negative
parity proxy: the feasible energy set for the sign flip. -/
@[expose] def negativeParityMeans (y : Rat) : Prop :=
  ∃ w n, Normalized w n ∧ parityProxy w n < 0
    ∧ meanPhoton w n = y

/-- Means of normalized truncations with nonpositive
parity proxy: the non-strict sign condition. -/
@[expose] def nonposParityMeans (y : Rat) : Prop :=
  ∃ w n, Normalized w n ∧ parityProxy w n ≤ 0
    ∧ meanPhoton w n = y

theorem deficitMeans_lowerBound (c : Rat) :
    LowerBoundRat (deficitMeans c) ((1 + c) / 2) := by
  intro y hy
  obtain ⟨w, n, hnorm, hpar, hmean⟩ := hy
  rw [← hmean]
  exact parity_deficit_tradeoff hnorm hpar

/-- At fixed deficit `c` in `[0, 1]` the infimum of the
mean is `(1 + c) / 2` and it is attained: the level-one
distribution is a minimizer, not merely an approximating
sequence.  Fixed-deficit attainment is a proxy-model
fact; it neither asserts nor denies attainment for the
true Wigner mass in issue #1546. -/
theorem deficit_infimum_attained {c : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsInfimumRat (deficitMeans c) ((1 + c) / 2)
      ∧ HasMinimumRat (deficitMeans c) := by
  obtain ⟨w, n, hnorm, hpar, hmean⟩ :=
    deficit_bound_attained_level_one hc0 hc1
  have hmem : deficitMeans c ((1 + c) / 2) :=
    ⟨w, n, hnorm, by rw [hpar]; grind, hmean⟩
  have hlb := deficitMeans_lowerBound c
  exact ⟨minimum_is_infimum hmem hlb,
    ⟨(1 + c) / 2, hmem, hlb⟩⟩

/-- Above deficit one the feasible set is empty, since the
proxy is at least `-1`: no distribution, no infimum, and
every rational is a vacuous lower bound.  The proxy model
has a hard feasibility wall where the true mass quantity
does not; that wall is the fence, stated exactly. -/
theorem deficit_above_one_empty {c : Rat} (hc : 1 < c) :
    ∀ y, ¬ deficitMeans c y := by
  intro y hy
  obtain ⟨w, n, hnorm, hpar, -⟩ := hy
  have hunit := normalized_parity_mem_unit hnorm
  grind

theorem deficit_above_one_no_infimum {c : Rat}
    (hc : 1 < c) :
    ¬ ∃ L, IsInfimumRat (deficitMeans c) L := by
  intro h
  obtain ⟨L, hL⟩ := h
  have hlb : LowerBoundRat (deficitMeans c) (L + 1) := by
    intro y hy
    exact False.elim (deficit_above_one_empty hc y hy)
  have hle := hL.2 (L + 1) hlb
  grind

theorem negativeParityMeans_lowerBound :
    LowerBoundRat negativeParityMeans (1 / 2) := by
  intro y hy
  obtain ⟨w, n, hnorm, hpar, hmean⟩ := hy
  rw [← hmean]
  have h1 := negative_parity_requires_mean_gt_half hnorm hpar
  grind

/-- The strict sign flip has infimum `1 / 2`, approached by
level-one distributions with excited weight just above
one half.  Epsilon-approximation is explicit and rational:
no limiting process is invoked. -/
theorem negativeParityMeans_infimum :
    IsInfimumRat negativeParityMeans (1 / 2) := by
  rw [infimum_epsilon_characterization]
  refine ⟨negativeParityMeans_lowerBound, ?_⟩
  intro eps heps
  by_cases heps1 : eps ≤ 1
  · refine ⟨(1 + eps) / 2, ?_, by grind⟩
    refine ⟨twoLevel 1 ((1 + eps) / 2), 2, ?_, ?_, ?_⟩
    · exact twoLevel_normalized (by omega) (by omega)
        (by grind) (by grind)
    · rw [twoLevel_level_one_parity]; grind
    · rw [twoLevel_level_one_mean]
  · refine ⟨3 / 4, ?_, by grind⟩
    refine ⟨twoLevel 1 (3 / 4), 2, ?_, ?_, ?_⟩
    · exact twoLevel_normalized (by omega) (by omega)
        (by grind) (by grind)
    · rw [twoLevel_level_one_parity]; grind
    · rw [twoLevel_level_one_mean]

/-- Descent inside the strict sign-flip set: below every
feasible mean there is a smaller feasible mean, again by
an explicit level-one distribution. -/
theorem negativeParityMeans_descent :
    ∀ y, negativeParityMeans y →
      ∃ z, negativeParityMeans z ∧ z < y := by
  intro y hy
  obtain ⟨w, n, hnorm, hpar, hmean⟩ := hy
  have hygt : 1 / 2 < y := by
    rw [← hmean]
    exact negative_parity_requires_mean_gt_half hnorm hpar
  by_cases hy1 : y ≤ 1
  · refine ⟨(1 / 2 + y) / 2, ?_, by grind⟩
    refine ⟨twoLevel 1 ((1 / 2 + y) / 2), 2, ?_, ?_, ?_⟩
    · exact twoLevel_normalized (by omega) (by omega)
        (by grind) (by grind)
    · rw [twoLevel_level_one_parity]; grind
    · rw [twoLevel_level_one_mean]
  · refine ⟨3 / 4, ?_, by grind⟩
    refine ⟨twoLevel 1 (3 / 4), 2, ?_, ?_, ?_⟩
    · exact twoLevel_normalized (by omega) (by omega)
        (by grind) (by grind)
    · rw [twoLevel_level_one_parity]; grind
    · rw [twoLevel_level_one_mean]

/-- Headline contrast: the strict sign-flip feasible means
have infimum `1 / 2` and no minimum.  Nonattainment here
is caused by strictness alone, exhibited in a model where
every quantity is an exact rational.  This is the finite
proxy analogue of the infimum / attainment distinction,
not the nonattainment theorem for true Wigner mass
proposed in issue #1546, which is Fierthraix's result in a
different model and is not claimed here. -/
theorem negative_parity_infimum_not_attained :
    IsInfimumRat negativeParityMeans (1 / 2)
      ∧ ¬ HasMinimumRat negativeParityMeans :=
  ⟨negativeParityMeans_infimum,
    no_minimum_of_descent negativeParityMeans_descent⟩

/-- Closing the strict inequality restores the minimizer:
nonpositive proxy has minimum mean exactly `1 / 2`,
attained at excited weight one half with proxy zero.  The
boundary between attainment and nonattainment in this
model is exactly the strictness of the sign condition. -/
theorem nonpos_parity_minimum_attained :
    IsInfimumRat nonposParityMeans (1 / 2)
      ∧ HasMinimumRat nonposParityMeans := by
  have hlb : LowerBoundRat nonposParityMeans (1 / 2) := by
    intro y hy
    obtain ⟨w, n, hnorm, hpar, hmean⟩ := hy
    rw [← hmean]
    have h1 := parity_deficit_tradeoff hnorm
      (c := 0) (by grind)
    grind
  have hmem : nonposParityMeans (1 / 2) := by
    refine ⟨twoLevel 1 (1 / 2), 2, ?_, ?_, ?_⟩
    · exact twoLevel_normalized (by omega) (by omega)
        (by grind) (by grind)
    · rw [twoLevel_level_one_parity]; grind
    · rw [twoLevel_level_one_mean]
  exact ⟨minimum_is_infimum hmem hlb, ⟨1 / 2, hmem, hlb⟩⟩

/-- The three regimes side by side, as one statement:
fixed deficit in `[0, 1]` attains its infimum, the strict
sign flip does not attain its infimum, and deficit above
one is infeasible with no infimum.  Any use of infimum
language for the proxy must say which regime it is in. -/
theorem infimum_regimes_trichotomy {c : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {c' : Rat} (hc' : 1 < c') :
    (IsInfimumRat (deficitMeans c) ((1 + c) / 2)
      ∧ HasMinimumRat (deficitMeans c))
    ∧ (IsInfimumRat negativeParityMeans (1 / 2)
      ∧ ¬ HasMinimumRat negativeParityMeans)
    ∧ ¬ ∃ L, IsInfimumRat (deficitMeans c') L :=
  ⟨deficit_infimum_attained hc0 hc1,
    negative_parity_infimum_not_attained,
    deficit_above_one_no_infimum hc'⟩

end

end LeanPool.WignerMassCompanion
