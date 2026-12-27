/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WignerMassCompanion.Infimum

/-!
# Mixtures of truncated distributions, and the capstone

Issue #1546 records that the unrestricted conjecture
behind Fierthraix's proposal was refuted using mixed
states, while Fierthraix's construction treats a pure,
energy-bounded restriction of Arnhem et al.,
Eqs. (130)-(132).  That history is background here; neither
the refutation nor Fierthraix's pure-state theorems
(original repo `Fierthraix/wigner-mass-energy` v1.0.0,
MIT, OpenAI Codex for Fierthraix) is formalized or claimed
in this package.

What is formalized is the finite diagonal shadow of
mixing: a convex combination of two truncated weight
distributions at the same cutoff.  Mass, mean photon
number, even weight, odd weight, and the parity proxy are
all exactly linear in the mixing parameter, so a mixture's
mean and proxy lie between the endpoints' values.  Mixing
cannot beat the better endpoint, cannot manufacture a
negative proxy from nonnegative endpoints, and cannot
escape the parity-deficit tradeoff: a mixture of
normalized truncations is normalized, so every bound in
this package applies to it unchanged.  In the diagonal
model, mixing is interpolation and nothing more; whatever
mixed states do in the true Wigner setting, they do it
through structure this proxy does not have, and the fence
is stated as theorems rather than left as prose.

The capstone collects the package's fences in one
statement: the proxy is bounded by one, fixed deficit
costs exact mean and attains it, the strict sign flip has
an unattained infimum, tails are Markov-bounded, and
mixtures interpolate.  Claims only what Lean proves.
-/

namespace LeanPool.WignerMassCompanion

public section

/-! ## Convex mixtures of weight distributions -/

/-- Convex mixture of two weight distributions at mixing
parameter `t`: weight `1 - t` on `w`, weight `t` on `v`,
level by level.  The finite diagonal analogue of a mixed
state, with no coherences anywhere. -/
@[expose] def mixWeights (t : Rat) (w v : Nat → Rat)
    (i : Nat) : Rat :=
  (1 - t) * w i + t * v i

theorem mixWeights_zero (w v : Nat → Rat) (i : Nat) :
    mixWeights 0 w v i = w i := by
  unfold mixWeights; grind

theorem mixWeights_one (w v : Nat → Rat) (i : Nat) :
    mixWeights 1 w v i = v i := by
  unfold mixWeights; grind

theorem mixWeights_self (t : Rat) (w : Nat → Rat)
    (i : Nat) :
    mixWeights t w w i = w i := by
  unfold mixWeights; grind

theorem mixWeights_swap (t : Rat) (w v : Nat → Rat)
    (i : Nat) :
    mixWeights t w v i = mixWeights (1 - t) v w i := by
  unfold mixWeights; grind

theorem mixWeights_nonneg {t : Rat} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {w v : Nat → Rat} {n : Nat}
    (hw : NonnegOn w n) (hv : NonnegOn v n) :
    NonnegOn (mixWeights t w v) n := by
  intro i hi
  unfold mixWeights
  have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - t by grind)
    (hw i hi)
  have h2 := Rat.mul_nonneg ht0 (hv i hi)
  grind

/-! ## Linearity of every quantity in the mixture -/

/-- Mass is linear in the mixture: no weight is created or
destroyed by mixing. -/
theorem mixWeights_mass (t : Rat) (w v : Nat → Rat)
    (n : Nat) :
    mass (mixWeights t w v) n
      = (1 - t) * mass w n + t * mass v n := by
  unfold mass mixWeights
  exact sumBelow_const_mul_add (1 - t) t w v n

/-- Mean photon number is linear in the mixture: the mixed
energy is the weighted average of the endpoint energies. -/
theorem mixWeights_mean (t : Rat) (w v : Nat → Rat)
    (n : Nat) :
    meanPhoton (mixWeights t w v) n
      = (1 - t) * meanPhoton w n + t * meanPhoton v n := by
  unfold meanPhoton mixWeights
  rw [← sumBelow_const_mul_add]
  apply sumBelow_congr
  intro i _; grind

theorem mixWeights_evenWeight (t : Rat) (w v : Nat → Rat)
    (n : Nat) :
    evenWeight (mixWeights t w v) n
      = (1 - t) * evenWeight w n + t * evenWeight v n := by
  unfold evenWeight mixWeights
  rw [← sumBelow_const_mul_add]
  apply sumBelow_congr
  intro i _
  split <;> grind

theorem mixWeights_oddWeight (t : Rat) (w v : Nat → Rat)
    (n : Nat) :
    oddWeight (mixWeights t w v) n
      = (1 - t) * oddWeight w n + t * oddWeight v n := by
  unfold oddWeight mixWeights
  rw [← sumBelow_const_mul_add]
  apply sumBelow_congr
  intro i _
  split <;> grind

/-- The parity proxy is linear in the mixture.  This one
identity is why diagonal mixing cannot do what coherence
does: the proxy of a mixture is an average, never an
amplification. -/
theorem mixWeights_parity (t : Rat) (w v : Nat → Rat)
    (n : Nat) :
    parityProxy (mixWeights t w v) n
      = (1 - t) * parityProxy w n
        + t * parityProxy v n := by
  unfold parityProxy mixWeights
  rw [← sumBelow_const_mul_add]
  apply sumBelow_congr
  intro i _; grind

/-- Headline linearity bundle: mass, mean, and parity of a
mixture are simultaneously the same convex combinations of
the endpoint values. -/
theorem mixture_linearity (t : Rat) (w v : Nat → Rat)
    (n : Nat) :
    mass (mixWeights t w v) n
        = (1 - t) * mass w n + t * mass v n
      ∧ meanPhoton (mixWeights t w v) n
        = (1 - t) * meanPhoton w n + t * meanPhoton v n
      ∧ parityProxy (mixWeights t w v) n
        = (1 - t) * parityProxy w n
          + t * parityProxy v n :=
  ⟨mixWeights_mass t w v n, mixWeights_mean t w v n,
    mixWeights_parity t w v n⟩

theorem mixWeights_normalized {t : Rat} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {w v : Nat → Rat} {n : Nat}
    (hw : Normalized w n) (hv : Normalized v n) :
    Normalized (mixWeights t w v) n := by
  refine ⟨mixWeights_nonneg ht0 ht1 hw.1 hv.1, ?_⟩
  rw [mixWeights_mass, hw.2, hv.2]; grind

/-! ## Betweenness: mixing interpolates, never extrapolates -/

/-- A convex combination lies between its endpoints.  The
single arithmetic fact behind every no-free-lunch result
for mixtures in this module. -/
theorem convex_between {t a b : Rat} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hab : a ≤ b) :
    a ≤ (1 - t) * a + t * b
      ∧ (1 - t) * a + t * b ≤ b := by
  have h1 : (0 : Rat) ≤ t * (b - a) :=
    Rat.mul_nonneg ht0 (by grind)
  have h2 : (0 : Rat) ≤ (1 - t) * (b - a) :=
    Rat.mul_nonneg (by grind) (by grind)
  constructor <;> grind

theorem convex_between' {t a b : Rat} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (a ≤ (1 - t) * a + t * b
        ∧ (1 - t) * a + t * b ≤ b)
      ∨ (b ≤ (1 - t) * a + t * b
        ∧ (1 - t) * a + t * b ≤ a) := by
  by_cases hab : a ≤ b
  · exact Or.inl (convex_between ht0 ht1 hab)
  · have hba : b ≤ a := by grind
    have h := convex_between (t := 1 - t) (a := b) (b := a)
      (by grind) (by grind) hba
    refine Or.inr ⟨?_, ?_⟩ <;> grind

/-- Strict betweenness at interior mixing parameters:
a genuine mixture of distinct endpoint values is strictly
between them, so it attains neither endpoint's optimum. -/
theorem convex_strict_between {t a b : Rat}
    (ht0 : 0 < t) (ht1 : t < 1) (hab : a < b) :
    a < (1 - t) * a + t * b
      ∧ (1 - t) * a + t * b < b := by
  have h1 : (0 : Rat) < t * (b - a) := by
    have hpos : 0 < b - a := by grind
    have := Rat.mul_pos ht0 hpos
    exact this
  have h2 : (0 : Rat) < (1 - t) * (b - a) := by
    have hpos : 0 < b - a := by grind
    have := Rat.mul_pos (show (0 : Rat) < 1 - t by grind)
      hpos
    exact this
  constructor <;> grind

/-- Headline betweenness: the mean and the parity proxy of
a mixture each lie between the endpoint values, in
whichever order the endpoints come. -/
theorem mixture_between_endpoints {t : Rat} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (w v : Nat → Rat) (n : Nat) :
    ((meanPhoton w n
        ≤ meanPhoton (mixWeights t w v) n
        ∧ meanPhoton (mixWeights t w v) n
          ≤ meanPhoton v n)
      ∨ (meanPhoton v n
        ≤ meanPhoton (mixWeights t w v) n
        ∧ meanPhoton (mixWeights t w v) n
          ≤ meanPhoton w n))
    ∧ ((parityProxy w n
        ≤ parityProxy (mixWeights t w v) n
        ∧ parityProxy (mixWeights t w v) n
          ≤ parityProxy v n)
      ∨ (parityProxy v n
        ≤ parityProxy (mixWeights t w v) n
        ∧ parityProxy (mixWeights t w v) n
          ≤ parityProxy w n)) := by
  rw [mixWeights_mean, mixWeights_parity]
  exact ⟨convex_between' ht0 ht1, convex_between' ht0 ht1⟩

/-- Mixing cannot beat a common floor: if both endpoints
have mean at least `L`, so does every mixture.  In
particular the deficit tradeoff floor `(1 + c) / 2` is
mixture-proof. -/
theorem mixture_mean_ge_of_endpoints {t : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w v : Nat → Rat}
    {n : Nat} {L : Rat}
    (hw : L ≤ meanPhoton w n) (hv : L ≤ meanPhoton v n) :
    L ≤ meanPhoton (mixWeights t w v) n := by
  rw [mixWeights_mean]
  have h1 : (0 : Rat) ≤ (1 - t) * (meanPhoton w n - L) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : (0 : Rat) ≤ t * (meanPhoton v n - L) :=
    Rat.mul_nonneg ht0 (by grind)
  grind

theorem mixture_mean_le_of_endpoints {t : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w v : Nat → Rat}
    {n : Nat} {U : Rat}
    (hw : meanPhoton w n ≤ U) (hv : meanPhoton v n ≤ U) :
    meanPhoton (mixWeights t w v) n ≤ U := by
  rw [mixWeights_mean]
  have h1 : (0 : Rat) ≤ (1 - t) * (U - meanPhoton w n) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : (0 : Rat) ≤ t * (U - meanPhoton v n) :=
    Rat.mul_nonneg ht0 (by grind)
  grind

/-- Mixing cannot manufacture a negative proxy: if both
endpoints have nonnegative parity proxy, every mixture
does too.  The sign flip must already be present in an
endpoint; interpolation creates no new sign. -/
theorem mixture_parity_nonneg_of_endpoints {t : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w v : Nat → Rat}
    {n : Nat}
    (hw : 0 ≤ parityProxy w n) (hv : 0 ≤ parityProxy v n) :
    0 ≤ parityProxy (mixWeights t w v) n := by
  rw [mixWeights_parity]
  have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - t by grind)
    hw
  have h2 := Rat.mul_nonneg ht0 hv
  grind

theorem mixture_parity_neg_of_endpoints {t : Rat}
    (ht0 : 0 < t) (ht1 : t < 1) {w v : Nat → Rat}
    {n : Nat}
    (hw : parityProxy w n < 0) (hv : parityProxy v n < 0) :
    parityProxy (mixWeights t w v) n < 0 := by
  rw [mixWeights_parity]
  have h1 : (1 - t) * parityProxy w n < 0 := by
    have hpos : 0 < (1 - t) * (-parityProxy w n) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  have h2 : t * parityProxy v n < 0 := by
    have hpos : 0 < t * (-parityProxy v n) :=
      Rat.mul_pos ht0 (by grind)
    grind
  grind

/-- A common deficit is preserved by mixing: endpoints at
proxy at most `-c` mix to proxy at most `-c`, and the
mixed mean still pays the tradeoff floor. -/
theorem mixture_deficit_preserved {t : Rat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {w v : Nat → Rat}
    {n : Nat} {c : Rat}
    (hw : Normalized w n) (hv : Normalized v n)
    (hpw : parityProxy w n ≤ -c)
    (hpv : parityProxy v n ≤ -c) :
    parityProxy (mixWeights t w v) n ≤ -c
      ∧ (1 + c) / 2 ≤ meanPhoton (mixWeights t w v) n := by
  have hnorm := mixWeights_normalized ht0 ht1 hw hv
  have hpar : parityProxy (mixWeights t w v) n ≤ -c := by
    rw [mixWeights_parity]
    have h1 : (0 : Rat)
        ≤ (1 - t) * (-c - parityProxy w n) :=
      Rat.mul_nonneg (by grind) (by grind)
    have h2 : (0 : Rat) ≤ t * (-c - parityProxy v n) :=
      Rat.mul_nonneg ht0 (by grind)
    grind
  exact ⟨hpar, parity_deficit_tradeoff hnorm hpar⟩

/-- The tradeoff applies to mixtures unchanged, because a
mixture of normalized truncations is normalized.  There
is no diagonal-mixture loophole in the finite model; any
mixed-state advantage in the true Wigner setting lives
outside this proxy, which is exactly the fence. -/
theorem mixture_tradeoff {t : Rat} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {w v : Nat → Rat} {n : Nat} {c : Rat}
    (hw : Normalized w n) (hv : Normalized v n)
    (hc : parityProxy (mixWeights t w v) n ≤ -c) :
    (1 + c) / 2 ≤ meanPhoton (mixWeights t w v) n :=
  parity_deficit_tradeoff
    (mixWeights_normalized ht0 ht1 hw hv) hc

/-- Mixing vacuum with a level-one distribution is again
a level-one distribution, at scaled excited weight:
mixtures do not leave the two-level family that attains
the bound, they only move along it. -/
theorem mixture_vacuum_level_one {t eps : Rat} :
    ∀ i, mixWeights t (twoLevel 1 0) (twoLevel 1 eps) i
      = twoLevel 1 (t * eps) i := by
  intro i
  unfold mixWeights twoLevel spike
  by_cases hi0 : i = 0
  · subst hi0; simp; grind
  by_cases hi1 : i = 1
  · subst hi1; simp; grind
  · simp [hi0, hi1]; grind

/-! ## Capstone -/

/-- Capstone: the finite proxy fences in one statement.
The absolute proxy of a normalized truncation is at most
one and below every target `M > 1`; fixed deficit `c` in
`[0, 1]` costs mean at least `(1 + c) / 2` and that cost
is attained; the strict sign flip has infimum `1 / 2`
with no minimum; mean at most `1 / 10` forces proxy at
least `4 / 5`; tails obey the Markov bound; and mixtures
interpolate mean and proxy between endpoints.  Every
clause is about the diagonal finite proxy defined in this
package.  None of it restates or claims Fierthraix's
theorems about true absolute Wigner mass in issue #1546,
and the contrast between the two models is the point. -/
theorem capstone_finite_proxy_limits {c : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ w n, Normalized w n → ∀ M : Rat, 1 < M →
        absRat (parityProxy w n) < M)
      ∧ (∀ w n, Normalized w n →
          parityProxy w n ≤ -c →
          (1 + c) / 2 ≤ meanPhoton w n)
      ∧ (∃ w n, Normalized w n ∧ parityProxy w n = -c
          ∧ meanPhoton w n = (1 + c) / 2)
      ∧ (IsInfimumRat negativeParityMeans (1 / 2)
          ∧ ¬ HasMinimumRat negativeParityMeans)
      ∧ (∀ w n, Normalized w n →
          meanPhoton w n ≤ 1 / 10 →
          4 / 5 ≤ parityProxy w n)
      ∧ (∀ (w : Nat → Rat) (m n : Nat), m ≤ n →
          NonnegOn w n →
          (m : Rat) * tailWeight w m n ≤ meanPhoton w n)
      ∧ (∀ (t : Rat) (w v : Nat → Rat) (n : Nat),
          mass (mixWeights t w v) n
            = (1 - t) * mass w n + t * mass v n
          ∧ meanPhoton (mixWeights t w v) n
            = (1 - t) * meanPhoton w n
              + t * meanPhoton v n
          ∧ parityProxy (mixWeights t w v) n
            = (1 - t) * parityProxy w n
              + t * parityProxy v n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w n h M hM
    exact origin_proxy_cannot_reach_mass_above_one h hM
  · intro w n h hc
    exact parity_deficit_tradeoff h hc
  · exact deficit_bound_attained_level_one hc0 hc1
  · exact negative_parity_infimum_not_attained
  · intro w n h hE
    exact threshold_mean_tenth h hE
  · intro w m n hmn h
    exact tail_markov_bound hmn h
  · intro t w v n
    exact mixture_linearity t w v n

end

end LeanPool.WignerMassCompanion
