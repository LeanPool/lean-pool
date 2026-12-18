/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Windows

/-! # Finite walk on the ordered-prime sequence

The two analytic inputs are the raising estimate for the wave class and
the high-level estimate on the marked sequence. Theorem LocalEstimates.initial
then excludes the starting pairing at level one. The geometry of the support,
harmonic Cauchy–Schwarz at the lower endpoint, all norm and recurrence
identities, and the walk are proved inside the reduction.
-/

@[expose] public section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

/-- Harmonic complex inner product, linear in the first entry. -/
def ip (a b : ℕ → ℂ) : ℂ := ∑' n : ℕ, a n * conj (b n) / (n : ℂ)

theorem re_ip (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip a b).re = cross a b := by
  classical
  let S := (show (support b).Finite from hb).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : b n = 0 := by simpa [S] using hn
  rw [ip, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn]),
    Complex.re_sum, cross, tsum_eq_sum (s := S) (fun n hn => by simp [term, hs n hn])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp [term, Complex.mul_re]

theorem re_ip_real (f : ℕ → ℝ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip (fun n => (f n : ℂ)) b).re = pairing f b := by
  rw [re_ip _ hb]
  refine tsum_congr fun n => ?_
  simp [term]

theorem cross_diff_le (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) (v : ℝ) :
    |cross a b - v| ≤ ‖ip a b - (v : ℂ)‖ := by
  simpa only [Complex.sub_re, Complex.ofReal_re, re_ip _ hb] using
    Complex.abs_re_le_norm (ip a b - (v : ℂ))

/-- Prime and support parameters. The first band is P and Q is the
independently marked exterior range, which may be a union of many bands. -/
structure Ranges (P Q : Finset ℕ) (Z B δ : ℝ) : Prop where
  first : ∀ p ∈ P, Nat.Prime p
  second : ∀ q ∈ Q, Nat.Prime q
  disjoint : Disjoint P Q
  mass_second : 2 ≤ mass Q
  center_pos : 0 < Z
  band_pos : 0 < B
  narrow : ∀ p ∈ P, B ≤ (p : ℝ) ∧ (p : ℝ) ≤ B * (2 : ℝ) ^ (δ ^ 10)

/-- The A.5 comparison in its sum-of-errors form and the consequence of
A.16 on aligned tests with harmonic weights. Neither estimate asserts a
gain, a contraction, or a bound on intermediate pairings. -/
structure LocalEstimates (cost : Cost) (P Q : Finset ℕ) (J : ℕ) (Z B δ z R C : ℝ) : Prop where
  raise {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (center Z B j) r a → cost j k a →
    ∃ c : ℕ → ℂ, InWindow (center Z B (j + 1)) (r + 2 * δ ^ 10) c ∧ cost (j + 1) (2 * k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)
  terminal {r k : ℝ} {a : ℕ → ℂ} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (center Z B J) r a → cost J k a → size a ≤ 1 →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

namespace LocalEstimates

variable {cost : Cost} {P Q : Finset ℕ} {J : ℕ} {Z B δ z R C : ℝ}
variable (H : LocalEstimates cost P Q J Z B δ z R C)
variable (hcost : CostRules cost P) (hrange : Ranges P Q Z B δ)
include H hcost hrange

/-- Concrete estimates give every hypothesis of the abstract walk. -/
theorem toEstimates :
    (model (tests cost Z B) P Q).Estimates J δ z R C := by
  have hξ : 0 ≤ δ ^ 10 := by positivity
  have hclosed := hcost.closed hrange.center_pos hrange.band_pos hξ hrange.first hrange.narrow
  refine {
    toRules := hclosed.rules hrange.first hrange.second hrange.disjoint
    raise := ?_
    low := ?_
    terminal := ?_ }
  · intro j r k a hj hj' hr hr' hk hk' ha
    obtain ⟨c, hc, hkc, e⟩ := H.raise hj hj' hr hr' hk hk' ha.1 ha.2
    have hb := Band.finite_U hrange.first hc.finite
    refine ⟨c, ⟨hc, hkc⟩, le_trans ?_ e⟩
    exact add_le_add_left (add_le_add_right (cross_diff_le a hb _) _) _
  · intro r k a _ hr _ _ ha
    exact low hrange.second hrange.mass_second
      (ha.1.supported64 (center_pos hrange.center_pos hrange.band_pos _) hr)
  · intro r k a hr hr' hk hk' ha hu
    have he := H.terminal hr hr' hk hk' ha.1 ha.2 hu
    have hre := le_trans (Complex.re_le_norm _) he
    rw [re_ip_real _ ha.1.finite] at hre
    exact hre

/-- The concrete §A.17 conclusion. The real pairing here has exactly
the level-one marked function appearing after selection of a band. -/
theorem initial (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    pairing (fun n => L n * mark Q n * mark P n) d < δ / 2 := by
  have hu := size_le_four (hd.supported16 hrange.center_pos) (hcost.unit hk)
  have hc : InWindow (center Z B 1) 2 d := by
    rw [center_succ hrange.band_pos 0, pow_zero, mul_one]
    exact hd
  have hh : pairing (F P (mark Q) 1) d < δ / 2 :=
    (H.toEstimates hcost hrange).initial hJ hδ hz hR hC ⟨hc, hk⟩ hu
  have hF : F P (mark Q) 1 = fun n => L n * mark Q n * mark P n :=
    funext (F_one hrange.first)
  rwa [hF] at hh

/-- The same conclusion with the original complex pairing. -/
theorem initial_re (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    (ip (fun n => ((L n * mark Q n * mark P n : ℝ) : ℂ)) d).re < δ / 2 := by
  rw [re_ip_real _ hd.finite]
  exact H.initial hcost hrange hJ hδ hz hR hC hd hk

end LocalEstimates
end Chowla.Levels.Harmonic
