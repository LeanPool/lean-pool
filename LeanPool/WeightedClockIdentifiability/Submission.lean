/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.Solution
public import LeanPool.WeightedClockIdentifiability.SolutionK4
public import LeanPool.WeightedClockIdentifiability.SolutionPrime31
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_generic_fixed_table_identification.{v, u_1} :
    ∀ {n N : ℕ} {E : Type u_1} [Fintype E] (T : C109Palomar.Topology n N E)
      (W : Fin (N + 1) → ℝ),
      (∀ (i : Fin (N + 1)), 0 < W i) →
        ∃ (G : MvPolynomial (E × Bool) ℝ),
          have S : Set (E × Bool → ℝ) :=
            {z : E × Bool → ℝ |
              (∀ (q : E × Bool), 0 < z q) ∧
                (MvPolynomial.eval z : MvPolynomial (E × Bool) ℝ → ℝ) G ≠ 0};
          IsOpen S ∧
            S.Nonempty ∧
              {z : E × Bool → ℝ | ∀ (q : E × Bool), 0 < z q} ⊆ closure S ∧
                ∀ (f r : E → ℝ) (R : ℝ) (hf : ∀ (e : E), 0 < f e) (hr : ∀ (e : E), 0 < r e)
                  (hR : 0 < R ∧ R ≤ W 0),
                  C109Palomar.rates f r ∈ S →
                    ∀ {M : ℕ} {F : Type v} [Fintype F] [DecidableEq F]
                      (y : C109Palomar.Model n M F) (V : Fin (M + 1) → ℝ),
                      (∀ (i : Fin (M + 1)), 0 < V i) →
                        y.gain ≤ V 0 →
                          have x :=
                            { graph := T, f := f, r := r, gain := R, hf := hf, hr := hr,
                              hg := hR.left : C109Palomar.Model n N E };
                          C109Palomar.SameTable x y W V →
                            (∀ (d : C109Palomar.Control n → ℝ),
                                (∀ (i : C109Palomar.Control n), 0 < 1 + d i) →
                                  C109Palomar.read x W d = C109Palomar.read y V d) ∧
                              C109Palomar.affinity x = C109Palomar.affinity y :=
  _root_.C109Palomar.generic_fixed_table_identification

public theorem problem_ordinary_generic_identification.{u, v} :
    ∀ {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E]
      (t : C109VenueK4.ControlledK4 n E),
      ∃ (P : MvPolynomial (E × Bool) ℝ),
        P ≠ 0 ∧
          IsOpen (C109VenueK4.positiveLocus P) ∧
            (C109VenueK4.positiveLocus P).Nonempty ∧
              C109VenueK4.positiveOrthant E ⊆ closure (C109VenueK4.positiveLocus P) ∧
                ∀ (m : C109VenueK4.PositiveRates E),
                  C109VenueK4.rateCoordinates m ∈ C109VenueK4.positiveLocus P →
                    ∀ {n' : ℕ} {E' : Type v} [Fintype E'] [DecidableEq E']
                      (t' : C109VenueK4.ControlledK4 n' E')
                      (m' : C109VenueK4.PositiveRates E'),
                      C109VenueK4.matches43 t t' (C109VenueK4.ordinaryReading t m)
                          (C109VenueK4.ordinaryReading t' m') →
                        C109VenueK4.normalizedRates t' m' =
                            C109VenueK4.normalizedRates t m ∧
                          C109VenueK4.cycleExponential t' m' =
                              C109VenueK4.cycleExponential t m ∧
                            C109VenueK4.cycleAffinity t' m' = C109VenueK4.cycleAffinity t m :=
  _root_.C109VenueK4.ordinary_generic_identification

public theorem problem_weighted_generic_identification.{u, v} :
    ∀ {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E]
      (t : C109VenueK4.ControlledK4 n E) (W : Fin (n + 1) → ℝ),
      (∀ (i : Fin (n + 1)), 0 < W i) →
        ∃ (P : MvPolynomial (E × Bool) ℝ),
          P ≠ 0 ∧
            IsOpen (C109VenueK4.positiveLocus P) ∧
              (C109VenueK4.positiveLocus P).Nonempty ∧
                C109VenueK4.positiveOrthant E ⊆ closure (C109VenueK4.positiveLocus P) ∧
                  ∀ (m : C109VenueK4.PositiveRates E),
                    C109VenueK4.rateCoordinates m ∈ C109VenueK4.positiveLocus P →
                      ∀ {n' : ℕ} {E' : Type v} [Fintype E']
                        [DecidableEq E'] (t' : C109VenueK4.ControlledK4 n' E')
                        (m' : C109VenueK4.PositiveRates E') (W' : Fin (n' + 1) → ℝ),
                        (∀ (i : Fin (n' + 1)), 0 < W' i) →
                          C109VenueK4.matches43 t t' (C109VenueK4.weightedReading t m W)
                              (C109VenueK4.weightedReading t' m' W') →
                            C109VenueK4.normalizedRates t' m' =
                                C109VenueK4.normalizedRates t m ∧
                              C109VenueK4.cycleExponential t' m' =
                                  C109VenueK4.cycleExponential t m ∧
                                C109VenueK4.cycleAffinity t' m' =
                                  C109VenueK4.cycleAffinity t m :=
  _root_.C109VenueK4.weighted_generic_identification

public theorem problem_compatible_PRIME31_unique23.{u} :
    ∀ {n : ℕ} {E : Type u} [Fintype E] [DecidableEq E]
      (m : C109VenuePrime31.Model n E),
      C109VenuePrime31.compatiblePRIME31 m →
        C109VenuePrime31.responseA m = C109VenuePrime31.literalA23 ∧
          C109VenuePrime31.responseB m = C109VenuePrime31.literalB23 :=
  _root_.C109VenuePrime31.compatible_PRIME31_unique23
