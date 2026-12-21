/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzuRivalLaw

/-! Supports the binary-movie formalization, beginning with `canonical_window`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
open A62U12.Family A62U12.Bridge A62U12.Accuracy
open scoped NNReal ENNReal
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : Rival X) (b : X → Bool)
theorem canonical_window (P : Measure (RegularPath X)) [IsProbabilityMeasure P] (law : hiddenLaw
    (rivalSkeleton C) (P.map Subtype.val))
    (k u v z L R l r) (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (hL : 0 ≤ L) (hR : 0 ≤ R) (hl : 0 ≤
        l) (hr :
      l ≤ r)
    (past : pastTiming C b (P.map Subtype.val) k u v z L) (future : futureTiming C b
      (P.map Subtype.val) k u v z R l r) :
    (P.map (readWindow b (-L) (L+R) ∘ Subtype.val)) (windowTest k u v z L R (times l r))=
      ENNReal.ofReal (nativeBin C b k u v z hu hv hz l r) := by
  have mh:=markov_halves_join C b _ law (fun t x y => by rw [rival_instant];split <;> simp_all)
    (native_pin C law) k u v z L R l r past future
  have eq:=native_window_of_halves C b _ k hu hv hz hL hR hl hr mh
  rw [Measure.map_map (readWindow_meas ..) (tint_meas b),Measure.map_map ((readWindow_meas ..).comp
    (tint_meas b)) measurable_subtype_coe] at eq
  exact eq
/-- No uniform clock hypothesis here: the bound pays the *actual* log peak.
It only yields a uniform inverse asymptotic if that penalty is controlled. -/
theorem canonical_price (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k c hc u v z s Λ) (hu : 0 < u)
    (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (hs : 0 < s) (hsw : s < Real.log 2) (hl : 2 * s ≤ hi c) (hΛ : 1 ≤ Λ)
    (peak : ∀ x, exits C x ≤ Λ) (o : X) (ho : b o = false) (i : Inside b) :
    let L := reach k v z;
    let R := outerR k u v z c;
    let m := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L + R)))
          (P.map (readWindow b (-L) (L + R) ∘ Subtype.val)) ≤
        ENNReal.ofReal (u * m * s / 16) →
      pastTiming C b (P.map Subtype.val) k u v z L →
        futureTiming C b (P.map Subtype.val) k u v z R (hi c - s) (hi c) →
          futureTiming C b (P.map Subtype.val) k u v z R (hi c) (hi c + s) →
            (hi c) ^ 2 * m / (2 * s) - (2 / u) * (1 + Real.log Λ) - 3 ≤ dissipation C := by
  intro L R m tv hP hE hF
  let Q := (P.map Subtype.val).map (tint b)
  have eq :
    Q.map (readWindow id (-L) (L + R)) = P.map (readWindow b (-L) (L + R) ∘ Subtype.val) := by
    dsimp only [Q];
    rw [Measure.map_map (readWindow_meas ..) (tint_meas b),
      Measure.map_map ((readWindow_meas ..).comp (tint_meas b)) measurable_subtype_coe];
    rfl
  rw [← eq] at tv
  have join (l r : ℝ) (h : futureTiming C b (P.map Subtype.val) k u v z R l r) :=
    markov_halves_join C b _ law (fun t x y => by rw [rival_instant]; split <;> simp_all)
      (native_pin C law) k u v z L R l r hP h
  obtain ⟨a, q⟩ :=
    tv_native_contrast C b Q k c hc u v z s hu hv hcut hz hshort hs hsw hl tv (join _ _ hE)
      (join _ _ hF)
  apply
    guarded_signal_lower C b hΛ peak hu hs (perGuard_pos k hu hv hz) hl o ho i _ _ _ _ _ a q
  · intro j _
    have bound := physical_guard C b hu.le hv.le hz.le k j
    unfold liveK at bound; rw [reverse_survival_is_guard] at bound
    simpa [mul_comm] using (le_div_iff₀ (C.positive j)).mp bound
  · exact fun _ e => near_bounds C b hu.le hv.le hz.le k e
theorem canonical_inverse (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k c hc u v z s K) (hu : 0 < u)
    (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (hs : 0 < s) (hsw : s < Real.log 2) (hl : 2 * s ≤ hi c) (hs1 : s ≤ 1) (hK : 1 ≤ K)
    (peak : ∀ x, exits C x ≤ K / s ^ 2) (o : X) (ho : b o = false) (i : Inside b) :
    let L := reach k v z;
    let R := outerR k u v z c;
    let m := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L + R)))
          (P.map (readWindow b (-L) (L + R) ∘ Subtype.val)) ≤
        ENNReal.ofReal (u * m * s / 16) →
      pastTiming C b (P.map Subtype.val) k u v z L →
        futureTiming C b (P.map Subtype.val) k u v z R (hi c - s) (hi c) →
          futureTiming C b (P.map Subtype.val) k u v z R (hi c) (hi c + s) →
            6 * (3 + (2 / u) * (2 + Real.log K)) * Real.sqrt s ≤ (hi c) ^ 2 * m / 2 →
              (hi c) ^ 2 * m / (4 * s) ≤ dissipation C := by
  intro L R m tv hP hE hF small
  let Q := (P.map Subtype.val).map (tint b)
  have eq :
    Q.map (readWindow id (-L) (L + R)) = P.map (readWindow b (-L) (L + R) ∘ Subtype.val) := by
    dsimp only [Q];
    rw [Measure.map_map (readWindow_meas ..) (tint_meas b),
      Measure.map_map ((readWindow_meas ..).comp (tint_meas b)) measurable_subtype_coe];
    rfl
  rw [← eq] at tv
  have join (l r : ℝ) (h : futureTiming C b (P.map Subtype.val) k u v z R l r) :=
    markov_halves_join C b _ law (fun t x y => by rw [rival_instant]; split <;> simp_all)
      (native_pin C law) k u v z L R l r hP h
  exact
    window_peak_inverse C b Q k c hc u v z s K hu hv hcut hz hshort hs hsw hs1 hl hK peak o ho
      i tv (join _ _ hE) (join _ _ hF) small
end A62U12.Ideal
