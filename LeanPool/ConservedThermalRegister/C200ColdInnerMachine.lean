/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200AddressIO
public import LeanPool.ConservedThermalRegister.C200ColdNative

/-! # Exact cold Gaussian cells handed directly to the native executable inner code -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding C200.Coding.Resource C200.Physical C200.Entropy.Pulse U3 Finset Filter
open scoped ENNReal Topology
variable {R k L m : ℕ}

/-- Actual stored cell numerator from one physical parameter-name request:
the residual integer ticks are returned to the unique zero site. -/
def coldTicks (name : Fin R → ℕ → Box) (p : ℕ) (j : Fin R) (i : Sites p) :=
  filled (nativeCell (name j p) p p) (2 ^ p) i

/-- Exact normalization at every site for the very numerator table fed to the
joint integer DP. The exponential-accuracy certificate used below is for this table. -/
theorem coldTicks_mass {u T : Fin R → ℝ} {τ : ℝ} {name : Fin R → ℕ → Box} {p : ℕ}
    (ok : ColdOK u T τ L name p) (j : Fin R) : ∑ i, coldTicks name p j i = 2 ^ p :=
  by
  have eq := ok.norm j
  change (∑ i : Sites p, (coldTicks name p j i : ℚ) / 2 ^ p) = 1 at eq
  rw [← sum_div, ← Nat.cast_sum, div_eq_iff (by positivity), one_mul] at eq
  exact_mod_cast eq

/-- From physical parameter names and their scalar precision only: compute the
entire real inner pre-book, its retained indices, and its hard readout table. -/
def coldMachine (L k m : ℕ) (name : Fin R → ℕ → Box) (p : ℕ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den D : ℕ) (g₁ g₂ : G L) : Tables L k m × Counts :=
  measuredBuild L k m (coldTicks name p) site blank read num den (D ^ 2) g₁ g₂

/-- Every retained word of the actually computed inner code has exponentially
small true native bad-block probability and a correct hard decision for every
admissible boundary carry outside that bad set. No supplied approximate
joint distribution, Gaussian digit table, center, decoder, or carry witness. -/
theorem cold_machine_inner {u T : Fin R → ℝ} (tp : ∀ j, 0 < T j) (name : Fin R → ℕ → Box)
    (valid : ∀ j p, (name j p).Valid (u j) (T j) ((1 / 2 : ℚ) ^ p)) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den : ℕ) (hd : 0 < den) {r τ : ℝ}
    (P : TypicalParams u T blank read ((num : ℝ) / den * Real.log 2)) (ht : 0 < τ)
    (margin : r + (num : ℝ) / den * Real.log 2 + 2 * τ ≤ Real.log 2) :
    ∃ M : ℕ,
      0 < M ∧
        ∃ a : ℝ,
          0 < a ∧
            ∃ L₀ : ℝ,
              ∀ᶠ L : ℕ in atTop,
                ∀ t : ℕ,
                  L = t * P.n →
                    ∀ D m : ℕ,
                      0 < m →
                        (m : ℝ) ≤ Real.exp (r * L) →
                          L₀ ≤ L →
                            8 * (k + 1 : ℕ) * Real.log ((D : ℝ) + 1) ≤ τ * L →
                              ∀ g₁ g₂ : G L,
                                let tab :=
                                  (coldMachine L k m name (2 * (M * L)) blank read num den D
                                      g₁ g₂).1
                                m ≤ tab.kept.card ∧
                                  ∀ i ∈ tab.kept,
                                    ∃ evil : Finset (Bundle L k),
                                      (∑ v ∈ evil,
                                            (directLaw R (k + 1) L u T (shared blank read)
                                                v).toReal) ≤
                                          Real.exp (-a * L) ∧
                                        ∀ v ∉ evil,
                                          ∀ h ∈ vectorWindow k (D ^ 2) g₁ g₂,
                                            decideBlock tab
                                                (diagonal tab.centers[i] + v + h) =
                                              some i :=
  by
  classical
  obtain ⟨M, mp, cold⟩ := native_linear_cold_certificate u T tp τ name valid
  have hb : 0 ≤ (num : ℝ) / den * Real.log 2 := by positivity
  obtain ⟨a, ap, L₀, H⟩ := certified_inner tp P hb ht margin
  refine ⟨M, mp, a, ap, L₀, ?_⟩
  filter_upwards [cold] with L ok
  intro t eq; subst L
  intro D m hm size long width g₁ g₂ tab
  let L := t * P.n
  let p := 2 * (M * L)
  let q := coldRows name p
  let Q := finiteReport R k L q site blank read
  let A := fun s =>
    topList ⌈Real.exp ((L : ℝ) * ((num : ℝ) / den * Real.log 2))⌉₊
      (fun z => Q (packReports s z))
  let cs := vectorWindow k (D ^ 2) g₁ g₂
  let W := rivalTable Q A cs
  let c := scannedBook L W (2 * m)
  let kept := retained W c ((2 * (m : ℚ) - 1) * (∑ z, W z) / Fintype.card (G L))
  have qpos (j : Fin R) (x : Sites p) : 0 ≤ q j x := by dsimp [q, coldRows]; positivity
  have h :=
    H t D m hm size long width q qpos ok.norm site (coldCommon name p) ok.le_true ok.le_finite
      ok.error g₁ g₂
  change m ≤ kept.card ∧ _ at h
  have tabEq : tab = build L k m (coldTicks name p) site blank read num den (D ^ 2) g₁ g₂ :=
    measuredBuild_same ..
  have impl :=
    build_exact (coldTicks name p) (fun _ => p) (coldTicks_mass ok) site blank read num den
      (D ^ 2) hd hm g₁ g₂
  change
    (∀ i : Fin (2 * m), _[i] = c i) ∧
      _ = kept ∧ (∀ v, decideBlock _ v = hardIndex c A cs v) at impl
  have center : ∀ i : Fin (2 * m), tab.centers[i] = c i := tabEq ▸ impl.1
  have keep : tab.kept = kept := tabEq ▸ impl.2.1
  have readout : ∀ v, decideBlock tab v = hardIndex c A cs v := tabEq ▸ impl.2.2
  refine ⟨keep ▸ h.1, ?_⟩
  intro i hi
  let E := univ.filter (rawBad c A cs i)
  have inside : i ∈ kept := keep ▸ hi
  have good := h.2 i inside
  change
    (∑ v,
          if rawBad c A cs i v then (directLaw R (k + 1) L u T (shared blank read) v).toReal
          else 0) ≤
        _ ∧
      (∀ v,
        ¬rawBad c A cs i v →
          ∀ h ∈ cs, hardIndex c A cs (diagonal (c i) + v + h) = some i) at good
  refine ⟨E, ?_, ?_⟩
  · rw [show E = univ.filter (rawBad c A cs i) from rfl, Finset.sum_filter]; exact good.1
  · intro v hv sh hs
    have ng : ¬rawBad c A cs i v := by simpa [E] using hv
    rw [readout, center]; exact good.2 v ng sh hs

end C200.Coding.InnerScan
