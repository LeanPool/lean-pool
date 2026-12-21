/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PostPolynomial

/-! # Coupled all-rate physical coding with a fully bit-metered preprocessor -/

@[expose] public section

namespace C200.Physical.Patch.Array
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Filter Finset

/-- The exact raw retained flags, frozen data for the wire-level codec, and
the original-D runtime bound belong to the same code, at the actual choices
used by the original-rate kernel. -/
def WiredPostAt (name : ℕ → Box) (k : ℕ) (ri : ℚ) (M prec num den D : ℕ) : Prop :=
  let L := geom M D
  let d := D / L * L + D % L
  let w := scheduleFloor ri L
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let post := nativePost L p w names 0 Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  let dp :=
    bitInner L p (2 ^ w) names 0 Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  post.table = dp.1 ∧
    (∀ i : Fin (2 * 2 ^ w), post.flags[i] = decide (i ∈ dp.1.kept)) ∧
      post.cost ≤ (postPolynomial M prec k (k + 2) num den).eval D

/-- Prepare the exact postprocessor on *any* original published code geometry.
This form lets the cold, field-symbol and original-experiment proofs all reuse
identical k, ri, M, prec and threshold witnesses, without returning to choice. -/
theorem wiredPost_ready (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) (k : ℕ) {ri : ℚ} (hip : 0 < ri)
    (hi' : ri < 1) {M prec : ℕ} (mp : 0 < M) (pp : 0 < prec) (num den : ℕ) :
    ∀ᶠ D : ℕ in atTop, WiredPostAt name k ri M prec num den D :=
  by
  let names := fun _ : Fin (k + 2) => name
  have ev :=
    memo_eventual names (fun _ => u) (fun _ => T) (fun _ => tp) (fun _ => valid) mp pp
  filter_upwards [ev] with D e
  let L := geom M D; let w := scheduleFloor ri L; let p := 2 * (prec * L)
  have span : w ≤ L := by
    unfold w; rw [scheduleFloor_eq hip.le]
    calc
      _ ≤ ⌊(1 : ℝ) * L⌋₊ :=
        Nat.floor_mono
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hi'.le) (Nat.cast_nonneg L))
      _ = L := by simp
  have d : D / L * L + D % L = D := by rw [Nat.add_comm, Nat.mul_comm, Nat.mod_add_div]
  have z :=
    nativePost_exact L p w names (fun _ => u) (fun _ => T) (fun _ => valid p)
      (fun j => (e j).1) (fun j => (e j).2) 0 Fin.succ num den D (weightAt L L)
      (weightAt L (L - 1))
  have fee :=
    nativePost_poly D M prec w num den span names (fun _ => u) (fun _ => T) (fun _ => valid p)
      (fun j => (e j).1) (fun j => (e j).2) 0 Fin.succ (weightAt L L) (weightAt L (L - 1))
  dsimp only [WiredPostAt]
  rw [show D / geom M D * geom M D + D % geom M D = D from d]
  exact ⟨z.1, z.2.1, fee⟩

/-- One set of witnesses for original unbounded native physical error and
the bounded Boolean rank, carry, rivalry, stable selection and expurgation
construction. No per-depth optimal code or free marginal oracle enters. -/
theorem wired_physical_with_post (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) {r : ℝ} (rp : 0 < r)
    (low : r < integerCapacity (thermalSite u T)) :
    ∃ k : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              WiredAt name u tp k r c ri ro M prec num den D ∧
                                WiredPostAt name k ri M prec num den D :=
  by
  obtain ⟨k, ri, ro, hip, hop, hi', ho', M, prec, num, den, mp, pp, db, c, cp, works⟩ :=
    wired_physical_all_rates name u tp valid rp low
  exact
    ⟨k, ri, ro, hip, hop, hi', ho', M, prec, num, den, mp, pp, db, c, cp,
      works.and (wiredPost_ready name u tp valid k hip hi' mp pp num den)⟩
end C200.Physical.Patch.Array
