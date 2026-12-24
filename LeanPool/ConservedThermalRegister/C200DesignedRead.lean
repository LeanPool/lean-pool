/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200NativeReadCode
public import LeanPool.ConservedThermalRegister.GlobalRate

/-! # Joining the physical read clock to the complete designed bank
The transport is the equality between the computed number of consecutive sites
and d+2. No unphysical bijection or comparison chain replaces the integer array.
-/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Patch.Array
open Jump U3

/-- The dimension-indexed literal move kernel and already-proved native estimates.
This is used only to transport the constructed object across equality of site counts. -/
structure BankData (N : ℕ) (u T : ℝ) (g : ℝ≥0) where
  /-- Actual attempt kernel on the ordered raw sites. -/
  K : (Fin N → ℤ) → PMF (Fin N → ℤ)
  /-- Invariance of the physical unbounded product Gaussian. -/
  sta : ∀ y, (∑' x, gibbsProduct u T x * K x y) = gibbsProduct u T y
  /-- The lower bound supplied by the true proposal bank and proved geometric comparison. -/
  gap :
    ∀ f : (Fin N → ℤ) → ℝ,
      (g : ℝ≥0∞) * spread (gibbsProduct u T) f ≤ jumpEnergy (gibbsProduct u T) K f

/-- Spectral lower bound per genuine, uniformly chosen, signed proposal. -/
def bankRate (d m : ℕ) (T : ℝ) :=
  rate (5 * (1 + d / m)) T ((d + 3 * (design d m).length : ℕ) : ℝ≥0∞)⁻¹

/-- The complete signed bank has a nonzero, finite per-tick spectral lower bound. -/
theorem bankRate_bounds (d m : ℕ) (T : ℝ) : 0 < bankRate d m T ∧ bankRate d m T ≤ 2 :=
  by
  have p :=
    rate_bounds (5 * (1 + d / m)) T (w₀ := ((d + 3 * (design d m).length : ℕ) : ℝ≥0∞)⁻¹)
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  exact
    ⟨p.1, by change rate _ _ _ ≤ 2; exact_mod_cast (p.2.trans (by norm_num : (1 : ℝ) ≤ 2))⟩

/-- The actual contiguous register with all allowed crossing moves, transported
in original physical order to its manuscript type (Fin (d+2) → ℤ). -/
def rawBank {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    BankData (d + 2) u T (bankRate d m T) :=
  by
  let n := lengthSum (design d m)
  have hn : n = d + 2 := (design_size hm hd).2.2.2.1
  apply hn ▸ (show BankData n u T (bankRate d m T) from ?_)
  refine ⟨bankKernel hm hd u T, ?_, fun f => bank_gap hm hd u hT f⟩
  have : Nonempty (Bank d m) := Fintype.card_pos_iff.mp (by rw [(bank_card hm hd).1]; omega)
  let w := equalColumns (Bank d m)
  have bal :=
    row_balance (gibbsProduct (m := n) u T) (proposal w (bankCol d m))
      (proposal_neg w (bankCol d m)) (fun x => (gibbs_valid u hT x).1)
      (fun x => (gibbs_valid u hT x).2)
  intro y
  change
    (∑' x, gibbsProduct u T x * row (gibbsProduct u T) (proposal w (bankCol d m)) x y) = _
  simp_rw [bal]; rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Physical-time code on one balanced complete bank: one actual non-lazy
Metropolis clock, any positive finite proposal intensity, arbitrary lawful
closed hold, all ordered endpoints, and the explicit exp(-a(d+2)) penalty.
No variational, read-error, or conditional-mixing premise remains. -/
theorem physical_bank_code {M : Type*} [Fintype M] [Nonempty M] {d m k : ℕ}
    (hm : 0 < m) (hd : m ≤ d) (u a : ℝ) (ha : 0 ≤ a) {T : ℝ} (hT : 0 < T)
    (S : Side d k → Finset (G d)) (clock : ℝ≥0) (hr : 0 < clock) :
    let bank := rawBank hm hd u hT
    let g := bankRate d m T
    let γ := (clock : ℝ) * (g : ℝ) / 2
    let hγ : 0 < γ := by
      have h := (bankRate_bounds d m T).1
      change 0 < (clock : ℝ) * ((bankRate d m T : ℝ≥0) : ℝ) / 2; positivity
    let P := fun x y => heat bank.K clock (interval u T a ha γ hγ (d + 2)) x y
    let p := chargeMass (thermalSite u T) d
    let q := @gibbsProduct (d + 2) u T
    ∃ (code : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ),
      (∀ y b, D y b = 0 ∨ D y b = 1) ∧
        (∀ y, ∑ b, D y b ≤ 1) ∧
          ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
            (∀ x, ∑' z, H x z = 1) →
              (∀ z, (∑' x, q x * H x z) = q z) →
                ∀ b,
                  holdReadTest q (firstRead H P (code b)) P k (specimenFailure (code b) D b) ≤
                    ENNReal.ofReal
                        (2 *
                          (missed p S +
                            (2 * (Fintype.card M : ℝ) - 1) * haarMass d *
                              (∑ t, sideNoise p t * (S t).card))) +
                      (2 * ((k : ℝ≥0∞) + 1)) * ee (-a * (d + 2 : ℕ)) :=
  variational_code u a ha hT S (rawBank hm hd u hT).K (rawBank hm hd u hT).sta
    (bankRate d m T) clock (bankRate_bounds d m T).1 (bankRate_bounds d m T).2 hr
    (fun h _ => (rawBank hm hd u hT).gap (fun x => (h x).toReal))

end C200.Physical.Patch.Array
