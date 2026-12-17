/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GridCoupling
public import LeanPool.ConservedThermalRegister.C200KernelDecision

/-! # Literal preservation of the constructive fixed-K near-capacity code -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal Topology
namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Entropy.Pulse Filter

/-- Actual test of a hard decision on the original trajectory. No ideal
configuration, carry, or nuisance state is passed to the decoder. -/
def reject {d k : ℕ} {M : Type*} [DecidableEq M] (enc : M → Fin d → Bool)
    (dec : (Fin (k + 1) → G d) → M) (msg : M) (x : Fin (d + 2) → ℤ)
    (ys : Fin (k + 1) → Fin (d + 2) → ℤ) : ℝ≥0∞ :=
  if dec (specimenReports (addr (enc msg)) x ys) ≠ msg then 1 else 0

/-- An arbitrary *particular* ideal hard encoder and decoder keep their
maximal-error guarantee after one physical write and any stationary closed
hold. Only the common uniform thermal relaxation tail is added. -/
theorem transfer_code {d k : ℕ} {M : Type*} [DecidableEq M] (u a : ℝ) (ha : 0 ≤ a) {T : ℝ}
    (hT : 0 < T) (g : ℝ≥0) (hg : 0 < g) (hgb : g ≤ 2) (bank : BankData (d + 2) u T g)
    (clock : ℝ≥0) (hr : 0 < clock) (enc : M → Fin d → Bool) (dec : (Fin (k + 1) → G d) → M)
    (msg : M) (B : ℝ≥0∞)
    (ideal :
      (∑' x : Fin d → Fin (k + 2) → ℤ,
          if dec (exportCharge 0 Fin.succ (enc msg) x) ≠ msg then
            thermalGrid (k + 2) d (fun _ => u) (fun _ => T) x
          else 0) ≤
        B)
    (H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (hn : ∀ x, ∑' z, H x z = 1)
    (sta : ∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z) :
    let γ := (clock : ℝ) * (g : ℝ) / 2
    let hγ : 0 < γ := by dsimp [γ]; positivity
    let P := fun x y => heat bank.K clock (interval u T a ha γ hγ (d + 2)) x y
    holdReadTest (gibbsProduct u T) (firstRead H P (addr (enc msg))) P k
        (reject enc dec msg) ≤
      B + 2 * ((k : ℝ≥0∞) + 1) * ee (-a * (d + 2 : ℕ)) :=
  by
  intro γ hγ P
  let b (y : Fin (k + 1) → G d) : ℝ≥0∞ := if dec y ≠ msg then 1 else 0
  have t :=
    kernel_same_decision u a ha hT g hg hgb bank clock hr (addr (enc msg)) H hn sta
      (reject enc dec msg) (fun x ys => by unfold reject; split <;> simp)
  apply t.trans; gcongr
  change holdReadTest _ _ _ _ (fun x ys => b (specimenReports (addr (enc msg)) x ys)) ≤ B
  rw [ideal_is_grid u hT (enc msg) b]
  simpa only [b, mul_ite, mul_one, mul_zero] using ideal

open Classical in
/-- At every positive rate strictly below the K-report threshold (true
joint-minus-side Shannon rates), the original constructive code is exponentially
reliable on the native held register. The same quantitative guarantee holds for
all stationary closed holds, not for one prespecified message or hold time. -/
theorem native_fixedK_achievable (k : ℕ) (u : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ hj hd : ℝ,
      Tendsto
          (fun d =>
            shannon
                (directLaw (k + 2) (k + 1) d (fun _ => u) (fun _ => T) (shared 0 Fin.succ)) /
              d)
          atTop (𝓝 hj) ∧
        Tendsto
            (fun d =>
              shannon
                  (directLaw (k + 2) k d (fun _ => u) (fun _ => T) (sideProfile Fin.succ)) /
                d)
            atTop (𝓝 hd) ∧
          hd ≤ hj ∧
            ∀ R : ℝ,
              0 < R →
                R < 1 - (hj - hd) / Real.log 2 →
                  ∃ c : ℝ,
                    0 < c ∧
                      ∀ᶠ d : ℕ in atTop,
                        ∃ w l : ℕ,
                          let F := GaloisField 2 w
                          R * d ≤ (w : ℝ) * l ∧
                            Nat.card (Fin l → F) = 2 ^ (w * l) ∧
                              ∃ enc : (Fin l → F) → Fin d → Bool,
                                ∃ dec : (Fin (k + 1) → G d) → (Fin l → F),
                                  ∀ (msg : Fin l → F) (g : ℝ≥0) (hg : 0 < g) (_ : g ≤ 2)
                                    (bank : BankData (d + 2) u T g) (clock : ℝ≥0)
                                    (hc : 0 < clock),
                                    let γ := (clock : ℝ) * (g : ℝ) / 2
                                    let hγ : 0 < γ := by dsimp [γ]; positivity
                                    let P := fun x y =>
                                      heat bank.K clock
                                        (interval u T 1 (by norm_num) γ hγ (d + 2)) x y
                                    ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                                      (∀ x, ∑' z, H x z = 1) →
                                        (∀ z,
                                            (∑' x, gibbsProduct u T x * H x z) =
                                              gibbsProduct u T z) →
                                          holdReadTest (gibbsProduct u T)
                                              (firstRead H P (addr (enc msg))) P k
                                              (reject enc dec msg) ≤
                                            (ee (-(d : ℝ)) + ee (-c * d)) +
                                              2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ)) :=
  by
  obtain ⟨hj, hd, jt, st, order, go⟩ :=
    true_native_near_capacity (R := k + 2) (k := k) (fun _ => u) (fun _ => T) (fun _ => hT) 0
      Fin.succ
  refine ⟨hj, hd, jt, st, order, ?_⟩
  intro R pos lim
  obtain ⟨c, hc, tail⟩ := go R pos lim; refine ⟨c, hc, ?_⟩
  filter_upwards [tail] with d cert
  obtain ⟨w, l, size, card, enc, dec, good⟩ := cert
  refine ⟨w, l, size, card, enc, dec, ?_⟩
  intro msg g hg hgb bank clock hp γ hγ P H hn sta
  exact
    transfer_code u 1 (by norm_num) hT g hg hgb bank clock hp enc dec msg _ (good msg) H hn
      sta

end C200.Physical.Patch.Array
