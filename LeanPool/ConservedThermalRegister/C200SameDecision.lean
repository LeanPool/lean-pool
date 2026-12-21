/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DesignedRead

/-! # Uniform total-variation test transfer without changing the message code -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Patch.Array
open Jump U3

/-- For every fixed binary command address and every bounded decision on the
initial configuration and the complete ordered read path, the physical error
is at most its independent-equilibrium error plus the uniform thermal tail.
In particular the native constructive decoder is retained without modification. -/
theorem same_decision {d m k : ℕ} (hm : 0 < m) (hd : m ≤ d) (u a : ℝ) (ha : 0 ≤ a) {T : ℝ}
    (hT : 0 < T) (clock : ℝ≥0) (hr : 0 < clock) (cmd : G d)
    (H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞) (hn : ∀ x, ∑' z, H x z = 1)
    (sta : ∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z)
    (test : (Fin (d + 2) → ℤ) → (Fin (k + 1) → Fin (d + 2) → ℤ) → ℝ≥0∞)
    (hb : ∀ x ys, test x ys ≤ 1) :
    let bank := rawBank hm hd u hT
    let g := bankRate d m T
    let γ := (clock : ℝ) * (g : ℝ) / 2
    let hγ : 0 < γ := by
      have h := (bankRate_bounds d m T).1
      change 0 < (clock : ℝ) * ((bankRate d m T : ℝ≥0) : ℝ) / 2; positivity
    let P := fun x y => heat bank.K clock (interval u T a ha γ hγ (d + 2)) x y
    let q := @gibbsProduct (d + 2) u T
    holdReadTest q (firstRead H P cmd) P k test ≤
      holdReadTest q (fun _ => q) (fun _ => q) k test +
        (2 * ((k : ℝ≥0∞) + 1)) * ee (-a * (d + 2 : ℕ)) :=
  by
  intro bank g γ hγ P q
  let s := ee (-a * (d + 2 : ℕ))
  let A := shellCut u T a
  let r := ee (-(2 * γ) * readInterval u T a γ (d + 2))
  have pn (x) : ∑' y, P x y = 1 := (heat bank.K clock _ x).tsum_coe
  have gap (h : (Fin (d + 2) → ℤ) → ℝ≥0∞) (hh : ∀ x, h x ≤ 1) :
    eavg q (fun z => rowDefect q P h z ^ 2) ≤ r :=
    by
    have b :=
      native_read_decay (gibbsP (d + 2) u hT) bank.K bank.sta g (bankRate_bounds d m T).2
        (fun f _ => bank.gap (fun x => (f x).toReal)) h hh clock
        (interval u T a ha γ hγ (d + 2))
    apply b.trans_eq; congr 1
    change
      -((clock : ℝ) * (g : ℝ)) * readInterval u T a γ (d + 2) =
        -(2 * ((clock : ℝ) * (g : ℝ) / 2)) * readInterval u T a γ (d + 2);
    ring
  have bu := scheduled_budgets u a hT hγ (d + 2)
  have rows := shell_rows_of_gap u A hT H P hn pn sta r s s bu.1 bu.2 gap
  have z :=
    gibbs_joint_transfer u A hT (firstRead H P cmd) P (firstRead_norm H P hn pn _) pn s s
      (fun x hx h hh => (rows x hx h hh).1 cmd) (fun x hx h hh => (rows x hx h hh).2) k test
      hb
  apply z.trans_eq
  dsimp only [A, s]; rw [chosen_tail u a hT (d + 2)]; ring
end C200.Physical.Patch.Array
