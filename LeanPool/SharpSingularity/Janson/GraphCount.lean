/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Twin.Lemma12

/-!
# The number of `d`-regular graphs

Janson's formula in the configuration model gives the classical asymptotic count
(Bender–Canfield, Bollobás): for fixed `d ≥ 1`, as `n → ∞` with `nd` even,

  `#{simple d-regular graphs on [n]} · (d!)^n / (nd - 1)!! → exp (-(d² - 1)/4)`.
-/

@[expose] public section

namespace SharpSingularity

open Finset Filter Topology

theorem pairProb_simple_eq_count (n d : ℕ) (hn : Even (n * d)) :
    pairProb n d IsSimplePairing =
      ((regularGraphs n d).card * d.factorial ^ n : ℝ) / (n * d - 1).doubleFactorial := by
  classical
  have h2 : ((pairings n d).filter IsSimplePairing).card =
      d.factorial ^ n * (regularGraphs n d).card := by
    have := card_simple_pairings_filter (n := n) (d := d) (fun _ => True)
    convert this using 3 <;> simp
  unfold pairProb
  rw [card_pairings]
  unfold pairCount
  rw [ite_eq_left hn]
  congr 1
  rw [show ((pairings n d).filter IsSimplePairing) = ((pairings n d).filter IsSimplePairing)
    from rfl]
  convert congrArg (fun m : ℕ => (m : ℝ)) h2 using 1
  push_cast
  ring

/-- **Asymptotic number of `d`-regular graphs.** -/
theorem tendsto_card_regularGraphs (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((regularGraphs n d).card * d.factorial ^ n : ℝ) /
      (n * d - 1).doubleFactorial) (evenAtTop d)
      (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  rw [tendsto_evenAtTop_iff]
  refine (tendsto_evenAtTop_iff.mp (tendsto_pairProb_simple d hd)).congr fun i => ?_
  exact pairProb_simple_eq_count i.val d i.property

end SharpSingularity
