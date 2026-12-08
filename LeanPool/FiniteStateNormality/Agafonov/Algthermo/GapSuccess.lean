/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.PrefixUpper

/-! # Gale success from a positive empirical margin
This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open Filter
open scoped Topology BigOperators
noncomputable section

private theorem eventually_affine_gt {d : ℝ} (hd : 0 < d) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c < d*(n:ℝ) := by
  have C : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [C.eventually (eventually_gt_atTop (c/d))] with n hn
  exact mul_comm (n:ℝ) d ▸ (div_lt_iff₀ hd).mp hn

private theorem eventually_gale_gt_on_margin {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b)
    (H : ℕ → ℝ) (U D C d : ℝ) (hd : 0 < d)
    (bound : ∀ n : ℕ, 0<n →
      U-H n-D-C/(n:ℝ) ≤
        Real.log (G.galeValue s G.start (prefixList x n))/(n:ℝ))
    (positive : ∀ n : ℕ, 0<G.galeValue s G.start (prefixList x n))
    (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, d ≤ U-H n-D → M < G.galeValue s G.start (prefixList x n) := by
  have mpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [eventually_affine_gt hd (Real.log (max M 1)+C),
    eventually_gt_atTop (0:ℕ)] with n hn hnpos hgap
  have nr : (0:ℝ)<n := Nat.cast_pos.mpr hnpos
  have A := (le_div_iff₀ nr).mp ((sub_le_sub_right hgap (C/(n:ℝ))).trans (bound n hnpos))
  have E : (d-C/(n:ℝ))*(n:ℝ) = d*(n:ℝ)-C := by
    rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt nr)]
  rw [E] at A
  have B : Real.log (max M 1) < Real.log (G.galeValue s G.start (prefixList x n)) :=
    ((lt_sub_iff_add_lt).mpr hn).trans_le A
  exact (le_max_left M 1).trans_lt ((Real.log_lt_log_iff mpos (positive n)).mp B)

/-- A positive score margin at arbitrarily late cutoffs implies ordinary gale success. -/
theorem galeSucceeds_of_frequent_margin {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b)
    (H : ℕ → ℝ) (U D C d : ℝ) (hd : 0 < d)
    (bound : ∀ n : ℕ, 0<n →
      U-H n-D-C/(n:ℝ) ≤ Real.log (G.galeValue s G.start (prefixList x n))/(n:ℝ))
    (positive : ∀ n : ℕ, 0<G.galeValue s G.start (prefixList x n))
    (good : ∃ᶠ n : ℕ in atTop, d ≤ U-H n-D) :
    G.GaleSucceeds s x := by
  intro M N
  have h := (eventually_ge_atTop N).and
    (eventually_gale_gt_on_margin G s x H U D C d hd bound positive M)
  obtain ⟨n, hgap, hN, hn⟩ := (good.and_eventually h).exists
  exact ⟨n,hN,hn hgap⟩

/-- An eventually positive score margin forces gale values to tend to infinity. -/
theorem gale_tendsto_of_eventual_margin {b : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (s : ℝ) (x : ℕ → Fin b)
    (H : ℕ → ℝ) (U D C d : ℝ) (hd : 0 < d)
    (bound : ∀ n : ℕ, 0<n →
      U-H n-D-C/(n:ℝ) ≤ Real.log (G.galeValue s G.start (prefixList x n))/(n:ℝ))
    (positive : ∀ n : ℕ, 0<G.galeValue s G.start (prefixList x n))
    (good : ∀ᶠ n : ℕ in atTop, d ≤ U-H n-D) :
    Tendsto (fun n : ℕ=>G.galeValue s G.start (prefixList x n)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [good, eventually_gale_gt_on_margin G s x H U D C d hd bound positive M]
    with n h hn using (hn h).le

/-- The universal phase gambler has positive gale value on every word. -/
theorem phaseGale_pos {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (s : ℝ) (w : List (Fin b)) :
    let G := universalPhaseGambler hb hm hk
    0<G.galeValue s G.start w := by
  let G := universalPhaseGambler hb hm hk
  have A : ∀ q, 0<G.capital q w := by
    induction w with
    | nil => intro q; exact zero_lt_one
    | cons a w ih =>
      intro q
      exact mul_pos (universalPhaseGambler_positive hb hm hk q a) (ih _)
  have B : 0<(LetterDistribution.uniform b hb).wordMass w := by
    rw [LetterDistribution.uniform_wordMass]
    exact inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hb) _)
  exact mul_pos (Real.rpow_pos_of_pos B _) (A _)

/-- For a single positive entropy margin choose one chunk length and one
positive rational gambler, working for both frequency quantifiers. -/
theorem exists_phaseGambler_of_margin {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (x : ℕ → Fin b) (s : ℝ) (H : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (pool : ∀ k N : ℕ, 0<k → 0<N →
      -(N:ℝ)*H N/(m:ℝ) ≤ (k:ℝ)/(m:ℝ) *
        (∑ j : Fin (N/phaseHorizon m k),∑ r : Fin m,phaseLocalScore (k:=k) x j r)) :
    ∃ k : ℕ, ∃ hk : 0<k,
      let G := universalPhaseGambler hb hm hk
      G.RationalWagers ∧
      ((∃ᶠ n : ℕ in atTop, d ≤ s*Real.log (b:ℝ)-H n/(m:ℝ)) → G.GaleSucceeds s x) ∧
      ((∀ᶠ n : ℕ in atTop, d ≤ s*Real.log (b:ℝ)-H n/(m:ℝ)) →
        Tendsto (fun n : ℕ=>G.galeValue s G.start (prefixList x n)) atTop atTop) := by
  have hd' : 0<d/2 := half_pos hd
  have small := (phaseCodeCost_div_horizon_tendsto hb hm).eventually
    (eventually_lt_nhds hd')
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and small).exists
  let G := universalPhaseGambler hb hm hk
  let D := phaseCodeCost b m k/(phaseHorizon m k:ℝ)
  obtain ⟨C,_,bound⟩ := phaseGaleLog_lower_pooled hb hm hk x s H (fun N hN => pool k N hk hN)
  have margin (n : ℕ) (hn : d ≤ s*Real.log (b:ℝ)-H n/(m:ℝ)) :
      d/2 ≤ s*Real.log (b:ℝ)-H n/(m:ℝ)-D := by
    have hD : D ≤ d/2 := hsmall.le
    apply (le_sub_iff_add_le).mpr
    exact (add_le_add_right hD (d/2)).trans (by rwa [add_halves])
  refine ⟨k,hk,universalPhaseGambler_rational hb hm hk,?_,?_⟩
  · intro h
    exact galeSucceeds_of_frequent_margin G s x (fun n=>H n/(m:ℝ)) _ D C _ hd'
      bound (fun n=>phaseGale_pos hb hm hk s _) (h.mono margin)
  · intro h
    exact gale_tendsto_of_eventual_margin G s x (fun n=>H n/(m:ℝ)) _ D C _ hd'
      bound (fun n=>phaseGale_pos hb hm hk s _) (h.mono margin)


end
end Agafonov.Algthermo
