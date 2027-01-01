/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop37.Prop71Start

/-! # Verifying the history hypotheses for Proposition 7.1 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop37

open Finset Process HorizInfo

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

section Coord

variable {π : Proc N Φ C} (hH : π.Hyp)

open Classical in
theorem xN_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) : xN π l g' = xN π l g := by
  funext x; unfold xN; rw [e]

open Classical in
theorem yN_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) : yN π l g' = yN π l g := by
  funext x; unfold yN c0; rw [e]

open Classical in
theorem sN_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) : sN π l g' = sN π l g := by
  funext x; unfold sN c0; rw [e]

open Classical in
include hH in
theorem xN_mem_hist {l : ℕ} {g g' : Φ} (e : π.hist l g' = π.hist l g) :
    0 ≤ xN π l g g' ∧ xN π l g g' < 1 := by
  obtain ⟨h1, h2, h3⟩ := Proc.hist_props hH l g'
  rw [e] at h1 h2 h3
  obtain ⟨hx1, hx2⟩ := h3 _ h2
  have hW : 0 < rootW (π.hist l g) := by unfold rootW; linarith
  have f1 := frac_nonneg π.J (π.θ l (π.hist l g)).1 (π.tail l 0)
  have f2 := frac_lt_one π.J (π.θ l (π.hist l g)).1 (π.tail l 0)
  unfold xN Proc.rootX
  unfold rootW at hW ⊢
  constructor
  · apply div_nonneg _ hW.le; nlinarith
  · rw [div_lt_one hW]; nlinarith

open Classical in
include hH in
theorem sN_mem (l : ℕ) (g : Φ) : 0 ≤ sN π l g g ∧ sN π l g g < 1 := by
  have hm := hH.mem_cell l g
  unfold Proc.Icell at hm
  have hw := hH.wc_pos (π.cell l (π.S g))
  unfold sN c0
  rw [Proc.hist_fst]
  constructor
  · exact div_nonneg (by linarith [hm.1]) hw.le
  · rw [div_lt_one hw]; linarith [hm.2]

end Coord

open Classical in
theorem Hy_of {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ)
    (lam0 : ℝ) (K : ℕ) (g₀ : Φ)
    (hmaj : ∀ (f : (sdOf π l T dep lam0).Om (π.hist l g₀)) i,
      (sdOf π l T dep lam0).balanced (π.hist l g₀) i (Covariance.dcell i (sN π l f.val f.val)) →
        i < nE π l f.val dep)
    (hK : ∀ f : (sdOf π l T dep lam0).Om (π.hist l g₀),
      ((range (nE π l f.val dep)).filter (fun i => (sdOf π l T dep lam0).balanced (π.hist l g₀) i
        (Covariance.dcell i (sN π l f.val f.val)))).card ≤ K) :
    (sdOf π l T dep lam0).Hy (π.hist l g₀) K := by
  set d := sdOf π l T dep lam0
  have hμ : ∀ g, 0 < d.μ g := π.μ_pos
  exact
    { nonneg := fun f => div_nonneg (π.μ_pos f.val).le (d.hm_pos hμ g₀).le
      total := d.sum_σ hμ g₀
      x_mem := fun f => by
        change 0 ≤ xN π l f.val f.val ∧ xN π l f.val f.val < 1
        exact xN_mem_hist hH rfl
      S_mem := fun f => sN_mem hH l f.val
      xy_P := fun f f' hP => by
        have e1 : π.hist l f.val = π.hist l g₀ := f.property
        have e2 : π.hist l f'.val = π.hist l g₀ := f'.property
        have hP' : π.P f.val = π.P f'.val := hP
        constructor
        · change xN π l f.val f.val = xN π l f'.val f'.val
          rw [xN_hist e1, xN_hist e2]; unfold xN; rw [hP']
        · change yN π l f.val f.val = yN π l f'.val f'.val
          rw [yN_hist e1, yN_hist e2]; unfold yN; rw [hP']
      balanced_lt := fun f i h => hmaj f i h
      balanced_K := fun f => hK f }

open Classical in
theorem hm_sdOf (π : Proc N Φ C) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ) (lam0 : ℝ)
    (g : Φ) : (sdOf π l T dep lam0).hm (π.hist l g) = hm π l g := by
  unfold SD.hm hm sdOf
  congr

open Classical in
theorem mass_Xn {π : Proc N Φ C} (hH : π.Hyp) (l : ℕ) (T : Segments.FlagTree Φ) (dep : C → ℕ)
    (lam0 : ℝ) (g : Φ) (j : ℕ) (b : ℤ) (hb : 0 ≤ b) :
    MutualInfo.mass (sig π l g) (Xn π l g (j + 1)) b.toNat =
      Covariance.mass ((sdOf π l T dep lam0).σ (π.hist l g))
        {f' | Covariance.dcell (j + 1) (xN π l f'.val f'.val) = b} := by
  set d := sdOf π l T dep lam0
  unfold MutualInfo.mass Covariance.mass
  have e1 : ∀ g', (if Xn π l g (j + 1) g' = b.toNat then sig π l g g' else 0) =
      if π.hist l g' = π.hist l g then
        (if Covariance.dcell (j + 1) (xN π l g' g') = b then π.μ g' / hm π l g else 0) else 0 := by
    intro g'
    by_cases e : π.hist l g' = π.hist l g
    · rw [ite_eq_left e]
      have hx := xN_mem_hist hH e
      have hx' : xN π l g' g' = xN π l g g' := by rw [xN_hist e]
      have hX : (Xn π l g (j + 1) g' : ℤ) = Covariance.dcell (j + 1) (xN π l g g') := by
        unfold Xn ccell
        rw [ite_eq_left hx]
        exact Int.toNat_of_nonneg (Int.floor_nonneg.2 (mul_nonneg (by positivity) hx.1))
      have hiff : Xn π l g (j + 1) g' = b.toNat ↔ Covariance.dcell (j + 1) (xN π l g' g') = b := by
        rw [hx', ← hX]
        constructor
        · intro h; rw [h]; exact Int.toNat_of_nonneg hb
        · intro h; omega
      by_cases hc : Covariance.dcell (j + 1) (xN π l g' g') = b
      · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]; unfold sig; rw [ite_eq_left e]
      · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc]
    · rw [ite_eq_right e]
      split_ifs <;> first | rfl | (unfold sig; rw [ite_eq_right e])
  rw [sum_congr rfl fun g' _ => e1 g', ← sum_filter]
  have e2 : ∀ f : d.Om (π.hist l g), {f' : d.Om (π.hist l g) |
      Covariance.dcell (j + 1) (xN π l f'.val f'.val) = b}.indicator (d.σ (π.hist l g)) f =
      (fun g' => if Covariance.dcell (j + 1) (xN π l g' g') =
          b then π.μ g' / hm π l g else 0) f.val := by
    intro f
    by_cases hc : Covariance.dcell (j + 1) (xN π l f.val f.val) = b
    · rw [Set.indicator_of_mem (show f ∈ {f' : d.Om (π.hist l g) |
        Covariance.dcell (j + 1) (xN π l f'.val f'.val) = b} from hc)]
      change π.μ f.val / d.hm (π.hist l g) = if Covariance.dcell (j + 1) (xN π l f.val f.val) =
          b then
        π.μ f.val / hm π l g else 0
      rw [ite_eq_left hc, hm_sdOf]
    · rw [Set.indicator_of_notMem (show f ∉ {f' : d.Om (π.hist l g) |
        Covariance.dcell (j + 1) (xN π l f'.val f'.val) = b} from hc)]
      change (0 : ℝ) = if Covariance.dcell (j + 1) (xN π l f.val f.val) =
          b then π.μ f.val / hm π l g else 0
      rw [ite_eq_right hc]
  rw [sum_congr rfl fun f _ => e2 f]
  exact Finset.sum_subtype (univ.filter (fun g' => π.hist l g' = π.hist l g))
    (fun x => by simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl)
    (fun g' => if Covariance.dcell (j + 1) (xN π l g' g') = b then π.μ g' / hm π l g else 0)

end Prop37
end Halving
