/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterRatio
public import LeanPool.MandelbrotLocalConnectivity.RootCycle
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit

/-! # [Jas26b, Sections 15.1 to 15.3], assembled

From the data of a satellite component at its center (`Center.Data`, `Basins`) and at its root
(`RootData`) we construct the
setting `Cyc` in which `MLC/FirstVariation.lean` works, with constants that do not depend on the
component. Lemma 15.2,
Proposition 15.3, Lemma 15.1 and Corollary 4.2(b) are proved, not assumed. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

namespace RootData
variable {Λ : ℝ}

/--
restriction to a smaller half-plane, and another starting point for the labels of the vertices
-/
def adapt (D : RootData Λ) {Λ' : ℝ} (h : Λ' ≤ Λ) (i₀ : ℤ) : RootData Λ' :=
  { D with
    α := fun i => D.α (i + i₀)
    α_an := fun i => D.α_an _
    α_per := fun i => by rw [show i + D.nm + i₀ = i + i₀ + D.nm by ring]; exact D.α_per _
    α_dyn := fun i => by rw [show i + 1 + i₀ = i + i₀ + 1 by ring]; exact D.α_dyn _
    α_inj := fun i j hij => by have := D.α_inj _ _ hij; rwa [add_sub_add_right_eq_sub] at this
    α_mult := fun i => D.α_mult _
    dmult := fun i => D.dmult _
    flat := fun i => D.flat _
    nonflat := fun i => D.nonflat _
    only := fun z h1 h2 => by
      obtain ⟨i, hi⟩ := D.only z h1 h2
      exact ⟨i - i₀, by rw [sub_add_cancel]; exact hi⟩
    w_diff := fun i s hs => D.w_diff i s (hs.trans_le h)
    dyn := fun i s hs => D.dyn i s (hs.trans_le h)
    mult := fun i s hs => D.mult i s (hs.trans_le h)
    ne := fun i j s hs => D.ne i j s (hs.trans_le h)
    set := fun i s hs => D.set i s (hs.trans_le h) }

end RootData

/--
A satellite component `H` with the facts about its center, its root and the path between them.
-/
structure Component (κ C ε : ℝ) where
  /-- The marked orbit data in the logarithmic root chart. -/
  D : RootData (Real.log (2 * ε))
  /--
  Theorem 2.1 (NEW) and the attracting cycle for `|μ| < 1` (ACCEPTED); `D.c` is the chart `ψ_H`
  -/
  comp : FinOrb.Comp κ D.c (D.k * D.nm)
  /-- the points of `W` as functions of `μ` in the disk -/
  ω : ℤ → ℂ → ℂ
  ω_diff : ∀ i, DifferentiableOn ℂ (ω i) (ball 0 1)
  ω_ne : ∀ i j, ∀ μ ∈ ball (0 : ℂ) 1, ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i → ω j μ ≠ ω i μ
  /-- the labels near the root continue those in the disk -/
  glue : ∀ i, D.w i (Real.log ε + π * I) = ω i (1 - ε)
  /-- the center, Sections 5 and 6 -/
  E : Center.Data C
  /-- The based disk and basin coordinates at the center. -/
  P : Center.Basins E
  hk : E.k = D.k
  hnm : E.nm = D.nm
  hν' : E.ν' = D.ν'
  center : ∀ i, P.w i = ω i 0

/--
**Sections 15.1 to 15.3**: the setting `Cyc`, with a constant that does not depend on the component.
-/
theorem exists_cyc (hS : Schottky) (hU : FinOrb.CuspUniformization)
    (hGB : FinOrb.GaussBonnet) {κ C : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC : 1 ≤ C) :
    ∃ ε₀ : ℝ,
      0 < ε₀ ∧
        ∀ ε : ℝ,
          0 < ε →
            ε ≤ ε₀ →
              ∃ Cδ : ℝ,
                0 < Cδ ∧
                  ∀ X : Component κ C ε,
                    ∃ Z : Cyc Cδ (Real.log ε),
                      Z.k = X.D.k ∧
                        Z.n = X.D.k * X.D.nm ∧
                          Z.h = X.D.h ∧ Z.w = X.D.w ∧ Z.c = fun s => X.D.c (1 + exp s) :=
  by
  obtain ⟨cs, hcs, hfree⟩ := FinOrb.free_labelled hU hGB hκ
  obtain ⟨C₀, hC₀, h152⟩ := Center.lemma_15_2 hS hC
  refine ⟨min cs (κ / 2), lt_min hcs (by linarith [hκ.1]), fun ε hε hε₀ => ?_⟩
  have hεs : ε ≤ cs := hε₀.trans (min_le_left _ _)
  have hεκ : ε ≤ κ / 2 := hε₀.trans (min_le_right _ _)
  have hκ2 := hκ.2
  obtain ⟨Cδ, hCδ, h153⟩ := prop_15_3 hS C₀ ε hε (by linarith)
  refine ⟨Cδ, hCδ, fun X => ?_⟩
  have hΛ : Real.log ε ≤ Real.log (2 * ε) :=
    Real.log_le_log hε
      (by linarith)
        -- the vertices are labelled by their limits
  obtain ⟨i₀, hi₀⟩ := X.D.exists_shift
  have hlab₀ : (X.D.adapt le_rfl i₀).Lab := hi₀
  have hlab : (X.D.adapt hΛ i₀).Lab := hi₀
  have hh : X.E.h = X.D.h := by simp only [Center.Data.h, RootData.h, X.hν', X.hnm]; push_cast; ring
  have hn2 : 2 ≤ X.D.k * X.D.nm := by have := X.D.two_le; have := X.D.nm_pos; nlinarith
  have hexp : ∀ s : ℂ, s.re < Real.log ε → ‖exp s‖ < ε := fun s hs => by
    rw [norm_exp]
    exact (Real.lt_log_iff_exp_lt hε).1 hs
  have hnear :=
    h153 (X.D.k * X.D.nm) X.D.k X.D.h X.ω X.D.w (by have := X.D.two_le; omega)
      ⟨X.D.ν', by rw [RootData.h]; push_cast; ring⟩ X.D.w_per X.ω_diff X.ω_ne X.D.w_diff
      X.D.ne (fun i s hs => RootData.turn hlab₀ i hs) X.glue
      (fun i j hij =>
        by
        have := h152 X.E X.P i j (by rw [X.hk, X.hnm]; exact hij)
        rw [X.center, X.center, X.center, hh] at this; exact this)
      (fun i j hij => RootData.ratio_limit hlab₀ i j hij)
  refine
    ⟨RootData.toCyc (C := Cδ) (X.D.adapt hΛ i₀) hlab (fun s hs => ?_)
        (fun i j s hs hij => hnear i j s hs.le hij) (fun M s hs l hl i => ?_),
      rfl, rfl, rfl, rfl, rfl⟩
  · refine (X.comp.analytic ?_).differentiableAt
    have := norm_add_le (1 : ℂ) (exp s)
    rw [norm_one] at this
    linarith [hexp s hs, hκ.1]
  · have hs' : s.re < Real.log (2 * ε) :=
      by
      have : 0 ≤ Real.log ((M : ℝ) + 3) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
      exact lt_of_lt_of_le (by linarith) hΛ
    refine
      hfree X.D.c _ X.comp hn2 (ε / 2) (by linarith) (by linarith) X.D.w s
        (fun i => congrFun (X.D.w_per i) s) (fun i => X.D.dyn i s hs')
        (fun i => X.D.mult i s hs') (fun i j hij => X.D.ne i j s hs' hij) M ?_ l hl i
    rwa [show 2 * (ε / 2) = ε by ring]

end MLC.Near
