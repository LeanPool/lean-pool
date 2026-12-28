/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatWords
public import LeanPool.MandelbrotLocalConnectivity.SatRays

/-! # `SatComp` for every satellite word

`PortraitFacts` (ACCEPTED) are the three classical facts about a satellite component that the
later sections use. With them, `exists_satComps` gives the bundled structure
`SatAll.SatComp` for the component of every satellite word of the tuning data. The only NEW
hypothesis is `RootExt`, [Jas26b, Theorem A.1]. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SatFam
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.Quad MLC.SatAll MLC.SatConf

/--
**The wake and the portrait of a satellite component.** ALL FIELDS ARE PROVED where used
(`Lit.portraitFacts`; Douady-Hubbard; [Mil00b, Theorems 1.2, 4.1, 9.1, Corollary 9.2], [Sch00]).
`SatCore` says that `ψ` is the
chart of the component attached at internal angle `ξ` to the component with chart `ψp`, and `V`
the parent cycle over it.
* `wake`: the cycle that is attracting in the parent continues over the wake, and is repelling
  there;
* `rays`: at the center, `k` rays land at every vertex, and the return map moves them by `ν`
  places if `ξ = e(ν/k)`;
* `portrait`: over the whole component these rays move holomorphically, and they form one cycle of
  `k n₋` rays.
-/
structure PortraitFacts : Prop where
  wake :
    ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ},
      SatCore κ εF ψp ψ nm k ξ V → κ ∈ Ioo (0 : ℝ) (1 / 2) → ∃ mm W, Wake ψp ψ mm W
  rays :
    ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ},
      SatCore κ εF ψp ψ nm k ξ V →
        κ ∈ Ioo (0 : ℝ) (1 / 2) →
          ∃ P, ∀ ν : ℕ, ξ = exp (2 * π * I * (ν / k)) → RayFacts (ψ 0) k nm ν (V 0) P
  portrait :
    ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ},
      SatCore κ εF ψp ψ nm k ξ V →
        κ ∈ Ioo (0 : ℝ) (1 / 2) →
          Nonempty (Portrait ψ (k * nm) fun j μ => lab (ψ μ) nm (V μ) j)

/-- the component of the word `w ++ [i]` as a `SatComp`, with parent the component of `w` -/
structure IsSatComp (T : TuningData) (rot : T.P → ℝ) {κ εF : ℝ} (ψ : List T.P → ℂ → ℂ)
    (w : List T.P) (i : T.P) (X : SatComp κ εF) : Prop where
  ψp : X.ψp = ψ w
  ψ : X.ψ = ψ (w ++ [i])
  nm : X.nm = T.wordPeriod w
  k : X.k = T.period i
  ξ : X.ξ = Chart.e (rot i)

theorem exists_satComps (hU : Cusp.Uniformization) (hU' : CuspUniformization)
    (hGB : GaussBonnet) (hS : Near.Schottky) (hP : LeauFatou) (hDH : Quad.Charts)
    (hF : PortraitFacts) {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) :
    ∃ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ εF : ℝ,
        0 < εF ∧
          εF ≤ κ ∧
            ∀ {T : TuningData} {rot : T.P → ℝ},
              SatLink T rot →
                ∃ ψ : List T.P → ℂ → ℂ,
                  ψ [] = Chart.cardioid ∧
                    (∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w)) ∧
                      ∀ w i,
                        (∀ j ∈ w, T.satellite j) →
                          T.satellite i →
                            T.root (w ++ [i]) = ψ w (Chart.e (rot i)) ∧
                              ∃ X : SatComp κ εF, IsSatComp T rot ψ w i X :=
  by
  obtain ⟨κ, hκ, εF, h1, h2, H⟩ := exists_charts hU hU' hGB hS hP hDH hr₁ hA
  refine ⟨κ, hκ, εF, h1, h2, fun {T rot} L => ?_⟩
  obtain ⟨ψ, V, h3, h4, h5⟩ := H L
  refine ⟨ψ, h3, h4, fun w i hw hi => ⟨(h5 w i hw hi).1, ?_⟩⟩
  have C := (h5 w i hw hi).2
  have hwi : ∀ j ∈ w ++ [i], T.satellite j := fun j hj =>
    by
    rcases List.mem_append.1 hj with h | h
    · exact hw j h
    · rw [List.mem_singleton.1 h]; exact hi
  have hc := (h4 (w ++ [i]) hwi).comp
  rw [Prim.wordPeriod_snoc, mul_comm] at hc
  obtain ⟨P, hR⟩ := hF.rays C hκ
  obtain ⟨Q⟩ := hF.portrait C hκ
  exact
    ⟨⟨ψ w, ψ (w ++ [i]), T.wordPeriod w, T.period i, Chart.e (rot i), V w i, P, C,
        (h4 w hw).comp, hc, hF.wake C hκ, hR, Q⟩,
      rfl, rfl, rfl, rfl, rfl⟩

/-! ## `SatCharts` -/

/-- the center of the component is the value of the chart at `0` -/
lemma center_eq {T : TuningData} (F : SizeFacts T) {κ : ℝ} {w : List T.P} {ψ : ℂ → ℂ}
    (W : WordChart T κ w ψ) : ψ 0 = T.center w := by
  have hn := W.comp.n_pos
  obtain ⟨l, hl, hlc⟩ : T.center w ∈ ψ '' ball 0 1 := W.image ▸ ⟨⟨_, _⟩, ⟨⟨0, zero_mem_M⟩,
      zero_mem_Card, rfl⟩, rfl⟩
  obtain ⟨z, hz⟩ := W.comp.att l (mem_ball_zero_iff.1 hl)
  have h0 : (f (ψ l))^[T.wordPeriod w] 0 = 0 := by rw [hlc]; exact F.center_per w
  have h1 : ‖m (T.wordPeriod w) (ψ l) 0‖ < 1 := by
    have : m (T.wordPeriod w) (ψ l) 0 = 0 := by
      change deriv (f (ψ l))^[T.wordPeriod w] 0 = 0
      rw [(iter_deriv _ _ _).deriv]; exact Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp)
    rw [this, norm_zero]; exact one_pos
  -- the critical orbit converges to the attracting cycle, and it is periodic
  obtain ⟨j, hj⟩ := attracts hz.fix (by
    change ‖deriv _ _‖ < 1
    rw [hz.mult]
    exact mem_ball_zero_iff.1 hl)
  have h2 : ∀ n, (f (ψ l))^[T.wordPeriod w * n + j] 0 = (f (ψ l))^[j] 0 := fun n => by
    rw [add_comm, iterate_add_apply, iterate_mul, iterate_fixed h0]
  have h3 : z = (f (ψ l))^[j] 0 := tendsto_nhds_unique hj (by simp only [h2]; exact
      tendsto_const_nhds)
  have h4 : (0 : ℂ) ∈ cyc (ψ l) (T.wordPeriod w) z := by
    have hle : j ≤ T.wordPeriod w * j := Nat.le_mul_of_pos_left _ hn
    have : (f (ψ l))^[T.wordPeriod w * j - j] z = 0 := by
      rw [h3, ← iterate_add_apply, Nat.sub_add_cancel hle, iterate_mul, iterate_fixed h0]
    rw [← this]; exact hz.mem _
  rw [← hlc, hz.mult_eq_zero.2 h4]

lemma comp_cont (T : TuningData) (w : List T.P) : Continuous (T.comp w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (T.cont i).comp ih

/--
**`SatCharts`** from the charts and [Jas26b, Proposition 3.1(b)] (`hM`, NEW): the attracting cycle
of the parent continues to a neighborhood of the copy.
-/
theorem satCharts {T : TuningData} {rot : T.P → ℝ} (F : SizeFacts T) {κ : ℝ}
    {ψ : List T.P → ℂ → ℂ} (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w))
    (hR :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i)))
    {μ : List T.P → T.P → ℂ → ℂ} {U : List T.P → T.P → Set ℂ}
    (hM :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i →
            IsOpen (U w i) ∧
              Subtype.val '' T.copy (w ++ [i]) ⊆ U w i ∧
                DifferentiableOn ℂ (μ w i) (U w i) ∧
                  μ w i (T.root (w ++ [i])) = Chart.e (rot i) ∧
                    ∀ᶠ c in 𝓝 (T.root (w ++ [i])), c ∈ T.main w → ψ w (μ w i c) = c)
    (hMc : IsPreconnected M) : SatCharts T rot κ ψ μ U
    where
  chart w hw := (hW w hw).comp.chart
  image w hw := (hW w hw).image
  center w hw := center_eq F (hW w hw)
  root w i hw hi := hR w i hw hi
  sat w i hw
    hi := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hM w i hw hi
    have hcont : Continuous fun x : M => ((T.comp (w ++ [i]) x : M) : ℂ) :=
      continuous_subtype_val.comp (comp_cont T _)
    have hc :
      Subtype.val '' T.copy (w ++ [i]) =
        range fun x : M => ((T.comp (w ++ [i]) x : M) : ℂ) :=
      by rw [TuningData.copy, ← range_comp]; rfl
    have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 hMc
    refine ⟨?_, ?_, ?_, h1, h2, h3, ?_, ?_⟩
    · rw [hc]; exact isCompact_range hcont
    · rw [hc]; exact isPreconnected_range hcont
    · rw [hc, ← hR w i hw hi];
      exact mem_range_self (f := fun x : M => ((T.comp (w ++ [i]) x : M) : ℂ)) _
    · rw [← hR w i hw hi]; exact h4
    · rw [← hR w i hw hi, (hW w hw).image]; exact h5

end MLC.SatFam
