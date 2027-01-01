/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatFamily
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import LeanPool.MandelbrotLocalConnectivity.PrimModel

/-! # The charts of all satellite words

`SatLink T rot` (ACCEPTED): how the components `T.main w` of the tuning data sit in the parameter
plane. `exists_charts`: from it and Theorem A.1 (`RootExt`), one function `ψ`
giving the extended multiplier chart of every satellite word, with `SatCore` and `Comp` for each,
and fixed constants. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SatFam
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.Quad

/-- **Satellites of the components of satellite words.** ALL FIELDS ARE PROVED where used
(`ParamFacts.satLink`).
* `prim`: the internal angle `rot i` of a satellite of the main cardioid is `a/q` in lowest terms,
  `q` the period of the satellite (Douady-Hubbard; [Mil00b]);
* `root`, `image`: tuning maps carry the satellite at angle `rot i` of the main cardioid to the
  satellite at the same internal angle of `T.main w`. [Mil00b] does not state this; it follows
  from
  [DH85] (a hybrid equivalence is holomorphic in the interior of the filled Julia set, so it
  preserves the multipliers of attracting cycles), the continuity of tuning [Mil00b, Theorem 8.2]
  and
  the uniqueness of the satellite at an internal angle [Mil00b, Remark 6.4, Theorem 6.5]:
  the point of `∂ T.main w` at internal angle `rot i` is the root of the copy with word `w ++
  [i]`, and `T.main (w ++ [i])` is the component of period `p q` attached there. -/
structure SatLink (T : TuningData) (rot : T.P → ℝ) : Prop where
  prim : ∀ i, T.satellite i → IsPrimitiveRoot (Chart.e (rot i)) (T.period i)
  root : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → ∀ ψ : ℂ → ℂ, ∀ [NeZero (T.wordPeriod
      w)], MultChart (T.wordPeriod w) ψ → ψ '' ball 0 1 = T.main w →
    Tendsto ψ (𝓝[ball 0 1] (Chart.e (rot i))) (𝓝 (T.root (w ++ [i])))
  image : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → ∀ ψ : ℂ → ℂ, ∀ [NeZero (T.wordPeriod w
      * T.period i)],
    Attached (T.wordPeriod w) (T.period i) (T.root (w ++ [i])) ψ → ψ '' ball 0 1 = T.main (w ++ [i])

lemma cardioid_injOn : InjOn Chart.cardioid (ball 0 1) := fun x hx y hy h =>
  by
  rw [mem_ball_zero_iff] at hx hy
  have h1 : (x - y) * (2 - (x + y)) = 0 := by simp only [Chart.cardioid] at h; linear_combination 4
    * h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have : ‖(2 : ℂ)‖ = ‖x + y‖ := by rw [sub_eq_zero.1 h2]
    rw [Complex.norm_two] at this
    linarith [norm_add_le x y]

/-- the component of the empty word is the main cardioid -/
lemma main_nil (T : TuningData) : T.main [] = Chart.cardioid '' ball 0 1 :=
  by
  have hd : ∀ c z : ℂ, deriv (f c) z = 2 * z := fun c z => (FinOrb.hasDerivAt_f c z).deriv
  ext c
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, h1, h2⟩ := hy
    rw [hd] at h2
    refine ⟨2 * z, mem_ball_zero_iff.2 h2, ?_⟩
    have h1 : z ^ 2 + (y : ℂ) = z := h1
    change 2 * z / 2 - (2 * z) ^ 2 / 4 = (y : ℂ)
    linear_combination -h1
  · rintro ⟨μ, hμ, rfl⟩
    rw [mem_ball_zero_iff] at hμ
    have hfix : f (Chart.cardioid μ) (μ / 2) = μ / 2 := by simp only [f, Chart.cardioid]; ring
    have hm : deriv (f (Chart.cardioid μ)) (μ / 2) = μ := by rw [hd]; ring
    have hM : Chart.cardioid μ ∈ M :=
      by
      obtain ⟨j, hj⟩ :=
        attracts (c := Chart.cardioid μ) (b := μ / 2) (p := 1) (by simpa using hfix)
          (by change ‖deriv (f _)^[1] _‖ < 1; rw [iterate_one, hm]; exact hμ)
      have h1 := (Metric.isBounded_range_of_tendsto _ hj).subset_closedBall 0
      obtain ⟨R, hR⟩ := h1
      refine
        (isBounded_iff_forall_norm_le.2
            ⟨max R
                ((Finset.range (j + 1)).sup' ⟨0, by simp⟩ fun n =>
                  ‖(f (Chart.cardioid μ))^[n] 0‖),
              ?_⟩ :
          Bornology.IsBounded (range fun n : ℕ => (f (Chart.cardioid μ))^[n] 0))
      rintro _ ⟨n, rfl⟩
      rcases le_total n j with h | h
      · exact
          le_max_of_le_right
            (Finset.le_sup' (fun n => ‖(f (Chart.cardioid μ))^[n] 0‖)
              (Finset.mem_range.2 (by omega)))
      · refine le_max_of_le_left ?_
        have := hR (mem_range_self (n - j))
        simpa [Nat.sub_add_cancel h] using this
    exact ⟨⟨_, hM⟩, ⟨⟨_, hM⟩, ⟨μ / 2, hfix, by rw [hm]; exact hμ⟩, rfl⟩, rfl⟩

lemma multChart_of_comp {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ} [NeZero n] (hκ : 0 < κ) (h : Comp κ ψ n)
    (hi : InjOn ψ (ball 0 1)) : MultChart n ψ :=
  by
  refine
    ⟨fun μ hμ => ((h.analytic ?_).differentiableAt).differentiableWithinAt, hi, fun l hl =>
      ?_⟩
  · linarith [mem_ball_zero_iff.1 hμ]
  · obtain ⟨z, hz⟩ := h.att l (mem_ball_zero_iff.1 hl)
    obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle hz
    exact ⟨B, hB⟩

/-- the data at one word -/
structure WordChart (T : TuningData) (κ : ℝ) (w : List T.P) (ψ : ℂ → ℂ) : Prop where
  comp : Comp κ ψ (T.wordPeriod w)
  inj : InjOn ψ (ball 0 1)
  image : ψ '' ball 0 1 = T.main w

theorem exists_charts (hU : Cusp.Uniformization) (hU' : CuspUniformization)
    (hGB : GaussBonnet) (hS : Near.Schottky) (hP : LeauFatou) (hDH : Quad.Charts) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hA : RootExt r₁) :
    ∃ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ εF : ℝ,
        0 < εF ∧
          εF ≤ κ ∧
            ∀ {T : TuningData} {rot : T.P → ℝ},
              SatLink T rot →
                ∃ (ψ : List T.P → ℂ → ℂ) (V : List T.P → T.P → ℂ → ℂ),
                  ψ [] = Chart.cardioid ∧
                    (∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w)) ∧
                      ∀ w i,
                        (∀ j ∈ w, T.satellite j) →
                          T.satellite i →
                            T.root (w ++ [i]) = ψ w (Chart.e (rot i)) ∧
                              SatCore κ εF (ψ w) (ψ (w ++ [i])) (T.wordPeriod w)
                                (T.period i) (Chart.e (rot i)) (V w i) :=
  by
  obtain ⟨κ, hκ, εF, h1, h2, H⟩ := exists_core hU hU' hGB hS hP hDH hr₁ hA
  refine
    ⟨κ, hκ, εF, h1, h2, fun {T rot} L => ?_⟩
      -- the attaching step as a function
  have step :
    ∀ (p : ℕ) (Ψ : ℂ → ℂ) (i : T.P),
      ∃ (ψ V : ℂ → ℂ),
        Comp κ Ψ p →
          T.satellite i →
            ∀ [NeZero (p * T.period i)],
              Step κ Ψ p (T.period i) (Chart.e (rot i)) ψ V ∧
                SatCore κ εF Ψ ψ p (T.period i) (Chart.e (rot i)) V :=
    fun p Ψ i => by
    by_cases h : Comp κ Ψ p ∧ T.satellite i
    · have : NeZero (p * T.period i) :=
        ⟨mul_ne_zero h.1.n_pos.ne' (by have := T.two_le_period i; omega)⟩
      obtain ⟨ψ, V, h3⟩ :=
        H p Ψ h.1 (T.period i) (Chart.e (rot i)) (T.two_le_period i) (L.prim i h.2)
      exact ⟨ψ, V, fun _ _ => h3⟩
    · exact ⟨0, 0, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose F G hFG using step
  let st : ℕ × (ℂ → ℂ) → T.P → ℕ × (ℂ → ℂ) := fun s i => (s.1 * T.period i, F s.1 s.2 i)
  let ψ : List T.P → ℂ → ℂ := fun w => (w.foldl st (1, Chart.cardioid)).2
  have hfst : ∀ w, (w.foldl st (1, Chart.cardioid)).1 = T.wordPeriod w := fun w => by
    induction w using List.reverseRecOn with
    | nil => simp [TuningData.wordPeriod]
    | append_singleton w i ih =>
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, st, ih]
      exact (Prim.wordPeriod_snoc w i).symm
  have hψ : ∀ w i, ψ (w ++ [i]) = F (T.wordPeriod w) (ψ w) i := fun w i => by
    simp only [ψ, List.foldl_append, List.foldl_cons, List.foldl_nil, st, hfst]
  have key :
    ∀ w i,
      (∀ j ∈ w, T.satellite j) →
        T.satellite i →
          WordChart T κ w (ψ w) →
            T.root (w ++ [i]) = ψ w (Chart.e (rot i)) ∧
              WordChart T κ (w ++ [i]) (ψ (w ++ [i])) ∧
                SatCore κ εF (ψ w) (ψ (w ++ [i])) (T.wordPeriod w) (T.period i)
                  (Chart.e (rot i)) (G (T.wordPeriod w) (ψ w) i) :=
    fun w i hw hi W =>
    by
    have n1 : NeZero (T.wordPeriod w) := ⟨W.comp.n_pos.ne'⟩
    have hq := T.two_le_period i
    have n2 : NeZero (T.wordPeriod w * T.period i) :=
      ⟨mul_ne_zero W.comp.n_pos.ne' (by omega)⟩
    obtain ⟨S, C⟩ := hFG (T.wordPeriod w) (ψ w) i W.comp hi
    rw [← hψ] at S C
    obtain ⟨e1, e2, -, -⟩ := parent_data hκ.1 W.comp hq (L.prim i hi)
    have hroot : T.root (w ++ [i]) = ψ w (Chart.e (rot i)) :=
      by
      have : (𝓝[ball (0 : ℂ) 1] (Chart.e (rot i))).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
          mem_closedBall_zero_iff, e1]
      exact
        tendsto_nhds_unique
          (L.root w i hw hi (ψ w) (multChart_of_comp hκ.1 W.comp W.inj) W.image)
          (e2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine ⟨hroot, ⟨?_, S.chart.inj, L.image w i hw hi _ (hroot ▸ S.att)⟩, C⟩
    rw [Prim.wordPeriod_snoc, mul_comm]; exact S.comp
  have all : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w) := fun w => by
    induction w using List.reverseRecOn with
    | nil =>
      exact fun _ =>
        ⟨show Comp κ Chart.cardioid (T.wordPeriod []) by
            simpa [TuningData.wordPeriod] using comp_cardioid κ,
          cardioid_injOn, (main_nil T).symm⟩
    | append_singleton w i ih =>
      intro h
      have hw : ∀ j ∈ w, T.satellite j := fun j hj => h j (List.mem_append_left _ hj)
      exact (key w i hw (h i (by simp)) (ih hw)).2.1
  exact
    ⟨ψ, fun w i => G (T.wordPeriod w) (ψ w) i, rfl, all, fun w i hw hi =>
      ⟨(key w i hw hi (all w hw)).1, (key w i hw hi (all w hw)).2.2⟩⟩

end MLC.SatFam
