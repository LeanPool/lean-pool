/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaA

/-!
# Logarithms of `w - c` in both variables (for package T13 of `notes-review/AL-blueprint-B.md`)

* `dbl`: if `w - c` has a logarithm in `c` for each `w`, and one in `w` for each `c`, the changes
  of the two around a rectangle are the same. No joint continuity is assumed.
* `fam`: for a closed connected unbounded set `F` and a connected set `W` off `F`, each point of
  which lies in a closed connected unbounded set off `F`, there is a logarithm of `w - c` on `F ×
  W` that is continuous in each variable.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Ga

/-- `int_loc` along a filter -/
lemma int_locF {X : Type*} {F : Filter X} {f : X → ℂ} {v : ℂ} (hf : Tendsto f F (𝓝 v))
    (hv : ∃ n : ℤ, v = n * (2 * π * I)) (h : ∀ᶠ y in F, ∃ n : ℤ, f y = n * (2 * π * I)) :
    ∀ᶠ y in F, f y = v := by
  obtain ⟨m, rfl⟩ := hv
  filter_upwards [h, hf.eventually (ball_mem_nhds _ Real.two_pi_pos)] with y ⟨n, hn⟩ hy
  replace hy : dist (f y) (m * (2 * π * I)) < 2 * π := hy
  rw [dist_eq_norm, hn, ← sub_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    Complex.norm_two, Real.norm_of_nonneg Real.pi_pos.le] at hy
  have h1 : ‖((n : ℂ) - m)‖ < 1 := by nlinarith [Real.pi_pos]
  rw [← Int.cast_sub, norm_intCast] at h1
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  rw [hn, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)]

/--
a function that is continuous on a connected set and has values in `2πiℤ` up to a constant is
constant
-/
lemma int_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℂ} (hf : ContinuousOn f S) (v : ℂ) (h : ∀ x ∈ S, exp (f x) = v) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : f x = f y :=
  by
  refine
    hS.induction₂ (fun x y => f x = f y) (fun z hz => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hx hy
  have h1 : Tendsto (fun y => f y - f z) (𝓝[S] z) (𝓝 0) := by
    have := (hf z hz).sub_const (f z); rw [sub_self] at this; exact this
  filter_upwards [int_locF h1 ⟨0, by simp⟩
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy using
          exp_diff ((h y hy).trans (h z hz).symm))] with
    y hy
  exact (sub_eq_zero.1 hy).symm

lemma slit {ρ : ℝ} {u y e : ℂ} (h1 : ρ ≤ ‖u - e‖) (hy : ‖y - u‖ < ρ) :
    (y - e) / (u - e) ∈ slitPlane :=
  by
  have h0 : 0 < ‖u - e‖ := (norm_nonneg _).trans_lt (hy.trans_le h1)
  have ne : u - e ≠ 0 := norm_pos_iff.1 h0
  have e1 : (y - e) / (u - e) = 1 + (y - u) / (u - e) := by field_simp; ring
  have h2 : ‖(y - u) / (u - e)‖ < 1 := by rw [norm_div, div_lt_one h0]; exact hy.trans_le h1
  have h3 := (abs_le.1 (abs_re_le_norm ((y - u) / (u - e)))).1
  refine Or.inl ?_; rw [e1, add_re, one_re]; linarith

/-- a logarithm of `w - e` near `u` -/
lemma near_log {W : Set ℂ} {u e : ℂ} {l : ℂ → ℂ} (hu : u ∈ W)
    (h1 : ContinuousWithinAt l W u) (h2 : ∀ w ∈ W, exp (l w) = w - e) :
    ∀ᶠ y in 𝓝[W] u, Complex.log ((y - e) / (u - e)) = l y - l u :=
  by
  have ne : ∀ w ∈ W, w - e ≠ 0 := fun w hw => h2 w hw ▸ exp_ne_zero _
  have h0 : u - e ≠ 0 := ne u hu
  have h3 : ContinuousAt (fun y => Complex.log ((y - e) / (u - e))) u :=
    by
    refine ContinuousAt.clog ((continuousAt_id.sub continuousAt_const).div_const _) ?_
    have : (u - e) / (u - e) = 1 := div_self h0
    change (u - e) / (u - e) ∈ slitPlane
    rw [this]; exact one_mem_slitPlane
  have h4 :
    ContinuousWithinAt (fun y => Complex.log ((y - e) / (u - e)) - (l y - l u)) W u :=
    h3.continuousWithinAt.sub (h1.sub continuousWithinAt_const)
  have e0 : Complex.log ((u - e) / (u - e)) - (l u - l u) = 0 := by
    rw [div_self h0, Complex.log_one, sub_self, sub_self]
  have h5 :
    ∀ᶠ y in 𝓝[W] u,
      ∃ n : ℤ, Complex.log ((y - e) / (u - e)) - (l y - l u) = n * (2 * π * I) :=
    by
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine exp_diff ?_
    rw [exp_log (div_ne_zero (ne y hy) h0), exp_sub, h2 y hy, h2 u hu]
  have h6 := int_locF (v := 0) (by have := h4.tendsto; rwa [e0] at this) ⟨0, by simp⟩ h5
  filter_upwards [h6] with y hy
  exact sub_eq_zero.1 hy

/-- the change of `log (y - ·)` along `F`, for `y` near `u` -/
lemma step {F : Set ℂ} (hFc : IsPreconnected F) {ρ : ℝ} {u y : ℂ}
    (dis : ∀ e ∈ F, ρ ≤ ‖u - e‖) (hy : ‖y - u‖ < ρ) {m l : ℂ → ℂ} (m1 : ContinuousOn m F)
    (m2 : ∀ e ∈ F, exp (m e) = y - e) (l1 : ContinuousOn l F)
    (l2 : ∀ e ∈ F, exp (l e) = u - e) {c c' : ℂ} (hc : c ∈ F) (hc' : c' ∈ F) :
    m c' - m c =
      l c' - l c + (Complex.log ((y - c') / (u - c')) - Complex.log ((y - c) / (u - c))) :=
  by
  have ne : ∀ e ∈ F, u - e ≠ 0 := fun e he => l2 e he ▸ exp_ne_zero _
  have ne' : ∀ e ∈ F, y - e ≠ 0 := fun e he => m2 e he ▸ exp_ne_zero _
  have h4 : ContinuousOn (fun e => (y - e) / (u - e)) F :=
    by
    have g1 : ContinuousOn (fun e : ℂ => y - e) F :=
      (continuous_const.sub continuous_id).continuousOn
    have g2 : ContinuousOn (fun e : ℂ => (u - e)⁻¹) F :=
      ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ne
    simp only [div_eq_mul_inv]
    exact g1.mul g2
  have h7 : ∀ e ∈ F, (y - e) / (u - e) ∈ slitPlane :=
    by
    intro e he
    exact slit (dis e he) hy
  have h5 : ContinuousOn (fun e => Complex.log ((y - e) / (u - e))) F :=
    ContinuousOn.clog h4 h7
  have h6 : ContinuousOn (fun e => l e + Complex.log ((y - e) / (u - e))) F := l1.add h5
  have h3 :=
    ArmLoop.log_unique hFc m1 h6
      (fun e he => by
        rw [exp_add, l2 e he, exp_log (div_ne_zero (ne' e he) (ne e he)), m2 e he,
          mul_div_cancel₀ _ (ne e he)])
      hc hc'
  linear_combination h3

/-- **Two changes around a rectangle.** -/
theorem dbl {F W : Set ℂ} (hF : IsClosed F) (hFc : IsPreconnected F) (hW : IsPreconnected W)
    (hd : ∀ w ∈ W, w ∉ F) {f g : ℂ → ℂ → ℂ} (f1 : ∀ w ∈ W, ContinuousOn (f w) F)
    (f2 : ∀ w ∈ W, ∀ c ∈ F, exp (f w c) = w - c) (g1 : ∀ c ∈ F, ContinuousOn (g c) W)
    (g2 : ∀ c ∈ F, ∀ w ∈ W, exp (g c w) = w - c) {c c' w w' : ℂ} (hc : c ∈ F) (hc' : c' ∈ F)
    (hw : w ∈ W) (hw' : w' ∈ W) :
    (f w' c' - f w' c) - (f w c' - f w c) = (g c' w' - g c' w) - (g c w' - g c w) :=
  by
  have loc :
    ∀ u ∈ W,
      ∀ᶠ y in 𝓝[W] u,
        (f y c' - f y c) - (g c' y - g c y) = (f u c' - f u c) - (g c' u - g c u) :=
    by
    intro u hu
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl u (hd u hu)
    have dis : ∀ e ∈ F, ρ ≤ ‖u - e‖ := by
      intro e he
      by_contra! h
      exact hball (show e ∈ ball u ρ by rw [mem_ball_iff_norm, norm_sub_rev]; exact h) he
    have k1 := near_log hu (g1 c hc u hu) (g2 c hc)
    have k2 := near_log hu (g1 c' hc' u hu) (g2 c' hc')
    have k3 : ∀ᶠ y in 𝓝[W] u, y ∈ ball u ρ := nhdsWithin_le_nhds (ball_mem_nhds u hρ)
    filter_upwards [self_mem_nhdsWithin, k3, k1, k2] with y hy hyb h1 h2
    have h3 :=
      step hFc dis (mem_ball_iff_norm.1 hyb) (f1 y hy) (f2 y hy) (f1 u hu) (f2 u hu) hc hc'
    linear_combination h3 - h1 + h2
  have key :=
    hW.induction₂
      (fun w w' =>
        (f w' c' - f w' c) - (g c' w' - g c w') = (f w c' - f w c) - (g c' w - g c w))
      loc (fun _ _ _ _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ h => h.symm) hw hw'
  linear_combination key

/-- **A logarithm of `w - c`, continuous in each variable.** -/
theorem fam {F W : Set ℂ} (hF : IsClosed F) (hFc : IsPreconnected F)
    (hFu : ¬Bornology.IsBounded F) (hW : IsPreconnected W)
    (hG :
      ∀ w ∈ W,
        ∃ G : Set ℂ,
          w ∈ G ∧ IsClosed G ∧ IsPreconnected G ∧ ¬Bornology.IsBounded G ∧ Disjoint G F) :
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ c ∈ F, ContinuousOn (Φ c) W) ∧
        (∀ w ∈ W, ContinuousOn (fun c => Φ c w) F) ∧
          ∀ c ∈ F, ∀ w ∈ W, exp (Φ c w) = w - c :=
  by
  classical
  have hd : ∀ w ∈ W, w ∉ F := fun w hw => by
    obtain ⟨G, h1, -, -, -, h5⟩ := hG w hw
    exact disjoint_left.1 h5 h1
  rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact absurd Bornology.isBounded_empty hFu
  have hf : ∀ w, ∃ l : ℂ → ℂ, w ∈ W → ContinuousOn l F ∧ ∀ c ∈ F, exp (l c) = w - c :=
    fun w => by
    by_cases hw : w ∈ W
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := hG w hw
      obtain ⟨l, l1, l2⟩ := Pb.log_off h2 h3 h4 h1
      have h6 : F ⊆ Gᶜ := fun c hc h => disjoint_left.1 h5 h hc
      exact
        ⟨fun c => l c + π * I, fun _ =>
          ⟨(l1.mono h6).add continuousOn_const, fun c hc => by
            rw [exp_add, l2 c (h6 hc), exp_pi_mul_I]; ring⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  have hg : ∀ c, ∃ l : ℂ → ℂ, c ∈ F → ContinuousOn l W ∧ ∀ w ∈ W, exp (l w) = w - c :=
    fun c => by
    by_cases hc : c ∈ F
    · obtain ⟨l, l1, l2⟩ := Pb.log_off hF hFc hFu hc
      exact ⟨l, fun _ => ⟨l1.mono hd, fun w hw => l2 w (hd w hw)⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose f hf using hf
  choose g hg using hg
  refine
    ⟨fun c w => g a w + f w c - f w a, fun c hc => ?_, fun w hw =>
      (continuousOn_const.add (hf w hw).1).sub continuousOn_const, fun c hc w hw => ?_⟩
  · rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, h0⟩
    · exact continuousOn_empty _
    refine
      ((hg c hc).1.add (continuousOn_const (c := f w₀ c - f w₀ a - g c w₀ + g a w₀))).congr
        fun w hw => ?_
    have :=
      dbl hF hFc hW hd (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2)
        (fun c hc => (hg c hc).1) (fun c hc => (hg c hc).2) ha hc h0 hw
    simp only [Pi.add_apply]; linear_combination this
  · have h1 : w - a ≠ 0 := sub_ne_zero.2 fun h => hd w hw (h ▸ ha)
    rw [exp_sub, exp_add, (hg a ha).2 w hw, (hf w hw).2 c hc, (hf w hw).2 a ha]; field_simp

end MLC.Ga
