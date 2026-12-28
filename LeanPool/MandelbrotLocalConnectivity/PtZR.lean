/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZL

/-! # The collars of the bushes in the exterior coordinate, upper bounds

For the paths of `Re.Side` (`notes-review/PartB-blueprint.md`, section 8). The other direction to
`ext_low`:
* `ext_grow`: **`|b - a| (|w| - 1)² ≤ 4 |w| |φ(w) - a|` for `a, b ∈ K`** (Koebe's growth theorem
  and the quarter theorem);
* `ext_schwarz`: `Z ⊆ X` ⟹ `|Θ_X| ≤ |Θ_Z|` outside `X`;
* `Fam.coll_le`: `|Θ| ≤ M` in the collars `D X PX s`, `s < 1/(2K)`, for all bushes;
* `Fam.coll_thin`: **`|Θ| < 1 + θ` in the thin collars of all bushes** (maximum principle in a
  strip);
* `Fam.coll_deep`: the collars of the level `N + l` are in the thin collars of the level `N`, for
  `l` large. -/

public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Annul
open MLC.CoverFacts (AC)

noncomputable section
namespace MLC.Pt

variable {K : Set ℂ} {φ Θ : ℂ → ℂ}

/-- **a lower bound for the exterior map** -/
theorem ext_grow (X : Ext K φ Θ) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) {w : ℂ}
    (hw : 1 < ‖w‖) : ‖b - a‖ * (‖w‖ - 1) ^ 2 ≤ 4 * ‖w‖ * ‖φ w - a‖ :=
  by
  rcases eq_or_ne b a with rfl | hne
  · rw [sub_self, norm_zero, zero_mul]; positivity
  have hset : (closedBall (0 : ℂ) 1)ᶜ = {w | 1 < ‖w‖} := by ext w; simp
  obtain ⟨g, g1, g2, g3, g4⟩ :=
    ext_inv (φ := φ) (a := a) (by rw [hset]; exact X.φ_diff) (by rw [hset]; exact X.inj)
      (by rw [← Metric.cobounded_eq_cocompact]; exact X.φ_inf)
      (by rw [hset]; rintro ⟨w, hw, rfl⟩; exact X.φ_notMem w hw ha)
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hba : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hψ : DifferentiableOn ℂ (fun z => z * g z) (ball 0 1) := differentiableOn_id.mul g1
  have hdψ : deriv (fun z => z * g z) 0 = g 0 :=
    by
    have h1 :=
      (hasDerivAt_id (0 : ℂ)).mul (g1.differentiableAt (isOpen_ball.mem_nhds z0)).hasDerivAt
    have h2 : deriv (fun z => z * g z) 0 = 1 * g 0 + id 0 * deriv g 0 := h1.deriv
    rw [h2];
    simp
      -- the quarter theorem: `1 / (b - a)` is not a value
  have q := koebe.quarter one_pos hψ g3
  rw [hdψ, zero_mul, one_mul] at q
  have h1 : ‖g 0‖ / 4 ≤ ‖b - a‖⁻¹ := by
    by_contra! h
    obtain ⟨z, hz, e⟩ := q (show (b - a)⁻¹ ∈ _ by rw [mem_ball_zero_iff, norm_inv]; exact h)
    have e : z * g z = (b - a)⁻¹ := e
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [zero_mul] at e; exact inv_ne_zero (sub_ne_zero.2 hne) e.symm
    · have hz1 : 1 < ‖z⁻¹‖ := by rw [norm_inv]; exact
      (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
      have h2 := g4 z⁻¹ hz1
      rw [inv_inv, e] at h2
      have h3 : φ z⁻¹ = b := by
        have := inv_injective h2
        exact (sub_left_injective this).symm
      exact
        X.φ_notMem _ hz1
          (h3 ▸ hb)
            -- the growth theorem
  have w0 : 0 < ‖w‖ := by linarith
  have w1 : 0 < ‖w‖ - 1 := by linarith
  have r1 : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have h2 := MLC.Koebe.growth hψ g3 r1
  have off : 0 < ‖φ w - a‖ := norm_pos_iff.2 fun h => X.φ_notMem w hw (sub_eq_zero.1 h ▸ ha)
  have h2 :
    ‖w⁻¹ * g w⁻¹ - 0 * g 0‖ ≤ ‖deriv (fun z => z * g z) 0‖ * ‖w⁻¹‖ / (1 - ‖w⁻¹‖) ^ 2 := h2
  rw [hdψ, zero_mul, sub_zero, g4 w hw, norm_inv, norm_inv,
    show ‖g 0‖ * ‖w‖⁻¹ / (1 - ‖w‖⁻¹) ^ 2 = ‖g 0‖ * (‖w‖ / (‖w‖ - 1) ^ 2) by
      field_simp] at h2
  have h3 : ‖g 0‖ ≤ 4 * ‖b - a‖⁻¹ := by linarith
  have h4 : ‖φ w - a‖⁻¹ ≤ 4 * ‖b - a‖⁻¹ * (‖w‖ / (‖w‖ - 1) ^ 2) := h2.trans (by gcongr)
  rw [inv_le_iff_one_le_mul₀ off] at h4
  calc
    _ = ‖b - a‖ * (‖w‖ - 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ ‖b - a‖ * (‖w‖ - 1) ^ 2 * (4 * ‖b - a‖⁻¹ * (‖w‖ / (‖w‖ - 1) ^ 2) * ‖φ w - a‖) := by
      gcongr
    _ = _ := by field_simp

/-- a point in the disk of radius `L diam K` around `a ∈ K` has `|Θ| ≤ 8 L + 2` -/
theorem ext_far (X : Ext K φ Θ) (hK : IsCompact K) (hn : K.Nontrivial) {a z : ℂ}
    (ha : a ∈ K) (hz : z ∉ K) {L : ℝ} (hL : ‖z - a‖ ≤ L * diam K) : ‖Θ z‖ ≤ 8 * L + 2 :=
  by
  have hw := X.Θ_norm z hz
  have d0 : 0 < diam K := Metric.diam_pos hn hK.isBounded
  set x := ‖Θ z‖
  have w1 : 0 < (x - 1) ^ 2 := by
    have : 0 < x - 1 := by linarith
    positivity
  have h1 : ∀ b ∈ K, ‖b - a‖ ≤ 4 * x * (L * diam K) / (x - 1) ^ 2 := fun b hb =>
    by
    rw [le_div_iff₀ w1]
    refine (ext_grow X ha hb hw).trans ?_
    rw [X.φ_Θ z hz]; gcongr
  have h2 : diam K ≤ 2 * (4 * x * (L * diam K) / (x - 1) ^ 2) :=
    by
    have h0 := (norm_nonneg _).trans (h1 a ha)
    refine diam_le_of_forall_dist_le (by linarith) fun u hu v hv => ?_
    have h3 := dist_triangle_right u v a
    have h4 := h1 u hu; have h5 := h1 v hv
    rw [← dist_eq_norm] at h4 h5; linarith
  have h3 : (x - 1) ^ 2 ≤ 8 * x * L :=
    by
    rw [show 2 * (4 * x * (L * diam K) / (x - 1) ^ 2) = 8 * x * L * diam K / (x - 1) ^ 2 by
        ring,
      le_div_iff₀ w1, mul_comm] at h2
    exact le_of_mul_le_mul_right h2 d0
  by_contra! h
  nlinarith

/-- **the Schwarz lemma for two continua** -/
theorem ext_schwarz {Z : Set ℂ} {φ' Θ' : ℂ → ℂ} (XZ : Ext Z φ Θ) (X : Ext K φ' Θ')
    (hZ : IsClosed Z) (h : Z ⊆ K) {z : ℂ} (hz : z ∉ K) : ‖Θ' z‖ ≤ ‖Θ z‖ :=
  by
  set k : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (Θ (φ' ζ⁻¹))⁻¹ with hk
  have k0 : k 0 = 0 := by simp [hk]
  have k1 : ∀ ζ, ζ ≠ 0 → k ζ = (Θ (φ' ζ⁻¹))⁻¹ := fun ζ h => by simp [hk, h]
  have inv1 : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → 1 < ‖ζ⁻¹‖ := fun ζ hζ h => by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 h)).2 (mem_ball_zero_iff.1 hζ)
  have off : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → φ' ζ⁻¹ ∉ Z := fun ζ hζ h0 h1 =>
    X.φ_notMem _ (inv1 ζ hζ h0) (h h1)
  have maps : MapsTo k (ball 0 1) (ball 0 1) := fun ζ hζ =>
    by
    rcases eq_or_ne ζ 0 with rfl | h0
    · rw [k0]; exact mem_ball_self one_pos
    · rw [k1 ζ h0, mem_ball_zero_iff, norm_inv];
      exact inv_lt_one_of_one_lt₀ (XZ.Θ_norm _ (off ζ hζ h0))
  have diff : DifferentiableOn ℂ k (ball 0 1) :=
    by
    refine
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1
        ⟨?_, ?_⟩
    · refine DifferentiableOn.congr (f := fun ζ => (Θ (φ' ζ⁻¹))⁻¹) ?_ fun ζ hζ => k1 ζ hζ.2
      refine
        DifferentiableOn.inv
          ((XZ.Θ_diff hZ).comp
            (X.φ_diff.comp (differentiableOn_inv.mono fun ζ hζ => hζ.2) fun ζ hζ =>
              inv1 ζ hζ.1 hζ.2)
            fun ζ hζ => off ζ hζ.1 hζ.2)
          fun ζ hζ e => ?_
      have := XZ.Θ_norm _ (off ζ hζ.1 hζ.2)
      rw [e, norm_zero] at this; linarith
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, k0]
      refine
        Tendsto.congr' (f₁ := fun ζ => (Θ (φ' ζ⁻¹))⁻¹)
          (eventually_mem_nhdsWithin.mono fun ζ hζ => (k1 ζ hζ).symm) ?_
      exact
        tendsto_inv₀_cobounded.comp (XZ.Θ_inf.comp (X.φ_inf.comp tendsto_inv₀_nhdsNE_zero))
  have hw := X.Θ_norm z hz
  have hw0 : Θ' z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm : (Θ' z)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have h1 :=
    Complex.norm_le_norm_of_mapsTo_ball diff (maps.mono_right ball_subset_closedBall) k0
      (mem_ball_zero_iff.1 hm)
  rw [k1 _ (inv_ne_zero hw0), inv_inv, X.φ_Θ z hz, norm_inv, norm_inv] at h1
  exact
    (inv_le_inv₀ (by have := XZ.Θ_norm z fun h' => hz (h h'); linarith) (by linarith)).1 h1

/-- a function `≤ M` on the line of height `s₁` and `→ ≤ 1` at the real line is `≤ e^{β y}`, `β =
log M / s₁` -/
theorem strip_max {G : ℂ → ℂ} {h s₁ M : ℝ} (s0 : 0 < s₁) (hs : s₁ < h) (hM : 1 ≤ M)
  (hG : DifferentiableOn ℂ G (S h)) (h1 : ∀ z ∈ S h, z.im ≤ s₁ → ‖G z‖ ≤ M)
    (h2 : ∀ ε > 0, ∃ η > 0, ∀ z ∈ S h, z.im < η → ‖G z‖ ≤ 1 + ε) {z : ℂ} (hz : 0 < z.im)
      (hz' : z.im ≤ s₁) : ‖G z‖ ≤ Real.exp (Real.log M / s₁ * z.im) := by
  set β := Real.log M / s₁ with hβ
  have b0 : 0 ≤ β := div_nonneg (Real.log_nonneg hM) s0.le
  have nE : ∀ w : ℂ, ‖exp (I * β * w)‖ = Real.exp (-(β * w.im)) :=
    fun w => by rw [norm_exp]; congr 1; simp
  have key : ‖G z * exp (I * β * z)‖ ≤ 1 := le_of_forall_pos_le_add fun ε ε0 => by
    obtain ⟨η, η0, hη⟩ := h2 ε ε0
    set a := min (η / 2) z.im with ha
    have a0 : 0 < a := lt_min (by linarith) hz
    have a1 : a < η := (min_le_left _ _).trans_lt (by linarith)
    have cl : closure (im ⁻¹' Ioo a s₁) ⊆ S h := (closure_minimal (s := im ⁻¹' Ioo a s₁) (t :=
      im ⁻¹' Icc a s₁) (fun w hw => ⟨hw.1.le, hw.2.le⟩) (isClosed_Icc.preimage continuous_im)).trans
      fun w (hw : w.im ∈ Icc a s₁) => ⟨a0.trans_le hw.1, hw.2.trans_lt hs⟩
    have hd : DifferentiableOn ℂ (fun w => G w * exp (I * β * w)) (S h) := hG.mul (by fun_prop)
    have le1 : ∀ w ∈ S h, ‖exp (I * β * w)‖ ≤ 1 :=
      fun w hw => by rw [nE, Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg b0 hw.1.le
    refine PhragmenLindelof.horizontal_strip (f := fun w => G w * exp (I * β * w)) (a := a) (b :=
      s₁) (hd.mono cl).diffContOnCl ?_ (fun w hw => ?_) (fun w hw => ?_) (min_le_right _ _) hz'
    · rcases lt_or_ge a s₁ with has | has
      · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, Asymptotics.IsBigO.of_bound M ?_⟩
        refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
        have hw' : w ∈ S h := cl (subset_closure hw)
        rw [zero_mul, Real.exp_zero, norm_one, mul_one, norm_mul]
        exact (mul_le_mul (h1 w hw' hw.2.le) (le1 w hw') (norm_nonneg _) (by linarith)).trans
          (mul_one M).le
      · have he : a = s₁ := le_antisymm ((min_le_right _ _).trans hz') has
        refine ⟨-1, by rw [he, sub_self, div_zero]; norm_num, 0, Asymptotics.IsBigO.of_bound M ?_⟩
        refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
        exact absurd (hw.1.trans hw.2) (by rw [he]; exact lt_irrefl _)
    · have hw : w.im = a := hw
      have hw' : w ∈ S h := ⟨hw ▸ a0, by rw [hw]; exact ((min_le_right _ _).trans hz').trans_lt hs⟩
      rw [norm_mul]
      exact (mul_le_mul (hη w hw' (hw ▸ a1)) (le1 w hw') (norm_nonneg _) (by linarith)).trans
        (mul_one _).le
    · have hw : w.im = s₁ := hw
      have hw' : w ∈ S h := ⟨hw ▸ s0, hw ▸ hs⟩
      rw [norm_mul, nE, hw, hβ, div_mul_cancel₀ _ s0.ne', Real.exp_neg, Real.exp_log (by linarith)]
      calc _ ≤ M * M⁻¹ := by gcongr; exact h1 w hw' hw.le
        _ = 1 := mul_inv_cancel₀ (by linarith)
        _ ≤ _ := by linarith
  rw [norm_mul, nE, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at key
  exact key

namespace Fam
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

/-- **the exterior coordinate in the collars** -/
theorem coll_le {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) :
    ∃ M : ℝ,
      1 ≤ M ∧
        ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ),
          (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) →
            ∀ N i PX,
              IsRing c n N i PX →
                ∀ z ∈ D (Bs c n N i) PX s, z ∉ Bs c n N i → ‖Θ N i z‖ ≤ M :=
  by
  obtain ⟨L, L1, hL⟩ := F.sub_ball s0 hs
  refine ⟨8 * L + 2, by linarith, fun φ Θ X N i PX A z hz hz' => ?_⟩
  obtain ⟨a, ha⟩ := (F.cont N i).conn.nonempty
  exact ext_far (X N i) (F.cont N i).cpt (F.cont N i).ntr ha hz' (hL N i PX A a ha z hz)

/-- **the exterior coordinate in the thin collars** -/
theorem coll_thin {θ : ℝ} (hθ : 0 < θ) :
    ∃ s : ℝ,
      0 < s ∧
        ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ),
          (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) →
            ∀ N i PX,
              IsRing c n N i PX →
                ∀ z ∈ D (Bs c n N i) PX s, z ∉ Bs c n N i → ‖Θ N i z‖ < 1 + θ :=
  by
  have K0 := F.Kpos
  have q1 : 1 / (4 * K) < 1 / (3 * K) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have q2 : 1 / (3 * K) < 1 / (2 * K) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have q3 : 1 / (2 * K) < 1 / K := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set s₁ := 1 / (4 * K) with hs₁
  have s0 : 0 < s₁ := by positivity
  obtain ⟨M, M1, hM⟩ := F.coll_le (s := 1 / (3 * K)) (by positivity) q2
  set β := Real.log M / s₁ with hβ
  have b0 : 0 ≤ β := div_nonneg (Real.log_nonneg M1) s0.le
  have l0 : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
  refine
    ⟨min s₁ (Real.log (1 + θ) / (β + 1)), lt_min s0 (by positivity),
      fun φ Θ X N i PX hA z hz hz' => ?_⟩
  obtain ⟨h, A⟩ := id hA
  have hh := F.ring_h A
  have cX := F.cont N i
  have hd := bsh_off (F.chain (N + 1) (by omega)) i
  have off : ∀ w ∈ S h, PX w ∉ Bs c n N i := fun w hw h1 =>
    disjoint_left.1 hd h1 (A.maps hw)
  obtain ⟨w, hw, rfl⟩ := hz.resolve_left hz'
  have w1 : w.im < s₁ := hw.2.trans_le (min_le_left _ _)
  have w2 : w.im < Real.log (1 + θ) / (β + 1) := hw.2.trans_le (min_le_right _ _)
  have hG : DifferentiableOn ℂ (fun w => Θ N i (PX w)) (S h) :=
    ((X N i).Θ_diff cX.cpt.isClosed).comp A.diff off
  have key :=
    strip_max (G := fun w => Θ N i (PX w)) s0 (show s₁ < h by linarith) M1 hG
      (fun w hw hw' =>
        hM φ Θ X N i PX hA _ (.inr ⟨w, ⟨hw.1, hw'.trans_lt q1⟩, rfl⟩) (off w hw))
      (fun ε ε0 => by
        have C := A.collar cX.cpt cX.conn hd
        have l1 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
        have E :=
          (ext_coll (X N i) cX.cpt cX.conn (Real.log (1 + ε) / (2 * π) + 1)).nhd
            (Real.log (1 + ε) / (2 * π)) (by positivity) (by linarith)
        obtain ⟨η, η0, hη⟩ := C.low _ E subset_union_left
        refine ⟨min η (h / 2), lt_min η0 (by linarith [A.h_pos]), fun w hw hw' => ?_⟩
        have h1 :=
          (mem_ext (X N i)).1
            (hη w ⟨hw.1, hw'.trans_le (min_le_right _ _)⟩ (hw'.trans_le (min_le_left _ _)))
            (off w hw)
        rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0),
          Real.exp_log (by linarith)] at h1
        exact h1.le)
      hw.1 w1.le
  refine key.trans_lt ?_
  rw [← Real.lt_log_iff_exp_lt (by linarith)]
  rw [lt_div_iff₀ (by linarith)] at w2
  have := hw.1
  change β * w.im < _
  nlinarith

/-- **the collars of a deeper level** -/
theorem coll_deep {κ θ : ℝ} (hκ : 1 < κ) (hθ : 0 < θ) :
    ∃ l₁ : ℕ,
      ∀ l ≥ l₁,
        ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ),
          (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) →
            ∀ N i z,
              (z ∉ Bs c n (N + l) i → ‖Θ (N + l) i z‖ ≤ κ) →
                z ∉ Bs c n N i → ‖Θ N i z‖ < 1 + θ :=
  by
  have l0 : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
  set yy := Real.log (1 + θ) / (2 * π) with hyy
  have yy0 : 0 < yy := by positivity
  obtain ⟨c₀, c0, hin⟩ := ball_in yy yy0
  obtain ⟨l₁, hl₁⟩ := F.decay (ε := c₀ / (8 * κ)) (by positivity)
  refine ⟨l₁, fun l hl φ Θ X N i z hz hz' => ?_⟩
  have cX := F.cont N i; have cZ := F.cont (N + l) i
  obtain ⟨a, ha⟩ := cZ.conn.nonempty
  have hzl : z ∉ Bs c n (N + l) i := fun h => hz' (F.sub' N l i h)
  have h1 := ext_size (X (N + l) i) cZ.cpt ha ((X (N + l) i).Θ_norm z hzl)
  rw [(X (N + l) i).φ_Θ z hzl] at h1
  have h2 := hl₁ l hl N i
  have h3 : 0 < c₀ * diam (Bs c n N i) := mul_pos c0 (F.diam_pos N i)
  have h4 : ‖z - a‖ < c₀ * diam (Bs c n N i) := by
    calc
      _ ≤ _ := h1
      _ ≤ 4 * κ * (c₀ / (8 * κ) * diam (Bs c n N i)) := by gcongr; exact hz hzl
      _ = c₀ * diam (Bs c n N i) / 2 := by field_simp; ring
      _ < _ := by linarith
  have h5 :=
    (mem_ext (X N i)).1
      (hin _ _ (yy + 1) (ext_coll (X N i) cX.cpt cX.conn _) (px_diff (X N i) _)
        (by linarith) a (F.sub' N l i ha)
        (show z ∈ ball a _ by rwa [mem_ball, dist_eq_norm]))
      hz'
  rwa [hyy, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Real.exp_log (by linarith)] at
    h5

/-- **the fields without the paths, with the round holes of radius `c₁ diam`**: every small `c₁`
is possible -/
theorem side₀_rad : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ l₀ : ℕ, ∀ l ≥ l₀,
    ∃ cm : ℝ, 0 < cm ∧ ∀ c₁, 0 < c₁ → c₁ ≤ cm → ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ δ₁ : ℝ, ∀ δ₀ ≥ δ₁,
    ∀ φ Θ : ℕ → ℕ → ℂ → ℂ, (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) →
    ∃ S : Side₀ c n l s (1 + s / 2) ((1 + 2 * s) / (1 + s)) R δ₀ φ, ∀ j κ, S.ρ j κ =
        c₁ * diam (Bs c n (l * j + 1) κ) := by
  obtain ⟨s₀, a0, a1, h1⟩ := F.side₀
  obtain ⟨A, A1, hA⟩ := F.step
  refine ⟨s₀, a0, a1, fun s s0 hs => ?_⟩
  obtain ⟨l₀, h2⟩ := h1 s s0 hs
  refine ⟨l₀, fun l hl => ?_⟩
  obtain ⟨R', h3⟩ := h2 l hl
  have s1 : s ≤ 1 := hs.trans a1
  set R₁ := max R' 1 with hR₁
  have R1 : 1 ≤ R₁ := le_max_right _ _
  have R10 : 0 < R₁ := by linarith
  have A0 : 0 < A := by linarith
  obtain ⟨δ₁, h4⟩ := h3 R₁ (le_max_left _ _)
  refine ⟨1 / (2 * R₁ ^ 2), by positivity, fun c₁ c0 hc => ⟨max R₁ (16 * R₁ * A / c₁),
      fun R hR => ⟨δ₁, fun δ₀ hδ φ Θ X => ?_⟩⟩⟩
  have R2 : R₁ ≤ R := (le_max_left _ _).trans hR
  have R3 : 16 * R₁ * A / c₁ ≤ R := (le_max_right _ _).trans hR
  have R0 : 0 < R := by linarith
  obtain ⟨S⟩ := h4 δ₀ hδ φ Θ X
  set r := 1 + s / 2 with hr
  set Λ := (1 + 2 * s) / (1 + s) with hΛ
  have r1 : 1 < r := by rw [hr]; linarith
  have r0 : 0 < r := by linarith
  have t0 : 0 < 1 + s := by linarith
  have M0 : 0 < 1 + 2 * s := by linarith
  have nM : ‖((1 + 2 * s : ℝ) : ℂ)‖ = 1 + 2 * s := by rw [norm_real, Real.norm_of_nonneg M0.le]
  have Mc : ((1 + 2 * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
  -- the points with a large value are outside the bush
  have out : ∀ j, ∀ i < n (l * j), ∀ z, 1 / r ≤ Λ * ‖S.χ j i z‖ → ∃ w : ℂ, ‖w‖ = (1 + 2 * s)
      * ‖S.χ j i z‖ ∧ 1 < ‖w‖ ∧ z = φ (l * j) i w := fun j i hi z hz => by
    have e : ‖((1 + 2 * s : ℝ) : ℂ) * S.χ j i z‖ = (1 + 2 * s) * ‖S.χ j i z‖ := by rw [norm_mul, nM]
    have h5 : (1 + s) / r ≤ (1 + 2 * s) * ‖S.χ j i z‖ := by
      have h6 : Λ * ‖S.χ j i z‖ = (1 + 2 * s) * ‖S.χ j i z‖ / (1 + s) := by rw [←
          div_mul_eq_mul_div]
      rw [h6, div_le_div_iff₀ r0 t0] at hz
      rw [div_le_iff₀ r0]; linarith
    refine ⟨_, e, ?_, ?_⟩
    · rw [e]; refine lt_of_lt_of_le ?_ h5
      rw [lt_div_iff₀ r0, hr]; linarith
    · refine (S.χ j i).injective ?_
      rw [S.ext j i hi _ (by rw [e]; exact h5), mul_div_cancel_left₀ _ Mc]
  -- the old radii are larger
  have cmp : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), c₁ * diam (Bs c n (l * j + 1) κ) ≤ S.ρ j κ :=
      fun j κ hκ => by
    have hi : κ % n (l * j) < n (l * j) := Nat.mod_lt _ (F.pos _)
    obtain ⟨x, d, d0, b1, -, -, b4⟩ := S.size j _ hi
    have b5 := b4 κ hκ rfl
    have h5 : diam (Bs c n (l * j) (κ % n (l * j))) ≤ 2 * (R₁ * d) := by
      refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
      have h6 : ∀ u ∈ Bs c n (l * j) (κ % n (l * j)), dist u x < R₁ * d := fun u hu => by
        rw [dist_eq_norm]
        refine b1 u ?_
        by_contra! h
        obtain ⟨w, -, hw, e⟩ := out j _ hi u ((div_le_one r0).2 r1.le |>.trans (r1.le.trans h))
        exact (X _ _).φ_notMem w hw (e ▸ hu)
      have h7 := dist_triangle_right u v x
      have := h6 u hu; have := h6 v hv; linarith
    have h6 : diam (Bs c n (l * j + 1) κ) ≤ diam (Bs c n (l * j) (κ % n (l * j))) := by
      rw [Fam.congr (N := l * j) (Nat.mod_mod κ _)]
      exact diam_mono (F.sub _ κ) (F.cont _ κ).cpt.isBounded
    calc _ ≤ 1 / (2 * R₁ ^ 2) * (2 * (R₁ * d)) := mul_le_mul hc (h6.trans h5) diam_nonneg (by
        positivity)
      _ = d / R₁ := by field_simp
      _ ≤ _ := b5
  refine ⟨{ χ := S.χ, ρ := fun j κ => c₁ * diam (Bs c n (l * j + 1) κ), ext := S.ext, qc :=
      S.qc, hol := S.hol, zero := S.zero, sib := S.sib, nest := S.nest, orb := S.orb, root :=
      S.root, ρ_pos := fun j κ _ => mul_pos c0 (F.diam_pos _ _), ρ_sib := fun j κ hκ κ' hκ'
      hne z hz => ?_, ρ_nest := fun j κ hκ z hz => S.ρ_nest j κ hκ z (hz.trans_le ?_), size :=
      fun j i hi => ?_ }, fun _ _ => rfl⟩
  · exact (mul_le_mul_of_nonneg_left (cmp j κ' hκ') r0.le).trans (S.ρ_sib j κ hκ κ' hκ' hne z
      (hz.trans_le (mul_le_mul_of_nonneg_left (cmp j κ hκ) r0.le)))
  · exact mul_le_mul_of_nonneg_left (cmp j κ hκ) r0.le
  · obtain ⟨x, d, d0, b1, b2, b3, -⟩ := S.size j i hi
    have h5 : d / R ≤ d / R₁ := by gcongr
    refine ⟨x, d, d0, fun z hz => (b1 z hz).trans_le (by gcongr), h5.trans b2, fun i' h h' =>
        h5.trans (b3 i' h h'), fun κ hκ hκi => ?_⟩
    -- the size of the bush
    have cX := F.cont (l * j) i
    obtain ⟨a, ha⟩ := cX.conn.nonempty
    have h6 : diam {z | Λ * ‖S.χ j i z‖ = 1} ≤ 16 * diam (Bs c n (l * j) i) := by
      have h7 : ∀ z ∈ {z | Λ * ‖S.χ j i z‖ = 1}, dist z a ≤ 8 * diam (Bs c n (l * j) i) :=
          fun z hz => by
        have hz : Λ * ‖S.χ j i z‖ = 1 := hz
        obtain ⟨w, w1, w2, rfl⟩ := out j i hi z (by rw [hz]; exact (div_le_one r0).2 r1.le)
        have h8 : ‖w‖ = 1 + s := by
          have h9 : Λ * ‖S.χ j i (φ (l * j) i w)‖ = (1 + 2 * s) * ‖S.χ j i (φ (l * j)
              i w)‖ / (1 + s) := by rw [← div_mul_eq_mul_div]
          rw [w1]; rw [h9, div_eq_one_iff_eq t0.ne'] at hz; exact hz
        rw [dist_eq_norm]
        refine (ext_size (X (l * j) i) cX.cpt ha w2).trans ?_
        rw [h8]; gcongr; linarith
      refine diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
      have := dist_triangle_right u v a; have := h7 u hu; have := h7 v hv; linarith
    have h7 := hA (l * j) i κ (by rw [hκi, Nat.mod_eq_of_lt hi])
    have h8 : d ≤ 16 * R₁ * A * diam (Bs c n (l * j + 1) κ) := by
      rw [div_le_iff₀ R10] at b2
      calc d ≤ _ := b2
        _ ≤ 16 * (A * diam (Bs c n (l * j + 1) κ)) * R₁ := by gcongr; exact h6.trans (by gcongr)
        _ = _ := by ring
    rw [div_le_iff₀ R0]
    rw [div_le_iff₀ c0] at R3
    calc d ≤ _ := h8
      _ ≤ R * c₁ * diam (Bs c n (l * j + 1) κ) := by gcongr
      _ = _ := by ring

end Fam

/-- **`side₀_two` with the same `c₁` for both parameters**: `ρ j κ = c₁ diam` -/
theorem side₀_two_rad {K K' : ℝ} {b : ℕ} {c c' : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {ρ y y' : ℕ → ℂ} (F : Fam K b c n t t' ρ y) (F' : Fam K' b c' n t t' ρ y') :
    ∃ s₀ : ℝ,
      0 < s₀ ∧
        s₀ ≤ 1 ∧
          ∀ s,
            0 < s →
              s ≤ s₀ →
                1 < 1 + s / 2 ∧
                  1 + s / 2 ≤ (1 + 2 * s) / (1 + s) ∧
                    ∃ l₀ : ℕ,
                      1 ≤ l₀ ∧
                        ∀ l ≥ l₀,
                          ∃ cm : ℝ,
                            0 < cm ∧
                              ∀ c₁,
                                0 < c₁ →
                                  c₁ ≤ cm →
                                    ∃ R₀ : ℝ,
                                      1 ≤ R₀ ∧
                                        ∀ R ≥ R₀,
                                          ∃ δ₁ : ℝ,
                                            0 < δ₁ ∧
                                              ∀ δ₀ ≥ δ₁,
                                                (∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                                    (∀ N i,
                                                        Ext (Bs c n N i) (φ N i) (Θ N i)) →
                                                      ∃ S :
                                                        Side₀ c n l s (1 + s / 2)
                                                          ((1 + 2 * s) / (1 + s)) R δ₀ φ,
                                                        ∀ j κ,
                                                          S.ρ j κ =
                                                            c₁ *
                                                              diam (Bs c n (l * j + 1) κ)) ∧
                                                  ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                                    (∀ N i,
                                                        Ext (Bs c' n N i) (φ N i) (Θ N i)) →
                                                      ∃ S :
                                                        Side₀ c' n l s (1 + s / 2)
                                                          ((1 + 2 * s) / (1 + s)) R δ₀ φ,
                                                        ∀ j κ,
                                                          S.ρ j κ =
                                                            c₁ *
                                                              diam
                                                                (Bs c' n (l * j + 1) κ) :=
  by
  obtain ⟨s₁, a1, a2, a3⟩ := F.side₀_rad
  obtain ⟨s₂, b1, -, b3⟩ := F'.side₀_rad
  refine
    ⟨min s₁ s₂, lt_min a1 b1, (min_le_left _ _).trans a2, fun s s0 hs =>
      ⟨by linarith, ?_, ?_⟩⟩
  · have : s ≤ 1 := hs.trans ((min_le_left _ _).trans a2)
    rw [le_div_iff₀ (by linarith)]; nlinarith
  obtain ⟨l₁, c1⟩ := a3 s s0 (hs.trans (min_le_left _ _))
  obtain ⟨l₂, d1⟩ := b3 s s0 (hs.trans (min_le_right _ _))
  refine ⟨max 1 (max l₁ l₂), le_max_left _ _, fun l hl => ?_⟩
  obtain ⟨m₁, p1, c2⟩ := c1 l (((le_max_left _ _).trans (le_max_right _ _)).trans hl)
  obtain ⟨m₂, p2, d2⟩ := d1 l (((le_max_right _ _).trans (le_max_right _ _)).trans hl)
  refine ⟨min m₁ m₂, lt_min p1 p2, fun c₁ c0 hc => ?_⟩
  obtain ⟨R₁, c2⟩ := c2 c₁ c0 (hc.trans (min_le_left _ _))
  obtain ⟨R₂, d2⟩ := d2 c₁ c0 (hc.trans (min_le_right _ _))
  refine ⟨max 1 (max R₁ R₂), le_max_left _ _, fun R hR => ?_⟩
  obtain ⟨δ₁, c3⟩ := c2 R (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  obtain ⟨δ₂, d3⟩ := d2 R (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  exact
    ⟨max 1 (max δ₁ δ₂), lt_max_of_lt_left one_pos, fun δ₀ hδ =>
      ⟨c3 δ₀ (((le_max_left _ _).trans (le_max_right _ _)).trans hδ),
        d3 δ₀ (((le_max_right _ _).trans (le_max_right _ _)).trans hδ)⟩⟩

end MLC.Pt
