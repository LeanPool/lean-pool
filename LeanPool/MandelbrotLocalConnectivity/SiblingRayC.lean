/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverF
public import LeanPool.MandelbrotLocalConnectivity.RootActual
public import LeanPool.MandelbrotLocalConnectivity.ArmWire
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB

/-!
# Centers of actual components and uniqueness of normalized basin coordinates

`G : ArmLoop.Dyn C` is the setting of Section 11.
* `β_img`: `G.β i` maps the open disk onto the immediate basin of `f^i(0)`;
* `β_unique`: two settings at the same center have the same coordinate `β 1` on the closed disk;
* `center_of`: `SibRays.Center`.
No new hypothesis.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.FinOrb MLC.RecordWire
open MLC.ArmLoop (Dyn Rays ex)

section
variable {C : ℝ} (G : Dyn C)

lemma dyn_w0 : G.w 0 = 0 := by
  have h1 := G.w_succ 0
  rw [zero_add, G.w_one] at h1
  have h2 : G.w 0 ^ 2 = 0 := by
    have : G.c = G.w 0 ^ 2 + G.c := h1
    linear_combination -this
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

lemma dyn_w (i : ℕ) : G.w i = (f G.c)^[i] 0 := by
  induction i with
  | zero => exact_mod_cast dyn_w0 G
  | succ i ih => rw [iterate_succ_apply', ← ih]; push_cast; exact G.w_succ i

lemma dyn_per : minimalPeriod (f G.c) 0 = G.n :=
  by
  have key : ∀ m : ℕ, (f G.c)^[m] 0 = 0 ↔ G.n ∣ m := fun m =>
    by
    have h1 := G.w_eq m 0
    rw [dyn_w0, dyn_w, sub_zero, Int.natCast_dvd_natCast] at h1
    exact h1
  exact
    Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ((key _).2 dvd_rfl))
      ((key _).1 iterate_minimalPeriod)

lemma dyn_Gr (i : ℤ) (b : ℂ) (hb : ‖b‖ < 1) : Gr G.c (G.β i b) = 0 :=
  by
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (G.β_cont i)).isBounded.exists_norm_le
  refine CoverFacts.Gr_zero_of G.n_pos (B := B) fun j => ?_
  rw [mul_comm, ← ArmWire.f_eq, G.F_iter j i hb.le]
  exact
    hB _
      ⟨_,
        mem_closedBall_zero_iff.2
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb.le),
        rfl⟩

lemma K_eq (c : ℂ) : SibRays.K c = {z | Gr c z = 0} := RootActual.Kf_eq c

/-- `G.β i` maps the disk onto the immediate basin -/
theorem β_img (i : ℕ) : G.β i '' ball 0 1 = SibRays.basin G.c i :=
  by
  have hw : G.β i 0 = (f G.c)^[i] 0 := by rw [G.β_zero, dyn_w]
  have hO : IsOpen (G.β i '' ball 0 1) :=
    by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    have h1 :=
      ((G.β_diff i).analyticAt (isOpen_ball.mem_nhds hw)).hasStrictDerivAt.map_nhds_eq
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball (G.β_diff i)
          ((G.β_inj i).mono ball_subset_closedBall) hw)
    rw [← h1]; exact image_mem_map (isOpen_ball.mem_nhds hw)
  have hsub : G.β i '' ball 0 1 ⊆ interior (SibRays.K G.c) :=
    interior_maximal
      (by
        rintro _ ⟨b, hb, rfl⟩
        rw [K_eq]; exact dyn_Gr G i b (mem_ball_zero_iff.1 hb))
      hO
  have h0 : (f G.c)^[i] 0 ∈ G.β i '' ball 0 1 := ⟨0, mem_ball_self one_pos, hw⟩
  refine Subset.antisymm ?_ ?_
  · exact
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _
            ((G.β_cont i).mono ball_subset_closedBall)).subset_connectedComponentIn
        h0 hsub
  · refine
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO
        ⟨_, mem_connectedComponentIn (hsub h0), h0⟩ ?_
    rintro z ⟨hz1, hz2⟩
    have hK : IsClosed (G.β i '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (G.β_cont i)).isClosed
    obtain ⟨b, hb, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hz1
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h | h
    · exact ⟨b, mem_ball_zero_iff.2 h, rfl⟩
    · have h1 := (ArmWire.β_frontier G (dyn_Gr G) i h).2
      have h2 := connectedComponentIn_subset _ _ hz2
      rw [K_eq] at h2
      exact absurd h2 h1

/-- the coordinate is a covering of the basin -/
lemma β_univ (i : ℕ) : Cusp.Univ (SibRays.basin G.c i) (G.β i) :=
  by
  have hi : InjOn (G.β i) (ball 0 1) := (G.β_inj i).mono ball_subset_closedBall
  have hd : ∀ z ∈ ball (0 : ℂ) 1, deriv (G.β i) z ≠ 0 := fun z hz =>
    Koebe.deriv_ne_zero_of_injOn isOpen_ball (G.β_diff i) hi hz
  refine
    ⟨G.β_diff i, fun z hz => β_img G i ▸ mem_image_of_mem _ hz, hd,
      fun g hg hgm a ha b hb hab => ?_⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ G.β i '' ball 0 1 := fun z hz => by
    rw [β_img G i]
    exact hgm hz
  refine
    ⟨fun z => invFunOn (G.β i) (ball 0 1) (g z), fun z hz => ?_, fun z hz =>
      invFunOn_mem (hm z hz), fun z hz => invFunOn_eq (hm z hz), ?_⟩
  · obtain ⟨x, hx, he⟩ := hm z hz
    have h1 := Chart.hasDerivAt_invFunOn isOpen_ball (G.β_diff i) hi hx (hd x hx)
    rw [he] at h1
    exact
      (h1.differentiableAt.comp z
          (hg.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
  · change invFunOn (G.β i) (ball 0 1) (g a) = b; rw [← hab]; exact hi.leftInvOn_invFunOn hb

end

/--
**the normalized coordinate of a basin is unique**: the normalization is `F(β(b)) = β(b²)`
-/
theorem β_unique {C C' : ℝ} (G : Dyn C) (G' : Dyn C') (hc : G'.c = G.c) (hn' : G'.n = G.n)
    (i : ℕ) {b : ℂ} (hb : ‖b‖ ≤ 1) : G'.β i b = G.β i b :=
  by
  have h0 : G'.β i 0 = G.β i 0 := by rw [G.β_zero, G'.β_zero, dyn_w, dyn_w, hc]
  have hU := β_univ G' i
  rw [hc] at hU
  obtain ⟨ω, hω, hr⟩ := ArmWire.exists_rot hU (β_univ G i) h0.symm
  have h2 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h3 : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [norm_real]; norm_num
  set x : ℂ := ((1 / 2 : ℝ) : ℂ)
  have h4 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h3 two_ne_zero
  have h5 := G'.β_F i x h3.le
  rw [← hr x h3, ← hr _ h4] at h5
  have h6 := G.β_F i (ω * x) (by rw [norm_mul, hω, one_mul]; exact h3.le)
  have h7 : (ArmLoop.f G.c)^[G.D.k * G.D.nm] (G.β i (ω * x)) = G.β i (ω * x ^ 2) := by
    rw [hc] at h5; rw [← h5]; congr 1; exact hn'.symm
  rw [h7] at h6
  have hmem₁ : ω * x ^ 2 ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hω, one_mul]
    exact h4.le
  have hmem₂ : (ω * x) ^ 2 ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_pow, norm_mul, hω, one_mul]
    exact pow_le_one₀ (norm_nonneg _) h3.le
  have h8 := G.β_inj i hmem₁ hmem₂ h6
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
  have h9 : ω = 1 :=
    by
    have : ω * x ^ 2 * (ω - 1) = 0 := by linear_combination -h8
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hω0 (pow_ne_zero _ h2))
    · exact sub_eq_zero.1 h
  have h10 : EqOn (G'.β i) (G.β i) (ball 0 1) := fun z hz => by
    rw [← hr z (mem_ball_zero_iff.1 hz), h9, one_mul]
  have h11 : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := by rw [closure_ball _ one_ne_zero]
  exact
    h10.of_subset_closure (G'.β_cont i) (G.β_cont i) ball_subset_closedBall h11
      (mem_closedBall_zero_iff.2 hb)

/-- **the center of an actual component satisfies `SibRays.Center`** -/
theorem center_of {C p : ℝ} (G : Rays C p) {Y : ℂ → ℂ → ℂ} (hY : Boe Y)
    (hG : EqOn G.ψ (fun w => Y w G.c) {w | 1 < ‖w‖})
    (hper : ∀ i : ℤ, ∀ z : ℂ, ‖z‖ < 1 → G.β (i + (G.n : ℕ)) z = G.β i z)
    (hstep :
      ∀ i : ℤ,
        ∀ z : ℂ,
          ‖z‖ < 1 →
            f G.c (G.β i z) = G.β (i + 1) (if ((G.n : ℕ) : ℤ) ∣ i then z ^ 2 else z)) :
    SibRays.Center G.c G.n G.ψ (fun i => G.β i) :=
  by
  have h0 : Gr G.c 0 = 0 := by rw [← dyn_w0 G.toDyn, ← G.β_zero]; exact dyn_Gr G.toDyn 0 0 (by simp)
  have hlog : ∀ {w : ℂ}, 1 < ‖w‖ → Gr G.c 0 < Real.log ‖w‖ := fun hw => by
    rw [h0]
    exact Real.log_pos hw
  have hsub : {w : ℂ | 1 < ‖w‖} ⊆ {w : ℂ | 1 ≤ ‖w‖} := ArmWire.ext_sub'
  refine
    ⟨dyn_per G.toDyn, G.ψ_cont.mono hsub, G.ψ_inj, ?_, ?_, fun w hw => (G.ψ_f w hw.le).symm,
      fun i _ => G.β_cont i, fun i _ => G.β_inj i, fun i _ => β_img G.toDyn i, fun i _ => by
      rw [G.β_zero, dyn_w], fun i hi z hz => ?_⟩
  · ext z
    rw [mem_compl_iff, K_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩ (h : Gr G.c (G.ψ w) = 0)
      rw [hG hw] at h
      have h1 := hY.gr w G.c hw (hlog hw)
      exact absurd (h1.symm.trans h) (Real.log_pos hw).ne'
    · intro h
      obtain ⟨w, h1, -, h2⟩ :=
        ParamFacts.boe_surj hY G.c z
          (by rw [h0]; exact lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm h))
      exact ⟨w, h1, (hG h1).trans h2⟩
  · have h1 := (ParamFacts.boe_norm hY G.c).norm
    rw [norm_one] at h1
    have h2 := tendsto_norm_cobounded_atTop (E := ℂ)
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (h2.atTop_mul_pos one_pos h1).congr' ?_
    filter_upwards [h2.eventually_gt_atTop 1] with w hw
    rw [hG (show w ∈ {w : ℂ | 1 < ‖w‖} from hw), norm_div,
      mul_div_cancel₀ _ (by linarith : ‖w‖ ≠ 0)]
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hz2 : ‖if i = 0 then z ^ 2 else z‖ < 1 :=
      by
      split_ifs
      · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero
      · exact hz1
    have hdv : ((G.n : ℕ) : ℤ) ∣ (i : ℤ) ↔ i = 0 := by
      rw [Int.natCast_dvd_natCast]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hi, fun h => h ▸ dvd_zero _⟩
    simp only [hstep i z hz1, hdv]
    rcases Nat.lt_or_ge (i + 1) G.n with h | h
    · rw [Nat.mod_eq_of_lt h]; push_cast; rfl
    · have h3 : i + 1 = G.n := by omega
      rw [h3, Nat.mod_self, ← hper ((0 : ℕ) : ℤ) _ hz2, ← h3]
      congr 1; push_cast; ring

end MLC.SibRay
