/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatVert
public import LeanPool.MandelbrotLocalConnectivity.MovingSat

/-! # The setting of [Jas26b, Section 17] for actual satellite components

`SatComp κ εF`: a satellite component with its parent, and the accepted facts about it.
`exists_collarSat`: for every such component the structures
`Near.Cyc.Sat`, `Disks` and `Mid` of `MLC/Collars.lean`; Lemma 6.5 (`InjDisks`) holds with
constants that do not depend on the component. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SatAll
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.Near MLC.SatConf MLC.Moving

/--
**The portrait rays** of a component over the whole disk: the rays that land at the cycle of
vertices `v`, one cycle of `n` rays. ACCEPTED
(Douady-Hubbard, Milnor; [Mil00b]): the statement of `Near.Cyc.Rays`, without its coordinate near
the root.
-/
structure Portrait (ψ : ℂ → ℂ) (n : ℕ) (v : ℤ → ℂ → ℂ) where
  /-- The point of the indexed portrait ray at a given depth and multiplier. -/
  pt : ℤ → ℝ → ℂ → ℂ
  per : ∀ j, pt (j + n) = pt j
  dyn : ∀ j d, ∀ μ : ℂ, ‖μ‖ < 1 → f (ψ μ) (pt j d μ) = pt (j + 1) (d - 1) μ
  cont : ∀ j, ContinuousOn (fun p : ℝ × ℂ => pt j p.1 p.2) {p | ‖p.2‖ < 1}
  diff : ∀ j d, ∀ μ : ℂ, ‖μ‖ < 1 → DifferentiableAt ℂ (pt j d) μ
  green : ∀ j d, ∀ μ : ℂ, ‖μ‖ < 1 → Near.Cyc.HasGreen (ψ μ) (pt j d μ) (2 ^ (-d))
  land : ∀ j, ∀ μ : ℂ, ‖μ‖ < 1 → Tendsto (fun d => pt j d μ) atTop (𝓝 (v j μ))
  c_le : ∀ μ : ℂ, ‖μ‖ < 1 → ‖ψ μ‖ ≤ 2

/-- Relabel the vertices and their portrait rays by a fixed integer shift. -/
def Portrait.shift {ψ : ℂ → ℂ} {n : ℕ} {v : ℤ → ℂ → ℂ} (R : Portrait ψ n v) (t : ℤ) :
    Portrait ψ n fun j => v (j + t)
    where
  pt j := R.pt (j + t)
  per j := by rw [show j + (n : ℤ) + t = j + t + n by ring]; exact R.per _
  dyn j d μ hμ := by rw [show j + 1 + t = j + t + 1 by ring]; exact R.dyn _ d μ hμ
  cont j := R.cont _
  diff j := R.diff _
  green j := R.green _
  land j := R.land _
  c_le := R.c_le

/--
**A satellite component.** `ψ` is its chart, `ψp` that of its parent, `ξ` the multiplier of the
parent cycle at the root, `V` the cycle of vertices
over the component. `core`, `par`, `comp` contain [Jas26b, Theorem 2.1] and Lemma 4.1(b), NEW; the
other parts are ACCEPTED.
-/
structure SatComp (κ εF : ℝ) where
  /-- The multiplier parametrization of the parent component. -/
  ψp : ℂ → ℂ
  /-- The multiplier parametrization of the satellite component. -/
  ψ : ℂ → ℂ
  /-- The period of the parent component. -/
  nm : ℕ
  /-- The ratio of the satellite period to the parent period. -/
  k : ℕ
  /-- The value of the parent multiplier at the satellite root. -/
  ξ : ℂ
  /-- The distinguished moving vertex of the satellite component. -/
  V : ℂ → ℂ
  /-- the inverse Böttcher map at the center -/
  P : ℂ → ℂ
  core : SatCore κ εF ψp ψ nm k ξ V
  par : Comp κ ψp nm
  comp : Comp κ ψ (k * nm)
  wake : ∃ mm W, Wake ψp ψ mm W
  rays : ∀ ν : ℕ, ξ = exp (2 * π * I * (ν / k)) → RayFacts (ψ 0) k nm ν (V 0) P
  /-- The ray portrait landing at the labeled vertices over the component. -/
  portrait : Portrait ψ (k * nm) fun j μ => lab (ψ μ) nm (V μ) j

lemma isCycle_w {Λ : ℝ} (D : RootData Λ) (i : ℤ) {s : ℂ} (hs : s.re < Λ) :
    IsCycle (D.c (1 + exp s)) (D.k * D.nm) (D.w i s) (1 + exp s) :=
  by
  have hn := D.n_pos
  have hfix : (f (D.c (1 + exp s)))^[D.k * D.nm] (D.w i s) = D.w i s := by
    rw [D.iter_w hs, D.w_per]
  refine ⟨hn, ?_, (D.mult i s hs).deriv⟩
  have h1 : minimalPeriod (f (D.c (1 + exp s))) (D.w i s) ∣ D.k * D.nm :=
    IsPeriodicPt.minimalPeriod_dvd hfix
  refine Nat.dvd_antisymm h1 ?_
  have h2 :
    (f (D.c (1 + exp s)))^[minimalPeriod (f (D.c (1 + exp s))) (D.w i s)] (D.w i s) =
      D.w i s :=
    iterate_minimalPeriod
  rw [D.iter_w hs] at h2
  by_contra h3
  exact
    D.ne i _ s hs (fun h4 => h3 (by rw [add_sub_cancel_left] at h4; exact_mod_cast h4)) h2

/-- the labels over the disk and those near the root agree at real multipliers -/
lemma ω_eq_w {κ C₀ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε2 : 2 * ε ≤ 1 / 2) (hεκ : 2 * ε ≤ κ)
    (Co : Component κ C₀ ε)
    (hω : ∀ i, ∀ μ : ℂ, ‖μ‖ < 1 → Co.ω i μ ∈ SatRoot.W Co.D.c (Co.D.k * Co.D.nm) μ) (i : ℤ)
    {r : ℝ} (hr : 0 < r) (hr2 : r < 2 * ε) :
    Co.ω i (1 - r) = Co.D.w i (Real.log r + π * I) :=
  by
  have hpi := Real.pi_pos
  set S : Set ℂ :=
    {s | s.re < Real.log (2 * ε)} ∩ ({s | s.im < π + π / 3} ∩ {s | π - π / 3 < s.im}) with
    hS
  have hSo : IsOpen S :=
    (isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_im continuous_const).inter
        (isOpen_lt continuous_const continuous_im))
  have hSc : Convex ℝ S :=
    (convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_lt _).inter (convex_halfSpace_im_gt _))
  have hball : ∀ s ∈ S, ‖1 + exp s‖ < 1 := fun s ⟨h1, h2, h2'⟩ =>
    by
    have hE : Real.exp s.re < 1 / 2 :=
      ((Real.lt_log_iff_exp_lt (by linarith)).1 h1).trans_le hε2
    have h0 := Real.exp_pos s.re
    have hcos : Real.cos s.im < -1 / 2 :=
      by
      have h3 : Real.cos (s.im - π) = -Real.cos s.im := Real.cos_sub_pi _
      have h4 : Real.cos (π / 3) < Real.cos (s.im - π) :=
        by
        rw [← Real.cos_abs (s.im - π)]
        exact
          Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
            (abs_lt.2
              ⟨by change π - π / 3 < s.im at h2'; linarith, by
                change s.im < π + π / 3 at h2; linarith⟩)
      rw [Real.cos_pi_div_three] at h4; linarith
    have h5 : ‖1 + exp s‖ ^ 2 < 1 :=
      by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, one_re, add_im, one_im, zero_add, exp_re, exp_im]
      have h6 := Real.sin_sq_add_cos_sq s.im
      have h7 : Real.exp s.re * Real.cos s.im < Real.exp s.re * (-1 / 2) :=
        mul_lt_mul_of_pos_left hcos h0
      have h8 : Real.exp s.re * Real.exp s.re < Real.exp s.re * (1 / 2) :=
        mul_lt_mul_of_pos_left hE h0
      have h9 :
        (1 + Real.exp s.re * Real.cos s.im) * (1 + Real.exp s.re * Real.cos s.im) +
            Real.exp s.re * Real.sin s.im * (Real.exp s.re * Real.sin s.im) =
          1 + 2 * (Real.exp s.re * Real.cos s.im) + Real.exp s.re * Real.exp s.re :=
        by linear_combination (Real.exp s.re * Real.exp s.re) * h6
      rw [h9]; linarith
    nlinarith [norm_nonneg (1 + exp s)]
  have hx : ∀ {r : ℝ}, 0 < r → r < 2 * ε → (Real.log r + π * I : ℂ) ∈ S := fun {r} h1 h2 =>
    by
    have e1 : (Real.log r + π * I : ℂ).re = Real.log r := by simp
    have e2 : (Real.log r + π * I : ℂ).im = π := by simp
    refine ⟨?_, ?_, ?_⟩
    · change (Real.log r + π * I : ℂ).re < _
      rw [e1]; exact Real.log_lt_log h1 h2
    · change (Real.log r + π * I : ℂ).im < π + π / 3
      rw [e2]; linarith
    · change π - π / 3 < (Real.log r + π * I : ℂ).im
      rw [e2]; linarith
  have hexp : ∀ {r : ℝ}, 0 < r → 1 + exp (Real.log r + π * I : ℂ) = 1 - r := fun {r} h1 =>
    by rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log h1]; ring
  have key :=
    RootCont.section_unique (D := {s | s.re < Real.log κ}) (RootCont.sheets Co.comp hκ) hSo
      hSc.isPreconnected (fun s hs => hs.1.trans_le (Real.log_le_log (by linarith) hεκ))
      (w := fun s => Co.ω i (1 + exp s)) (w' := Co.D.w i)
      ((Co.ω_diff i).continuousOn.comp (by fun_prop) fun s hs =>
        mem_ball_zero_iff.2 (hball s hs))
      (fun s hs => (Co.D.w_diff i s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => hω i _ (hball s hs))
      (fun s hs =>
        by
        rw [(lemma_4_1_c Co.comp hκ).2 _ (hball s hs) _ (isCycle_w Co.D i hs.1)]
        exact (isCycle_w Co.D i hs.1).mem 0)
      (hx hε (by linarith)) (by simp only [hexp hε]; exact (Co.glue i).symm)
  have := key (hx hr hr2)
  simp only [hexp hr] at this; exact this

/-- **Section 17 applies to every satellite component.** -/
theorem exists_collarSat (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact)
    (hJ : JordanFact) (hL : LeauFatou) (hU : CuspUniformization)
    (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C : ℝ,
      1 ≤ C ∧
        ∃ ε₀ : ℝ,
          0 < ε₀ ∧
            ∀ ε : ℝ,
              0 < ε →
                ε ≤ ε₀ →
                  ∃ Cδ a₀ : ℝ,
                    0 < Cδ ∧
                      1 ≤ a₀ ∧
                        ∃ k₁ : ℕ,
                          ∀ (S : SatComp κ εF) (U : ℝ),
                            1 ≤ U →
                              ∃ (X : Near.Cyc.Sat Cδ (Real.log ε)) (D : Near.Cyc.Disks X),
                                Nonempty (Near.Cyc.Mid X D) ∧
                                  X.U = U ∧
                                    X.Z.k = S.k ∧
                                      X.Z.n = S.k * S.nm ∧
                                        X.Z.c = (fun s => S.ψ (1 + exp s)) ∧
                                          (k₁ ≤ S.k →
                                              ∀ j,
                                                InjOn (D.cov j) (ball 0 (1 - a₀ / S.k))) ∧
                                            ∃ (K : Config C) (M : Config.Models K) (t s :
                                              ℤ),
                                              K.c = S.ψ 0 ∧
                                                K.k = S.k ∧
                                                  K.nm = S.nm ∧
                                                    K.ClosedBasins ∧
                                                      (∀ i, K.w i = D.W i 0) ∧
                                                        (∀ i,
                                                            K.v i =
                                                              lab (S.ψ 0) S.nm (S.V 0)
                                                                (i + s)) ∧
                                                          (∀ j, D.cov j = M.P (j + t - s)) ∧
                                                            (∀ j,
                                                                X.R.pt j =
                                                                  S.portrait.pt (j + t)) ∧
                                                              ∀ j μ,
                                                                ‖μ‖ < 1 →
                                                                  D.B j μ =
                                                                    lab (S.ψ μ) S.nm (S.V μ)
                                                                      (j + t) :=
  by
  obtain ⟨C, C', hC, hCC', H⟩ := exists_center_root hS hB hP hJ hL hU hU' hGB hκ hεF hFκ
  obtain ⟨cV, C₃, hcV, hcV2, hC₃, H5⟩ := lemma_5_3 hS hB hP hκ hεF hFκ
  obtain ⟨a₁, k₁, ha₁, h65⟩ := Config.lemma_6_5 (C := C) hU' hGB hC
  obtain ⟨ε₁, hε₁, H15⟩ := exists_cyc hS hU hGB hκ (hC.trans hCC')
  have hκ0 := hκ.1
  have hκ2 := hκ.2
  refine
    ⟨C, hC, min ε₁ (min cV (κ / 4)), lt_min hε₁ (lt_min hcV (by linarith)), fun ε hε hεle =>
      ?_⟩
  obtain ⟨Cδ, hCδ, H15⟩ := H15 ε hε (hεle.trans (min_le_left _ _))
  have hεV : ε ≤ cV := (hεle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεκ : ε ≤ κ / 4 := (hεle.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨Cδ, a₁, hCδ, by linarith, k₁, fun S U hU1 => ?_⟩
  obtain ⟨K, s, ν', ⟨a1, a2, a3, -, a5, a6⟩, HX⟩ :=
    H S.ψp S.ψ S.nm S.k S.ξ S.V S.core S.par S.comp S.P S.rays
  obtain ⟨Co, x1, x2, x3, -, xξ, x5, ω₀, m₀, x6, x7⟩ := HX ε hε (by linarith)
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := H15 Co
  obtain ⟨G, ZZ, ⟨hG, hGV, -, hZd, hmu, -, hZ1, -, -⟩, -, -⟩ :=
    H5 S.ψp S.ψ S.nm S.k S.ξ S.V S.core
  have hnm := S.core.nm_pos
  have hk2 := S.core.two_le
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hn0 : 0 < S.k * S.nm := by positivity
  have hsub : ball (0 : ℂ) (1 + min cV κ) ⊆ ball 0 (1 + cV) :=
    ball_subset_ball (by linarith [min_le_left cV κ])
  have h1V : (1 : ℂ) ∈ ball (0 : ℂ) (1 + cV) := by rw [mem_ball_zero_iff, norm_one]; linarith
  have hψ : DifferentiableOn ℂ S.ψ (ball 0 (1 + min cV κ)) :=
    S.core.chart.diff.mono (ball_subset_ball (by linarith [min_le_right cV κ]))
  obtain ⟨A, t, hA, hsame⟩ :=
    exists_vert Co Z z1 z2 z3 z4 z5 hε (cV := min cV κ) (le_min hεV (by linarith)) (G := G)
      (by rw [x3]; exact hψ)
      (by rw [x3, x2]; exact ⟨hG.diff.mono hsub, fun μ hμ => hG.per μ (hsub hμ)⟩)
      (by rw [x3, x2, xξ, hmu 1 h1V, hZ1]; simp)
  rw [x2] at hsame
  have hcycV : ∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (S.ψ μ) S.nm (S.V μ) (m S.nm (S.ψ μ) (S.V μ)) :=
    fun μ hμ => ⟨hnm, S.core.V_branch.per μ (mem_ball_zero_iff.2 hμ), rfl⟩
  have hcycW : ∀ i, ∀ μ : ℂ, ‖μ‖ < 1 → IsCycle (S.ψ μ) (S.k * S.nm) (Co.ω i μ) μ :=
    fun i μ hμ => by rw [x7, mul_comm S.k]; exact lab_isCycle (x6 μ hμ) _
  have hω : ∀ i, ∀ μ : ℂ, ‖μ‖ < 1 → Co.ω i μ ∈ SatRoot.W Co.D.c (Co.D.k * Co.D.nm) μ :=
    fun i μ hμ => by
      rw [x1, x2, x3, (lemma_4_1_c S.comp hκ0).2 μ hμ _ (hcycW i μ hμ)]
      exact (hcycW i μ hμ).mem 0
  have hωdyn : ∀ i, ∀ μ : ℂ, ‖μ‖ < 1 → f (S.ψ μ) (Co.ω i μ) = Co.ω (i + 1) μ :=
    fun i μ hμ => by
      rw [x7, x7, show i + 1 + (m₀ : ℤ) = i + m₀ + 1 by ring]
      exact lab_step (x6 μ hμ).pos (x6 μ hμ).fix _
  have hn : Z.n = S.k * S.nm := by rw [z2, x1, x2]
  have hc : Z.c = fun s => S.ψ (1 + exp s) := by rw [z5, x3]
  have hα :
    ∀ i (s : ℂ),
      ‖1 + exp s‖ < 1 → A.α i s = lab (S.ψ (1 + exp s)) S.nm (S.V (1 + exp s)) (i + t) :=
    fun i s hs => by rw [hA, x3, x2, hGV (mem_ball_zero_iff.2 hs)]
  have hsJ :
    ∀ J : ℝ,
      0 < J →
        ‖(Real.exp (-1 / J) : ℂ)‖ < 1 ∧ 1 + exp (Near.Cyc.sJ J) = (Real.exp (-1 / J) : ℂ) :=
    fun J hJ => by
    refine ⟨?_, by rw [Near.Cyc.exp_sJ hJ]; push_cast; ring⟩
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; linarith [Near.Cyc.kap_pos hJ]
  let R : Near.Cyc.Rays Z A :=
    { pt := (S.portrait.shift t).pt
      per := fun j => by rw [hn]; exact (S.portrait.shift t).per j
      dyn := fun j d s _ h => by rw [hc]; exact (S.portrait.shift t).dyn j d _ h
      cont := (S.portrait.shift t).cont
      diff := (S.portrait.shift t).diff
      green := fun j d s _ h => by rw [hc]; exact (S.portrait.shift t).green j d _ h
      land := fun j s _ h => by rw [hα j s h]; exact (S.portrait.shift t).land j _ h
      c_le := fun s _ h => by rw [hc]; exact S.portrait.c_le _ h }
  obtain ⟨M⟩ := K.exists_models hU
  obtain ⟨F⟩ := Config.exists_frame M
  have hWK : (range fun i => Co.ω i 0) = range K.w := by congr 1; funext i; exact x5 i
  have hnk : S.nm < S.k * S.nm := by nlinarith
  have green0 :
    ∀ {c z μ : ℂ} {n : ℕ}, IsCycle c n z μ → ∀ g, Near.Cyc.HasGreen c z g → g = 0 :=
    fun {c z μ n} h g hg =>
    hg.eq_zero
      (((Finset.range n).image fun i => (f c)^[i] z).finite_toSet.isBounded.subset
        (by
          rintro _ ⟨m, rfl⟩
          exact Finset.mem_coe.2 (h.mem m)))
  let D : Near.Cyc.Disks (⟨Z, A, R, U, hU1⟩ : Near.Cyc.Sat Cδ (Real.log ε)) :=
    { W := Co.ω
      B := fun j μ => lab (S.ψ μ) S.nm (S.V μ) (j + t)
      cov := fun j => M.P (j + t - s)
      W_diff := Co.ω_diff
      B_diff := fun j =>
        AMap.differentiableOn_iter
          (hψ.mono (ball_subset_ball (by linarith [lt_min hcV hκ0]))) S.core.V_branch.diff _
      W_per := fun i j hij => by
        funext μ
        obtain ⟨b, hb⟩ := hij
        change j - i = (Z.n : ℤ) * b at hb
        rw [hn] at hb
        rw [x7, x7]
        have :=
          Near.per_mul (F := fun i μ => lab (S.ψ μ) (S.nm * S.k) (ω₀ μ) i) (n := S.nm * S.k)
            (fun i => funext fun μ => lab_per _ _ _ _) (i + m₀) b
        rw [show j + (m₀ : ℤ) = i + m₀ + b * (S.nm * S.k : ℕ) by
          push_cast at hb ⊢
          linear_combination hb]
        exact congrFun this μ
      W_ne := fun i j hij μ hμ => Co.ω_ne i j μ hμ (by rw [x1, x2, ← hn]; exact hij)
      B_same := fun i j hij => by
        obtain ⟨b, hb⟩ := (hsame i j).1 hij
        funext μ
        have :=
          Near.per_mul (F := fun i μ => lab (S.ψ μ) S.nm (S.V μ) i) (n := S.nm)
            (fun i => funext fun μ => lab_per _ _ _ _) (i + t) b
        rw [show j + t = i + t + b * S.nm by linear_combination hb]; exact congrFun this μ
      B_ne := fun i j hij μ hμ he =>
        hij
          ((hsame i j).2
            (by
              have := lab_inj (hcycV μ (mem_ball_zero_iff.1 hμ)) he
              rwa [add_sub_add_right_eq_sub] at this))
      B_ne_W := fun i j μ hμ he =>
        by
        have h1 := (lab_isCycle (hcycV μ (mem_ball_zero_iff.1 hμ)) (i + t)).per
        have h2 := (hcycW j μ (mem_ball_zero_iff.1 hμ)).per
        rw [he, h2] at h1; omega
      W_eq := fun i J hJ hs => by
        have h1 := Near.Cyc.kap_pos hJ
        have h2 : 1 - Real.exp (-1 / J) < ε := by
          rwa [Near.Cyc.sJ_re, Real.log_lt_log_iff h1 hε] at hs
        have h3 := ω_eq_w hκ0 hε (by linarith) (by linarith) Co hω i h1 (by linarith)
        change _ = Z.w i _
        rw [z4, Near.Cyc.sJ, ← h3]; congr 1; push_cast; ring
      B_eq := fun i J hJ hs => by
        obtain ⟨h1, h2⟩ := hsJ J hJ
        change _ = A.α i _
        rw [hα i _ (by rw [h2]; exact h1), h2]
      based := fun j => by
        have h1 := MovSat.based_of K M (j + t - s)
        rw [a5, sub_add_cancel] at h1
        rw [hWK, ← K.S_eq]; exact h1
      esc := fun j d i μ hμ => by
        have hμ' := mem_ball_zero_iff.1 hμ
        have h1 : (0 : ℝ) < 2 ^ (-d) := by positivity
        refine
              ⟨fun he => h1.ne' (green0 (hcycW i μ hμ') _ ?_), fun he =>
                h1.ne' (green0 (lab_isCycle (hcycV μ hμ') (i + t)) _ ?_)⟩ <;>
            rw [← he] <;>
          exact (S.portrait.shift t).green j d μ hμ' }
  refine
    ⟨⟨Z, A, R, U, hU1⟩, D,
      ⟨{  c₀ := S.ψ 0
          crit := ⟨0, (x5 0).trans K.w_zero⟩
          W_dyn := fun i => hωdyn i 0 (by simp)
          B_dyn := fun i =>
            by
            change f (S.ψ 0) (SatRoot.lab _ _ _ (i + t)) = SatRoot.lab _ _ _ (i + 1 + t)
            rw [show i + 1 + t = i + t + 1 by ring];
            exact lab_step hnm (hcycV 0 (by simp)).fix _
          pt_dyn := fun j d => (S.portrait.shift t).dyn j d 0 (by simp)
          land := fun j => (S.portrait.shift t).land j 0 (by simp) }⟩, rfl, z1.trans x1, hn,
      hc, fun hk j => ?_, K, M, t, s, a1, a2, a3, a6, fun i => (x5 i).symm, a5, fun _ =>
      rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have h1 := (h65 K (by rw [a2]; exact hk) M F a₁ le_rfl).2.1 (j + t - s)
  rw [a2] at h1
  exact h1.mono fun u hu => (mem_ball_zero_iff.1 hu).le

end MLC.SatAll
