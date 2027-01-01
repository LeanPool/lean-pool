/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhC
public import LeanPool.MandelbrotLocalConnectivity.ReK
public import LeanPool.MandelbrotLocalConnectivity.ReN

/-! # The end of Part B, XVI: one constant; the outer map; the paths `ν`

* `unif`: a homeomorphism of the plane that is metrically quasiconformal with the constant `H`
  near each point, and preserves the orientation of one circle, is quasiconformal with a constant
  that depends on `H` only;
* `out_map`: the map outside the bush of depth `0`;
* `nu`: the paths `ω`, put together from the pieces. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd MLC.Gehr
open MLC.Btt (Rb)

/-! ## 1. One constant -/

lemma Loc.mqc {Φ : ℂ ≃ₜ ℂ} {K : ℝ} (h : Loc univ Φ K) : MQc univ Φ K :=
  ⟨isOpen_univ, Φ.continuous.continuousOn, Φ.injective.injOn, fun z hz => by
    obtain ⟨V, h1, h2⟩ := h z hz; exact h2.met z h1⟩

theorem unif (H : ℝ) :
    ∃ K : ℝ,
      ∀ h : ℂ ≃ₜ ℂ,
        Loc univ h H →
          (∃ z₀ r₀, 0 < r₀ ∧ PlanarPairs.WindAt h z₀ r₀) →
            NoWanderingDomains.IsQCGeometric h K :=
  by
  have hκ : 1 ≤ max H 1 := le_max_right _ _
  refine
    ⟨(1 + (max H 1 - 1) / (max H 1 + 1)) / (1 - (max H 1 - 1) / (max H 1 + 1)),
      fun h h1 ⟨z₀, r₀, h2, h3⟩ => ?_⟩
  have h4 := h1.mqc
  obtain ⟨K₀, h5⟩ := Pb.geo_of h finite_empty (by rw [compl_empty]; exact h4) h2 h3
  have hk0 : 0 ≤ (max H 1 - 1) / (max H 1 + 1) := div_nonneg (by linarith) (by linarith)
  have hk1 : (max H 1 - 1) / (max H 1 + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨b, b1, b2⟩ :=
    Dh.of_bel (φ := h) h5 hk0 hk1
      (by
        filter_upwards [h4.ae_diff, TnE.ae_det h5] with z g1 ⟨g2, g3⟩
        have g4 := BersR.sq_norm_le_det h4 (mem_univ z) g2
        rw [abs_of_pos g3] at g4
        exact
          Mr.norm_dzbar_le hκ g3
            (g4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) g3.le)))
  exact TnE.geo_le b1 b2 hk1

lemma wind_congr {f g : ℂ → ℂ} {z₀ : ℂ} {r₀ : ℝ} (hr : 0 < r₀)
    (h : PlanarPairs.WindAt f z₀ r₀) (e : EqOn f g (closedBall z₀ r₀)) :
    PlanarPairs.WindAt g z₀ r₀ :=
  by
  obtain ⟨θ, h1, h2, h3⟩ := h
  refine ⟨θ, h1, fun t => ?_, h3⟩
  rw [← h2 t, e (mem_closedBall_self hr.le), e]
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I,
    norm_real, Real.norm_of_nonneg hr.le, mul_one]

variable {c c' : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

/-! ## 2. The outer map -/

theorem out_map (hc : c ∈ M) (hc' : c' ∈ M) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
    (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) (hF : ∃ F, Cm S S' 0 F) :
    ∃ Ψ : ℂ ≃ₜ ℂ, QcH Ψ ∧ (∀ z, ‖S.χ 0 0 z‖ ≤ 1 → Ψ z = (S'.χ 0 0).symm (S.χ 0 0 z)) ∧ (∀ θ u,
        δ₀ ≤ u → Ψ (Rb c θ u) = Rb c' θ u) ∧ ∀ κ ∈ Icc 1 (n (l * 0 + 1)), Lnd (Orb c')ᶜ (Ψ ∘ S.ω 0
        κ) (S'.ω 0 κ) := by
  obtain ⟨F, hF⟩ := hF
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have n1 : n (l * 0) = 1 := by rw [mul_zero, hQ.zero]
  have hi : 0 < n (l * 0) := hQ.pos _
  have md : ∀ κ, κ % n (l * 0) = 0 := fun κ => by rw [n1, Nat.mod_one]
  have km := mk_mem hQ hi
  set κ₀ := mk (n (l * 0)) 0 with hκ₀
  set a := pt c κ₀ with ha
  set a' := pt c' κ₀ with ha'
  have aP : a ∈ Pts c (n (l * 0 + 1)) := ⟨_, km, rfl⟩
  have aP' : a' ∈ Pts c' (n (l * 0 + 1)) := ⟨_, km, rfl⟩
  have Fa : F a = a' := hF.2.2.1 _ km
  have hXO : (Orb c)ᶜ ⊆ {a}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 (pts_sub _ _ aP))
  have hXO' : (Orb c')ᶜ ⊆ {a'}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 (pts_sub _ _ aP'))
  have hXP' : (Pts c' (n (l * 0 + 1)))ᶜ ⊆ {a'}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 aP')
  have hX : IsOpen ({a}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hX' : IsOpen ({a'}ᶜ : Set ℂ) := isOpen_compl_singleton
  have Fm : MapsTo F {a}ᶜ {a'}ᶜ := fun z hz e => hz (F.injective (e.trans Fa.symm))
  obtain ⟨B, p, h, hs⟩ := Rd.exists_cv (finite_singleton a)
  obtain ⟨B', p', h', hs'⟩ := Rd.exists_cv (finite_singleton a')
  have w := fun κ hκ => S.ω_pth 0 κ hκ
  have w' := fun κ hκ => S'.ω_pth 0 κ hκ
  simp only [md] at w w'
  -- the base points
  obtain ⟨x, xB, xp⟩ := hs (S.ω 0 κ₀ 0) (hXO ((w _ km).2.1 i0).2)
  obtain ⟨x', xB', xp'⟩ := hs' (S'.ω 0 κ₀ 0) (hXO' ((w' _ km).2.1 i0).2)
  have Fst : ∀ κ ∈ Icc 1 (n (l * 0 + 1)), F (far c (Q.st 0 κ)) = far c' (Q.st 0 κ) :=
      fun κ hκ => hF.2.1 _ _ (hQ.st 0 κ hκ)
  obtain ⟨T, hT, Tx⟩ := exists_lft h h' hX' F.continuous.continuousOn Fm xB xB' (by rw [xp', xp,
      (w' _ km).2.2.1, (w _ km).2.2.1, Fst _ km])
  obtain ⟨e, he⟩ := En.ex h hX (w _ km).1 (fun t ht => hXO ((w _ km).2.1 ht).2) xB xp
  obtain ⟨e', he'⟩ := En.ex h' hX' (w' _ km).1 (fun t ht => hXO' ((w' _ km).2.1 ht).2) xB' xp'
  have z0 : S.χ 0 0 a = 0 := S.zero 0 0 hi
  have z0' : S'.χ 0 0 a' = 0 := S'.zero 0 0 hi
  have tl := S.tail 0 0 hi
  have tl' := S'.tail 0 0 hi
  have hL : Lnd {a'}ᶜ (F ∘ cat (S.ω 0 κ₀) (PBw.rad (S.χ 0 0))) (cat (S'.ω 0 κ₀) (PBw.rad (S'.χ 0
      0))) :=
    (Lnd.trans (Lnd.map (P' := {a'}ᶜ) tl F.continuous fun z hz e => hz ⟨0, hi, F.injective
        (Fa.trans (Eq.symm e))⟩) (Lnd.mono (hF.2.2.2 0 le_rfl _ km).1 hXP')).trans (Lnd.mono
        (Lnd.symm tl') (compl_subset_compl.2 (singleton_subset_iff.2 ⟨0, hi, rfl⟩)))
  obtain ⟨H, T₁, H1, H2, H3, H4, H5, H6⟩ := outEx2 h h' hT hr (S.qc 0 0 hi) (S'.qc 0 0 hi)
      z0 z0' hF.1 Fa he he' Tx (w _ km).2.2.2 (w' _ km).2.2.2 hL
  have fr : ∀ z, δ₀ ≤ Gr c z → r ≤ ‖S.χ 0 0 z‖ := fun z hz => far_out S hQ hr hΛ hz 0 0 hi
  have fr' : ∀ z, δ₀ ≤ Gr c' z → r ≤ ‖S'.χ 0 0 z‖ := fun z hz => far_out S' hQ hr hΛ hz 0 0 hi
  have gb : ∀ θ u, δ₀ ≤ u → r ≤ ‖S.χ 0 0 (Rb c θ u)‖ ∧ r ≤ ‖S'.χ 0 0 (F (Rb c θ u))‖ :=
      fun θ u hu =>
    ⟨fr _ (by rw [Btt.Rb_gr hc _ (hQ.δ_pos.trans_le hu)]; exact hu),
      by rw [hF.2.1 _ _ hu]; exact fr' _ (by rw [Btt.Rb_gr hc' _ (hQ.δ_pos.trans_le hu)]; exact hu)⟩
  have H7 : ∀ z, ‖S.χ 0 0 z‖ ≤ 1 → H z = (S'.χ 0 0).symm (S.χ 0 0 z) := fun z hz => by rw [← H3 z
      hz, Homeomorph.symm_apply_apply]
  have H8 : ∀ z, 1 ≤ ‖S.χ 0 0 z‖ → 1 ≤ ‖S'.χ 0 0 (H z)‖ := fun z hz => by
    by_contra h1
    have h2 : H ((S.χ 0 0).symm (S'.χ 0 0 (H z))) = H z :=
      by rw [H7 _ (by rw [Homeomorph.apply_symm_apply]; exact
      (not_le.1 h1).le), Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
    rw [← H.injective h2, Homeomorph.apply_symm_apply] at hz
    exact h1 hz
  refine ⟨H, H1, H7, fun θ u hu => by rw [H4 _ (gb θ u hu).1 (gb θ u hu).2, hF.2.1 _ _ hu],
      fun κ hκ => ?_⟩
  have ex : p e = S.ω 0 κ 1 := by rw [he.mem.2.2.2, (w _ km).2.2.2, (w _ hκ).2.2.2]
  have ex' : p' e' = S'.ω 0 κ 1 := by rw [he'.mem.2.2.2, (w' _ km).2.2.2, (w' _ hκ).2.2.2]
  obtain ⟨v, hv⟩ := En.ex' h hX (w _ hκ).1 (fun t ht => hXO ((w _ hκ).2.1 ht).2) he.mem.2.1 ex
  obtain ⟨v', hv'⟩ := En.ex' h' hX' (w' _ hκ).1 (fun t ht => hXO' ((w' _ hκ).2.1 ht).2)
      he'.mem.2.1 ex'
  have l1 := (hv.cat he.rev).lnd h hX (Lnd.mono (S.loop 0 _ hκ _ km (by rw [md, md])) hXO)
  have l2 := (hv'.cat he'.rev).lnd h' hX' (Lnd.mono (S'.loop 0 _ hκ _ km (by rw [md, md])) hXO')
  have e1 : T v = v' := l1.bwd h' hX' hT l2 Tx (Lnd.mono ((hF.2.2.2 0 le_rfl _ hκ).2 _ km (by rw
      [md, md])) hXP')
  have pv : p v = far c (Q.st 0 κ) := by rw [hv.mem.2.2.1, (w _ hκ).2.2.1]
  have e2 : T₁ v = v' := by
    have := gb (Q.st 0 κ).1 (Q.st 0 κ).2 (hQ.st 0 κ hκ)
    rw [H5 v hv.mem.1 (by rw [pv]; exact this.1) (by rw [pv]; exact this.2), e1]
  have l3 := hv.map H2
  rw [e2, H6] at l3
  refine Lnd.mono (push z0' (l3.toLnd h' hv') (fun t ht => H8 _ ((w _ hκ).2.1 ht).1)
      fun t ht => ((w' _ hκ).2.1 ht).1) fun z hz ⟨m, hm, hz'⟩ => ?_
  have h1 := S'.orb 0 m hm
  rw [md, hz'] at h1
  have h2 : 1 ≤ ‖S'.χ 0 0 z‖ := hz
  nlinarith

/-! ## 3. The paths `ν` -/

/-- the path `ω j κ`, made of its parts in the pieces -/
def nu (S : Side c n l Q r Λ R C δ₀) : ℕ → ℕ → ℝ → ℂ
  | 0, κ => S.ω 0 κ
  | j + 1, κ =>
    cat (fun t => far c (Q.g j κ t))
      (cat (nu S j (Q.par j κ)) (cat (rg Λ (S.χ j (κ % n (l * j)))) (S.τ j κ)))

section
variable (hc : c ∈ M) (S : Side c n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)
include hQ hr hΛ

lemma far_zz {z : ℂ} (hz : δ₀ ≤ Gr c z) (j : ℕ) : z ∈ Zz S j := fun i hi => by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have := far_out S hQ hr hΛ hz j i hi
  nlinarith

omit hQ in
lemma ring_zz {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (h1 : 1 ≤ Λ * ‖S.χ j i z‖)
    (h2 : ‖S.χ j i z‖ ≤ 1) : z ∈ Zz S j := fun i' hi' =>
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  by_cases e : i = i'
  · rw [← e]; exact h1
  · have := S.sib j i hi i' hi' e z (h2.trans_lt hr)
    nlinarith

lemma om_zz {j i : ℕ} (hi : i < n (l * j)) {z : ℂ} (hz : z ∈ Om S j i) : z ∈ Zz S (j + 1) :=
  fun i' hi' => by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  by_cases e : i' % n (l * j) = i
  · have h1 := hz.2 i' hi' e
    have h2 : 1 ≤ Λ * (1 / r) := by rw [mul_one_div, le_div_iff₀ r0]; linarith
    nlinarith
  · by_contra h
    have h1 := S.nest j i' hi' z ((lam_le hr hΛ ((not_le.1 h).trans hr)).trans hr)
    have h2 :=
      S.sib j _ (Nat.mod_lt i' (hQ.pos _)) i hi e z
        ((lam_le hr hΛ (h1.trans_lt (ir.trans hr))).trans hr)
    have h3 : Λ * ‖S.χ j i z‖ < r := hz.1
    nlinarith

lemma arm_mid {j κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1))) :
    ContinuousOn (cat (rg Λ (S.χ j (κ % n (l * j)))) (S.τ j κ)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        cat (rg Λ (S.χ j (κ % n (l * j)))) (S.τ j κ) t ∈ Zz S (j + 1) ∩ (Orb c)ᶜ :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  have hi := Nat.mod_lt κ (hQ.pos (l * j))
  obtain ⟨g1, g2, g3, g4⟩ := rg_fac L1 (S.χ j (κ % n (l * j)))
  obtain ⟨t1, t2, t3, t4⟩ := S.τ_pth j κ hκ
  exact
    ⟨catOn g1.continuousOn t1 (by rw [g3, t3]),
      cat_mem
        (fun t ht =>
          ⟨zz_mono S hQ hr hΛ (Nat.le_succ j) (ring_zz S hr hΛ hi (g4 t ht).1 (g4 t ht).2),
            ring_orb S hQ hr hΛ hi (g4 t ht).1 (g4 t ht).2⟩)
        fun t ht => ⟨om_zz S hQ hr hΛ hi (t2 ht), om_orb S hQ hr hΛ hi (t2 ht)⟩⟩

include hc
theorem nu_fac (j : ℕ) :
    ∀ κ ∈ Icc 1 (n (l * j + 1)),
      ContinuousOn (nu S j κ) (Icc 0 1) ∧
        nu S j κ 0 = far c (Q.st j κ) ∧
          nu S j κ 1 = (S.χ j (κ % n (l * j))).symm 1 ∧
            (∀ t ∈ Icc (0 : ℝ) 1, nu S j κ t ∈ Zz S j ∩ (Orb c)ᶜ) ∧
              Lnd (Orb c)ᶜ (S.ω j κ) (nu S j κ) :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  induction j with
  | zero =>
    intro κ hκ
    obtain ⟨w1, w2, w3, w4⟩ := S.ω_pth 0 κ hκ
    have n1 : n (l * 0) = 1 := by rw [mul_zero, hQ.zero]
    refine
      ⟨w1, w3, w4, fun t ht => ⟨fun i hi => ?_, (w2 ht).2⟩,
        lnd_refl w1 fun t ht => (w2 (Ico_subset_Icc_self ht)).2⟩
    have h1 : 1 ≤ ‖S.χ 0 (κ % n (l * 0)) (S.ω 0 κ t)‖ := (w2 ht).1
    have e : κ % n (l * 0) = i := by rw [n1] at hi ⊢; rw [Nat.mod_one]; omega
    rw [e] at h1
    change 1 ≤ Λ * ‖S.χ 0 i (S.ω 0 κ t)‖; nlinarith
  | succ j ih =>
    intro κ hκ
    obtain ⟨p1, p2⟩ := hQ.par j κ hκ
    obtain ⟨v1, v2, v3, v4, v5⟩ := ih _ p1
    obtain ⟨g1, g2, g3, g4⟩ := hQ.g j κ hκ
    obtain ⟨a1, a2⟩ := arm_mid S hQ hr hΛ hκ
    have gc : ContinuousOn (fun t => far c (Q.g j κ t)) (Icc 0 1) :=
      far_cont hc g1 fun t ht => hQ.δ_pos.trans_le (g4 t ht)
    have gg : ∀ t ∈ Icc (0 : ℝ) 1, δ₀ ≤ Gr c (far c (Q.g j κ t)) := fun t ht => by
      rw [far, Btt.Rb_gr hc _ (hQ.δ_pos.trans_le (g4 t ht))]; exact g4 t ht
    have m1 : far c (Q.g j κ 1) = nu S j (Q.par j κ) 0 := by rw [g3, v2]
    have m2 : nu S j (Q.par j κ) 1 = cat (rg Λ (S.χ j (κ % n (l * j)))) (S.τ j κ) 0 := by
      rw [cat0, v3, (rg_fac L1 _).2.1, p2]
    have w := S.ω_pth j _ p1
    have k1 : ∀ t ∈ Icc (0 : ℝ) 1, far c (Q.g j κ t) ∈ Zz S (j + 1) ∩ (Orb c)ᶜ :=
      fun t ht => ⟨far_zz S hQ hr hΛ (gg t ht) _, far_orb S hQ hr hΛ (gg t ht)⟩
    refine
      ⟨catOn gc (catOn v1 a1 m2) (by rw [cat0]; exact m1), by rw [nu, cat0, g2], by
        rw [nu, cat1, cat1, cat1, (S.τ_pth j κ hκ).2.2.2],
        cat_mem k1
          (cat_mem
            (fun t ht => ⟨zz_mono S hQ hr hΛ (Nat.le_succ j) (v4 t ht).1, (v4 t ht).2⟩) a2),
        ?_⟩
    refine
      Lnd.trans (S.step j κ hκ)
        (Lnd.cat (lnd_refl gc fun t ht => (k1 t (Ico_subset_Icc_self ht)).2)
          (Lnd.cat v5 (lnd_refl a1 fun t ht => (a2 t (Ico_subset_Icc_self ht)).2) ?_
            (w.2.1 i1).2)
          ?_ (k1 1 i1).2)
    · rw [cat0, w.2.2.2, (rg_fac L1 _).2.1, p2]
    · rw [cat0, w.2.2.1, g3]

end
end MLC.Re
