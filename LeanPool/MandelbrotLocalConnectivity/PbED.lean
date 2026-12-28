/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbCD
public import LeanPool.MandelbrotLocalConnectivity.PbEB

/-! # Tools for the pull-back argument (`Tun.PullBack`), XXI: the map on the whole closed sector

Proof: `notes-review/PullBack-proof.md`, section 5, (c). The map `F` on `SBar₁ ∖ K₁` is extended
to `K₁` by the hybrid conjugacy `φ = Ψ₂⁻¹ Ψ₁`, `Ψ_j = ψ_j ∘ f_j^{n-1}`.
* `Act.psi`, `Act.exists_g`: `Ψ` and its inverse are metrically quasiconformal; `Act.psi_c`: `Ψ(c)
  = y₀`;
* `exists_hat`: **the extended map is continuous, satisfies `SQ` at the points of `K₁`, and is a
  conjugacy**. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-- composition of one-sided conditions -/
lemma SQ.comp {β γ : ℂ → ℂ} {S S' : Set ℂ} {z : ℂ} {l H H' : ℝ} (h : SQ β S z l H)
    (h' : SQ γ S' (β z) H H') (hc : ContinuousWithinAt β S z)
    (hS : ∀ᶠ a in 𝓝 z, a ∈ S → β a ∈ S') (hl : 0 < l) : SQ (fun a => γ (β a)) S z l H' :=
  by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨η, hη, h'⟩ := h'
  have h1 : ∀ᶠ a in 𝓝 z, a ∈ S → β a ∈ ball (β z) η :=
    eventually_nhdsWithin_iff.1 (hc.tendsto.eventually (ball_mem_nhds _ hη))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and hS)
  refine ⟨min ε (min δ (δ / l)), by positivity, fun a ha b hb hb1 hab => ?_⟩
  have b1 := hb1.trans_le (min_le_left _ _)
  have b2 := hb1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b3 := hb1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have a1 : dist a z < δ := hab.trans_lt (by rw [lt_div_iff₀ hl] at b3; linarith)
  exact h' _ ((h2 a1).2 ha) _ ((h2 b2).2 hb) ((h2 b2).1 hb) (h a ha b hb b1 hab)

namespace Act
variable {n : ℕ} {t t' : ℝ} {c y₀ y y' : ℂ} {K : Set ℂ} {Φ b : ℂ → ℂ} {ε : ℝ} {N : Set ℂ}
  {α : ℂ} {U' U : Set ℂ} {e : ℂ} {ψ₀ : ℂ → ℂ} {N₀ : Set ℂ} {H : ℝ}
  (A : Act n t t' c y₀ y y' K Φ b ε N α U' U e ψ₀ N₀ H)
include A

lemma psi : ∃ L, Gehr.MQc N (fun z => ψ₀ ((f c)^[n - 1] z)) L :=
  Str.comp A.qc
    (Str.of_hol A.X.Z.opn (Pseudo.f_iter_diff c (n - 1)).differentiableOn
      (A.inj.mono A.subU))
    A.subN

lemma psi_inj : InjOn (fun z => ψ₀ ((f c)^[n - 1] z)) N := A.psi.choose_spec.inj

lemma exists_g :
    ∃ (γ : ℂ → ℂ) (L : ℝ),
      Gehr.MQc ((fun z => ψ₀ ((f c)^[n - 1] z)) '' N) γ L ∧
        ∀ z ∈ N, γ (ψ₀ ((f c)^[n - 1] z)) = z :=
  by
  obtain ⟨g, L, h1, h2⟩ :=
    Str.exists_inv A.qc ((ae_restrict_iff' A.qc.isOpen.measurableSet).1 A.det)
  have hq : InjOn (f c)^[n - 1] N := A.inj.mono A.subU
  have hVo : IsOpen ((f c)^[n - 1] '' N) := Pseudo.isOpenMap_iter c (n - 1) N A.X.Z.opn
  obtain ⟨g1, g2⟩ :=
    Two.inv_holo A.X.Z.opn (Pseudo.f_iter_diff c (n - 1)).differentiableOn hq
  have hi : InjOn (Function.invFunOn (f c)^[n - 1] N) ((f c)^[n - 1] '' N) :=
    fun a ha b hb e => by rw [← (g1 a ha).2, ← (g1 b hb).2, e]
  have h3 : (fun z => ψ₀ ((f c)^[n - 1] z)) '' N = ψ₀ '' ((f c)^[n - 1] '' N) := by
    rw [image_image]
  have hs : (f c)^[n - 1] '' N ⊆ N₀ := by rintro _ ⟨z, hz, rfl⟩; exact A.subN hz
  have h4 := Str.mono h1 (Str.image_open A.qc hVo hs) (image_mono hs)
  rw [← h3] at h4
  obtain ⟨L', hL'⟩ :=
    Str.comp (Str.of_hol hVo g2 hi) h4
      (by rintro _ ⟨z, hz, rfl⟩; simp only; rw [h2 _ (A.subN hz)]; exact mem_image_of_mem _ hz)
  refine ⟨_, L', hL', fun z hz => ?_⟩
  rw [h2 _ (A.subN hz)]
  exact hq (g1 _ (mem_image_of_mem _ hz)).1 hz (g1 _ (mem_image_of_mem _ hz)).2

lemma psi_img : (fun z => ψ₀ ((f c)^[n - 1] z)) '' K = FJ y₀ := by rw [← A.img₀, A.kn, image_image]

/-- `Ψ` is a conjugacy on `K` -/
lemma psi_conj {z : ℂ} (hz : z ∈ K) :
    ψ₀ ((f c)^[n - 1] ((f c)^[n] z)) = f y₀ (ψ₀ ((f c)^[n - 1] z)) :=
  by
  have hcomm : (f c)^[n - 1] ((f c)^[n] z) = (f c)^[n] ((f c)^[n - 1] z) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  have h1 := (A.K_step (A.X.cl hz)).2 hz
  have h2 := A.subN (A.X.Z.sub h1)
  rw [hcomm] at h2 ⊢
  exact A.conj₀ _ (A.subN (A.X.Z.sub hz)) h2

/-- `Ψ(c) = y₀` -/
lemma psi_c : ψ₀ ((f c)^[n - 1] c) = y₀ :=
  by
  have hn := A.X.A.C.hn
  have h0 : (0 : ℂ) ∈ N₀ :=
    by
    have h1 : e ∈ K := by
      rw [A.K_eq]; intro k
      rcases k with _ | k
      · exact McL.QE.memU A.D.ql
      · rw [Function.iterate_succ_apply, A.D.val]; have h2 := A.val; rw [A.K_eq] at h2;
        exact h2 k
    have h2 : (f c)^[n - 1] e = 0 := by
      have h3 := A.D.val
      rw [← Ctx.f_pred hn, f] at h3
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h3)
    rw [← h2]; exact A.subN (A.X.Z.sub h1)
  have hcn : (f c)^[n - 1] c = (f c)^[n] 0 :=
    by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply]
    congr 1; simp [f]
  have h1 : (f c)^[n] 0 ∈ N₀ := by rw [← hcn]; exact A.subN (A.X.Z.sub A.val)
  have hev : ∀ w, (f c)^[n] (-w) = (f c)^[n] w := fun w => by
    rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply,
      Function.iterate_succ_apply];
    congr 1;
    simp [f]
      -- the conjugacy is odd at the critical point
  have h2 : ψ₀ 0 = 0 :=
    by
    have hc0 : ContinuousAt ψ₀ 0 := A.qc.cont.continuousAt (A.qc.isOpen.mem_nhds h0)
    have hneg : Tendsto (fun w : ℂ => -w) (𝓝[≠] 0) (𝓝 0) :=
      by
      have : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
      rw [neg_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ψ₀ w = -ψ₀ (-w) :=
      by
      have e1 := A.qc.isOpen.mem_nhds h0
      have e2 : ∀ᶠ w in 𝓝 (0 : ℂ), (f c)^[n] w ∈ N₀ :=
        (f_cont c n).continuousAt.eventually (A.qc.isOpen.mem_nhds h1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds e1, hneg.eventually e1,
        mem_nhdsWithin_of_mem_nhds e2, self_mem_nhdsWithin] with w a1 a2 a3 a4
      have b1 := A.conj₀ w a1 a3
      have b2 := A.conj₀ (-w) a2 (by rw [hev]; exact a3)
      rw [hev, b1, f, f] at b2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel b2) with e | e
      · have := A.qc.inj a1 a2 e
        exact absurd (show w = 0 by linear_combination this / 2) a4
      · exact e
    have h4 :=
      tendsto_nhds_unique ((hc0.tendsto.mono_left nhdsWithin_le_nhds).congr' h3)
        ((hc0.tendsto.comp hneg).neg)
    linear_combination h4 / 2
  rw [hcn, A.conj₀ 0 h0 h1, h2, f]; ring

end Act

section
variable {n : ℕ} {t t' : ℝ} {y₀ : ℂ} {c₁ y₁ y₁' : ℂ} {K₁ : Set ℂ} {Φ₁ b₁ : ℂ → ℂ} {ε₁ : ℝ}
  {N₁ : Set ℂ} {α₁ : ℂ} {U₁' U₁ : Set ℂ} {e₁ : ℂ} {ψ₁ : ℂ → ℂ} {N₁₀ : Set ℂ} {H₁ : ℝ}
  {c₂ y₂ y₂' : ℂ} {K₂ : Set ℂ} {Φ₂ b₂ : ℂ → ℂ} {ε₂ : ℝ} {N₂ : Set ℂ} {α₂ : ℂ}
  {U₂' U₂ : Set ℂ} {e₂ : ℂ} {ψ₂ : ℂ → ℂ} {N₂₀ : Set ℂ} {H₂ : ℝ}
  (A₁ : Act n t t' c₁ y₀ y₁ y₁' K₁ Φ₁ b₁ ε₁ N₁ α₁ U₁' U₁ e₁ ψ₁ N₁₀ H₁)
  (A₂ : Act n t t' c₂ y₀ y₂ y₂' K₂ Φ₂ b₂ ε₂ N₂ α₂ U₂' U₂ e₂ ψ₂ N₂₀ H₂)
include A₁ A₂

/-- **The map on the closed sector.** -/
theorem exists_hat {F : ℂ → ℂ} (T : Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F) {C : ℝ}
    (hC : 0 < C) {O : Set ℂ} (hO : IsOpen O) (hKO : K₁ ⊆ O)
    (hw :
      ∀ z ∈ O,
        z ∈ closure (Sec (Rb c₁) y₁ t t') →
          z ∉ K₁ →
            z ∈ N₁ ∧
              F z ∈ N₂ ∧
                ∀ q,
                  Gr y₀ q = 0 →
                    ‖ψ₂ ((f c₂)^[n - 1] (F z)) - ψ₁ ((f c₁)^[n - 1] z)‖ ≤
                        C * ‖ψ₁ ((f c₁)^[n - 1] z) - q‖ ∧
                      ‖ψ₂ ((f c₂)^[n - 1] (F z)) - ψ₁ ((f c₁)^[n - 1] z)‖ ≤
                        C * ‖ψ₂ ((f c₂)^[n - 1] (F z)) - q‖)
    {l : ℝ} (hl : 0 < l) :
    ∃ Fh : ℂ → ℂ,
      (∀ z ∉ K₁, Fh z = F z) ∧
        MapsTo Fh K₁ K₂ ∧
          (∀ z ∈ K₁, ψ₂ ((f c₂)^[n - 1] (Fh z)) = ψ₁ ((f c₁)^[n - 1] z)) ∧
            ContinuousOn Fh (closure (Sec (Rb c₁) y₁ t t')) ∧
              ∃ H, 0 ≤ H ∧ ∀ z ∈ K₁, SQ Fh (closure (Sec (Rb c₁) y₁ t t')) z l H :=
  by
  classical
  have h0 : ∀ z, ∃ w, z ∈ K₁ → w ∈ K₂ ∧ ψ₂ ((f c₂)^[n - 1] w) = ψ₁ ((f c₁)^[n - 1] z) :=
    fun z => by
    by_cases hz : z ∈ K₁
    · have h1 : ψ₁ ((f c₁)^[n - 1] z) ∈ (fun z => ψ₂ ((f c₂)^[n - 1] z)) '' K₂ := by
        rw [A₂.psi_img, ← A₁.psi_img]; exact ⟨z, hz, rfl⟩
      obtain ⟨w, hw, e⟩ := h1; exact ⟨w, fun _ => ⟨hw, e⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose φ hφ using h0
  set Fh : ℂ → ℂ := fun z => if z ∈ K₁ then φ z else F z with hFh
  have e1 : ∀ z ∈ K₁, Fh z = φ z := fun z hz => ite_eq_left hz
  have e2 : ∀ z ∉ K₁, Fh z = F z := fun z hz => ite_eq_right hz
  obtain ⟨L₁, hL₁⟩ := A₁.psi
  obtain ⟨γ, L₂, hγ, hγ'⟩ := A₂.exists_g
  set S := closure (Sec (Rb c₁) y₁ t t') with hS
  set α : ℂ → ℂ := fun z => ψ₁ ((f c₁)^[n - 1] z) with hα
  set β : ℂ → ℂ := fun z => ψ₂ ((f c₂)^[n - 1] (Fh z)) with hβ
  have b1 : ∀ z ∈ K₁, β z = α z := fun z hz => by
    simp only [hβ, hα]; rw [e1 z hz]
    exact (hφ z hz).2
  have hN : ∀ a ∈ O, a ∈ S → a ∈ N₁ ∧ Fh a ∈ N₂ := fun a h1 h2 =>
    by
    by_cases ha : a ∈ K₁
    · rw [e1 a ha]; exact ⟨A₁.X.Z.sub ha, A₂.X.Z.sub (hφ a ha).1⟩
    · rw [e2 a ha]; exact ⟨(hw a h1 h2 ha).1, (hw a h1 h2 ha).2.1⟩
  have hcmp :
    ∀ z ∈ K₁,
      ∀ a ∈ O,
        a ∈ S →
          dist (β a) (β z) ≤ (1 + C) * dist (α a) (α z) ∧
            dist (α a) (α z) ≤ (1 + C) * dist (β a) (β z) :=
    fun z hz a h1 h2 => by
    rw [b1 z hz]
    by_cases ha : a ∈ K₁
    · rw [b1 a ha]; have := dist_nonneg (x := α a) (y := α z); constructor <;> nlinarith
    · have hq : Gr y₀ (α z) = 0 :=
        by
        have : α z ∈ FJ y₀ := by rw [← A₁.psi_img]; exact ⟨z, hz, rfl⟩
        rw [Str.FJ_eq] at this; exact this
      obtain ⟨h3, h4⟩ := (hw a h1 h2 ha).2.2 _ hq
      rw [← e2 a ha] at h3 h4
      simp only [dist_eq_norm]
      have t1 := norm_sub_le_norm_sub_add_norm_sub (β a) (α a) (α z)
      have t2 := norm_sub_le_norm_sub_add_norm_sub (α a) (β a) (α z)
      rw [norm_sub_rev (α a) (β a)] at t2
      constructor
      · linarith [h3, t1]
      · linarith [h4, t2]
  have hγβ : ∀ a ∈ O, a ∈ S → γ (β a) = Fh a := fun a h1 h2 => hγ' _ (hN a h1 h2).2
  have hβm : ∀ a ∈ O, a ∈ S → β a ∈ (fun z => ψ₂ ((f c₂)^[n - 1] z)) '' N₂ := fun a h1 h2 =>
    ⟨_, (hN a h1 h2).2, rfl⟩
  have hKS : K₁ ⊆ S := A₁.X.cl.trans (closure_mono A₁.X.A.sec'_sub)
  have hβc : ∀ z ∈ K₁, ContinuousWithinAt β S z := fun z hz =>
    by
    have h1 : ContinuousAt α z :=
      hL₁.cont.continuousAt (hL₁.isOpen.mem_nhds (A₁.X.Z.sub hz))
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero] at h1
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    refine
      squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
        ((by simpa using h1.const_mul (1 + C) :
              Tendsto (fun a => (1 + C) * dist (α a) (α z)) (𝓝 z) (𝓝 0)).mono_left
          nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hKO hz))] with a h2 h3 using
      (hcmp z hz a h3 h2).1
  have ev : ∀ z ∈ K₁, ∀ᶠ a in 𝓝 z, a ∈ S → Fh a = γ (β a) := fun z hz => by
    filter_upwards [hO.mem_nhds (hKO hz)] with a h1 h2 using (hγβ a h1 h2).symm
  obtain ⟨Q₁, hQ₁, s1⟩ := sq_of_mqc L₁ l
  obtain ⟨Q₂, hQ₂, s2⟩ := sq_of_mqc L₂ ((1 + C) * (Q₁ * (1 + C)))
  refine
    ⟨Fh, e2, fun z hz => by rw [e1 z hz]; exact (hφ z hz).1, fun z hz => b1 z hz,
      fun z hz => ?_, Q₂, hQ₂, fun z hz => ?_⟩
  · by_cases hzK : z ∈ K₁
    · have h1 : ContinuousAt γ (β z) :=
        hγ.cont.continuousAt (hγ.isOpen.mem_nhds (hβm z (hKO hzK) hz))
      refine
        (h1.comp_continuousWithinAt (hβc z hzK)).congr_of_eventuallyEq ?_
          (hγβ z (hKO hzK) hz).symm
      exact eventually_nhdsWithin_iff.2 (ev z hzK)
    · have h1 : ContinuousWithinAt F S z :=
        by
        refine (T.cont z ⟨hz, hzK⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (A₁.cpt.isClosed.isOpen_compl.mem_nhds hzK)] with a h2
          h3 using ⟨h2, h3⟩
      refine h1.congr_of_eventuallyEq ?_ (e2 z hzK)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
          (A₁.cpt.isClosed.isOpen_compl.mem_nhds hzK)] with
        a h3 using e2 a h3
  · have hz' := hKS hz
    have h1 : SQ β S z l ((1 + C) * (Q₁ * (1 + C))) :=
      by
      obtain ⟨ε, hε, h2⟩ := s1 _ _ hL₁ z (A₁.X.Z.sub hz) S
      obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 hO z (hKO hz)
      refine ⟨min ε (min δ (δ / l)), by positivity, fun a ha b hb hb1 hab => ?_⟩
      have b1 := hb1.trans_le (min_le_left _ _)
      have b2 := hb1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have b3 := hb1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have a1 : dist a z < δ := hab.trans_lt (by rw [lt_div_iff₀ hl] at b3; linarith)
      calc
        _ ≤ (1 + C) * dist (α a) (α z) := (hcmp z hz a (h3 a1) ha).1
        _ ≤ (1 + C) * (Q₁ * dist (α b) (α z)) := by gcongr; exact h2 a ha b hb b1 hab
        _ ≤ (1 + C) * (Q₁ * ((1 + C) * dist (β b) (β z))) := by gcongr; exact (hcmp z hz b (h3 b2)
            hb).2
        _ = _ := by ring
    refine
      (h1.comp (s2 _ _ hγ (β z) (hβm z (hKO hz) hz') univ) (hβc z hz)
            (.of_forall fun _ _ => mem_univ _) hl).congr
        hl (ev z hz) (hγβ z (hKO hz) hz').symm

end
end MLC.Pb
