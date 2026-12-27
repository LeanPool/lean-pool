/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridCharts
public import LeanPool.MandelbrotLocalConnectivity.Inputs

/-! # [Jas26a, Section 8] at one hybrid class

`charts` builds the charts at a point `y ∈ M` from an equation of the hybrid class and its
transversality, used at this one `y` only: `Lit8At T y` is `HC.Lit8'` with the fields `lyu417`,
`trans` at `y`.
`HC.chartsAt'` is the special case in which they are given at every `y`. -/

@[expose] public section

open Set Filter Topology Metric Asymptotics Polynomial
open scoped Pointwise

noncomputable section
namespace MLC.HC.One

/-- `HC.Lyu417` at one class -/
def Lyu417At (y : M) : Prop :=
  ∀ (g : ℂ → ℂ) (V' V : Set ℂ),
    QL g V' V →
      Nrm g →
        Cls y g V' →
          ∀ N : Set ℂ,
            IsOpen N →
              Kf g V' ⊆ N →
                ∃ (U Q T : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ) (h₀ : Tan U),
                  Eqn y U Q T W Ψ ∧
                    h₀ ∈ W ∧
                      closure U ⊆ N ∩ V' ∧ Kf g V' ⊆ Q ∧ ∀ z ∈ closure U, fn h₀ z = g z

/-- `HC.Transverse` at one class -/
def TransAt (T : TuningData) (y : M) : Prop :=
  ∀ w i,
    ¬T.satellite i →
      ∀ (E V : Set ℂ),
        Adm (per T w i) (pt T w i y) E V →
          Cls y ((f (pt T w i y))^[per T w i]) E →
            A (per T w i) (pt T w i y) ≠ 0 →
              ∃ N₀ : Set ℂ,
                IsOpen N₀ ∧
                  Kf (Ret (per T w i) (pt T w i y)) (pre (A (per T w i) (pt T w i y))⁻¹ E) ⊆
                      N₀ ∧
                    ∀ (U Q Tc : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ),
                      Eqn y U Q Tc W Ψ →
                        hR (per T w i) U (pt T w i y) ∈ W →
                          closure U ⊆ N₀ ∩ pre (A (per T w i) (pt T w i y))⁻¹ E →
                            deriv (fun c => Ψ (hR (per T w i) U c)) (pt T w i y) ≠ 0

/-- `HC.Lit8'` at one class -/
structure Lit8At (T : TuningData) (y : M) : Prop where
  lyu417 : Lyu417At y
  lyu413 : Lyu413
  mcm511 : McM511
  renorm : RenormCopy T
  trans : TransAt T y
  period : ∀ i, ¬ T.satellite i → 3 ≤ T.period i

lemma three_le {T : TuningData} (hper : ∀ i, ¬T.satellite i → 3 ≤ T.period i) {w : List T.P}
    {i : T.P} (hi : ¬T.satellite i) : 3 ≤ per T w i :=
  by
  have h1 := hper i hi
  have h2 := T.one_le_wordPeriod w
  have h3 : per T w i = T.wordPeriod w * T.period i := by simp [per, TuningData.wordPeriod]
  rw [h3]; nlinarith

lemma Lit8At.three_le {T : TuningData} {y : M} (A8 : Lit8At T y) {w : List T.P} {i : T.P}
    (hi : ¬T.satellite i) : 3 ≤ per T w i :=
  One.three_le A8.period hi

section
variable {y : M} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

/--
**[Jas26a, Lemma 8.2]**, in the form needed for `Charts.transfer`: two equations of one class,
near two maps `g₁`,
`g₂` with the same filled Julia set, bound each other, uniformly for all maps `f` near both.
-/
lemma compare (L4 : Lyu417At y) (M5 : McM511) {U₁ Q₁ T₁ U₂ Q₂ T₂ : Set ℂ}
    {W₁ : Set (Tan U₁)} {W₂ : Set (Tan U₂)} {Ψ₁ : Tan U₁ → ℂ} {Ψ₂ : Tan U₂ → ℂ}
    (E₁ : Eqn y U₁ Q₁ T₁ W₁ Ψ₁) (E₂ : Eqn y U₂ Q₂ T₂ W₂ Ψ₂) {g₁ : Tan U₁} (hg₁ : g₁ ∈ W₁)
    (h0 : Ψ₁ g₁ = 0) {g₂ : Tan U₂} (hg₂ : g₂ ∈ W₂) {N : Set ℂ} (hN : IsOpen N)
    (hKN : Kf (fn g₁) (cs (fn g₁) U₁ Q₁) ⊆ N)
    (hK : Kf (fn g₂) (cs (fn g₂) U₂ Q₂) = Kf (fn g₁) (cs (fn g₁) U₁ Q₁)) :
    ∃ K : ℝ,
      0 ≤ K ∧
        ∀ᶠ q : Tan U₁ × Tan U₂ in 𝓝 (g₁, g₂),
          ∀ g : ℂ → ℂ,
            (∀ z ∈ closure U₁, fn q.1 z = g z) →
              (∀ z ∈ closure U₂, fn q.2 z = g z) → ‖Ψ₂ q.2‖ ≤ K * ‖Ψ₁ q.1‖ :=
  by
  obtain ⟨P, v₁, hPO, hv₁, hDv⟩ := E₁.exists_poly hg₁
  obtain ⟨v₂, hv₂⟩ := exists_tan E₂.bdd P.differentiable.diffContOnCl hPO
  have hst₁ := (E₁.an g₁ hg₁).hasStrictFDerivAt
  obtain ⟨K₁, hK₁, hmove⟩ := move hst₁ h0 hDv
  have hcls := (E₁.zero g₁ hg₁).1 h0
  have h0U₁ := E₁.QU (E₁.zero_Q hg₁)
  set S₁ := cs (fn g₁) U₁ Q₁ with hS₁
  set S₂ := cs (fn g₂) U₂ Q₂ with hS₂
  obtain ⟨U, Q, T, W, Ψ, h₀, E, hh₀, hUN, hKQ, hUeq⟩ :=
    L4 (fn g₁) S₁ Q₁ (E₁.ql g₁ hg₁) (fn_nrm E₁.openU h0U₁ g₁) hcls (N ∩ S₂)
      (hN.inter (E₂.isOpen_cs hg₂)) (subset_inter hKN (hK ▸ Kf_subset))
  have hUS₁ : closure U ⊆ S₁ := fun z hz => (hUN hz).2
  have hUS₂ : closure U ⊆ S₂ := fun z hz => (hUN hz).1.2
  have hUU₁ : U ⊆ U₁ := fun z hz => (cs_subset _ _ _ (hUS₁ (subset_closure hz))).1
  have hUU₂ : U ⊆ U₂ := fun z hz => (cs_subset _ _ _ (hUS₂ (subset_closure hz))).1
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 E.openW h₀ hh₀
  obtain ⟨r₁, hr₁, hrW₁⟩ := Metric.isOpen_iff.1 E₁.openW g₁ hg₁
  obtain ⟨L, s, hs, hL⟩ := (E₂.an g₂ hg₂).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r₂, hr₂, hrW₂⟩ := Metric.mem_nhds_iff.1 (inter_mem hs (E₂.openW.mem_nhds hg₂))
  set η := min r (min r₁ r₂) with hη
  have hη0 : 0 < η := lt_min hr (lt_min hr₁ hr₂)
  have hsmall : ∀ᶠ h in 𝓝 g₁, K₁ * ‖Ψ₁ h‖ * (‖v₁‖ + ‖v₂‖) < η / 2 :=
    by
    have h1 :
      Tendsto (fun h => K₁ * ‖Ψ₁ h‖ * (‖v₁‖ + ‖v₂‖)) (𝓝 g₁)
        (𝓝 (K₁ * ‖Ψ₁ g₁‖ * (‖v₁‖ + ‖v₂‖))) :=
      (hst₁.continuousAt.norm.const_mul K₁).mul_const _
    rw [h0, norm_zero, mul_zero, zero_mul] at h1
    exact h1.eventually_lt_const (half_pos hη0)
  refine ⟨L * (K₁ * ‖v₂‖), by positivity, ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually hmove, tendsto_fst.eventually hsmall,
    tendsto_fst.eventually (ball_mem_nhds g₁ (half_pos hη0)),
    tendsto_snd.eventually (ball_mem_nhds g₂ (half_pos hη0))] with q hq1 hq2 hq3 hq4 g hg1
    hg2
  obtain ⟨t, ht, hz⟩ := hq1
  rw [dist_eq_norm] at hq3 hq4
  have hb₁ : ‖t‖ * ‖v₁‖ < η / 2 :=
    by
    refine lt_of_le_of_lt ?_ hq2
    exact mul_le_mul ht (by linarith [norm_nonneg v₂]) (norm_nonneg _) (by positivity)
  have hb₂ : ‖t‖ * ‖v₂‖ < η / 2 :=
    by
    refine lt_of_le_of_lt ?_ hq2
    exact mul_le_mul ht (by linarith [norm_nonneg v₁]) (norm_nonneg _) (by positivity)
  set h₁ := q.1 + t • v₁ with hh₁
  set h₂ := q.2 + t • v₂ with hh₂
  have hd₁ : ‖h₁ - g₁‖ < η := by
    rw [hh₁, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]; linarith
  have hd₂ : ‖h₂ - g₂‖ < η := by
    rw [hh₂, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]; linarith
  have hW₁ : h₁ ∈ W₁ :=
    hrW₁ (mem_ball_iff_norm.2 (hd₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hW₂ : h₂ ∈ s ∩ W₂ :=
    hrW₂ (mem_ball_iff_norm.2 (hd₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hq2s : q.2 ∈ s :=
    (hrW₂
        (mem_ball_iff_norm.2
          ((hq4.trans (half_lt_self hη0)).trans_le
            ((min_le_right _ _).trans (min_le_right _ _))))).1
  have hf₁ : ∀ z ∈ closure U₁, fn h₁ z = g z + t * P.eval z := fun z hz =>
    by
    rw [← hg1 z hz, fn_of h₁ hz, fn_of q.1 hz, ← hv₁ ⟨z, hz⟩]
    change q.1.1 ⟨z, hz⟩ + t * v₁.1 ⟨z, hz⟩ + z ^ 2 = _
    ring
  have hf₂ : ∀ z ∈ closure U₂, fn h₂ z = g z + t * P.eval z := fun z hz =>
    by
    rw [← hg2 z hz, fn_of h₂ hz, fn_of q.2 hz, ← hv₂ ⟨z, hz⟩]
    change q.2.1 ⟨z, hz⟩ + t * v₂.1 ⟨z, hz⟩ + z ^ 2 = _
    ring
      -- the restriction to the small disk
  obtain ⟨k, hk⟩ := tan_res E.bdd hUU₁ h₁
  have hkW : k ∈ W :=
    by
    refine
      hrW
        (mem_ball_iff_norm.2
          (lt_of_le_of_lt (tan_dist_le (norm_nonneg (h₁ - g₁)) fun z hz => ?_)
            (hd₁.trans_le (min_le_left _ _))))
    rw [hk z hz, hUeq z hz]
    exact fn_sub_le _ _ (closure_mono hUU₁ hz)
  have hk₂ : ∀ z ∈ closure U, fn k z = fn h₂ z := fun z hz => by
    rw [hk z hz, hf₁ z (closure_mono hUU₁ hz), hf₂ z (closure_mono hUU₂ hz)]
  have hql := E.ql k hkW
  set S := cs (fn k) U Q with hS
  have hSU : S ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hQU : Q ⊆ closure U := E.QU.trans subset_closure
  have hS1 : S ⊆ cs (fn h₁) U₁ Q₁ :=
    by
    refine
      hql.isPreconnected.subset_connectedComponentIn hql.zero_mem fun z hz =>
        ⟨hUU₁ (hSU hz), ?_⟩
    rw [← hk z (subset_closure (hSU hz))]
    exact (E₁.ql g₁ hg₁).subset (hUS₁ (hQU (hql.mapsTo hz)))
  have hS2 : S ⊆ cs (fn h₂) U₂ Q₂ :=
    by
    refine
      hql.isPreconnected.subset_connectedComponentIn hql.zero_mem fun z hz =>
        ⟨hUU₂ (hSU hz), ?_⟩
    rw [← hk₂ z (subset_closure (hSU hz))]
    exact (E₂.ql g₂ hg₂).subset (hUS₂ (hQU (hql.mapsTo hz)))
  have e1 : EqOn (fn k) (fn h₁) S := fun z hz => hk z (subset_closure (hSU hz))
  have e2 : EqOn (fn k) (fn h₂) S := fun z hz => hk₂ z (subset_closure (hSU hz))
  have k1 := M5 _ _ _ _ _ (E₁.ql h₁ hW₁) (hql.congr e1) hS1
  have k2 := M5 _ _ _ _ _ (E₂.ql h₂ hW₂.2) (hql.congr e2) hS2
  rw [← Kf_congr e1] at k1
  rw [← Kf_congr e2] at k2
  have hz₂ : Ψ₂ h₂ = 0 :=
    by
    refine
      (E₂.zero h₂ hW₂.2).2
        (((E₁.zero h₁ hW₁).1 hz).transfer (k2.symm.trans k1) E.openU ?_ fun z hz => ?_)
    · rw [← k1]; exact Kf_subset.trans hSU
    · rw [← hk z (subset_closure hz), hk₂ z (subset_closure hz)]
  have h5 := hL.dist_le_mul _ hq2s _ hW₂.1
  rw [hz₂, dist_zero_right, dist_eq_norm, hh₂, sub_add_cancel_left, norm_neg,
    norm_smul] at h5
  calc
    ‖Ψ₂ q.2‖ ≤ L * (‖t‖ * ‖v₂‖) := h5
    _ ≤ L * (K₁ * ‖Ψ₁ q.1‖ * ‖v₂‖) := by gcongr
    _ = _ := by ring

end

/-- Charts exist at every pair of class `y ≠ 0`. -/
lemma exists_chart {y : M} (L4 : Lyu417At y) (hy : (y : ℂ) ≠ 0) {b M' δ θ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (hθ : θ < 1) {s : Co} (hs : s ∈ Box M' δ θ) (hc : Cls y (G s) (src s)) :
    ∃ X : Chart y b M' δ θ, X.s₀ = s :=
  by
  have hq := ql_G hθ hs
  set K := Kf (G s) (src s) with hK
  have hKc : IsCompact K := hq.isCompact_Kf
  have hG0 := hc.ne_zero hq hy
  have hdiam := diam_pos_of hq hc.1 hG0
  obtain ⟨Up, h1, h2, h3, h4⟩ :=
    exists_open_between_and_isCompact_closure hKc
      ((isOpen_thickening (δ := b / 2 * diam K) (E := K)).inter hq.isOpen)
      (subset_inter (self_subset_thickening (by positivity) K) Kf_subset)
  obtain ⟨U, Q, T, W, Ψ, h₀, E, hh₀, h5, h6, h7⟩ :=
    L4 (G s) (src s) (tgt s) hq (nrm_G hδ hs) hc Up h1 h2
  have h8 : ∀ᶠ h in 𝓝 h₀, h ∈ W ∧ fn h 0 ≠ 0 ∧ fn h 0 ∈ cs (fn h) U Q :=
    by
    have h0U : (0 : ℂ) ∈ closure U := subset_closure (E.QU (E.zero_Q hh₀))
    have hcont : Tendsto (fun h : Tan U => fn h 0) (𝓝 h₀) (𝓝 (fn h₀ 0)) :=
      by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun h => fn_sub_le h h₀ h0U) ?_
      exact tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    have hne : fn h₀ 0 ≠ 0 := by rw [h7 0 h0U]; exact hG0
    have hcq := E.ql h₀ hh₀
    have hcls : Cls y (fn h₀) (cs (fn h₀) U Q) :=
      by
      refine
        hc.transfer (N := Q) ?_ E.openQ h6 fun z hz =>
          (h7 z (subset_closure (E.QU hz))).symm
      have hsub : cs (fn h₀) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
      have e : EqOn (fn h₀) (G s) (cs (fn h₀) U Q) := fun z hz =>
        h7 z
          (subset_closure (hsub hz))
            -- The smaller source contains the connected invariant set `K` with `0` in it.
      refine Subset.antisymm (fun z hz n => ?_) (fun z hz => ?_)
      · have h9 := hz n
        rw [← Kf_iterate_congr e hz n] at h9
        exact (h5 (subset_closure (hsub h9))).2
      · have hKcs : K ⊆ cs (fn h₀) U Q :=
          by
          refine
            hc.2.1.isPreconnected.subset_connectedComponentIn hc.1 fun w hw =>
              ⟨E.QU (h6 hw), ?_⟩
          rw [h7 w (subset_closure (E.QU (h6 hw)))]; exact h6 (Kf_maps hw)
        rw [Kf_congr e]
        exact fun n =>
          hKcs
            (by
              have : ∀ m, (G s)^[m] z ∈ K := fun m => by
                induction m with
                | zero => exact hz
                | succ m ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
              exact this n)
    obtain ⟨⟨ψ, φ, hψ, -, -⟩, -⟩ := id hcq
    obtain ⟨O, C, o1, o2, o3, -, o5, o6, o7, o8⟩ :=
      exists_exhaust hψ (K := {fn h₀ 0}) isCompact_singleton
        (singleton_subset_iff.2 (Kf_subset (Kf_maps hcls.1)))
    filter_upwards [E.openW.mem_nhds hh₀, hcont.eventually_ne hne,
      E.cs_lower o2 o3 (o7 o5) o8, hcont.eventually_mem (o1.mem_nhds (o6 rfl))] with h k1 k2
      k3 k4
    exact ⟨k1, k2, k3 (o7 k4)⟩
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h8
  exact
    ⟨⟨s, U, Up, Q, T, W, Ψ, h₀, r, E, hs, hc, hr, fun h hh => (hrb hh).1, h7, h1, h4,
        fun z hz => (h5 hz).1, fun z hz => (h3 hz).2, fun z hz => (h3 hz).1, fun h hh =>
        (hrb hh).2⟩,
      rfl⟩

lemma pair_a {T : TuningData} {b D θ : ℝ} (hb : 0 < b)
    (hper : ∀ i, ¬T.satellite i → 3 ≤ T.period i) (N8 : New8 T b D θ) {w : List T.P}
    {i : T.P} (hi : ¬T.satellite i) (y : M) :
    ∃ s ∈ BoxD b D θ, Rep (per T w i) (pt T w i y) (cen T w i) s ∧ Cls y (G s) (src s) :=
  by
  obtain ⟨E, V, h1, h2, h3⟩ := N8.prop61 w i hi y
  have hp : 1 ≤ per T w i := by have := three_le hper (w := w) hi; omega
  obtain ⟨hA, s, hs, h4, -, h5⟩ := to_box hp hb h1 h2.1 (Kf_maps h2.1) h3
  refine ⟨s, hs, ⟨E, V, h1, N8.lemma72 w i hi y E V h1 h2.1, hA, h4, h5⟩, ?_⟩
  have h6 := h2.sc (inv_ne_zero hA)
  rw [h4]
  have he : EqOn (Ret (per T w i) (pt T w i y)) (G s) (src s) := h5.symm
  rw [h4] at he
  exact h6.transfer (Kf_congr he).symm (h4 ▸ isOpen_unif (unif_src hs)) Kf_subset he

variable {T : TuningData} {b D θ L : ℝ} {y : M}

private lemma eventually_normalized_returns {U C : Set ℂ} (hU : IsOpen U)
    (hC : IsCompact C) (hCU : C ⊆ U) {h : ℕ → Tan U} {g : Tan U}
    (hh : Tendsto h atTop (𝓝 g)) {B : ℕ → ℂ} {β : ℂ} (hBlim : Tendsto B atTop (𝓝 β))
    (hβ0 : β ≠ 0)
    (hmul : ∀ z, Tendsto (fun q : ℕ × ℂ => B q.1 / β * q.2) (atTop ×ˢ 𝓝 z) (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ C, ‖fn (h n) (B n / β * z) / B n - fn g z / β‖ < ε := by
  refine tube (P := fun (n : ℕ) (z : ℂ) => ‖fn (h n) (B n / β * z) / B n - fn g z / β‖ < ε)
      hC fun z hz => ?_
  have hzU : z ∈ U := hCU hz
  have hcg : ContinuousAt (fn g) z := ((fn_diff g).1.differentiableAt (hU.mem_nhds
      hzU)).continuousAt
  have e2 : Tendsto (fun q : ℕ × ℂ => fn (h q.1) (B q.1 / β * q.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (fn g z)) := by
    have e3 := hcg.tendsto.comp (hmul z)
    have e4 : Tendsto (fun q : ℕ × ℂ => fn (h q.1) (B q.1 / β * q.2) - fn g (B q.1 / β *
        q.2)) (atTop ×ˢ 𝓝 z) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun q : ℕ × ℂ => ‖h q.1 - g‖) ?_
        ((tendsto_iff_norm_sub_tendsto_zero.1 hh).comp tendsto_fst)
      filter_upwards [(hmul z).eventually_mem (hU.mem_nhds hzU)] with q hq
      exact fn_sub_le _ _ (subset_closure hq)
    have e5 := e4.add e3
    rw [zero_add] at e5
    exact e5.congr fun q => by simp only [Function.comp_apply, sub_add_cancel]
  have e6 := (e2.div (hBlim.comp (tendsto_fst (g := 𝓝 z))) hβ0).sub
    ((hcg.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))).div_const β)
  rw [sub_self] at e6
  exact e6.norm.eventually_lt_const (by simpa using hε)

private lemma ret_differentiableOn (p : ℕ) (c : ℂ) (U : Set ℂ) :
    DifferentiableOn ℂ (Ret p c) U := by
  have h : Ret p c = fun z => (RP p c).eval z := funext fun z => (eval_RP _ _ _).symm
  rw [h]
  exact (Polynomial.differentiable _).differentiableOn

/-- **[Jas26a, Proposition 8.5]**, with the limit `g` of the returns in the slice of the chart. -/
lemma prop85 (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ)
    (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (w : ℕ → List T.P) (i : ℕ → T.P) (hi : ∀ n,
        ¬ T.satellite (i n))
    (c : ℕ → ℂ) (hc : ∀ n, c n ∈ closure (OO X L (per T (w n) (i n)) (cen T (w n) (i n))))
    (hΨ : Tendsto (fun n => X.Ψ (hR (per T (w n) (i n)) X.U (c n))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : Tan X.U) (S : ℕ → Co) (s : Co), StrictMono φ ∧ g ∈ closedBall X.h₀ X.r ∧
        X.Ψ g = 0 ∧
      Tendsto (fun n => hR (per T (w (φ n)) (i (φ n))) X.U (c (φ n))) atTop (𝓝 g) ∧
      (∀ n, S n ∈ BoxD b D θ) ∧ s ∈ BoxD b D θ ∧ Tendsto S atTop (𝓝 s) ∧ Cls y (G s) (src s) ∧
      Kf (G s) (src s) = Kf (fn g) (cs (fn g) X.U X.Q) ∧
      thickening (b / 2 * diam (Kf (fn g) (cs (fn g) X.U X.Q))) (Kf (fn g) (cs (fn g) X.U X.Q))
          ⊆ src s ∧
      ∀ n, Rep (per T (w (φ n)) (i (φ n))) (c (φ n)) (cen T (w (φ n)) (i (φ n))) (S n) := by
  have hW : ∀ n, Weak X L (per T (w n) (i n)) (cen T (w n) (i n)) (c n) := fun n =>
      weak_of_closure X (A8.three_le (w := w n) (hi n)) (hc n)
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  -- the limit in the slice
  obtain ⟨g, φ₁, hφ₁, hg⟩ := montel (U := X.U) (Up := X.Up) X.E.openU X.E.bdd X.zeroU X.openUp X.UUp
    (g := fun n => Ret (per T (w n) (i n)) (c n)) (B := L / 2)
    (fun n => ret_differentiableOn (per T (w n) (i n)) (c n) _)
    (fun n z hz => (hW n).bd z (subset_closure hz))
    (h := fun n => hR (per T (w n) (i n)) X.U (c n))
    (fun n z hz => fn_hR (by have := A8.three_le (w := w n) (hi n); omega) X.E.bdd (hW n).A0 hz)
  have hgb : g ∈ closedBall X.h₀ X.r := isClosed_closedBall.mem_of_tendsto hg
    (Eventually.of_forall fun n => mem_closedBall_iff_norm.2 (hW _).near)
  have hgW := X.ballW hgb
  have hΨg : X.Ψ g = 0 := tendsto_nhds_unique (((X.E.an g hgW).continuousAt.tendsto).comp hg)
    (hΨ.comp hφ₁.tendsto_atTop)
  have hcls := (X.E.zero g hgW).1 hΨg
  have hql := X.E.ql g hgW
  set S₀ := cs (fn g) X.U X.Q with hS₀
  set K := Kf (fn g) S₀ with hK
  have hKc : IsCompact K := hql.isCompact_Kf
  have h0U : (0 : ℂ) ∈ closure X.U := subset_closure X.zeroU
  have hS₀U : S₀ ⊆ X.U := fun z hz => (cs_subset _ _ _ hz).1
  set β := fn g 0 with hβ
  have hβ0 : β ≠ 0 := (X.nz g hgb).1
  have hdK : 0 < diam K := diam_pos_of hql hcls.1 hβ0
  -- notation along the subsequence
  let P : ℕ → ℕ := fun n => per T (w (φ₁ n)) (i (φ₁ n))
  let C : ℕ → ℂ := fun n => c (φ₁ n)
  let h : ℕ → Tan X.U := fun n => hR (P n) X.U (C n)
  have hh : Tendsto h atTop (𝓝 g) := hg
  have hWk : ∀ n, Weak X L (P n) (cen T (w (φ₁ n)) (i (φ₁ n))) (C n) := fun n => hW _
  have hP1 : ∀ n, 1 ≤ P n := fun n => by
    have := A8.three_le (w := w (φ₁ n)) (hi (φ₁ n))
    change 1 ≤ per T _ _
    omega
  let B : ℕ → ℂ := fun n => Ret (P n) (C n) 0
  have hfn : ∀ n, ∀ z ∈ closure X.U, fn (h n) z = Ret (P n) (C n) z := fun n z hz => fn_hR (hP1 n)
      X.E.bdd (hWk n).A0 hz
  have hBlim : Tendsto B atTop (𝓝 β) := (tendsto_fn hh h0U).congr fun n => hfn n 0 h0U
  have hzB : ∀ n, (f (C n))^[P n] 0 = (A (P n) (C n))⁻¹ * B n := fun n => by
    simp only [B, Ret_apply, zero_div, inv_mul_cancel_left₀ (hWk n).A0]
  have hB0 : ∀ n, B n ≠ 0 := fun n => by
    have := (X.nz (h n) (mem_closedBall_iff_norm.2 (hWk n).near)).1
    rwa [hfn n 0 h0U] at this
  have hzp0 : ∀ n, (f (C n))^[P n] 0 ≠ 0 := fun n => by
    rw [hzB]; exact mul_ne_zero (inv_ne_zero (hWk n).A0) (hB0 n)
  have hmlim : Tendsto (fun n => B n / β) atTop (𝓝 1) := by
    have := hBlim.div_const β; rwa [div_self hβ0] at this
  -- the neighborhood `𝒩`
  obtain ⟨⟨ψ₀, φ₀, hψ₀, -, -⟩, -⟩ := id hql
  obtain ⟨O₁, C₁, o1, o2, o3, o4, o5, o6, o7, o8⟩ := exists_exhaust hψ₀ hKc Kf_subset
  obtain ⟨O₂, C₂, q1, q2, q3, q4, q5, q6, q7, q8⟩ := exists_exhaust hψ₀ o2 o8
  have hmul : ∀ z, Tendsto (fun q : ℕ × ℂ => B q.1 / β * q.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := fun z => by
    have := (hmlim.comp (tendsto_fst (g := 𝓝 z))).mul (tendsto_snd (f := (atTop : Filter ℕ)) (g :=
        𝓝 z))
    rwa [one_mul] at this
  have ev1 : ∀ᶠ n in atTop, ∀ z ∈ C₁, B n / β * z ∈ O₂ := tube (P := fun (n : ℕ) (z : ℂ)
      => B n / β * z ∈ O₂) o2 fun z hz =>
    (hmul z).eventually_mem (q1.mem_nhds (q6 hz))
  have ev2 : ∀ᶠ n in atTop, C₂ ⊆ cs (fn (h n)) X.U X.Q :=
    hh.eventually (X.E.cs_lower q2 q3 (q7 q5) q8)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev1.and ev2)
  -- apply Proposition 7.4
  have h74 := N8.prop74 (fun n => w (φ₁ (n + n₀))) (fun n => i (φ₁ (n + n₀))) (fun n => hi _)
      (fun n => C (n + n₀))
    (fun n => pre (A (P (n + n₀)) (C (n + n₀))) (cs (fn (h (n + n₀))) X.U X.Q)) (fun n => pre (A
        (P (n + n₀)) (C (n + n₀))) X.Q)
    (fun n => (hWk _).lt) (fun n => (hWk _).adm) (fun n => (hWk _).link) (fun n => hzp0 _)
        (sc β (fn g)) (pre β S₀)
    (pre β X.Q) (pre β O₁) (hql.sc hβ0) (by rw [Kf_sc hβ0]; simpa [pre] using hcls.1)
    (by rw [Kf_sc hβ0, pre_eq hβ0]; exact (Homeomorph.isConnected_preimage _).2 hcls.2.1)
    (by rw [sc, mul_zero, ← hβ, inv_mul_cancel₀ hβ0]) (o1.preimage (continuous_const_mul β))
    (by rw [Kf_sc hβ0]; exact fun z hz => o6 hz)
    (fun n ζ hζ => by
      obtain ⟨e1, e2⟩ := hn₀ (n + n₀) (Nat.le_add_left _ _)
      have e3 := e2 (q7 (e1 _ (o7 hζ)))
      change A (P (n + n₀)) (C (n + n₀)) * ((f (C (n + n₀)))^[P (n + n₀)] 0 * ζ) ∈ cs (fn (h (n +
          n₀))) X.U X.Q
      rw [hzB, ← mul_assoc, mul_inv_cancel_left₀ (hWk _).A0]
      have e4 : B (n + n₀) / β * (β * ζ) = B (n + n₀) * ζ := by field_simp
      rwa [e4] at e3)
    (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have e1 := eventually_normalized_returns X.E.openU o2 (o8.trans hS₀U)
        hh hBlim hβ0 hmul hε
      have e1' := (tendsto_add_atTop_nat n₀).eventually e1
      filter_upwards [e1'] with n hn ζ hζ
      have e7 := hn _ (o7 hζ)
      obtain ⟨k1, k2⟩ := hn₀ (n + n₀) (Nat.le_add_left _ _)
      have e8 : B (n + n₀) / β * (β * ζ) ∈ X.U := (cs_subset _ _ _ (k2 (q7 (k1 _ (o7 hζ))))).1
      have e4 : B (n + n₀) / β * (β * ζ) = B (n + n₀) * ζ := by field_simp
      rw [hfn _ _ (subset_closure e8), e4] at e7
      have hA0 := (hWk (n + n₀)).A0
      have e9 : (f (C (n + n₀)))^[P (n + n₀)] ((f (C (n + n₀)))^[P (n + n₀)] 0 * ζ)
          / (f (C (n + n₀)))^[P (n + n₀)] 0
          = Ret (P (n + n₀)) (C (n + n₀)) (B (n + n₀) * ζ) / B (n + n₀) := by
        rw [Ret_apply, hzB]
        have e10 : (A (P (n + n₀)) (C (n + n₀)))⁻¹ * B (n + n₀) * ζ = B (n + n₀) * ζ / A (P (n +
            n₀)) (C (n + n₀)) := by
          rw [div_eq_inv_mul]; ring
        rw [e10]
        have := hB0 (n + n₀)
        field_simp
      rw [dist_comm, dist_eq_norm]
      change ‖(f (C (n + n₀)))^[P (n + n₀)] ((f (C (n + n₀)))^[P (n + n₀)] 0 * ζ)
          / (f (C (n + n₀)))^[P (n + n₀)] 0
        - β⁻¹ * fn g (β * ζ)‖ < ε
      rw [e9, ← div_eq_inv_mul]; exact e7)
  rw [Kf_sc hβ0] at h74
  -- the pairs in the `A`-coordinate
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 h74
  have hN : ∀ n, ∃ s ∈ BoxD b D θ, Rep (P (n + n₁ + n₀)) (C (n + n₁ + n₀)) (cen T (w (φ₁ (n + n₁ +
      n₀))) (i (φ₁ (n + n₁ + n₀)))) s ∧
      ∀ k ∈ K, closedBall (B (n + n₁ + n₀) / β * k) (b * (‖B (n + n₁ + n₀) / β‖ * diam K))
          ⊆ src s := by
    intro n
    obtain ⟨E', V', k1, k2, k3⟩ := hn₁ (n + n₁) (Nat.le_add_left _ _)
    set m := n + n₁ + n₀ with hm
    have hA0 := (hWk m).A0
    set K₀ := (fun ζ => (f (C m))^[P m] 0 * ζ) '' pre β K with hK₀
    have h0K : (0 : ℂ) ∈ K₀ := ⟨0, by simpa [pre] using hcls.1, by simp⟩
    have h1K : (f (C m))^[P m] 0 ∈ K₀ := ⟨1, by
      change β * 1 ∈ K; rw [mul_one, hβ]; exact Kf_maps hcls.1, by simp⟩
    obtain ⟨-, s, hs, h4, -, h5⟩ := to_box (hP1 m) hb k1 h0K h1K k2
    refine ⟨s, hs, ⟨E', V', k1, k3, hA0, h4, h5⟩, fun k hk x hx => ?_⟩
    have hK₀' : K₀ = ((A (P m) (C m))⁻¹ * (B m / β)) • K := by
      ext z
      rw [hK₀, mem_smul_set]
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨β * ζ, hζ, by simp only [smul_eq_mul, hzB]; field_simp⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨β⁻¹ * u, by change β * (β⁻¹ * u) ∈ K; rwa [mul_inv_cancel_left₀ hβ0], by
          simp only [smul_eq_mul, hzB]; field_simp⟩
    have hdiam : diam K₀ = ‖A (P m) (C m)‖⁻¹ * (‖B m / β‖ * diam K) := by
      rw [hK₀', diam_smul₀, norm_mul, norm_inv]; ring
    rw [h4]
    refine k2.inner ((A (P m) (C m))⁻¹ * (B m / β * k)) ?_ ?_
    · rw [hK₀']; exact ⟨k, hk, by simp only [smul_eq_mul]; ring⟩
    · rw [mem_closedBall, dist_eq_norm, ← mul_sub, norm_mul, norm_inv, hdiam]
      rw [mem_closedBall, dist_eq_norm] at hx
      calc _ ≤ ‖A (P m) (C m)‖⁻¹ * (b * (‖B m / β‖ * diam K)) := by gcongr
        _ = _ := by ring
  choose S₁ hS₁ hRep hBall using hN
  obtain ⟨s, hs, φ₂, hφ₂, hlim⟩ := (box_compact hδ hθ).tendsto_subseq hS₁
  have hidx : Tendsto (fun n => φ₂ n + n₁ + n₀) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) hφ₂.tendsto_atTop
  -- kernel convergence
  have hthick : thickening (b / 2 * diam K) K ⊆ src s := by
    refine carath hδ hs (S := S₁ ∘ φ₂) (fun n => hS₁ _) hlim (thick_conn hcls.2.1.isPreconnected _)
      (self_subset_thickening (by positivity) K hcls.1) fun z hz => ?_
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    refine ⟨b * diam K / 8, by positivity, ?_⟩
    have t1 : Tendsto (fun n => B (φ₂ n + n₁ + n₀) / β * k) atTop (𝓝 (1 * k)) := (hmlim.comp
        hidx).mul_const k
    have t2 : Tendsto (fun n => ‖B (φ₂ n + n₁ + n₀) / β‖) atTop (𝓝 ‖(1 : ℂ)‖) := (hmlim.comp
        hidx).norm
    rw [one_mul] at t1
    rw [norm_one] at t2
    filter_upwards [Metric.tendsto_nhds.1 t1 (b * diam K / 8) (by positivity),
      t2.eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num)] with n e1 e2
    refine Subset.trans (fun x hx => ?_) (hBall (φ₂ n) k hk)
    rw [mem_closedBall]
    rw [mem_ball] at hx
    have e3 := dist_triangle4 x z k (B (φ₂ n + n₁ + n₀) / β * k)
    rw [dist_comm k] at e3
    have e4 : b * diam K * (3 / 4) ≤ b * (‖B (φ₂ n + n₁ + n₀) / β‖ * diam K) := by
      calc _ = b * (3 / 4 * diam K) := by ring
        _ ≤ _ := by gcongr
    have : 0 < b * diam K := by positivity
    linarith
  -- the two limits agree
  have hagree : ∀ z ∈ thickening (b / 2 * diam K) K ∩ X.U, fn g z = G s z := by
    rintro z ⟨hz1, hz2⟩
    have hzs := hthick hz1
    have hSl : Tendsto (S₁ ∘ φ₂) atTop (𝓝[Box (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ] s) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hS₁ _⟩
    have e1 := (tendsto_G hδ hs hzs).comp (hSl.prodMk (tendsto_const_nhds (x := z)))
    have e2 := (tendsto_fn hh (subset_closure hz2)).comp hidx
    refine tendsto_nhds_unique e2 (e1.congr' ?_)
    filter_upwards [hSl.eventually (near_compact hδ hs (isCompact_singleton (x := z))
        (singleton_subset_iff.2 hzs) one_pos)]
      with n hn
    obtain ⟨-, -, -, -, -, -, h5⟩ := hRep (φ₂ n)
    simp only [Function.comp_apply]
    rw [h5 (hn.1 rfl), hfn _ _ (subset_closure hz2)]
  obtain ⟨U, Q, Tc, W, Ψ, h₀, E, hh₀, hUN, hKQ, hUeq⟩ := A8.lyu417 (fn g) S₀ X.Q hql (fn_nrm
      X.E.openU X.zeroU g) hcls
    (thickening (b / 2 * diam K) K) isOpen_thickening (self_subset_thickening (by positivity) K)
  have hsG := ql_G hθ hs
  have hes : EqOn (fn h₀) (G s) U := fun z hz => by
    rw [hUeq z (subset_closure hz)]
    exact hagree z ⟨(hUN (subset_closure hz)).1, hS₀U (hUN (subset_closure hz)).2⟩
  have k1 := E.Kf_eq A8.mcm511 hh₀ hsG (fun z hz => hthick (hUN (subset_closure hz)).1) hes
  have k2 := E.Kf_eq A8.mcm511 hh₀ hql (fun z hz => (hUN (subset_closure hz)).2) (fun z hz => hUeq
      z (subset_closure hz))
  have hKK : Kf (G s) (src s) = K := k1.symm.trans k2
  have hclsG : Cls y (G s) (src s) := by
    refine hcls.transfer hKK E.openU (hKQ.trans E.QU) fun z hz => ?_
    rw [← hUeq z (subset_closure hz)]; exact hes hz
  have hmono : StrictMono fun n => φ₁ (φ₂ n + n₁ + n₀) :=
    fun _ _ h => hφ₁ (Nat.add_lt_add_right (Nat.add_lt_add_right (hφ₂ h) _) _)
  exact ⟨fun n => φ₁ (φ₂ n + n₁ + n₀), g, S₁ ∘ φ₂, s, hmono, hgb, hΨg, hh.comp hidx,
      fun n => hS₁ _, hs, hlim, hclsG, hKK,
    hthick, fun n => hRep _⟩

/-- **[Jas26a, Lemma 8.4]** -/
lemma zero_lemma (A8 : Lit8At T y) (N8 : New8 T b D θ)
    (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {w : List T.P} {i : T.P}
    (hi : ¬T.satellite i) {c : ℂ} (hc : c ∈ closure (OO X L (per T w i) (cen T w i)))
    (h0 : X.Ψ (hR (per T w i) X.U c) = 0) :
    c = pt T w i y ∧ deriv (fun c => X.Ψ (hR (per T w i) X.U c)) c ≠ 0 :=
  by
  have hp3 := A8.three_le (w := w) hi
  have hp1 : 1 ≤ per T w i := by omega
  have hW := weak_of_closure X hp3 hc
  set p := per T w i with hp
  have hgW := X.ballW (mem_closedBall_iff_norm.2 hW.near)
  have hA := hW.A0
  set S := cs (fn (hR p X.U c)) X.U X.Q with hS
  have hSU : S ⊆ X.U := fun z hz => (cs_subset _ _ _ hz).1
  have he : EqOn (fn (hR p X.U c)) (Ret p c) S := fun z hz =>
    fn_hR hp1 X.E.bdd hA (subset_closure (hSU hz))
  have hSo : IsOpen S := X.E.isOpen_cs hgW
  have hcls := (X.E.zero _ hgW).1 h0
  have hclsR : Cls y (Ret p c) S := hcls.transfer (Kf_congr he).symm hSo Kf_subset he
  have hfp : sc (A p c) (Ret p c) = (f c)^[p] :=
    by
    funext z
    rw [sc, Ret_apply, mul_div_cancel_left₀ _ hA, inv_mul_cancel_left₀ hA]
  have hclsf : Cls y ((f c)^[p]) (pre (A p c) S) := by
    have := hclsR.sc hA; rwa [hfp] at this
  obtain ⟨w', i', hi', hp', hc'⟩ := A8.renorm p c _ _ y hp3 hW.adm hclsf
  have hadm := hW.adm
  have hL2 : Linked p c (pre (A p c) X.Q) (cen T w' i') :=
    by
    have := N8.lemma72 w' i' hi' y (pre (A p c) S) (pre (A p c) X.Q)
    rw [hp', ← hc'] at this
    exact this hadm hclsf.1
  have hcen : cen T w i = cen T w' i' :=
    by
    obtain ⟨γ, g1, g2, g3, g4⟩ := hW.link
    obtain ⟨γ', g1', g2', g3', g4'⟩ := hL2
    obtain ⟨⟨-, φ, -, hφ, -⟩, -⟩ := hadm.ql
    exact
      N8.lemma71 p hp3 _ _
        (g4.symm.trans
          ((link_disk hφ hadm.mem_Xp (fun i hi => hadm.mark hi) g1 g1' g2 g3 g2' g3').trans
            g4'))
  have hw := word_eq (hp ▸ hp').symm hcen
  have hcy : c = pt T w i y := by rw [hc', pt, pt, hw]
  refine ⟨hcy, fun hd0 => ?_⟩
  have hQR : QL (Ret p c) S X.Q := (X.E.ql _ hgW).congr he
  have hpre : pre (A p c)⁻¹ (pre (A p c) S) = S := by
    ext z
    simp only [pre, mem_ofPred_eq, mul_inv_cancel_left₀ hA]
  have htr := A8.trans w i hi (pre (A p c) S) (pre (A p c) X.Q)
  rw [← hcy, ← hp] at htr
  obtain ⟨N₀, hN₀, hKN, htr⟩ := htr hadm hclsf hA
  rw [hpre] at hKN htr
  obtain ⟨U', Q', T', W', Ψ', h', E', h1, h2, -, h4⟩ :=
    A8.lyu417 (Ret p c) S X.Q hQR (nrm_Ret hp1 hA) hclsR N₀ hN₀ hKN
  have hh' : h' = hR p U' c :=
    by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (tan_dist_le le_rfl fun z hz => ?_))
    rw [h4 z hz, fn_hR hp1 E'.bdd hA hz, sub_self, norm_zero]
  rw [hh'] at h1
  have h3 := htr U' Q' T' W' Ψ' E' h1 h2
  have hK1 : Kf (fn (hR p U' c)) (cs (fn (hR p U' c)) U' Q') = Kf (fn (hR p X.U c)) S :=
    by
    rw [Kf_congr he]
    exact
      E'.Kf_eq A8.mcm511 h1 hQR (fun z hz => (h2 (subset_closure hz)).2) fun z hz =>
        fn_hR hp1 E'.bdd hA (subset_closure hz)
  obtain ⟨K, hK0, hK⟩ :=
    compare A8.lyu417 A8.mcm511 X.E E' hgW h0 h1 isOpen_univ (subset_univ _) hK1
  have hcont :
    Tendsto (fun c' => (hR p X.U c', hR p U' c')) (𝓝 c) (𝓝 (hR p X.U c, hR p U' c)) :=
    (hR_diff p X.U hA).continuousAt.tendsto.prodMk_nhds
      (hR_diff p U' hA).continuousAt.tendsto
  have hev : ∀ᶠ c' in 𝓝 c, ‖Ψ' (hR p U' c')‖ ≤ K * ‖X.Ψ (hR p X.U c')‖ :=
    by
    filter_upwards [hcont.eventually hK,
      (continuous_A p).continuousAt.eventually_ne hA] with c' k1 k2
    exact
      k1 (Ret p c') (fun z hz => fn_hR hp1 X.E.bdd k2 hz) fun z hz => fn_hR hp1 E'.bdd k2 hz
  have hF : HasDerivAt (fun c => X.Ψ (hR p X.U c)) 0 c :=
    by
    rw [← hd0]
    exact ((X.E.an _ hgW).differentiableAt.comp c (hR_diff p X.U hA)).hasDerivAt
  have h00 : Ψ' (hR p U' c) = 0 :=
    by
    have := hev.self_of_nhds
    rw [h0, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  refine h3 (HasDerivAt.deriv ?_)
  rw [hasDerivAt_iff_isLittleO] at hF ⊢
  simp only [h0, h00, sub_zero, smul_zero] at hF ⊢
  exact (IsBigO.of_bound K hev).trans_isLittleO hF

/--
**[Jas26a, (8.3)]**: on the boundary of the open set of a chart, finitely many scaled coefficients
are far from their
values at the center. -/
lemma boundary_lemma (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8At T y) (N8 : New8 T b D θ)
    (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) :
    ∃ m : ℕ,
      ∀ w i,
        ¬T.satellite i →
          ∀ c ∈ frontier (OO X L (per T w i) (cen T w i)),
            3 ≤ ∑ k : Fin m, ‖lam m * rc (per T w i) k c - lam m * tc X.h₀ k‖ ^ 2 :=
  by
  by_contra hcon
  push Not at hcon
  choose w i hi c hc hlt using hcon
  have hp3 : ∀ m, 3 ≤ per T (w m) (i m) := fun m => A8.three_le (hi m)
  have hp1 : ∀ m, 1 ≤ per T (w m) (i m) := fun m => by have := hp3 m; omega
  have hcl : ∀ m, c m ∈ closure (OO X L (per T (w m) (i m)) (cen T (w m) (i m))) := fun m =>
    frontier_subset_closure (hc m)
  have hW := fun m => weak_of_closure X (hp3 m) (hcl m)
  have hcoef :
    ∀ m k, k < m → ‖rc (per T (w m) (i m)) k (c m) - tc X.h₀ k‖ ≤ 1 / ((m : ℝ) + 1) :=
    by
    intro m k hk
    have h1 :=
      (Finset.single_le_sum (f := fun k : Fin m =>
            ‖lam m * rc (per T (w m) (i m)) k (c m) - lam m * tc X.h₀ k‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ (⟨k, hk⟩ : Fin m))).trans_lt
        (hlt m)
    simp only at h1
    rw [← mul_sub, norm_mul, norm_lam] at h1
    have h2 := norm_nonneg (rc (per T (w m) (i m)) k (c m) - tc X.h₀ k)
    rw [le_div_iff₀ (by positivity)]
    by_contra h3
    push Not at h3
    nlinarith
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (X.E.openU.mem_nhds X.zeroU)
  obtain ⟨g, φ₁, hφ₁, hg⟩ :=
    montel (U := X.U) (Up := X.Up) X.E.openU X.E.bdd X.zeroU X.openUp X.UUp (g := fun n =>
      Ret (per T (w n) (i n)) (c n)) (B := L / 2)
      (fun n =>
        by
        have :
          Ret (per T (w n) (i n)) (c n) = fun z => (RP (per T (w n) (i n)) (c n)).eval z :=
          funext fun z => (eval_RP _ _ _).symm
        rw [this]; exact (Polynomial.differentiable _).differentiableOn)
      (fun n z hz => (hW n).bd z (subset_closure hz)) (h := fun n =>
      hR (per T (w n) (i n)) X.U (c n)) (fun n z hz => fn_hR (hp1 n) X.E.bdd (hW n).A0 hz)
  have hgh : g = X.h₀ :=
    by
    refine eq_of_tc X.E.openU X.E.conn X.zeroU fun k => ?_
    have t1 :
      Tendsto (fun n => rc (per T (w (φ₁ n)) (i (φ₁ n))) k (c (φ₁ n))) atTop (𝓝 (tc g k)) :=
      by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hg).div_const (ρ ^ k)
      rw [zero_div] at h1
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
      rw [← tc_hR (hp1 _) X.E.openU X.E.bdd X.zeroU (hW _).A0]
      exact tc_sub_le X.E.openU hρ hρU _ _ k
    have t2 :
      Tendsto (fun n => rc (per T (w (φ₁ n)) (i (φ₁ n))) k (c (φ₁ n))) atTop
        (𝓝 (tc X.h₀ k)) :=
      by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine
        squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ₁.tendsto_atTop)
      filter_upwards [hφ₁.tendsto_atTop.eventually_gt_atTop k] with n hn using hcoef _ k hn
    exact tendsto_nhds_unique t1 t2
  have hΨ :
    Tendsto (fun n => X.Ψ (hR (per T (w (φ₁ n)) (i (φ₁ n))) X.U (c (φ₁ n)))) atTop (𝓝 0) :=
    by
    rw [← X.Ψ_zero A8.mcm511 hθ]
    exact ((X.E.an _ X.h₀W).continuousAt.tendsto).comp (hgh ▸ hg)
  obtain ⟨φ, g', S, s, hφ, -, -, h1, h2, h3, h4, -, h6, h7, h8⟩ :=
    prop85 hb hD hθ A8 N8 X (w ∘ φ₁) (i ∘ φ₁) (fun n => hi _) (c ∘ φ₁) (fun n => hcl _) hΨ
  have hg' : g' = X.h₀ := tendsto_nhds_unique h1 ((hgh ▸ hg).comp hφ.tendsto_atTop)
  subst hg'
  have hKe : Kf (fn X.h₀) (cs (fn X.h₀) X.U X.Q) = Kf (G X.s₀) (src X.s₀) :=
    X.E.Kf_eq A8.mcm511 X.h₀W (ql_G hθ X.box) (X.UUp'.trans X.Upsrc) fun z hz =>
      X.center z (subset_closure hz)
  rw [hKe] at h7
  have hUps : closure X.Up ⊆ src s := X.Upthick.trans h7
  obtain ⟨-, -, -, -, h9⟩ :=
    catch_limit hb hD hθ hL X (ε := X.r) le_rfl (p := fun n =>
      per T (w (φ₁ (φ n))) (i (φ₁ (φ n)))) (fun n => hp1 _) (c := fun n => c (φ₁ (φ n)))
      (a := fun n => cen T (w (φ₁ (φ n))) (i (φ₁ (φ n)))) (fun n => (hW _).lt) h2 h3 h4 h8
      hUps (ε' := 0) X.r_pos
      (fun z hz => by
        rw [agree hb hD X.E.bdd (fun n => hp1 _) h2 h3 h4 h8 h1 hz
            (hUps (subset_closure (X.UUp hz))),
          sub_self, norm_zero])
      le_rfl
  obtain ⟨n, hn, -⟩ := h9.exists
  have h10 := hc (φ₁ (φ n))
  rw [(OO_open X _ _).frontier_eq] at h10
  exact h10.2 hn

/--
The finite family of charts, [Jas26a, Section 8.3]: every pair of class `y` is caught by a chart.
-/
lemma family (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0) :
    ∃ (a : ℕ) (X : Fin a → Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (m : Fin a → ℕ) (ε :
      Fin a → ℝ),
      (∀ j, 0 < ε j ∧ ε j ≤ (X j).r) ∧
        (∀ j w i,
            ¬T.satellite i →
              ∀ c ∈ frontier (OO (X j) L (per T w i) (cen T w i)),
                3 ≤
                  ∑ k : Fin (m j),
                    ‖lam (m j) * rc (per T w i) k c - lam (m j) * tc (X j).h₀ k‖ ^ 2) ∧
          (∀ j (h : Tan (X j).U),
              ‖h - (X j).h₀‖ < ε j →
                ∑ k : Fin (m j), ‖lam (m j) * tc h k - lam (m j) * tc (X j).h₀ k‖ ^ 2 < 1) ∧
            ∀ s ∈ BoxD b D θ,
              Cls y (G s) (src s) →
                ∃ j,
                  closure (X j).Up ⊆ src s ∧
                    ∀ z ∈ closure (X j).U, ‖G s z - fn (X j).h₀ z‖ ≤ ε j / 2 :=
  by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  have key :
    ∀ s : {s | s ∈ BoxD b D θ ∧ Cls y (G s) (src s)},
      ∃ (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (m : ℕ) (ε : ℝ),
        (0 < ε ∧ ε ≤ X.r) ∧
          (∀ w i,
              ¬T.satellite i →
                ∀ c ∈ frontier (OO X L (per T w i) (cen T w i)),
                  3 ≤ ∑ k : Fin m, ‖lam m * rc (per T w i) k c - lam m * tc X.h₀ k‖ ^ 2) ∧
            (∀ h : Tan X.U,
                ‖h - X.h₀‖ < ε →
                  ∑ k : Fin m, ‖lam m * tc h k - lam m * tc X.h₀ k‖ ^ 2 < 1) ∧
              ∀ᶠ s' in 𝓝[BoxD b D θ] (s : Co),
                closure X.Up ⊆ src s' ∧ ∀ z ∈ closure X.U, ‖G s' z - fn X.h₀ z‖ ≤ ε / 2 :=
    by
    rintro ⟨s, hs, hcls⟩
    obtain ⟨X, rfl⟩ := exists_chart A8.lyu417 hy hb hδ hθ hs hcls
    obtain ⟨m, hm⟩ := boundary_lemma hb hD hθ hL A8 N8 X
    obtain ⟨ρ, hρ, hρU⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (X.E.openU.mem_nhds X.zeroU)
    have h1 :
      Tendsto (fun ε : ℝ => ∑ k : Fin m, (2 * ((m : ℝ) + 1) * (ε / ρ ^ (k : ℕ))) ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
      by
      have :
        Continuous fun ε : ℝ => ∑ k : Fin m, (2 * ((m : ℝ) + 1) * (ε / ρ ^ (k : ℕ))) ^ 2 :=
        by fun_prop
      have h2 := this.tendsto 0
      simp only [zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h3, h4, h5⟩ :=
      ((h1.eventually_lt_const one_pos).and
          ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ X.r from
                nhdsWithin_le_nhds (Iic_mem_nhds X.r_pos)).and
            (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ)))).exists
    have hε : 0 < ε := h5
    refine
      ⟨X, m, ε, ⟨hε, h4⟩, hm, fun h hh =>
        lt_of_le_of_lt (Finset.sum_le_sum fun k _ => ?_) h3, ?_⟩
    · rw [← mul_sub, norm_mul, norm_lam]
      have := tc_sub_le X.E.openU hρ hρU h X.h₀ k
      gcongr
      exact this.trans (by gcongr)
    · filter_upwards [near_compact hδ hs X.compUp X.Upsrc (half_pos hε)] with s' hs'
      exact
        ⟨hs'.1, fun z hz => by
          rw [X.center z hz]
          exact (hs'.2 z (subset_closure (X.UUp hz))).le⟩
  choose X m ε h1 h2 h3 h4 using key
  obtain ⟨t, ht⟩ :=
    (compact_cls A8.lyu413 (M' := D ^ 2 / b ^ 2) hδ hθ y).elim_nhdsWithin_subcover'
      (fun s hs =>
        {s' |
          closure (X ⟨s, hs⟩).Up ⊆ src s' ∧
            ∀ z ∈ closure (X ⟨s, hs⟩).U, ‖G s' z - fn (X ⟨s, hs⟩).h₀ z‖ ≤ ε ⟨s, hs⟩ / 2})
      fun s hs =>
      nhdsWithin_mono s
        (fun (s' : Co) (hs' : s' ∈ {s | s ∈ BoxD b D θ ∧ Cls y (G s) (src s)}) => hs'.1)
        (h4 ⟨s, hs⟩)
  let e := t.equivFin.symm
  refine
    ⟨t.card, fun j => X (e j), fun j => m (e j), fun j => ε (e j), fun j => h1 _, fun j =>
      h2 _, fun j => h3 _, fun s hs hcls => ?_⟩
  obtain ⟨x, hx, hxs⟩ := mem_iUnion₂.1 (ht ⟨hs, hcls⟩)
  obtain ⟨j, rfl⟩ : ∃ j, (e j : {s | s ∈ BoxD b D θ ∧ Cls y (G s) (src s)}) = x :=
    ⟨e.symm ⟨x, hx⟩, by rw [Equiv.apply_symm_apply]⟩
  exact ⟨j, hxs⟩

/--
The field `transfer` for one chart, by contradiction from Proposition 8.5, "Limits in a chart" and
Lemma 8.2.
-/
lemma transfer_lemma (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8At T y) (N8 : New8 T b D θ) {a : ℕ}
    {X : Fin a → Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ} {ε : Fin a → ℝ}
    (hε : ∀ j, 0 < ε j ∧ ε j ≤ (X j).r)
    (hcov :
      ∀ s ∈ BoxD b D θ,
        Cls y (G s) (src s) →
          ∃ j,
            closure (X j).Up ⊆ src s ∧
              ∀ z ∈ closure (X j).U, ‖G s z - fn (X j).h₀ z‖ ≤ ε j / 2)
    (j : Fin a) :
    ∃ n : ℕ,
      ∀ w i,
        ¬T.satellite i →
          ∀ c ∈ closure (OO (X j) L (per T w i) (cen T w i)),
            ‖(X j).Ψ (hR (per T w i) (X j).U c)‖ < 1 / ((n : ℝ) + 1) →
              ∃ l,
                c ∈ OO (X l) L (per T w i) (cen T w i) ∧
                  ‖hR (per T w i) (X l).U c - (X l).h₀‖ < ε l ∧
                    ∃ q : ℂ → ℂ,
                      ContinuousAt q c ∧
                        ‖q c‖ ≤ n ∧
                          ∀ᶠ c' in 𝓝 c,
                            (X l).Ψ (hR (per T w i) (X l).U c') =
                              q c' * (X j).Ψ (hR (per T w i) (X j).U c') :=
  by
  by_contra hcon
  push Not at hcon
  choose w i hi c hc hlt hno using hcon
  have hp3 : ∀ m, 3 ≤ per T (w m) (i m) := fun m => A8.three_le (hi m)
  have hp1 : ∀ m, 1 ≤ per T (w m) (i m) := fun m => by have := hp3 m; omega
  have hW := fun m => weak_of_closure (X j) (hp3 m) (hc m)
  have hΨ : Tendsto (fun n => (X j).Ψ (hR (per T (w n) (i n)) (X j).U (c n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hlt n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ, g, S, s, hφ, hgb, hΨg, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    prop85 hb hD hθ A8 N8 (X j) w i hi c hc hΨ
  obtain ⟨l, hl1, hl2⟩ := hcov s h3 h5
  obtain ⟨g₂, hg₂b, hg₂, hg₂l, h9⟩ :=
    catch_limit hb hD hθ hL (X l) (hε l).2 (fun n => hp1 (φ n)) (c := fun n => c (φ n))
      (fun n => (hW _).lt) h2 h3 h4 h8 hl1 (half_lt_self (hε l).1) hl2
      (half_pos (hε l).1).le
  have hg₂W := (X l).ballW hg₂b
  have hK :
    Kf (fn g₂) (cs (fn g₂) (X l).U (X l).Q) = Kf (fn g) (cs (fn g) (X j).U (X j).Q) :=
    by
    rw [← h6]
    exact
      (X l).E.Kf_eq A8.mcm511 hg₂W (ql_G hθ h3) ((X l).UUp'.trans hl1) fun z hz =>
        hg₂ z (subset_closure hz)
  obtain ⟨K, hK0, hKe⟩ :=
    compare A8.lyu417 A8.mcm511 (X j).E (X l).E ((X j).ballW hgb) hΨg hg₂W isOpen_univ
      (subset_univ _) hK
  have h10 := (h1.prodMk_nhds hg₂l).eventually hKe.eventually_nhds
  obtain ⟨n, ⟨hn1, hn2⟩, hn3, hn4⟩ :=
    (h9.and (h10.and (hφ.tendsto_atTop.eventually_ge_atTop ⌈K⌉₊))).exists
  have hA := (hW (φ n)).A0
  have hWl := weak_of_closure (X l) (hp3 (φ n)) (subset_closure hn1)
  have hcont :
    Tendsto
      (fun c' =>
        (hR (per T (w (φ n)) (i (φ n))) (X j).U c',
          hR (per T (w (φ n)) (i (φ n))) (X l).U c'))
      (𝓝 (c (φ n)))
      (𝓝
        (hR (per T (w (φ n)) (i (φ n))) (X j).U (c (φ n)),
          hR (per T (w (φ n)) (i (φ n))) (X l).U (c (φ n)))) :=
    (hR_diff _ (X j).U hA).continuousAt.tendsto.prodMk_nhds
      (hR_diff _ (X l).U hA).continuousAt.tendsto
  have hev :
    ∀ᶠ c' in 𝓝 (c (φ n)),
      ‖(X l).Ψ (hR (per T (w (φ n)) (i (φ n))) (X l).U c')‖ ≤
        K * ‖(X j).Ψ (hR (per T (w (φ n)) (i (φ n))) (X j).U c')‖ :=
    by
    filter_upwards [hcont.eventually hn3,
      (continuous_A _).continuousAt.eventually_ne hA] with c' k1 k2
    exact
      k1 (Ret _ c') (fun z hz => fn_hR (hp1 _) (X j).E.bdd k2 hz) fun z hz =>
        fn_hR (hp1 _) (X l).E.bdd k2 hz
  obtain ⟨q, q1, q2, q3⟩ :=
    ratio (OO_diff (X j) hA ((X j).ballW (mem_closedBall_iff_norm.2 (hW (φ n)).near)))
      (OO_diff (X l) hA ((X l).ballW (mem_closedBall_iff_norm.2 hWl.near))) hev fun h0 =>
      (zero_lemma A8 N8 (X j) (hi _) (hc _) h0).2
  exact
    hno (φ n) l hn1 hn2 q q1 (q2.trans ((Nat.le_ceil K).trans (by exact_mod_cast hn4)))
      (q3.mono fun _ h h' => h' h)

/-- The field `small`. -/
lemma small_lemma (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8At T y) (N8 : New8 T b D θ) {a : ℕ}
    {X : Fin a → Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ} {ε : Fin a → ℝ}
    (hε : ∀ j, 0 < ε j ∧ ε j ≤ (X j).r)
    (hcov :
      ∀ s ∈ BoxD b D θ,
        Cls y (G s) (src s) →
          ∃ j,
            closure (X j).Up ⊆ src s ∧
              ∀ z ∈ closure (X j).U, ‖G s z - fn (X j).h₀ z‖ ≤ ε j / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ V ∈ 𝓝 y,
      ∀ w i,
        ¬T.satellite i →
          ∀ y' ∈ V,
            ∃ j,
              pt T w i y' ∈ OO (X j) L (per T w i) (cen T w i) ∧
                ‖(X j).Ψ (hR (per T w i) (X j).U (pt T w i y'))‖ < η :=
  by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  choose w i hi y' hy' hno using fun n : ℕ =>
    hcon (ball y (1 / ((n : ℝ) + 1))) (ball_mem_nhds _ (by positivity))
  have hyl : Tendsto y' atTop (𝓝 y) :=
    by
    rw [tendsto_iff_dist_tendsto_zero]
    exact
      squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hy' n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose S hS hRep hcls using fun n => pair_a hb A8.period N8 (w := w n) (hi n) (y' n)
  obtain ⟨s, hs, φ, hφ, hlim⟩ := (box_compact hδ hθ).tendsto_subseq hS
  have hs' :=
    limclass A8.lyu413 hδ hθ (fun n => hS (φ n)) hs hlim (hyl.comp hφ.tendsto_atTop)
      fun n => hcls (φ n)
  obtain ⟨l, hl1, hl2⟩ := hcov s hs hs'
  obtain ⟨g₂, hg₂b, hg₂, hg₂l, h9⟩ :=
    catch_limit hb hD hθ hL (X l) (hε l).2 (p := fun n => per T (w (φ n)) (i (φ n)))
      (fun n => by have := A8.three_le (w := w (φ n)) (hi (φ n)); omega) (c := fun n =>
      pt T (w (φ n)) (i (φ n)) (y' (φ n))) (a := fun n => cen T (w (φ n)) (i (φ n)))
      (fun n =>
        (mem_closedBall_zero_iff.1 (M_subset (T.comp _ (y' (φ n))).2)).trans_lt
          (by norm_num))
      (fun n => hS (φ n)) hs hlim (fun n => hRep (φ n)) hl1 (half_lt_self (hε l).1) hl2
      (half_pos (hε l).1).le
  have hg₂W := (X l).ballW hg₂b
  have h0 : (X l).Ψ g₂ = 0 :=
    ((X l).E.zero_iff A8.mcm511 hg₂W (ql_G hθ hs) ((X l).UUp'.trans hl1) fun z hz =>
          hg₂ z (subset_closure hz)).2
      hs'
  have h10 := (((X l).E.an _ hg₂W).continuousAt.tendsto).comp hg₂l
  rw [h0] at h10
  have h11 := h10.norm
  rw [norm_zero] at h11
  obtain ⟨n, hn1, hn2⟩ := (h9.and (h11.eventually_lt_const hη)).exists
  exact (hno (φ n) l hn1.1).not_gt hn2

/-- **[Jas26a, Section 8] at one class `y ≠ 0`**: the finitely many charts exist. -/
theorem charts (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0) :
    ∃ (a : ℕ) (n : Fin a → ℕ) (O : List T.P → T.P → Fin a → Set ℂ) (Ψ :
      List T.P → T.P → Fin a → ℂ → ℂ) (J : List T.P → T.P → ∀ j, Fin (n j) → ℂ → ℂ) (e :
      ∀ j, Fin (n j) → ℂ) (S R δ K : ℝ),
      0 < δ ∧ Charts T (Omega T L) y (n := fun j => Fin (n j)) O Ψ J e S R δ K :=
  by
  have hL0 : 0 < L := lt_of_le_of_lt (by positivity) hL
  obtain ⟨a, X, m, ε, hε, hbd, hclose, hcov⟩ := family (L := L) hb hD hθ hL A8 N8 hy
  choose n hn using transfer_lemma hb hD hθ hL A8 N8 hε hcov
  have hρ : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧ closedBall 0 ρ ⊆ (X j).U := fun j =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((X j).E.openU.mem_nhds (X j).zeroU)
  choose ρ hρ hρU using hρ
  set N : ℕ := ∑ j, n j with hN
  have hnN : ∀ j, n j ≤ N := fun j =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  let S₁ : Fin a → ℝ := fun j =>
    ∑ l, ∑ k : Fin (m l), (2 * ((m l : ℝ) + 1) * (L / 2 / ρ j ^ (k : ℕ))) ^ 2
  let S₂ : Fin a → ℝ := fun j =>
    ∑ k : Fin (m j), (2 * ((m j : ℝ) + 1) * (L / 2 / ρ j ^ (k : ℕ) + ‖tc (X j).h₀ k‖)) ^ 2
  have hS₁ : ∀ j, 0 ≤ S₁ j := fun j =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hS₂ : ∀ j, 0 ≤ S₂ j := fun j => Finset.sum_nonneg fun _ _ => by positivity
  have hSj : ∀ j, S₁ j + S₂ j ≤ ∑ j, (S₁ j + S₂ j) := fun j =>
    Finset.single_le_sum (f := fun j => S₁ j + S₂ j) (fun j _ => add_nonneg (hS₁ j) (hS₂ j))
      (Finset.mem_univ j)
  have hp3 : ∀ w i, ¬T.satellite i → 3 ≤ per T w i := fun w i hi => A8.three_le hi
  have hp1 : ∀ w i, ¬T.satellite i → 1 ≤ per T w i := fun w i hi => by
    have := hp3 w i hi
    omega
  have hW :=
    fun w i (hi : ¬T.satellite i) j c
      (hc : c ∈ closure (OO (X j) L (per T w i) (cen T w i))) =>
    weak_of_closure (X j) (hp3 w i hi) hc
  have hrc :
    ∀ w i,
      ¬T.satellite i →
        ∀ j,
          ∀ c ∈ closure (OO (X j) L (per T w i) (cen T w i)),
            ∀ k, ‖rc (per T w i) k c‖ ≤ L / 2 / ρ j ^ k :=
    fun w i hi j c hc k =>
    tc_bound (hp1 w i hi) (X j).E.openU (X j).E.bdd (hρ j) (hρU j) (hW w i hi j c hc).A0
      (fun z hz => (hW w i hi j c hc).bd z ((X j).UUp' hz)) k
  refine
    ⟨a, m, fun w i j => OO (X j) L (per T w i) (cen T w i), fun w i j c =>
      (X j).Ψ (hR (per T w i) (X j).U c), fun w i j k c => lam (m j) * rc (per T w i) k c,
      fun j k => lam (m j) * tc (X j).h₀ k, ∑ j, (S₁ j + S₂ j), 4, 1 / ((N : ℝ) + 1), N, by
      positivity, ?_⟩
  constructor
  · exact fun w i _ j => OO_open (X j) _ _
  · intro w i hi j
    refine
      Metric.isCompact_of_isClosed_isBounded ?_
        ((isBounded_ball (x := (0 : ℂ)) (r := 4)).subset fun c hc =>
          mem_ball_zero_iff.2 (hW w i hi j c hc.1).lt)
    refine
      closed_inter (P := fun c => (Bpoly (per T w i)).eval c) hL0 isClosed_closure
        (fun c hc => ?_) _
    rw [← Ret_zero]
    exact (hW w i hi j c hc).bd 0 ((X j).UUp' (X j).zeroU)
  · exact fun w i hi j c hc =>
      OO_diff (X j) (hW w i hi j c hc.1).A0
        ((X j).ballW (mem_closedBall_iff_norm.2 (hW w i hi j c hc.1).near))
  · exact fun w i hi j c hc l k => (rc_diff _ _ (hW w i hi j c hc.1).A0).const_mul _
  · exact fun w i hi j c hc h0 => zero_lemma A8 N8 (X j) hi hc.1 h0
  · exact fun w i hi j c hc => (hW w i hi j c hc.1).lt.le
  · intro w i hi j c hc
    have hr := hrc w i hi j c hc.1
    refine
      ⟨le_trans ?_ ((le_add_of_nonneg_right (hS₂ j)).trans (hSj j)),
        le_trans ?_ ((le_add_of_nonneg_left (hS₁ j)).trans (hSj j))⟩
    · refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_lam]
      have := hr k
      gcongr
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, norm_mul, norm_lam]
      have :=
        (norm_sub_le (rc (per T w i) k c) (tc (X j).h₀ k)).trans (add_le_add_left (hr k) _)
      gcongr
  · exact fun w i hi j c hc => hbd j w i hi c hc.1
  · intro w i hi j c hc hsm
    have h1 : (n j : ℝ) ≤ N := by exact_mod_cast hnN j
    obtain ⟨l, h2, h3, q, h4, h5, h6⟩ := hn j w i hi c hc.1 (hsm.trans_le (by gcongr))
    refine ⟨l, h2, ?_, q, h4, h5.trans h1, h6⟩
    have h7 := hclose l _ h3
    have hA := (hW w i hi l c (subset_closure h2)).A0
    simpa only [tc_hR (hp1 w i hi) (X l).E.openU (X l).E.bdd (X l).zeroU hA] using h7
  · exact fun η hη => small_lemma hb hD hθ hL A8 N8 hε hcov hη

end MLC.HC.One

namespace MLC.HC
variable {T : TuningData} {b D θ L : ℝ}

/-- `HC.Lit8'` gives its version at each class -/
lemma Lit8'.at (A8 : Lit8' T) (y : M) : One.Lit8At T y :=
  ⟨A8.lyu417 y, A8.lyu413, A8.mcm511, A8.renorm, fun w i hi => A8.trans w i hi y, A8.period⟩

/-- **[Jas26a, Section 8]**: the finitely many charts exist at every class. -/
theorem chartsAt' (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8' T) (N8 : New8 T b D θ) : ChartsAt T (Omega T L) := fun _ hy =>
  One.charts hb hD hθ hL (A8.at _) N8 hy

end MLC.HC
