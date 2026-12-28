/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatChart
public import LeanPool.MandelbrotLocalConnectivity.AreaMap
public import LeanPool.MandelbrotLocalConnectivity.Identity

/-! # `SatCore` for every satellite component

`SatTree p ψ`: `ψ` is the multiplier chart of the main cardioid or of a component obtained from it
by attaching satellites. `exists_core`: if the charts of all
these components extend to a disk of a fixed radius around the root (Theorem A.1), then
`AMap.SatCore` holds for each of them, with fixed constants. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.SatFam
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.Quad MLC.SatChart

/-! ## One attaching step -/

/--
**[Jas26b, Theorem A.1]**: the chart of every satellite component extends univalently to a disk of
absolute radius about the root. NEW, PROVED where used (`exists_rootExt`).
-/
def RootExt (r₁ : ℝ) : Prop :=
  ∀ (p q : ℕ) [NeZero (p * q)] (ξ : ℂ) (Ψ ψ' : ℂ → ℂ),
    2 ≤ q →
      IsPrimitiveRoot ξ q →
        AnalyticAt ℂ Ψ ξ →
          deriv Ψ ξ ≠ 0 → FinOrb.Good Ψ p ξ → Attached p q (Ψ ξ) ψ' → ExtAt ψ' 1 r₁

section attach
variable {κ : ℝ} {Ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ}

lemma ne_one_of_prim (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) : ξ ≠ 1 := fun h => by
  have := hξ.unique (h ▸ IsPrimitiveRoot.one); omega

lemma deriv_ne (hκ : 0 < κ) (h : Chart.IsChart' κ Ψ) (h1 : ‖ξ‖ = 1) (h2 : ξ ≠ 1) :
    deriv Ψ ξ ≠ 0 := by
  rcases h with h | rfl
  · refine
      Koebe.deriv_ne_zero_of_injOn isOpen_ball (h.diff.mono ?_) (h.inj_circle ξ h1)
        (mem_ball_self hκ)
    exact ball_subset_ball' (by rw [dist_zero_right, h1]; linarith)
  · rw [Chart.cardioid_deriv]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm h2)) two_ne_zero

/-- what is needed of the parent at `ξ` -/
lemma parent_data (hκ : 0 < κ) (h : Comp κ Ψ p) (hq : 2 ≤ q) (hξ : IsPrimitiveRoot ξ q) :
    ‖ξ‖ = 1 ∧ AnalyticAt ℂ Ψ ξ ∧ deriv Ψ ξ ≠ 0 ∧ FinOrb.Good Ψ p ξ :=
  by
  have h1 : ‖ξ‖ = 1 := hξ.norm'_eq_one (by omega)
  have h2 := ne_one_of_prim hq hξ
  exact
    ⟨h1, h.analytic (by rw [h1]; linarith), deriv_ne hκ h.chart h1 h2,
      h.continues hκ (by rw [h1]; linarith) h2⟩

/-- the vertices: the cycle of the parent, continued over the whole component -/
theorem exists_vertices (hP : LeauFatou) [NeZero (p * q)] (hq : 2 ≤ q)
    (hξ : IsPrimitiveRoot ξ q) (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0)
    (hG : FinOrb.Good Ψ p ξ) {ψ : ℂ → ℂ} (hA : Attached p q (Ψ ξ) ψ) :
    ∃ V : ℂ → ℂ,
      Branch ψ p (ball 0 1) V ∧
        Tendsto (fun μ => m p (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ) ∧
          ∀ᶠ μ in 𝓝[ball 0 1] 1, Ψ (m p (ψ μ) (V μ)) = ψ μ :=
  by
  have hq0 : 0 < q := by omega
  obtain ⟨α, ζ, M, N⟩ := hP.newCycle hq hξ hΨ hG
  obtain ⟨g, hg, hg1, -, hgm, hmg⟩ := N.exists_inv hq0 hξ
  have hgt : Tendsto g (𝓝 1) (𝓝 ξ) := by have := hg.continuousAt.tendsto; rwa [hg1] at this
  have hp : 0 < p := N.α_cyc.self_of_nhds.pos
  have e1 := N.germ hP hq hξ hΨ hdΨ hg hg1 hgm hmg hA
  have e3 : ∀ᶠ l in 𝓝 (1 : ℂ), DifferentiableAt ℂ (fun l => α (g l)) l :=
    by
    have : AnalyticAt ℂ (fun l => α (g l)) 1 :=
      AnalyticAt.comp (g := α) (f := g) (by rw [hg1]; exact N.α_an) hg
    exact this.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r, hr, H⟩ :=
    Metric.eventually_nhds_iff_ball.1 (e1.and ((hgt.eventually N.α_cyc).and e3))
  have hψ := hA.chart.diff
  have hatt : ∀ μ ∈ ball (0 : ℂ) 1, ∃ w, IsCycle (ψ μ) (p * q) w μ := fun μ hμ =>
    by
    obtain ⟨B, hB⟩ := hA.chart.mult μ hμ
    have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩
  have hm : ∀ μ ∈ ball (0 : ℂ) 1, ∀ z, (f (ψ μ))^[p] z = z → m p (ψ μ) z ≠ 1 :=
    fun μ hμ z hz => by
    obtain ⟨w, hw⟩ := hatt μ hμ
    exact Ident.attr_mult_ne_one hP hw (mem_ball_zero_iff.1 hμ) hp hz
  set S := ball (0 : ℂ) 1 ∩ ball 1 r
  have hS : IsOpen S := isOpen_ball.inter isOpen_ball
  have hcy : ∀ μ ∈ S, IsCycle (ψ μ) p (α (g μ)) (g μ) := fun μ hμ =>
    by
    obtain ⟨a1, a2, -⟩ := H μ hμ.2
    rw [a1 hμ.1]; exact a2
  have hSn : S ∈ 𝓝[ball (0 : ℂ) 1] 1 := inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  obtain ⟨b, hb⟩ := (nebot_disk).nonempty_of_mem hSn
  obtain ⟨V, hV, hVb⟩ := Ident.cont_disk hp hψ hm (mem_ball_zero_iff.1 hb.1) (hcy b hb).per
  have heq : EqOn V (fun l => α (g l)) S := by
    refine
      Root.unique hS ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        (hψ.mono inter_subset_left) (hV.root.mono inter_subset_left)
        ⟨fun μ hμ => (H μ hμ.2).2.2.differentiableWithinAt, fun μ hμ => (hcy μ hμ).fix⟩ hb
        hVb (hm b hb.1 _ (hV.root.fix b hb.1))
  have hmu : ∀ μ ∈ S, m p (ψ μ) (V μ) = g μ := fun μ hμ => by
    rw [heq hμ]
    exact (hcy μ hμ).mult
  refine ⟨V, hV, (hgt.mono_left nhdsWithin_le_nhds).congr' ?_, ?_⟩
  · filter_upwards [hSn] with μ hμ using (hmu μ hμ).symm
  · filter_upwards [hSn] with μ hμ
    rw [hmu μ hμ]; exact ((H μ hμ.2).1 hμ.1).symm

/-- value and derivative at the root of any extension of the chart of an attached component
-/
theorem root_values (hP : LeauFatou) (hκ : 0 < κ) [NeZero (p * q)] (hq : 2 ≤ q)
    (hξ : IsPrimitiveRoot ξ q) (hΨ : AnalyticAt ℂ Ψ ξ) (hdΨ : deriv Ψ ξ ≠ 0)
    (hG : FinOrb.Good Ψ p ξ) {ψ' ψ : ℂ → ℂ} (hA : Attached p q (Ψ ξ) ψ')
    (hE : EqOn ψ ψ' (ball 0 1)) (hψ : DifferentiableOn ℂ ψ (ball 0 (1 + κ))) :
    ψ 1 = Ψ ξ ∧ deriv ψ 1 = -(ξ * deriv Ψ ξ) / q ^ 2 :=
  by
  obtain ⟨Z, M, F, r, h⟩ := prop_A_9_core hP hq hξ hΨ hdΨ hG hA
  set ρ := min 1 (min r κ)
  have hρ : 0 < ρ := lt_min one_pos (lt_min h.pos hκ)
  have h1 : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : ρ ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  have hs : ball (0 : ℂ) 1 ∪ ball 1 ρ ⊆ ball 0 (1 + κ) :=
    union_subset (ball_subset_ball (by linarith))
      (ball_subset_ball' (by rw [dist_zero_right, norm_one]; linarith))
  have h3 :=
    agree (ξ := 1) (ξ' := 1) hρ (min_le_left _ _) norm_one (by simpa using hρ) (hψ.mono hs)
      hE (h.diff.mono (union_subset_union_right _ (ball_subset_ball h1))) h.ext
  have h4 : ψ =ᶠ[𝓝 1] F := by
    filter_upwards [ball_mem_nhds (1 : ℂ) hρ] with z hz using h3 ⟨hz, hz⟩
  exact ⟨h4.eq_of_nhds.trans h.root, h4.deriv_eq.trans h.deriv_one.deriv⟩

end attach

/-- the parts of the attaching step without Lemma 4.1 -/
structure Step (κ : ℝ) (Ψ : ℂ → ℂ) (p q : ℕ) [NeZero (p * q)] (ξ : ℂ) (ψ V : ℂ → ℂ) : Prop where
  att : Attached p q (Ψ ξ) ψ
  chart : Chart.IsChart κ ψ
  comp : Comp κ ψ (q * p)
  root : ψ 1 = Ψ ξ
  der : deriv ψ 1 = -(ξ * deriv Ψ ξ) / q ^ 2
  branch : Branch ψ p (ball 0 1) V
  lim : Tendsto (fun μ => m p (ψ μ) (V μ)) (𝓝[ball 0 1] 1) (𝓝 ξ)
  inv : ∀ᶠ μ in 𝓝[ball 0 1] 1, Ψ (m p (ψ μ) (V μ)) = ψ μ

theorem exists_step (hU : Cusp.Uniformization) (hS : Near.Schottky) (hP : LeauFatou)
    (hDH : Quad.Charts) {r₁ : ℝ} (hr₁ : 0 < r₁) (hA : RootExt r₁) :
    ∃ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ (p : ℕ) (Ψ : ℂ → ℂ),
        Comp κ Ψ p →
          ∀ (q : ℕ) [NeZero (p * q)] (ξ : ℂ),
            2 ≤ q → IsPrimitiveRoot ξ q → ∃ ψ V, Step κ Ψ p q ξ ψ V :=
  by
  obtain ⟨κ, hκ, H⟩ := theorem_2_1 hU hS hr₁
  refine ⟨κ, hκ, fun p Ψ h q _ ξ hq hξ => ?_⟩
  obtain ⟨-, hΨ, hdΨ, hG⟩ := parent_data hκ.1 h hq hξ
  obtain ⟨ψ', hψ'⟩ := (exists_attached hP hDH hq hξ hΨ hdΨ hG).1
  obtain ⟨ψ, hE, hc⟩ := H (p * q) ψ' hψ'.chart (hA p q ξ Ψ ψ' hq hξ hΨ hdΨ hG hψ')
  have hatt : Attached p q (Ψ ξ) ψ :=
    by
    refine
      ⟨⟨hψ'.chart.diff.congr hE, hc.inj, fun l hl => by
          rw [hE hl]
          exact hψ'.chart.mult l hl⟩,
        ?_⟩
    have : ψ' =ᶠ[𝓝[ball (0 : ℂ) 1] 1] ψ := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hE hz).symm
    exact (this.mapClusterPt_iff).1 hψ'.root
  obtain ⟨V, h1, h2, h3⟩ := exists_vertices hP hq hξ hΨ hdΨ hG hatt
  obtain ⟨h4, h5⟩ := root_values hP hκ.1 hq hξ hΨ hdΨ hG hatt (fun _ _ => rfl) hc.diff
  refine ⟨ψ, V, hatt, hc, ⟨.inl hc, fun μ hμ => ?_⟩, h4, h5, h1, h2, h3⟩
  obtain ⟨B, hB⟩ := hatt.chart.mult μ (mem_ball_zero_iff.2 hμ)
  have := isCycle_of_cycle B 0; rw [hB] at this
  rw [mul_comm]; exact ⟨_, this⟩

/--
**`SatCore` for every component attached to a component with a chart.** The only NEW hypothesis is
`RootExt`, [Jas26b, Theorem A.1].
-/
theorem exists_core (hU : Cusp.Uniformization) (hU' : CuspUniformization)
    (hGB : GaussBonnet) (hS : Near.Schottky) (hP : LeauFatou) (hDH : Quad.Charts) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hA : RootExt r₁) :
    ∃ κ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ εF : ℝ,
        0 < εF ∧
          εF ≤ κ ∧
            ∀ (p : ℕ) (Ψ : ℂ → ℂ),
              Comp κ Ψ p →
                ∀ (q : ℕ) [NeZero (p * q)] (ξ : ℂ),
                  2 ≤ q →
                    IsPrimitiveRoot ξ q →
                      ∃ ψ V, Step κ Ψ p q ξ ψ V ∧ SatCore κ εF Ψ ψ p q ξ V :=
  by
  obtain ⟨κ, hκ, H⟩ := exists_step hU hS hP hDH hr₁ hA
  obtain ⟨ε, cs, hε, hεκ, -, -, H4⟩ := section_4 hU' hGB hκ
  refine ⟨κ, hκ, ε / 4, by positivity, by linarith [hκ.1], fun p Ψ h q _ ξ hq hξ => ?_⟩
  obtain ⟨ψ, V, S⟩ := H p Ψ h q ξ hq hξ
  refine
    ⟨ψ, V, S, h.chart, S.chart, h.n_pos, hq, hξ, S.root, S.der, fun μ hμ => ?_,
      fun μ hμ h0 i j hij hj he => ?_, S.branch, S.lim, S.inv, fun r η hr hη => ?_⟩
  · obtain ⟨z, hz⟩ := S.comp.att μ hμ
    exact ⟨z, hz.per, hz.mult⟩
  · have h1 := ((H4 ψ (q * p) S.comp).1 2 μ le_rfl (by norm_num; linarith)).2.1 h0
    exact hij.ne (h1 (mem_Iic.2 (by omega)) (mem_Iic.2 hj) he)
  · have : NeZero (q * p * r) := ⟨mul_ne_zero S.comp.n_pos.ne' (by omega)⟩
    obtain ⟨ψ', V', S'⟩ := H (q * p) ψ S.comp r η hr hη
    refine ⟨ψ', S'.chart, S'.root, S'.der, fun μ hμ => ?_⟩
    obtain ⟨z, hz⟩ := S'.comp.att μ hμ
    exact ⟨z, hz.per, hz.mult⟩

end MLC.SatFam
