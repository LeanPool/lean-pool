/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverJ
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimD

/-! ## 24. Passages through islands -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)

section Rel
variable {X : Type} [TopologicalSpace X] {S Q : Set X}

lemma Hom.join {x y z : X} {a b a' b' : unitInterval → X} (h : Hom S { x } { y } a b)
    (h' : Hom S { y } { z } a' b') : Hom S { x } { z } (SCov.join a a') (SCov.join b b') :=
  by
  obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := h.exists_map
  obtain ⟨F', l1, l2, l3, l4, l5, l6⟩ := h'.exists_map
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  let H : unitInterval × unitInterval → X := fun q =>
    SCov.join (fun y => F (q.1, y)) (fun y => F' (q.1, y)) q.2
  have hH : Continuous H :=
    by
    have c1 : Continuous fun q : unitInterval × unitInterval => F (q.1, pr (2 * q.2)) :=
      k1.comp (by fun_prop)
    have c2 :
      Continuous fun q : unitInterval × unitInterval => F' (q.1, pr (2 * q.2 - 1)) :=
      l1.comp (by fun_prop)
    refine
      Continuous.if_le (α := ℝ) (f := fun q : unitInterval × unitInterval => (q.2 : ℝ))
        (g := fun _ => 1 / 2) c1 c2 (by fun_prop) (by fun_prop) ?_
    intro q hq
    have e1 : pr (2 * q.2) = 1 := by rw [hq]; simp [pr]
    have e2 : pr (2 * q.2 - 1) = 0 := by rw [hq]; simp [pr]
    change F (q.1, pr (2 * q.2)) = F' (q.1, pr (2 * q.2 - 1))
    rw [e1, e2, k4 q.1, l3 q.1]
  have e :=
    Hom.of_map (S := S) (B := { x }) (B' := { z }) hH
      (fun q => join_mem (fun _ => k2 _) (fun _ => l2 _) _)
      (fun s => by change SCov.join _ _ 0 ∈ _; rw [join_zero]; exact k3 s)
      (fun s => by change SCov.join _ _ 1 ∈ _; rw [join_one]; exact l4 s)
  have e1 : (fun y => H (0, y)) = SCov.join a a' := by
    funext y; change SCov.join _ _ y = _; congr 1; exacts [funext k5, funext l5]
  have e2 : (fun y => H (1, y)) = SCov.join b b' := by
    funext y
    change SCov.join _ _ y = _
    congr 1
    exacts [funext k6, funext l6]
  rwa [e1, e2] at e

lemma Hom.pt {x y : X} {a b : unitInterval → X} (h : Hom S { x } { y } a b) :
    a 0 = x ∧ a 1 = y ∧ b 0 = x ∧ b 1 = y :=
  by
  obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := h.exists_map
  exact ⟨k5 0 ▸ k3 0, k5 1 ▸ k4 0, k6 0 ▸ k3 1, k6 1 ▸ k4 1⟩

/-- the subpath over `[p, q]` can be pushed into `Q`, inside `S` -/
def Rl (S Q : Set X) (γ : ℝ → X) (p q : ℝ) : Prop :=
  ∃ b : unitInterval → X, Continuous b ∧ (∀ y, b y ∈ Q) ∧ Hom S {b 0} {b 1} b (cut γ p q)

variable {γ : ℝ → X} {I : Set ℝ}

lemma seg_mem (hI : Convex ℝ I) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (s : unitInterval) :
    p + s * (q - p) ∈ I :=
  by
  have := hI hp hq (a := 1 - s) (b := s) (by linarith [s.property.2]) s.property.1 (by ring)
  convert this using 1; simp only [smul_eq_mul]; ring

lemma Rl.symm {p q : ℝ} (h : Rl S Q γ p q) : Rl S Q γ q p := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨b ∘ unitInterval.symm, by fun_prop, fun y => h2 _, ?_⟩
  have e : cut γ q p = cut γ p q ∘ unitInterval.symm := by
    funext s; simp only [cut, comp_apply, unitInterval.coe_symm_eq]; congr 1; ring
  rw [e]
  simpa using h3.flip

lemma Rl.trans (hI : Convex ℝ I) (hγ : ContinuousOn γ I) (hS : MapsTo γ I S) {p q r : ℝ}
    (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I) (h : Rl S Q γ p q) (h' : Rl S Q γ q r) :
    Rl S Q γ p r := by
  obtain ⟨b, h1, h2, h3⟩ := h
  obtain ⟨b', h1', h2', h3'⟩ := h'
  obtain ⟨-, -, e1, e2⟩ := h3.pt
  obtain ⟨-, -, e3, e4⟩ := h3'.pt
  have hj : b 1 = b' 0 := by rw [← e2, ← e3]; simp
  rw [← hj] at h3'
  refine ⟨SCov.join b b', join_cont h1 h1' hj, join_mem h2 h2', ?_⟩
  rw [join_zero, join_one]
  refine (h3.join h3').trans ?_
  let P : ℝ → ℝ → unitInterval → ℝ := fun p q s => p + s * (q - p)
  have e : ∀ p q, SCov.cut γ p q = γ ∘ P p q := fun p q => rfl
  have hP : ∀ p q, Continuous (P p q) := fun p q => by fun_prop
  have hj : P p q 1 = P q r 0 := by simp [P]
  have h4 :=
    hom_convex hI hγ hS (p := SCov.join (P p q) (P q r)) (q := P p r)
      (join_cont (hP _ _) (hP _ _) hj) (hP _ _)
      (join_mem (fun y => seg_mem hI hp hq y) fun y => seg_mem hI hq hr y)
      (fun y => seg_mem hI hp hr y) (by simp [join_zero, P]) (by simp [join_one, P])
  rw [join_comp, ← e, ← e, ← e] at h4
  have e5 : P p r 0 = p := by simp [P]
  have e6 : P p r 1 = r := by simp [P]
  have e7 : SCov.join (P p q) (P q r) 0 = p := by simp [join_zero, P]
  have e8 : SCov.join (P p q) (P q r) 1 = r := by simp [join_one, P]
  rw [e7, e8] at h4
  have e9 : b 0 = γ p := by rw [← e1]; simp
  have e10 : b' 1 = γ r := by rw [← e4]; simp
  rw [e9, e10]; exact h4

lemma Rl.of (hI : Convex ℝ I) (hγ : ContinuousOn γ I) (hS : MapsTo γ I S) {p q : ℝ}
    (hp : p ∈ I) (hq : q ∈ I) (h : ∀ s, cut γ p q s ∈ Q) : Rl S Q γ p q :=
  by
  have hc : Continuous (cut γ p q) := hγ.comp_continuous (by fun_prop) (seg_mem hI hp hq)
  exact ⟨_, hc, h, Hom.refl hc (fun s => hS (seg_mem hI hp hq s)) rfl rfl⟩
end Rel

namespace Geo
variable {ι X Isl : Type} [TopologicalSpace X] (Y : Geo ι X Isl)

/-- all closed thin disks -/
def VV : Set ℂ := ⋃ i, Y.Vb Y.t i

lemma VV_closed : IsClosed Y.VV :=
  have := Y.finι;
  isClosed_iUnion_of_finite fun i => Y.Vb_closed Y.t_pos Y.t_pos' i

lemma mem_VV {x : X} : Y.G x ∈ Y.VV ↔ ∃ I, x ∈ Y.arch.isle I := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨I, rfl, h2⟩ := Y.ile_at i x (Y.Vb_W Y.t_lt' i hi)
    exact ⟨I, h2, hi⟩
  · rintro ⟨I, h1, h2⟩; exact mem_iUnion.2 ⟨_, h2⟩

lemma S0_free {x : X} (h1 : Y.G x ∈ Y.U) (h2 : Y.G x ∉ Y.VV) : x ∈ Y.arch.S ∅ :=
  Y.S0_iff.2 ⟨h1, fun i h => h2 (mem_iUnion.2 ⟨i, Y.V_Vb i h⟩)⟩

/-- an end of a free path is in `Σ°` -/
lemma S0_lim {x : X} (h1 : Y.G x ∈ Y.U) {l : Filter ℝ} [l.NeBot] {γ : ℝ → X}
    (h : Tendsto γ l (𝓝 x)) (h2 : ∀ᶠ y in l, Y.G (γ y) ∉ Y.VV) : x ∈ Y.arch.S ∅ :=
  by
  refine Y.S0_iff.2 ⟨h1, fun i hi => ?_⟩
  have h3 :=
    ((Y.cont.tendsto x).comp h).eventually_mem ((Y.V_open Y.t_pos Y.t_pos' i).mem_nhds hi)
  obtain ⟨y, h4, h5⟩ := (h2.and h3).exists
  exact h4 (mem_iUnion.2 ⟨i, Y.V_Vb i h5⟩)

/--
**A passage through an island**: a path with only trivial excursions meets one island only, and
can be pushed into it.
-/
theorem passage {γ : ℝ → X} {u v : ℝ} (huv : u ≤ v) (hγ : ContinuousOn γ (Icc u v))
    (hU : ∀ y ∈ Icc u v, Y.G (γ y) ∈ Y.U) {J : Isl} (hu : γ u ∈ Y.arch.isle J)
    (hv : Y.G (γ v) ∈ Y.VV)
    (hex :
      ∀ c d,
        u ≤ c →
          c < d →
            d ≤ v →
              Y.G (γ c) ∈ Y.VV →
                Y.G (γ d) ∈ Y.VV →
                  (∀ y ∈ Ioo c d, Y.G (γ y) ∉ Y.VV) →
                    ∃ i φ ψ,
                      Y.Lf i φ ∧
                        ContinuousOn ψ (Icc c d) ∧
                          (∀ y ∈ Icc c d, ψ y ∈ S (Y.h i) ∧ φ (ψ y) = γ y) ∧
                            (ψ c).im = Y.t ∧ (ψ d).im = Y.t) :
    (∀ y ∈ Icc u v, ∀ I, γ y ∈ Y.arch.isle I → I = J) ∧
      Rl (Y.arch.S { J }) (Y.ile J) γ u v :=
  by
  have hGγ : ContinuousOn (fun y => Y.G (γ y)) (Icc u v) := Y.cont.comp_continuousOn hγ
  let E : Set ℝ := Icc u v ∩ (fun y => Y.G (γ y)) ⁻¹' Y.VV
  have hE : IsCompact E :=
    isCompact_Icc.of_isClosed_subset
      (hGγ.preimage_isClosed_of_isClosed isClosed_Icc Y.VV_closed) inter_subset_left
  have huE : u ∈ E := ⟨⟨le_rfl, huv⟩, Y.mem_VV.2 ⟨J, hu⟩⟩
  have near : ∀ y ∈ E, ∀ I, γ y ∈ Y.arch.isle I → ∀ᶠ z in 𝓝[Icc u v] y, γ z ∈ Y.ile I :=
    fun y hy I hI => (hγ y hy.1).eventually_mem ((Y.ile_open I).mem_nhds hI.1)
  have hEl : ∀ y, 𝓝[E] y ≤ 𝓝[Icc u v] y := fun y => nhdsWithin_mono _ inter_subset_left
  have gap :
    ∀ c d,
      u ≤ c →
        d ≤ v →
          Surf.Gap E c d →
            ∃ I,
              γ c ∈ Y.ile I ∧
                γ d ∈ Y.ile I ∧
                  ∃ b : unitInterval → X,
                    Continuous b ∧
                      (∀ y, b y ∈ Y.ile I) ∧ Hom (Y.arch.S ∅) {b 0} {b 1} b (cut γ c d) :=
    by
    rintro c d huc hdv ⟨hc, hd, hcd, hfr⟩
    have hfr' : ∀ y ∈ Ioo c d, Y.G (γ y) ∉ Y.VV := fun y hy h =>
      hfr y hy ⟨⟨huc.trans hy.1.le, hy.2.le.trans hdv⟩, h⟩
    obtain ⟨i, φ, ψ, h1, h2, h3, h4, h5⟩ := hex c d huc hcd hdv hc.2 hd.2 hfr'
    obtain ⟨I, hI, hI'⟩ := h1.isl
    have hc' : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
    have hd' : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
    have e : φ ∘ cut ψ c d = cut γ c d := by funext s; exact (h3 _ (cut_mem hcd.le s)).2
    have hcI : γ c ∈ Y.ile I := by rw [← (h3 c hc').2]; exact hI' _ (Y.line_S h4)
    refine ⟨I, hcI, by rw [← (h3 d hd').2]; exact hI' _ (Y.line_S h5), ?_⟩
    have hS0 : ∀ s, φ (cut ψ c d s) ∈ Y.arch.S ∅ := fun s =>
      by
      rcases unit_cases s with rfl | rfl | hs
      · rw [cut_zero]; exact (Y.lf_S0 h1 (Y.line_S h4)).2 h4.ge
      · rw [cut_one]; exact (Y.lf_S0 h1 (Y.line_S h5)).2 h5.ge
      · have h6 := cut_mem' hcd hs
        change φ (ψ _) ∈ _
        rw [(h3 _ (Ioo_subset_Icc_self h6)).2]
        exact Y.S0_free (hU _ ⟨huc.trans h6.1.le, h6.2.le.trans hdv⟩) (hfr' _ h6)
    obtain ⟨b, b1, b2, b3⟩ :=
      h1.exc (cut_cont hcd.le h2) (fun s => (h3 _ (cut_mem hcd.le s)).1) hS0
        (by simpa using h4) (by simpa using h5) (I := I) (by simpa [(h3 c hc').2] using hcI)
    rw [e] at b3;
    exact
      ⟨b, b1, b2, b3⟩
        -- one island only
  have A : ∀ y ∈ E, γ y ∈ Y.arch.isle J :=
    by
    intro y hy
    have h1 : ∀ y ∈ E, ∀ I, γ y ∈ Y.ile I → {K | γ y ∈ Y.arch.isle K} = { I } :=
      fun y hy I hI => by
      obtain ⟨K, hK⟩ := Y.mem_VV.1 hy.2
      obtain rfl := Y.ile_disj _ _ _ hI hK.1
      exact
        Subset.antisymm (fun K' hK' => Y.arch.disj _ _ _ hK' hK) (by rintro _ rfl; exact hK)
    have h2 :=
      Surf.const_of_gaps hE (δ := fun y => {K | γ y ∈ Y.arch.isle K})
        (fun y hy => by
          obtain ⟨I, hI⟩ := Y.mem_VV.1 hy.2
          filter_upwards [hEl y (near y hy I hI), self_mem_nhdsWithin] with z hz hz'
          rw [h1 z hz' I hz, h1 y hy I hI.1])
        huE hy hy.1.1
        (fun c d hc hd hG =>
          by
          obtain ⟨I, h3, h4, -⟩ := gap c d hc (hd.trans hy.1.2) hG
          show {K | _} = {K | _}
          rw [h1 c hG.1 I h3, h1 d hG.2.1 I h4])
    have h3 : J ∈ {K | γ u ∈ Y.arch.isle K} := hu
    rw [show {K | γ u ∈ Y.arch.isle K} = {K | γ y ∈ Y.arch.isle K} from h2] at h3; exact h3
  have A' : ∀ y ∈ Icc u v, ∀ I, γ y ∈ Y.arch.isle I → I = J := fun y hy I hI =>
    Y.arch.disj _ _ _ hI (A y ⟨hy, Y.mem_VV.2 ⟨I, hI⟩⟩)
  refine ⟨A', ?_⟩
  have hS : MapsTo γ (Icc u v) (Y.arch.S { J }) := fun y hy =>
    Y.S_iff.2 ⟨hU y hy, fun I hI h1 h2 => hI (A' y hy I ⟨h1, Y.V_Vb _ h2⟩)⟩
  have hI : Convex ℝ (Icc u v) := convex_Icc u v
  have huI : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hvE : v ∈ E := ⟨⟨huv, le_rfl⟩, hv⟩
  have h0 : Rl (Y.arch.S { J }) (Y.ile J) γ u u :=
    Rl.of hI hγ hS huI huI fun s => by simpa [cut] using hu.1
  have h2 :=
    Surf.const_of_gaps hE (δ := fun y => Rl (Y.arch.S { J }) (Y.ile J) γ u y)
      (fun y hy =>
        by
        obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (near y hy J (A y hy))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hε),
          self_mem_nhdsWithin] with z hz hz'
        have h4 : Rl (Y.arch.S { J }) (Y.ile J) γ y z :=
          Rl.of hI hγ hS hy.1 hz'.1 fun s =>
            h3
              ⟨seg_mem (convex_ball y ε) (Metric.mem_ball_self hε) hz s,
                seg_mem hI hy.1 hz'.1 s⟩
        exact
          propext
            ⟨fun h => h.trans hI hγ hS huI hz'.1 hy.1 h4.symm, fun h =>
              h.trans hI hγ hS huI hy.1 hz'.1 h4⟩)
      huE hvE huv
      (fun c d hc hd hG =>
        by
        obtain ⟨I, h3, h4, b, b1, b2, b3⟩ := gap c d hc hd hG
        obtain rfl := Y.ile_disj _ _ _ h3 (A c hG.1).1
        have h4 : Rl (Y.arch.S { I }) (Y.ile I) γ c d :=
          ⟨b, b1, b2, b3.mono (Y.arch.S_mono (empty_subset _)) subset_rfl subset_rfl⟩
        exact
          propext
            ⟨fun h => h.trans hI hγ hS huI hG.1.1 hG.2.1.1 h4, fun h =>
              h.trans hI hγ hS huI hG.2.1.1 hG.1.1 h4.symm⟩)
  exact
    (show Rl (Y.arch.S { J }) (Y.ile J) γ u u = Rl (Y.arch.S { J }) (Y.ile J) γ u v from
        h2) ▸
      h0

end Geo
end MLC.SCov
