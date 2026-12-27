/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuG
public import LeanPool.MandelbrotLocalConnectivity.WvV

/-!
# Waves, E6, part L: the far island

`Good.right` in the form of the hypotheses `hQc`, `hQW`, `hv`, `hR` of `index` (`MLC/WzI.lean`).

* `Fq`: the times in `[v, 1)` at which the leaf is in the far island;
* `leaf_par`: a leaf and its lift have the parameters `(0, 1)`; `Stg.leaf_pr`: the image of the
  leaf in the plane, at the times 0 and `t`;
* `Good.fq_cl`, `Good.fq_v`, `Good.fq_gap`: for all towers with little sets;
* **`Stg.far`**: the four hypotheses, for `Case2`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Fl
open MLC.Funnel MLC.Surf MLC.CanonProof MLC.Pw MLC.Tw

variable {p : ℕ} {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} {U : ℕ → Set ℂ}
  {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}

/-- the times after `v` at which the curve is in the island of `j` -/
def Fq (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs : ℕ → ℂ → ℂ) (t : ℕ) (j : ZMod p)
    (g : Cv) (v : ℝ) : Set ℝ :=
  {y | y ∈ Ioo (0 : ℝ) 1 ∧ v ≤ y ∧ g.γ y ∈ Isl U C fs t j}

lemma leaf_par {q F : ℂ → ℂ} {x : ℝ} {c g : Cv} (hc : Leaf q x c) (hg : Img F g c) :
    g.a = 0 ∧ g.b = 1 :=
  ⟨hg.1.trans hc.1, hg.2.1.trans hc.2.1⟩

namespace Good
variable {t : ℕ} {b : Arc P h} {Pt : ℂ → ℂ} {c g : Cv} {u v : ℝ}
  (G : Good U C fs is t b Pt c g u v) (ga : g.a = 0) (gb : g.b = 1)
include G ga gb

lemma fq_v (h1 : v < 1) : v ∈ Fq U C fs t b.f g v :=
  ⟨⟨by linarith [G.le_u, G.lt], h1⟩, le_rfl, G.at_v (gb ▸ h1)⟩

variable [NeZero p] (T : Tower p U C fs is) (H : Little U C L fs is)
include T H

omit G in
/-- the island is closed -/
lemma fq_cl {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h1 : s ∈ closure (Fq U C fs t b.f g v)) :
    s ∈ Fq U C fs t b.f g v :=
  by
  have hg : ContinuousAt g.γ s :=
    g.cont.continuousAt (isOpen_Ioo.mem_nhds (by rw [ga, gb]; exact hs))
  obtain ⟨x, x1, x2⟩ := mem_closure_iff_seq_limit.1 h1
  exact
    ⟨hs, ge_of_tendsto' x2 fun k => (x1 k).2.1,
      (isl_cpt T H t b.f).isClosed.mem_of_tendsto (hg.tendsto.comp x2)
        (Eventually.of_forall fun k => (x1 k).2.2)⟩

/--
**the gaps.** Between two visits of the island the curve has a lift to the strip that starts and
ends near the ideal interval of `b`
-/
theorem fq_gap (HP : Lifted U C L fs t b Pt) {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : y ∈ Ioo v 1)
    (hyQ : y ∉ Fq U C fs t b.f g v) :
    ∃ r r',
      y ∈ Ioo r r' ∧
        v ≤ r ∧
          r' ≤ 1 ∧
            r ∈ Fq U C fs t b.f g v ∧
              (r' < 1 → r' ∈ Fq U C fs t b.f g v) ∧
                Disjoint (Ioo r r') (Fq U C fs t b.f g v) ∧
                  ∃ w' : ℝ → ℂ,
                    ContinuousOn w' (Ioo r r') ∧
                      MapsTo w' (Ioo r r') (S (h b.e)) ∧
                        (∀ s ∈ Ioo r r', Pt (w' s) = g.γ s) ∧
                          (∀ᶠ s in 𝓝[>] r, w' s ∈ {z | z ∈ S (h b.e) ∧ (b.T z).im < ε}) ∧
                            ∀ᶠ s in 𝓝[<] r', w' s ∈ {z | z ∈ S (h b.e) ∧ (b.T z).im < ε} :=
  by
  have v0 : 0 < v := by linarith [G.le_u, G.lt]
  obtain ⟨r, r', h1, h2, h3, h4, h5, w, ⟨w1, w2, w3, w4⟩, w5⟩ :=
    G.right y (by rw [gb]; exact hy) fun h => hyQ ⟨⟨v0.trans hy.1, hy.2⟩, hy.1.le, h⟩
  rw [gb] at h3 h5
  have rr : r < r' := h1.1.trans h1.2
  have m : MapsTo (fun s => b.T' (w s)) (Ioo r r') (S (h b.e)) := fun s hs =>
    b.L.m' (w2 s hs)
  have e : ∀ s ∈ Ioo r r', b.T (b.T' (w s)) = w s := fun s hs => b.L.r _ (w2 s hs)
  refine
    ⟨r, r', h1, h2, h3, ⟨⟨by linarith, by linarith [h1.1, hy.2]⟩, h2, h4⟩, fun h =>
      ⟨⟨by linarith, h⟩, by linarith, h5 h⟩, disjoint_left.2 fun s hs hQ => ?_, _,
      b.L.d'.continuousOn.comp w1 w2, m, fun s hs => (w5 s hs).symm, ?_, ?_⟩
  · have h6 := (HP.maps (m hs)).2
    rw [← w5 s hs] at h6
    have h7 := hQ.2.2
    rw [isl_eq T H] at h7
    exact h6 (mem_iUnion.2 ⟨_, h7.2⟩)
  · filter_upwards [Ioo_mem_nhdsGT rr, w3.eventually (gt_mem_nhds hε)] with s hs h6
    exact ⟨m hs, by change (b.T (b.T' (w s))).im < ε; rw [e s hs]; exact h6⟩
  · filter_upwards [Ioo_mem_nhdsLT rr, w4.eventually (gt_mem_nhds hε)] with s hs h6
    exact ⟨m hs, by change (b.T (b.T' (w s))).im < ε; rw [e s hs]; exact h6⟩
end Good
end MLC.Fl

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg MLC.Pw

section far
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the immersions do not change the projection to the plane -/
lemma Stg.pr_is (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    ∀ (k : ℕ), ∀ z ∈ U k, pr 0 (ft is 0 k z) = pr k z
  | 0, _, _ => rfl
  | k + 1, z, hz => by
    have h1 := H.stage.little.imm k
    have h2 : is k z ∈ U k := h1.maps hz
    have h3 : ft is 0 (k + 1) z = ft is 0 k (is k z) := by rw [ft, zero_add]
    rw [h3, Stg.pr_is H k _ h2, H.stage.proj.pi k z hz]

/-- **the leaf in the plane**, seen at the time 0 and at the time `k` -/
lemma Stg.leaf_pr (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {k : ℕ} {Pt : ℂ → ℂ} {x' : ℝ} {c₁ g : Cv} {u v : ℝ}
    (hc : Leaf (fun w => P a.e (Φ w)) x' c₁) (G : Good U C fs is k a Pt c₁ g u v) :
    ∀ s ∈ Ioo (0 : ℝ) 1, pr 0 (P a.e (Φ (x' + s * I))) = pr k (g.γ s) := fun s hs =>
  by
  obtain ⟨ga, gb⟩ := leaf_par hc G.img
  have hs' : s ∈ Ioo g.a g.b := by rw [ga, gb]; exact hs
  rw [← H.pr_is k _ (G.inU s hs'), ← G.img.2.2 s hs', hc.2.2 s hs]

/-- the outer side of the flower is in the outer region of the obstacle -/
lemma Stg.ws_rgn (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) :
    Ws c l n t t' x i 1 ⊆
      Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 :=
  fun w hw =>
  by
  have h3 : w ∉ ry (Rb c) ((f c)^[i] (x 1)) (e1 l n t t' i 1) := fun h4 =>
    connectedComponentIn_subset _ _ hw
      (Or.inr
        (by
          rcases h4 with h4 | ⟨s, hs, h4⟩
          · exact Or.inl h4
          · exact Or.inr ⟨s, hs, by rw [MLC.Btt.Rb_per]; exact h4⟩))
  exact
    outside H.nst H.stage.one_le H.chn H.i_lt h1 h2 R (H.no_gs 1 (Or.inl hw))
      (fun h => h3 (Or.inl h)) (Or.inr h3)

/-- **the far island**: the hypotheses `hQc`, `hQW`, `hv`, `hR` of `index`, for `s = 1` -/
theorem Stg.far (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (1 * p) a Pt) {x' : ℝ} {c₁ g : Cv} {u v : ℝ}
    (hc : Leaf (fun w => P a.e (Φ w)) x' c₁) (G : Good U C fs is (1 * p) a Pt c₁ g u v)
    {kk : ℝ → ℂ} (hkk : ∀ s ∈ Ioo (0 : ℝ) 1, pr 0 (P a.e (kk s)) = pr (1 * p) (g.γ s))
    {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) :
    (∀ s ∈ Ioo (0 : ℝ) 1,
        s ∈ closure (Fq U C fs (1 * p) a.f g v) → s ∈ Fq U C fs (1 * p) a.f g v) ∧
      (∀ s ∈ Fq U C fs (1 * p) a.f g v,
          s ∈ Ioo (0 : ℝ) 1 ∧
            pr 0 (P a.e (kk s)) ∈
              Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1) ∧
        (v < 1 → v ∈ Fq U C fs (1 * p) a.f g v) ∧
          ∀ ε > 0,
            ∀ s ∈ Ioo v 1,
              s ∉ Fq U C fs (1 * p) a.f g v →
                ∃ r r',
                  s ∈ Ioo r r' ∧
                    v ≤ r ∧
                      r' ≤ 1 ∧
                        r ∈ Fq U C fs (1 * p) a.f g v ∧
                          (r' < 1 → r' ∈ Fq U C fs (1 * p) a.f g v) ∧
                            Disjoint (Ioo r r') (Fq U C fs (1 * p) a.f g v) ∧
                              ∃ w' : ℝ → ℂ,
                                ContinuousOn w' (Ioo r r') ∧
                                  MapsTo w' (Ioo r r') (S (h a.e)) ∧
                                    (∀ q ∈ Ioo r r',
                                        pr (1 * p) (Pt (w' q)) = pr 0 (P a.e (kk q))) ∧
                                      (∀ᶠ q in 𝓝[>] r,
                                          w' q ∈ {z | z ∈ S (h a.e) ∧ (a.T z).im < ε}) ∧
                                        ∀ᶠ q in 𝓝[<] r',
                                          w' q ∈ {z | z ∈ S (h a.e) ∧ (a.T z).im < ε} :=
  by
  have Z := H.stage
  obtain ⟨ga, gb⟩ := leaf_par hc G.img
  obtain ⟨i', i1, i2, i3⟩ := H.nb
  refine
    ⟨fun s hs h3 => Good.fq_cl ga gb Z.tower Z.little hs h3, fun s hs => ⟨hs.1, ?_⟩,
      G.fq_v ga gb, fun ε hε s hs hsQ => ?_⟩
  · rw [hkk s hs.1]
    exact H.ws_rgn h1 h2 R (i3 1 (H.isl_pet 1 i1 i2 (mem_image_of_mem _ hs.2.2)))
  · obtain ⟨r, r', k1, k2, k3, k4, k5, k6, w', k7, k8, k9, k10⟩ :=
      G.fq_gap ga gb Z.tower Z.little HP hε hs hsQ
    exact
      ⟨r, r', k1, k2, k3, k4, k5, k6, w', k7, k8, fun q hq => by
        rw [k9 q hq, hkk q ⟨k4.1.1.trans hq.1, hq.2.trans_le k3⟩], k10⟩
end far

end MLC.Wv
