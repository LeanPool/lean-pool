/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuH
public import LeanPool.MandelbrotLocalConnectivity.WvW

/-!
# Waves, E6: the curves of the two `Gap`s in the region outside the obstacle

`SS = f^i (Ob … (l+1) 0)`, `X₂` = the angles of a side of `SS`, `Rgn … (X₂.2 - 1) X₂.1` = the
region outside its two rays, as in `Case2`.

* `Stg.off_ss`: the projections of the strip miss `SS` at the times 0 and 1.
* **`Stg.gap_zero`**, **`Stg.gap_one`**: the curve of the `Gap` of the time 0 is in this region or
  on the ray `X₂.1`, that of the time 1 is in the region; both start at the mark `a₀` and come
  arbitrarily near to the far end of the class (`c0` … `c1N` of `index`).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg

section stage7
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the projections miss the obstacle, at the times 0 and 1 -/
lemma Stg.off_ss (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    (∀ z ∈ S (h a.e), pr 0 (P a.e z) ∉ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0) ∧
      ∀ Pt,
        Lifted U C L fs (1 * p) a Pt →
          ∀ z ∈ S (h a.e), pr (1 * p) (Pt z) ∉ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0 :=
  by
  have A := Sd.ac_of (H.stage.tower.holes 0) H.cov a.e
  have h0 : ∀ z ∈ S (h a.e), pr 0 (P a.e z) ∉ Bsh c (n l) (n (l + 1)) (i + 1) :=
    fun z hz h1 => (A.maps hz).2 (mem_iUnion.2 ⟨_, (H.fl (A.maps hz).1).2 h1⟩)
  refine
    ⟨fun z hz h1 => h0 z hz (ss_flower H.nst H.stage.one_le H.chn H.i_lt h1),
      fun Pt HP z hz h1 => h0 z hz ?_⟩
  rw [← H.pt_eq HP hz]
  exact (ss_isl H.nst H.stage.one_le H.chn H.i_lt h1).2

omit [NeZero p] in
/-- a curve of the class comes near to its far end -/
lemma thr_fin {g : ℝ → ℂ} (T : Thr a g 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ Ioo (0 : ℝ) 1, g v ∈ {z | z ∈ S (h a.e) ∧ (a.T z).im < ε} :=
  by
  obtain ⟨v, hv, hv'⟩ :=
    ((show ∀ᶠ v in 𝓝[<] (1 : ℝ), v ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and
        (T.2.2.2.eventually (gt_mem_nhds hε))).exists
  exact ⟨v, hv, T.2.1 v hv, hv'⟩

variable {X₂ : ℝ × ℝ} {z z' : ℂ}

/-- **the curve of the `Gap` of the time 0** -/
theorem Stg.gap_zero (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1)))
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) {a₀ : ℝ}
    (G0 : Gap c n t t' x l i a (pr 0) (P a.e) 1 a₀) :
    ∃ g₀ : ℝ → ℂ,
      ContinuousOn g₀ (Ioo 0 1) ∧
        MapsTo g₀ (Ioo 0 1) (S (h a.e)) ∧
          (∀ v ∈ Ioo (0 : ℝ) 1,
              pr 0 (P a.e (g₀ v)) ∈
                  Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 ∨
                ∃ s > 0, pr 0 (P a.e (g₀ v)) = Rb c X₂.1 s) ∧
            Tendsto g₀ (𝓝[>] 0) (𝓝 (a₀ : ℂ)) ∧
              ∀ ε > 0, ∃ v ∈ Ioo (0 : ℝ) 1, g₀ v ∈ {z | z ∈ S (h a.e) ∧ (a.T z).im < ε} :=
  by
  have hl := H.stage.one_le
  obtain ⟨-, g₀, T, a1, a2⟩ := G0
  exact
    ⟨g₀, T.1, T.2.1, fun v hv =>
      off_out H.nst hl H.chn H.i_lt h1 h2 R (.inl rfl) (a1 v hv)
        (H.off_ss.1 _ (T.2.1 v hv)),
      a2, fun ε hε => thr_fin T hε⟩

/-- **the curve of the `Gap` of the time 1** -/
theorem Stg.gap_one (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1)))
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) {Pt : ℂ → ℂ}
    {a₀ : ℝ} (G1 : Gap c n t t' x l i a (pr (1 * p)) Pt 2 a₀) :
    ∃ g₁ : ℝ → ℂ,
      ContinuousOn g₁ (Ioo 0 1) ∧
        MapsTo g₁ (Ioo 0 1) (S (h a.e)) ∧
          (∀ v ∈ Ioo (0 : ℝ) 1,
              pr (1 * p) (Pt (g₁ v)) ∈
                  Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 ∨
                ∃ s > 0, pr (1 * p) (Pt (g₁ v)) = Rb c X₂.1 s) ∧
            Tendsto g₁ (𝓝[>] 0) (𝓝 (a₀ : ℂ)) ∧
              ∀ ε > 0, ∃ v ∈ Ioo (0 : ℝ) 1, g₁ v ∈ {z | z ∈ S (h a.e) ∧ (a.T z).im < ε} :=
  by
  obtain ⟨-, g₁, T, b1, b2⟩ := G1
  exact
    ⟨g₁, T.1, T.2.1, fun v hv =>
      .inl (outside₂ H.nst H.stage.one_le H.chn H.i_lt h1 h2 R (b1 v hv)), b2, fun ε hε =>
      thr_fin T hε⟩
end stage7
end MLC.Wv
