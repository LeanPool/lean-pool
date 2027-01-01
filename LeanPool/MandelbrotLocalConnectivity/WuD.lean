/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxG
public import LeanPool.MandelbrotLocalConnectivity.SdH
public import LeanPool.MandelbrotLocalConnectivity.WvI

/-!
# Waves, IX: the marks of rays at a flower

Package E2 (`notes-review/WaveBd-blueprint.md`, `GapEx`): the first step.

* `bsh_yk`: the flower of the tower lies in the component of the base at `0`;
* **`ray_mark`**: a ray that lands on the flower `e` of the tower has a mark on the lower line of
  the strip of `e` (by `Sd.lift_low`, `Sd.conv`).
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open MLC.HC MLC.StarRot
open MLC.Prim (fill)

variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} {J l p : ℕ} [NeZero p]
  {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

/-- the bushes of level `l` in the base -/
lemma bsh_pr_base (H : Lvs b c n t t' ρ y) (hJ : J ≤ l + 1) (i : ℕ) :
    Bsh c (n l) (n (l + 1)) i ⊆ Base c n J := fun z hz =>
  by
  have Cl := H.ch (l + 1) (by omega)
  have := Pt.bsh_lit Cl i (by simpa using hz)
  exact lit_base H hJ this

/-- **the flower `e` of the tower lies over the component of the base at `0`** -/
theorem bsh_yk (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is) {h₀ : ℝ}
    {P₀ E₀ : ℂ → ℂ}
    (F :
      Filled (Uk (f c)^[n (J - 1)] (Om c 0) 0) (Kk (f c)^[n (J - 1)] (Base c n J) 0)
        (Yk (f c)^[n (J - 1)] (Base c n J) 0 0) h₀ P₀ (U 0) (Y 0) (pr 0) E₀)
    (e : ZMod p) : Bsh c (n l) (n (l + 1)) (n (J - 1) * e.val) ⊆ pr 0 '' C 0 e :=
  fun q hq => by
  have Cl := H.ch (l + 1) (by omega)
  have hc : IsConnected (Bsh c (n l) (n (l + 1)) (n (J - 1) * e.val)) := by
    simpa using (bsh_cont Cl (n (J - 1) * e.val)).2.1
  obtain ⟨w, hw⟩ := ((Z.tower.holes 0).nontriv e).nonempty
  have hw' := hw
  rw [Z.fl] at hw
  have h1 : pr 0 w ∈ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 := by
    rw [← F.img]
    exact mem_image_of_mem _ hw.1
  have h2 : Bsh c (n l) (n (l + 1)) (n (J - 1) * e.val) ⊆
      Yk (f c)^[n (J - 1)] (Base c n J) 0 0 := by
    unfold Yk at h1 ⊢
    rw [connectedComponentIn_eq h1]
    exact
      hc.isPreconnected.subset_connectedComponentIn hw.2
        (by simpa using bsh_pr_base H (by have := Z.le; omega) _)
  rw [← F.img] at h2
  obtain ⟨w₀, hw₀, e₀⟩ := h2 hq
  exact ⟨w₀, by rw [Z.fl]; exact ⟨hw₀, by rw [mem_preimage, e₀]; exact hq⟩, e₀⟩

/-- **A ray that lands on the flower `e` has a mark** in the strip of `e`. -/
theorem ray_mark (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is)
    (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) (e : ZMod p)
    {θ : ℝ} {q : ℂ} (hq : q ∈ Bsh c (n l) (n (l + 1)) (n (J - 1) * e.val)) (lq : Ld (Rb c) θ q) :
    ∃ x : ℝ, Rm c (pr 0) (P e) (h e) θ x ∧ ∃ w₀ ∈ C 0 e, pr 0 w₀ = q ∧
      ∃ ε > 0, ∃ g : ℝ → ℂ, ContinuousOn g (Ioo 0 ε) ∧
        (∀ s ∈ Ioo 0 ε, g s ∈ S (h e) ∧ pr 0 (P e (g s)) = Rb c θ s) ∧
      Tendsto g (𝓝[>] 0) (𝓝 (x : ℂ)) ∧ Tendsto (fun s => P e (g s)) (𝓝[>] 0) (𝓝 w₀) := by
  have X := dynM H.mem
  have Cl := H.ch (l + 1) (by omega)
  obtain ⟨h₀, P₀, E₀, F⟩ := Z.proj.cover 0
  obtain ⟨w₀, hw₀, e₀⟩ := bsh_yk H Z F e hq
  have hwY : w₀ ∈ Y 0 := by have := hw₀; rw [Z.fl] at this; exact this.1
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv o1 (F.holo.mono o3) o4
  have hqO : q ∈ pr 0 '' O := ⟨w₀, o2 hwY, e₀⟩
  obtain ⟨τ, hτ, hτ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (lq.eventually_mem (s1.mem_nhds hqO))
  have hσc : ContinuousOn σ (pr 0 '' O) := s2.continuousOn
  -- the ray in `U 0`
  set ρ₀ : ℝ → ℂ := fun s => σ (Rb c θ s) with hρ₀
  have r1 : ContinuousOn ρ₀ (Ioo 0 τ) :=
    hσc.comp ((X.cray θ).mono Ioo_subset_Ioi_self) fun s hs => hτ' hs
  have hfill : ∀ j : ZMod p, ∀ z ∈ C 0 j, pr 0 z ∈ fill c := fun j z hz => by
    rw [Z.fl] at hz
    have := Pt.lit_gr Cl (Pt.bsh_lit Cl _ (by simpa using hz.2))
    rw [Tn.fill_eq]; exact this
  have r2 : MapsTo ρ₀ (Ioo 0 τ) (U 0 \ ⋃ j, C 0 j) := fun s hs => by
    have h1 := hτ' hs
    refine ⟨o3 (s3 h1), fun h2 => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    have := hfill j _ hj
    rw [s4 _ h1] at this
    exact X.esc θ s hs.1 this
  have r3 : Tendsto ρ₀ (𝓝[>] 0) (𝓝 w₀) := by
    have h1 : Tendsto σ (𝓝 q) (𝓝 w₀) := by
      have := (hσc.continuousAt (s1.mem_nhds hqO)).tendsto
      have e1 := s5 _ (o2 hwY)
      rw [← e₀] at this ⊢; rw [e1] at this; exact this
    exact h1.comp lq
  have A := Sd.ac_of (Z.tower.holes 0) hA e
  obtain ⟨β, τ', b1, b2, b3, b4, b5, b6⟩ := Sd.lift_low A (Sd.dY (U 0) (C 0) e) hτ r1 r2 hw₀ r3
  have b7 : Tendsto (fun s => P e (β s)) (𝓝[>] 0) (𝓝 w₀) :=
    r3.congr' (by filter_upwards [Ioo_mem_nhdsGT b1] with s hs using (b5 s hs).symm)
  obtain ⟨m, hm⟩ := Sd.conv A (F.bdd.subset sdiff_subset) b1 b3 b4 b6 b7
  have key : ∀ s ∈ Ioo 0 τ', β s ∈ S (h e) ∧ pr 0 (P e (β s)) = Rb c θ s := fun s hs =>
    ⟨b4 hs, by rw [b5 s hs, s4 _ (hτ' ⟨hs.1, hs.2.trans_le b2⟩)]⟩
  exact ⟨m, ⟨τ', b1, β, b3, key, hm⟩, w₀, hw₀, e₀, τ', b1, β, b3, key, hm, b7⟩
end MLC.Wv
