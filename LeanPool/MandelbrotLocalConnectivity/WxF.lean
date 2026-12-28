/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxE
public import LeanPool.MandelbrotLocalConnectivity.WdH
public import LeanPool.MandelbrotLocalConnectivity.WvC

/-!
# The base of the rectangle has length at most 1

`notes-review/WaveBd-blueprint.md`, section 3, package E3. The canonical rectangle `P e ∘ Φ` on
`(0, W) × (0, 1)` is injective, so `Φ ((0, W) × (0, 1))` does not meet its translate by 1. If the
boundary values satisfy
`β x' > β x + 1`, then `β x'' = β x + 1` for some `x''` between `x` and `x'`, and near these two
points `Φ` takes the values `z` and `z + 1`.

* `Stg`: the setting of the packages E and F.
* `rect_base`: the bound for a rectangle. `baseLe`: E3.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal
namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open MLC.HC MLC.StarRot

theorem rect_base {p : ℕ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h} {W : ℝ}
    {Φ : ℂ → ℂ} (R : Rect a W Φ) (hP : ∀ z ∈ S (h a.e), P a.e (z + 1) = P a.e z) :
    ∃ β : ℝ → ℝ,
      StrictMonoOn β (Ioo (-1) (W + 1)) ∧
        (∀ x ∈ Ioo (-1) (W + 1), Tendsto Φ (𝓝[Qd W] (x : ℂ)) (𝓝 (β x : ℂ))) ∧
          ∀ x ∈ Ioo 0 W, ∀ x' ∈ Ioo 0 W, β x' ≤ β x + 1 :=
  by
  obtain ⟨β, b1, b2, b3, b4⟩ :=
    base_vals (h := h a.e) R.hol (fun w hw => R.bij.mapsTo hw) R.bot
  have sub : Ioo 0 W ⊆ Ioo (-1) (W + 1) := Ioo_subset_Ioo (by norm_num) (by linarith)
  refine
    ⟨β, b1, fun x hx => (b3 x hx).mono_left (nhdsWithin_mono _ fun w hw => hw.2.1),
      fun x hx x' hx' => ?_⟩
  by_contra! hlt
  have hxx : x < x' := by
    by_contra! h
    have := b1.monotoneOn (sub hx') (sub hx) h;
    linarith
      -- the point `x''`
  have hI : Icc x x' ⊆ Ioo 0 W := fun u hu => ⟨hx.1.trans_le hu.1, hu.2.trans_lt hx'.2⟩
  obtain ⟨m, hm, e⟩ :=
    intermediate_value_Icc hxx.le (b2.mono (hI.trans sub))
      (⟨by linarith, hlt.le⟩ : β x + 1 ∈ Icc (β x) (β x'))
  have hne : (x : ℂ) ≠ (m : ℂ) := fun h => by rw [← ofReal_inj.1 h] at e; linarith
  obtain ⟨A, B, A1, B1, A2, B2, AB⟩ := t2_separation hne
  have hW : ∀ u ∈ Ioo 0 W, {w : ℂ | w.re ∈ Ioo 0 W} ∈ 𝓝 (u : ℂ) := fun u hu =>
    (isOpen_Ioo.preimage continuous_re).mem_nhds (by simpa using hu)
  have h1 := b4 x (sub hx) _ (inter_mem (A1.mem_nhds A2) (hW x hx))
  have h2 := b4 m (sub (hI hm)) _ (inter_mem (B1.mem_nhds B2) (hW m (hI hm)))
  have h3 :
    Tendsto (fun z : ℂ => z + 1) (𝓝[{w | 0 < w.im}] (β x : ℂ))
      (𝓝[{w | 0 < w.im}] (β m : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.add continuous_const).tendsto' _ _
              (by rw [e]; push_cast; rfl)).mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz⟩
  have := (Ct.Strand.tendsto_line (β x)).neBot
  obtain ⟨z, ⟨w, w1, w2, w3⟩, v, v1, v2, v3⟩ := (h1.and (h3.eventually h2)).exists
  have h4 : w = v :=
    R.inj ⟨w1.2, w2.2⟩ ⟨v1.2, v2.2⟩
      (by
        change P a.e (Φ w) = P a.e (Φ v)
        rw [v3, w3, hP z (w3 ▸ R.bij.mapsTo w2)])
  exact disjoint_left.1 AB w1.1 (h4 ▸ v1.1)

section stage2
variable (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (K : ℕ → Set ℂ)
  (x : ℕ → ℂ) (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
  (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (a : Arc P h)
  (W δ : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ) (i : ℕ)

/-- the setting of E and F -/
structure Stg : Prop where
  lvs : Lvs b c n t t' ρ y
  nst : Nst c (l + 3) n t t' y y' K
  chn : Chn c l n t t' y K x
  stage : Stage c n J l p U C L Y pr fs is
  cov : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)
  d0 : 0 < δ
  d1 : δ < 1 / 8
  wd : 6 / δ ≤ W
  wave : Wave U C L fs is a W δ (s0 (n (l + 1) / n l)) Φ X
  i_lt : i < n l
  i_eq : (i + 1) % n l = (n (J - 1) * a.e.val) % n l

/-- E3 = (6.1): the base of the rectangle has length at most 1 -/
def BaseLe : Prop :=
  Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i →
    ∃ β : ℝ → ℝ,
      StrictMonoOn β (Ioo (-1) (W + 1)) ∧
        (∀ x ∈ Ioo (-1) (W + 1), Tendsto Φ (𝓝[Qd W] (x : ℂ)) (𝓝 (β x : ℂ))) ∧
          ∀ x ∈ Ioo 0 W, ∀ x' ∈ Ioo 0 W, β x' ≤ β x + 1

variable {b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i}

/-- **E3.** -/
theorem baseLe : BaseLe b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i :=
  fun H => rect_base H.wave.rect (H.cov a.e).period
end stage2

end MLC.Wv
