/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzJ
public import LeanPool.MandelbrotLocalConnectivity.WvV
public import LeanPool.MandelbrotLocalConnectivity.WzB

/-!
# Waves, E6: the mark of `Gap` in the strip of the flower

* **`Pl.mark`**: the boundary function of a lift sends the mark of a ray to its mark in the strip
  of `E`.
* **`Pl.mark_ne`**: rays that land at different points have different marks, also after a lift and
  up to integers (the hypothesis `st` of `index`).
* **`st_one`**: this hypothesis in `Case2`: the mark of the `Gap` of the time 1 belongs to `f^i (x
  2)`, off the obstacle.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {E : Set ℂ} {q r Q G μ : ℂ → ℂ} {h h' : ℝ} {Λ : ℝ → ℝ → ℂ} {β : ℝ ≃o ℝ} {k : ℕ}

/-- the lift of a ray with the mark `a₀` is over the same ray and ends at `β a₀` -/
theorem Pl.mark (P : Pl q h' G h μ β k) (hG : ∀ z ∈ S h, G z = r (Q z)) {θ a₀ : ℝ}
    (R : Rm c r Q h θ a₀) :
    ∃ ε > 0,
      ∃ g : ℝ → ℂ,
        ContinuousOn g (Ioo 0 ε) ∧
          (∀ s ∈ Ioo 0 ε, g s ∈ S h' ∧ q (g s) = Rb c θ s) ∧
            Tendsto g (𝓝[>] 0) (𝓝 (β a₀ : ℂ)) :=
  by
  obtain ⟨ε, e0, g, g1, g2, g3⟩ := R
  refine
    ⟨ε, e0, fun s => μ (g s), P.hol.continuousOn.comp g1 fun s hs => (g2 s hs).1,
      fun s hs => ⟨P.maps (g2 s hs).1, ?_⟩, ?_⟩
  · rw [P.eq _ (g2 s hs).1, hG _ (g2 s hs).1, (g2 s hs).2]
  · exact
      (P.lim a₀).comp
        (tendsto_nhdsWithin_iff.2
          ⟨g3, by filter_upwards [Ioo_mem_nhdsGT e0] with s hs using (g2 s hs).1⟩)

/-- **rays that land at different points have different marks** -/
theorem Pl.mark_ne (L : La c E q h' Λ) (P : Pl q h' G h μ β k)
    (hG : ∀ z ∈ S h, G z = r (Q z)) {θ θ' a₀ m : ℝ} {z z' : ℂ} (R : Rm c r Q h θ a₀)
    (l : Ld (Rb c) θ z) (l' : Ld (Rb c) θ' z') (hz : z ≠ z')
    (hm : Tendsto (Λ θ') (𝓝[>] 0) (𝓝 (m : ℂ))) (j : ℤ) : β a₀ ≠ m + j := fun e =>
  by
  obtain ⟨ε, e0, g, g1, g2, g3⟩ := P.mark hG R
  obtain ⟨B, hB⟩ := om_bd c
  have A := L.dsk.ac
  have h3 : Tendsto (fun s => Λ θ' s + (j : ℂ)) (𝓝[>] 0) (𝓝 ((β a₀ : ℝ) : ℂ)) := by
    rw [e]; push_cast; exact hm.add_const _
  refine
    hz
      (lim_uniq' A.h_pos A.diff (fun w hw => hB _ (A.maps hw).1) L.dsk.fib e0 one_pos
        g1 ((L.cont1 θ').add continuousOn_const) (fun s hs => (g2 s hs).1)
        (fun s hs => add_int_mem (L.mem θ' s hs) j) g3 h3 (l.congr' ?_)
        (l'.congr' ?_))
  · filter_upwards [Ioo_mem_nhdsGT e0] with s hs using (g2 s hs).2.symm
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    exact ((Pw.per_int A.period j _ (L.mem θ' s hs)).trans (L.eq θ' s hs)).symm

/-- **the hypothesis `st` of `index` in `Case2`** -/
theorem st_one {l i p : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ}
    {K : ℕ → Set ℂ} {x : ℕ → ℂ} {hs : ZMod p → ℝ} {Ps : ZMod p → ℂ → ℂ} {a : Arc Ps hs}
    (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x) (hi : i < n l)
    {θ₁ θ₂ a₀ : ℝ} {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' θ₁ θ₂)
    (G1 : Gap c n t t' x l i a r Q 2 a₀)
    (L : La c (Il c (n l) (n (l + 1)) (K l) i 1) q h' Λ)
    (P : Pl q h' (fun w => r (Q w)) (hs a.e) μ β k) :
    ∀ m : ℝ,
      ∀ j : ℤ,
        (Tendsto (Λ θ₁) (𝓝[>] 0) (𝓝 (m : ℂ)) ∨ Tendsto (Λ θ₂) (𝓝[>] 0) (𝓝 (m : ℂ))) →
          β a₀ ≠ m + j :=
  by
  obtain ⟨h1, -, h3⟩ := x2_land S hl C hi
  rintro m j (hm | hm)
  · exact P.mark_ne L (fun _ _ => rfl) G1.1 h1 R.l (fun e => h3 (e ▸ R.hz)) hm j
  · exact P.mark_ne L (fun _ _ => rfl) G1.1 h1 R.l' (fun e => h3 (e ▸ R.hz')) hm j
end MLC.Wz
