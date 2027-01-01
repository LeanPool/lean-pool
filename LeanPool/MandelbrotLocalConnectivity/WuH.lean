/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvR

/-!
# Waves, E6: the projection of the lifted cover

For the cover `Pt` of the time `s p` (`Lifted`), `G = pr (s p) ∘ Pt` on the strip of the class.
The facts that `pull` (`MLC/WzH.lean`) needs:

* **`Stg.pt_turn`**: `f^{s n_l} ∘ G = pr 0 ∘ P`, and its derivative has no zeros (T1).
* **`Stg.pt_inj`**: near the lower line `G` is one-to-one up to integers (T2).
* **`Stg.pt_per`**: `G` has an integer period (T2).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg

section stage6
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

lemma Stg.pt_eq (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {z : ℂ} (hz : z ∈ S (h a.e)) :
    (f c)^[s * n l] (pr (s * p) (Pt z)) = pr 0 (P a.e z) := by
  rw [H.turn s (HP.maps hz).1, HP.comp z hz]

/-- **T1** -/
theorem Stg.pt_turn (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {z : ℂ} (hz : z ∈ S (h a.e)) :
    (f c)^[s * n l] (pr (s * p) (Pt z)) = pr 0 (P a.e z) ∧
      deriv (fun u => (f c)^[s * n l] (pr (s * p) (Pt u))) z ≠ 0 :=
  by
  obtain ⟨_, _, _, V₀⟩ := H.stage.proj.cover 0
  have A := Sd.ac_of (H.stage.tower.holes 0) H.cov a.e
  have hO := isOpen_S (h a.e)
  have e : (fun u => (f c)^[s * n l] (pr (s * p) (Pt u))) =ᶠ[𝓝 z] fun u => pr 0 (P a.e u) :=
    by filter_upwards [hO.mem_nhds hz] with u hu using H.pt_eq HP hu
  have h1 := (A.maps hz).1
  have h2 :=
    ((V₀.holo.differentiableAt ((H.stage.tower.opn 0).mem_nhds h1)).hasDerivAt.comp z
        (A.diff.differentiableAt (hO.mem_nhds hz)).hasDerivAt).deriv
  refine ⟨H.pt_eq HP hz, ?_⟩
  rw [e.deriv_eq]
  change deriv (pr 0 ∘ P a.e) z ≠ 0
  rw [h2]
  exact mul_ne_zero (V₀.imm _ h1) (A.deriv_ne z hz)

/-- **T2, near the lower line** -/
theorem Stg.pt_inj (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) :
    ∃ ε > 0,
      ∀ z ∈ S (h a.e),
        ∀ z' ∈ S (h a.e),
          z.im < ε →
            z'.im < ε → pr (s * p) (Pt z) = pr (s * p) (Pt z') → ∃ k : ℤ, z' = z + k :=
  by
  obtain ⟨_, _, _, V₀⟩ := H.stage.proj.cover 0
  have A := Sd.ac_of (H.stage.tower.holes 0) H.cov a.e
  obtain ⟨O, o1, o2, -, o4⟩ := V₀.near
  obtain ⟨ε, e1, e2⟩ := A.low O o1 fun w hw => o2 (by rw [H.stage.fl] at hw; exact hw.1)
  obtain ⟨ε', e3, e4⟩ := A.inj
  refine
    ⟨min ε ε', lt_min e1 e3, fun z hz z' hz' h1 h2 h3 =>
      e4 z hz z' hz' (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) ?_⟩
  refine
    o4 (e2 z hz (h1.trans_le (min_le_left _ _))) (e2 z' hz' (h2.trans_le (min_le_left _ _)))
      ?_
  rw [← H.pt_eq HP hz, h3, H.pt_eq HP hz']

/-- `Pt` has an integer period -/
theorem lifted_per (T : Tower p U C fs is) (hc : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j)
    (C 0 i) (h i) (P i)) {m : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs m a Pt) : ∃ N : ℕ,
    0 < N ∧ ∀ z ∈ S (h a.e), Pt (z + N) = Pt z := by
  have A := Sd.ac_of (T.holes 0) hc a.e
  have mem : ∀ {z : ℂ} (k : ℕ), z ∈ S (h a.e) → z + k ∈ S (h a.e) := fun {z}
      k hz => by have := CanonProof.add_mem hz (k : ℤ); push_cast at this; exact this
  have per : ∀ (k : ℕ), ∀ z ∈ S (h a.e), P a.e (z + k) = P a.e z := fun k z hz => by
      have := Pw.per_int A.period (k : ℤ) z hz; push_cast at this; exact this
  set z₀ : ℂ := ((h a.e / 2 : ℝ) : ℂ) * I
  have h0 : z₀ ∈ S (h a.e) := Funnel.mid_mem A.h_pos
  -- two of the translates agree at one point
  have hf : {z ∈ U (0 + m) | ft fs 0 m z = P a.e z₀}.Finite := finite_of_encard_le_coe (T.f_fib 0
      m _)
  have hm : ∀ k : ℕ, Pt (z₀ + k) ∈ {z ∈ U (0 + m) | ft fs 0 m z = P a.e z₀} :=
      fun k => ⟨by rw [zero_add]; exact (HP.maps (mem k h0)).1, by rw [HP.comp _ (mem k h0),
      per k _ h0]⟩
  obtain ⟨i, -, j, -, hij, e⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun k : ℕ => Pt
      (z₀ + k)) (fun k _ => hm k) hf
  wlog hl : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hl) hij.symm)
  have ct : ∀ k : ℕ, ContinuousOn (fun z => Pt (z + k)) (S (h a.e)) := fun k =>
      HP.hol.continuousOn.comp (by fun_prop) fun z hz => mem k hz
  have key := T.f_uniq 0 m (convex_S _).isPreconnected (ct j) (ct i)
      (fun z hz => by rw [zero_add]; exact (HP.maps (mem j hz)).1)
      (fun z hz => (HP.maps (mem j hz)).2)
    (fun z hz => by rw [HP.comp _ (mem j hz), HP.comp _ (mem i hz), per j z hz, per i z hz])
        h0 e.symm
  refine ⟨j - i, by omega, fun z hz => ?_⟩
  have h1 : z - i ∈ S (h a.e) := by have := CanonProof.add_mem hz (-(i : ℤ)); push_cast at this; rwa
    [← sub_eq_add_neg] at this
  have h2 := key _ h1
  simp only [sub_add_cancel] at h2
  rw [← h2, Nat.cast_sub hl.le]
  congr 1; ring

/-- **T2, the period** -/
theorem Stg.pt_per (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S (h a.e), pr (s * p) (Pt (z + N)) = pr (s * p) (Pt z) :=
  by
  obtain ⟨N, h1, h2⟩ := lifted_per H.stage.tower H.cov HP
  exact ⟨N, h1, fun z hz => by rw [h2 z hz]⟩
end stage6
end MLC.Wv
