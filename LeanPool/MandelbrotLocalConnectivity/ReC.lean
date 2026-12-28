/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReB

/-! # The end of Part B, III: tools for `Bdd` and `Lnd`

* `exists_bdd`: finitely many paths in a domain are bounded; `Bdd.aff`: the bound does not change
  under affine maps;
* `lnd_up`: two paths in the closed upper half plane with the same ends are homotopic. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)
open scoped Real

noncomputable section
namespace MLC.Re

/-! ## 1. Bounded families -/

lemma Bdd.mono {ι : Type*} {O : Set ℂ} {a : ℂ} {C C' : ℝ} {I I' : Set ι} {τ : ι → ℝ → ℂ}
    (h : Bdd O a C I τ) (hC : C ≤ C') (hI : I' ⊆ I) : Bdd O a C' I' τ :=
  by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact
    ⟨p, h1, h2, fun κ hκ => by
      obtain ⟨l, l1, l2, l3⟩ := h3 κ (hI hκ)
      exact ⟨l, l1, l2, l3.trans hC⟩⟩

lemma univ_aff {O : Set ℂ} {p : ℂ → ℂ} (h : Univ O p) (b : ℂ) {s : ℂ} (hs : s ≠ 0) :
    Univ ((fun z => b + s * z) '' O) (fun z => b + s * p z)
    where
  diff := (differentiableOn_const _).add (h.diff.const_mul s)
  maps z hz := mem_image_of_mem _ (h.maps hz)
  deriv_ne z
    hz :=
    by
    have h1 :=
      ((h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul s).const_add
        b
    rw [h1.deriv]; exact mul_ne_zero hs (h.deriv_ne z hz)
  lift f hf hm a ha b' hb'
    e :=
    by
    obtain ⟨F, h1, h2, h3, h4⟩ :=
      h.lift (fun z => (f z - b) / s) ((hf.sub_const b).div_const s)
        (fun z hz => by
          obtain ⟨w, hw, e⟩ := hm hz
          have e' : (f z - b) / s = w := by rw [← e]; field_simp; ring
          change (f z - b) / s ∈ O
          rw [e']; exact hw)
        a ha b' hb' (by rw [← e]; field_simp; ring)
    exact ⟨F, h1, h2, fun z hz => by rw [h3 z hz]; field_simp; ring, h4⟩

/-! ## 2. Homotopies -/

lemma Lnd.mono {P P' : Set ℂ} {γ γ' : ℝ → ℂ} (h : Lnd P γ γ') (hP : P ⊆ P') : Lnd P' γ γ' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, h2, h3, fun s hs t ht => hP (h4 s hs t ht)⟩

lemma catOn {γ δ : ℝ → ℂ} (hf : ContinuousOn γ (Icc 0 1)) (hg : ContinuousOn δ (Icc 0 1))
    (h : γ 1 = δ 0) : ContinuousOn (cat γ δ) (Icc 0 1) :=
  by
  have e1 : ContinuousOn (fun t : ℝ => γ (2 * t)) (Icc 0 (1 / 2)) :=
    hf.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e2 : ContinuousOn (fun t : ℝ => δ (2 * t - 1)) (Icc (1 / 2) 1) :=
    hg.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [this]
  refine
    ContinuousOn.union_of_isClosed (e1.congr fun t ht => ?_) (e2.congr fun t ht => ?_)
      isClosed_Icc isClosed_Icc
  · exact ite_eq_left ht.2
  · rcases ht.1.eq_or_lt with h' | h'
    · rw [← h']; simp [PBw.cat, h]
    · exact ite_eq_right (not_le.2 h')

/-- a path in the closed upper half plane that avoids `A` before its end -/
structure Up (A : Set ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  im : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im
  av : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ A

variable {A : Set ℂ} {γ δ γ' : ℝ → ℂ}

theorem Up.cat (h : Up A γ) (h1 : γ 1 ∉ A) (h' : Up A δ) (e : γ 1 = δ 0) : Up A (cat γ δ) where
  cont := catOn h.cont h'.cont e
  im t ht := by
    by_cases h2 : t ≤ 1 / 2
    · simp only [PBw.cat, h2, ite_true]; exact h.im _ ⟨by linarith [ht.1], by linarith⟩
    · simp only [PBw.cat, h2, ite_false]; exact h'.im _ ⟨by linarith, by linarith [ht.2]⟩
  av t ht := by
    by_cases h2 : t ≤ 1 / 2
    · simp only [PBw.cat, h2, ite_true]
      rcases h2.eq_or_lt with h3 | h3
      · rw [h3]; norm_num; exact h1
      · exact h.av _ ⟨by linarith [ht.1], by linarith⟩
    · simp only [PBw.cat, h2, ite_false]; exact h'.av _ ⟨by linarith, by linarith [ht.2]⟩

theorem Up.rev (h : Up A γ) (h1 : γ 1 ∉ A) : Up A (rev γ) where
  cont := h.cont.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  im t ht := h.im _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  av t ht := by
    rcases ht.1.eq_or_lt with rfl | h2
    · simpa [Re.rev] using h1
    · exact h.av _ ⟨by linarith [ht.2], by linarith⟩

end MLC.Re
