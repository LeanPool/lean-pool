/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonJ

/-!
# Paths that join the same pair of ideal intervals are homotopic

The converse of `CanonProof.joins_eqv`: `eqv_hom`, `rel_hom`. If `γ` and `γ'` join equivalent
pairs of ideal intervals over the ends `K i`, `K j`, they are homotopic as proper paths of `U \
𝒦`.

Proof: the lifts are moved to one strip by the integers of `Eqv`. The homotopy is, in the strip,
the straight one near `t = 0`, and near `t = 1` the image under `T'` of the straight one in the
strip of the far end.
Between them it is a convex combination.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.AlignProj
open MLC.Funnel MLC.Surf MLC.CanonProof
open AlignM (OHtp OHomV)

lemma sm_mem {h : ℝ} {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w ∈ S h :=
  by
  have :=
    (CoverFacts.convex_S h) hz hw (a := 1 - s) (b := s) (by linarith [hs.2]) hs.1 (by ring)
  simpa only [real_smul] using this

lemma sm_im {ε : ℝ} {z w : ℂ} (hz : z.im < ε) (hw : w.im < ε) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w).im < ε :=
  by
  have e : (((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w).im = (1 - s) * z.im + s * w.im := by simp
  rw [e]
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; simpa using hz
  · nlinarith [hs.2]

/-- the weight: `0` on `(0, 1/3]`, `1` on `[2/3, 1)` -/
noncomputable def lam (t : ℝ) : ℝ := max 0 (min 1 (3 * t - 1))

lemma lam_mem (t : ℝ) : lam t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma lam_cont : Continuous lam := by unfold lam; fun_prop
lemma lam_zero {t : ℝ} (h : t < 1 / 3) : lam t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
lemma lam_one {t : ℝ} (h : 1 - t < 1 / 3) : lam t = 1 := by
  unfold lam
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
section
variable {U : Set ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

lemma per' {h : ℝ} {P : ℂ → ℂ} (hP : ∀ z ∈ S h, P (z + 1) = P z) {z : ℂ} (hz : z ∈ S h)
    (n : ℤ) : P (z + n) = P z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, ← hP _ (add_mem hz k)]; push_cast; ring_nf
  | pred k ih => rw [← ih, ← hP _ (add_mem hz (-(k : ℤ) - 1))]; push_cast; ring_nf

/-- the convex combination of `x` and `y` with the weight `s` -/
noncomputable def mix (s : ℝ) (x y : ℂ) : ℂ := ((1 - s : ℝ) : ℂ) * x + (s : ℂ) * y

lemma mix_zero (x y : ℂ) : mix 0 x y = x := by simp [mix]
lemma mix_one (x y : ℂ) : mix 1 x y = y := by simp [mix]
lemma mix_self (s : ℝ) (x : ℂ) : mix s x x = x := by unfold mix; push_cast; ring
lemma mix_cont {X : Type*} [TopologicalSpace X] {A : Set X} {s : X → ℝ} {f g : X → ℂ}
    (hs : Continuous s) (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (fun q => mix (s q) (f q) (g q)) A :=
  ((by fun_prop : Continuous fun q => ((1 - s q : ℝ) : ℂ)).continuousOn.mul hf).add
    ((by fun_prop : Continuous fun q => (s q : ℂ)).continuousOn.mul hg)

/-- the homotopy in the strip -/
noncomputable def GG (T T' : ℂ → ℂ) (g g' : ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  mix (lam q.2) (mix q.1 (g q.2) (g' q.2)) (T' (mix q.1 (T (g q.2)) (T (g' q.2))))

section one
variable {Q Q' T T' : ℂ → ℂ} {h₁ h₂ : ℝ} (L : Lift Q Q' h₁ h₂ T T') {g g' : ℝ → ℂ}
include L

lemma GG_mem (g2 : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S h₁)
    (k2 : ∀ t ∈ Ioo (0 : ℝ) 1, g' t ∈ S h₁) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, GG T T' g g' (s, t) ∈ S h₁ := fun _ hs t ht =>
  sm_mem (sm_mem (g2 t ht) (k2 t ht) hs) (L.m' (sm_mem (L.m (g2 t ht)) (L.m (k2 t ht)) hs))
    (lam_mem t)

lemma GG_cont (g1 : ContinuousOn g (Ioo 0 1)) (g2 : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S h₁)
    (k1 : ContinuousOn g' (Ioo 0 1)) (k2 : ∀ t ∈ Ioo (0 : ℝ) 1, g' t ∈ S h₁) :
    ContinuousOn (GG T T' g g') (Icc 0 1 ×ˢ Ioo 0 1) :=
  by
  have c2 :
    ∀ {f : ℝ → ℂ},
      ContinuousOn f (Ioo 0 1) →
        ContinuousOn (fun q : ℝ × ℝ => f q.2) (Icc 0 1 ×ˢ Ioo 0 1) :=
    fun hf => hf.comp continuousOn_snd fun q hq => hq.2
  exact
    mix_cont (lam_cont.comp continuous_snd) (mix_cont continuous_fst (c2 g1) (c2 k1))
      (L.d'.continuousOn.comp
        (mix_cont continuous_fst (c2 (L.d.continuousOn.comp g1 g2))
          (c2 (L.d.continuousOn.comp k1 k2)))
        fun q hq => sm_mem (L.m (g2 _ hq.2)) (L.m (k2 _ hq.2)) hq.1)

/--
**The homotopy for one pair**: two lifts in one strip whose ends have small imaginary part, at the
start in the strip and at the end in the strip of the far side.
-/
theorem lift_hom {U 𝒦 : Set ℂ} (hc : ContinuousOn Q (S h₁)) (hm : MapsTo Q (S h₁) (U \ 𝒦))
    (low : ∀ O, IsOpen O → 𝒦 ⊆ O → ∃ ε > 0, ∀ z ∈ S h₁, z.im < ε → Q z ∈ O)
    (low' : ∀ O, IsOpen O → 𝒦 ⊆ O → ∃ ε > 0, ∀ z ∈ S h₂, z.im < ε → Q' z ∈ O)
    (g1 : ContinuousOn g (Ioo 0 1)) (g2 : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S h₁)
    (g3 : Tendsto (fun t => (g t).im) (𝓝[>] 0) (𝓝 0))
    (g4 : Tendsto (fun t => (T (g t)).im) (𝓝[<] 1) (𝓝 0)) (k1 : ContinuousOn g' (Ioo 0 1))
    (k2 : ∀ t ∈ Ioo (0 : ℝ) 1, g' t ∈ S h₁)
    (k3 : Tendsto (fun t => (g' t).im) (𝓝[>] 0) (𝓝 0))
    (k4 : Tendsto (fun t => (T (g' t)).im) (𝓝[<] 1) (𝓝 0)) :
    OHomV U 𝒦 (fun t => Q (g t)) fun t => Q (g' t) :=
  by
  have hG := GG_mem L g2 k2
  refine
    ⟨fun q => Q (GG T T' g g' q),
      ⟨hc.comp (GG_cont L g1 g2 k1 k2) fun q hq => hG _ hq.1 _ hq.2, fun s hs t ht =>
        (hm (hG s hs t ht)).2, fun O o1 o2 => ?_, fun O o1 o2 => ?_⟩,
      fun s hs t ht => (hm (hG s hs t ht)).1, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨ε, e1, e2⟩ := low O o1 o2
    obtain ⟨δ, d1, d2⟩ :=
      ev_delta.1 ((g3.eventually_lt_const e1).and (k3.eventually_lt_const e1))
    refine
      ⟨min δ (1 / 3), lt_min d1 (by norm_num), fun s hs t ht hd => e2 _ (hG s hs t ht) ?_⟩
    obtain ⟨h1, h2⟩ := d2 t ht (hd.trans_le (min_le_left _ _))
    have : GG T T' g g' (s, t) = mix s (g t) (g' t) := by
      simp only [GG, lam_zero (hd.trans_le (min_le_right _ _)), mix_zero]
    rw [this]; exact sm_im h1 h2 hs
  · obtain ⟨ε, e1, e2⟩ := low' O o1 o2
    obtain ⟨δ, d1, d2⟩ :=
      ev_delta.2 ((g4.eventually_lt_const e1).and (k4.eventually_lt_const e1))
    refine ⟨min δ (1 / 3), lt_min d1 (by norm_num), fun s hs t ht hd => ?_⟩
    obtain ⟨h1, h2⟩ := d2 t ht (hd.trans_le (min_le_left _ _))
    have : GG T T' g g' (s, t) = T' (mix s (T (g t)) (T (g' t))) := by
      simp only [GG, lam_one (hd.trans_le (min_le_right _ _)), mix_one]
    have h3 : mix s (T (g t)) (T (g' t)) ∈ S h₂ := sm_mem (L.m (g2 t ht)) (L.m (k2 t ht)) hs
    rw [this, ← L.c _ (L.m' h3), L.r _ h3]
    exact e2 _ h3 (sm_im h1 h2 hs)
  · simp only [GG, mix_zero, L.l _ (g2 t ht), mix_self]
  · simp only [GG, mix_one, L.l _ (k2 t ht), mix_self]
end one

lemma low_all {ι : Type*} {U : Set ℂ} {K : ι → Set ℂ} {i : ι} {h : ℝ} {P : ℂ → ℂ}
    (A : Height.AnnularCover U (⋃ i, K i) (K i) h P) :
    ∀ O, IsOpen O → (⋃ i, K i) ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∈ O :=
  fun O o1 o2 =>
  by
  obtain ⟨ε, e1, e2⟩ := A.collar.low O o1 ((subset_iUnion K i).trans o2)
  exact
    ⟨min ε (h / 2), lt_min e1 (half_pos A.pos), fun z hz hd =>
      e2 z ⟨hz.1, hd.trans_le (min_le_right _ _)⟩ (hd.trans_le (min_le_left _ _))⟩

/--
**Paths that join the same pair of ideal intervals are homotopic** in `U \ 𝒦`: the converse of
`CanonProof.joins_eqv`.
-/
theorem eqv_hom (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
    {a b : Arc P h} {γ γ' : ℝ → ℂ} (j : a.Joins γ) (j' : b.Joins γ') (E : a.Eqv b) :
    OHomV U (⋃ i, K i) γ γ' :=
  by
  obtain ⟨g, g1, g2, g3, g4⟩ := j
  obtain ⟨g', k1, k2, k3, k4⟩ := j'
  obtain ⟨e1, e2, n, m, e3⟩ := E
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, g' t + (-n : ℤ) ∈ S (h a.e) := fun t ht =>
    add_mem (by rw [e1]; exact (k2 t ht).1) _
  refine
    (lift_hom a.L (hA a.e).holo.continuousOn (hA a.e).cover.1 (low_all (hA a.e))
          (low_all (hA a.f)) g1 (fun t ht => (g2 t ht).1) g3 g4 (g' := fun t =>
          g' t + (-n : ℤ)) (k1.add continuousOn_const) hm (by simpa using k3)
          (k4.congr' ?_)).congr
      (fun t ht => (g2 t ht).2) fun t ht => ?_
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    have := e3 _ (hm t ht)
    push_cast at this ⊢
    rw [neg_add_cancel_right] at this; rw [this]; simp
  · rw [← (k2 t ht).2, e1]
    exact per' (hA b.e).period (k2 t ht).1 _

variable {h₀ : ℝ} {P₀ : ℂ → ℂ}

end
end MLC.AlignProj
