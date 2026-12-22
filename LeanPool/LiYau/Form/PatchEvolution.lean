/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ReverseMoment

/-! # Exact evolution at all pairs of good times -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet.Kernel

theorem chain_dense {S : Set ℝ} {a b T : ℝ} (ab : a < b) (ha : a ∈ S) (hb : b ∈ S)
    (H : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ t ∈ S, t ∈ Ioo x y)
    (ht : 0 < T) (P : ℝ → ℝ → Prop)
    (step : ∀ x ∈ S, ∀ y ∈ S, a ≤ x → x < y → y ≤ b → y - x < T → P x y)
    (trans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → P x y → P y z → P x z) :
    P a b := by
  have E (n : ℕ) (x y : ℝ) (i : x ∈ S) (j : y ∈ S) (u : a ≤ x) (v : x < y)
      (w : y ≤ b) (e : y-x < 2^n*T) : P x y := by
    induction n generalizing x y with
    | zero => exact step x i y j u v w (by simpa using e)
    | succ n ih =>
      rw [pow_succ] at e
      have g : 0 < 2^n*T := by positivity
      have l : max x (y-2^n*T) < min y (x+2^n*T) := by
        rw [max_lt_iff,lt_min_iff,lt_min_iff]
        constructor <;> constructor <;> linarith
      obtain ⟨t,k,m,r⟩ := H _ _ (u.trans (le_max_left _ _)) l ((min_le_left _ _).trans w)
      obtain ⟨x₁,x₂⟩ := max_lt_iff.mp m
      obtain ⟨y₁,y₂⟩ := lt_min_iff.mp r
      exact trans x i t k y j x₁ y₁ (ih x t i k u x₁ (y₁.le.trans w) (by linarith))
        (ih t y k j (u.trans x₁.le) y₁ w (by linarith))
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    ht).eventually (eventually_gt_atTop (b-a)) |>.exists
  exact E n a b ha hb le_rfl ab le_rfl hn

end LiYau.FormData.IsDirichlet.Kernel

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

theorem patch_evolution (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (q : D.PatchWindow v S)
    {l r : ℝ} (H : ∀ᵐ t ∂volume, t ∈ Ioo l r → t ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (la : l < a) (ab : a < b) (br : b < r) :
    propagate μ p (b-a) (fun y => ENNReal.ofReal (v a y)) =ᵐ[μ]
      fun y => ENNReal.ofReal (v b y) := by
  have Z (x y : ℝ) (i : a ≤ x) (j : x < y) (k : y ≤ r) : ∃ t ∈ S, t ∈ Ioo x y := by
    obtain ⟨t,h,e⟩ := (Measure.dense_of_ae H).inter_open_nonempty (Ioo x y)
      isOpen_Ioo (nonempty_Ioo.mpr j)
    exact ⟨t,e ⟨(la.trans_le i).trans h.1,h.2.trans_le k⟩,h⟩
  obtain ⟨c,hc,bc,_⟩ := Z b r ab.le br le_rfl
  obtain ⟨T,ht,E⟩ := K.propagate_short h d m hA hΛ hδ L z q
    (sub_pos.mpr bc) (sub_pos.mpr (ab.trans bc))
  let w := fun s y => ENNReal.ofReal (v s y)
  refine chain_dense ab ha hb (fun x y i j k => Z x y i j (k.trans br.le)) ht
    (fun x y => propagate μ p (y-x) (w x) =ᵐ[μ] w y)
    (fun x i y j u v w e => E x i y j c hc v e (by linarith) (by linarith)) ?_
  intro x i y j t k xy yt e f
  apply EventuallyEq.trans _ f
  filter_upwards with u
  rw [show t-x = t-y+(y-x) by ring,K.propagate_add h (sub_pos.mpr yt) (sub_pos.mpr xy)
    (q.1 x i).1.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [e] with v hv
  rw [hv]
end Kernel
end
end LiYau.FormData.IsDirichlet
