/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaContraction

/-! # The absolute-value rule on the full local domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


omit [SigmaFinite μ] in
include h in
theorem exact_clip_seq (u : F) :
    ∃ a : ℕ → F, Tendsto a atTop (𝓝 u) ∧ ∀ n, ∀ᵐ x ∂μ,
      D.j (a n) x = min (n:ℝ) (max (-(n:ℝ)) (D.j u x)) := by
  let ψ := fun n : ℕ => fun x : ℝ => min (n:ℝ) (max (-(n:ℝ)) x)
  have l (n : ℕ) : LipschitzWith 1 (ψ n) := by
    simpa [ψ] using (LipschitzWith.const (n:ℝ)).min ((LipschitzWith.const (-(n:ℝ))).max
      (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)))
  have z (n) : ψ n 0 = 0 := by simp [ψ]
  choose a e b using fun n => h.normal_contraction _ (z n) (l n) u
  refine ⟨a,h.clip_tendsto u 0 a b ?_,e⟩
  intro n
  filter_upwards [e n] with x hx
  simp only [hx,Function.comp_apply,ψ,abs_zero,add_zero]
  refine ⟨abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩,fun p => ?_⟩
  rw [max_eq_right (abs_le.mp p).1,min_eq_right (abs_le.mp p).2]

theorem abs_lip : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

theorem formGamma_abs {u v : F} (e : ∀ᵐ x ∂μ, D.j v x = |D.j u x|) :
    h.formGamma d v ≤ᵐ[μ] h.formGamma d u := by
  obtain ⟨a,l,b⟩ := h.exact_clip_seq u
  obtain ⟨w,r,bw⟩ := h.exact_clip_seq v
  have g (n : ℕ) : h.formGamma d (w n) ≤ᵐ[μ] h.formGamma d (a n) := by
    apply h.formGamma_contraction d abs_lip abs_zero (M := n)
    · filter_upwards [b n] with x hx
      rw [hx]
      exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
    filter_upwards [e,b n,bw n] with x he ha hb
    rw [hb,he,ha,max_eq_right (by linarith [abs_nonneg (D.j u x)] : -(n:ℝ) ≤ |D.j u x|)]
    simp only [abs_eq_max_neg]
    grind
  obtain ⟨p,hp,A⟩ := h.formGamma_subseq d l
  obtain ⟨q,hq,B⟩ := h.formGamma_subseq d (r.comp hp.tendsto_atTop)
  filter_upwards [A,B,ae_all_iff.mpr g] with x ha hb he
  exact le_of_tendsto_of_tendsto hb (ha.comp hq.tendsto_atTop)
    (Eventually.of_forall fun n => he (p (q n)))

theorem localGamma_abs_zero {f : X → ℝ} (hf : D.LocalDomain univ f) :
    D.LocalDomain univ (fun x => |f x|) ∧
      h.localGamma d (fun x => |f x|) ≤ᵐ[μ] h.localGamma d f := by
  have p (x : X) : ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ u v : F,
      (∀ᵐ y ∂μ, y ∈ V → D.j u y = f y) ∧ (∀ᵐ y ∂μ, y ∈ V → D.j v y = |f y|) ∧
        ∀ᵐ y ∂μ, D.j v y = |D.j u y| := by
    obtain ⟨V,o,m,u,e⟩ := hf x (mem_univ _)
    obtain ⟨v,t,_⟩ := h.normal_contraction _ abs_zero abs_lip u
    refine ⟨V,o,m,u,v,e,?_,t⟩
    filter_upwards [t,e] with y hy he hi
    rw [hy,Function.comp_apply,he hi]
  constructor
  · intro x _
    obtain ⟨V,o,m,_,v,_,e,_⟩ := p x
    exact ⟨V,o,m,v,e⟩
  suffices q : h.localGamma d (fun x => |f x|) ≤ᵐ[μ.restrict univ] h.localGamma d f by simpa using q
  apply patch_ae
  intro x _
  obtain ⟨V,o,m,u,v,e,t,k⟩ := p x
  refine ⟨V,o,m,?_⟩
  filter_upwards [h.localGamma_rep d o e,h.localGamma_rep d o t,
    ae_restrict_of_ae (h.formGamma_abs d k)] with y h1 h2 h3
  rwa [h1,h2]

theorem localGamma_abs {f : X → ℝ} (hf : D.LocalDomain univ f) (a : ℝ) :
    D.LocalDomain univ (fun x => |f x - a|) ∧
      h.localGamma d (fun x => |f x - a|) ≤ᵐ[μ] h.localGamma d f := by
  have g : D.LocalDomain univ (fun x => f x + -a) := by
    simpa using hf.linear (h.local_const univ (-a)) 1 1
  have t := h.localGamma_abs_zero d g
  rw [h.localGamma_add_const d f (-a)] at t
  simpa only [sub_eq_add_neg] using t

end
end LiYau.FormData.IsDirichlet
