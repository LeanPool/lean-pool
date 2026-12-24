/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicEnergy

/-! # Energy of a one-sided truncation of an unbounded local element -/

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

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}

omit [CompleteSpace F] [BorelSpace X] [μ.Regular] [LocallyCompactSpace X]
    [SecondCountableTopology X] [SigmaFinite μ] in
theorem trunc_lip (Δ : ℝ) : LipschitzWith 1 (fun t : ℝ => min Δ (max t 0)) := by
  simpa using (LipschitzWith.const Δ).min
    ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max (LipschitzWith.const 0))

theorem formGamma_trunc {u v : F} (p : 0 ≤ Δ)
    (e : ∀ᵐ x ∂μ, D.j v x = min Δ (max (D.j u x) 0)) :
    h.formGamma d v ≤ᵐ[μ] h.formGamma d u := by
  obtain ⟨a,l,b⟩ := h.exact_clip_seq u
  obtain ⟨w,r,bw⟩ := h.exact_clip_seq v
  have g (n : ℕ) : h.formGamma d (w n) ≤ᵐ[μ] h.formGamma d (a n) := by
    apply h.formGamma_contraction d (trunc_lip Δ) (by simp [p]) (M := n)
    · filter_upwards [b n] with x hx
      rw [hx]
      exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
    filter_upwards [e,b n,bw n] with x he ha hb
    rw [hb,he,ha]
    have hn : (0:ℝ) ≤ n := by positivity
    grind
  obtain ⟨i,hi,A⟩ := h.formGamma_subseq d l
  obtain ⟨q,hq,B⟩ := h.formGamma_subseq d (r.comp hi.tendsto_atTop)
  filter_upwards [A,B,ae_all_iff.mpr g] with x ha hb he
  exact le_of_tendsto_of_tendsto hb (ha.comp hq.tendsto_atTop)
    (Eventually.of_forall fun n => he (i (q n)))

theorem localGamma_trunc (hf : D.LocalDomain U f) (a : ℝ) (p : 0 ≤ Δ) :
    D.LocalDomain U (fun x => min Δ (max (f x - a) 0)) ∧
      h.localGamma d (fun x => min Δ (max (f x - a) 0)) ≤ᵐ[μ.restrict U] h.localGamma d f := by
  have z : D.LocalDomain U (fun x => f x + -a) := by
    simpa using hf.linear (h.local_const U (-a)) 1 1
  let g := fun x => min Δ (max (f x - a) 0)
  have l (x : X) (hx : x ∈ U) : ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ u v : F,
      (∀ᵐ y ∂μ, y ∈ V → D.j u y = f y + -a) ∧ (∀ᵐ y ∂μ, y ∈ V → D.j v y = g y) ∧
      ∀ᵐ y ∂μ, D.j v y = min Δ (max (D.j u y) 0) := by
    obtain ⟨V,o,m,u,e⟩ := z x hx
    obtain ⟨v,t,_⟩ := h.normal_contraction _ (by simp [p]) (trunc_lip Δ) u
    refine ⟨V,o,m,u,v,e,?_,t⟩
    filter_upwards [t,e] with y hy he hi
    rw [hy,Function.comp_apply,he hi]
    rfl
  constructor
  · intro x hx
    obtain ⟨V,o,m,_,v,_,e,_⟩ := l x hx
    exact ⟨V,o,m,v,e⟩
  rw [← h.localGamma_add_const d f (-a)]
  apply patch_ae
  intro x hx
  obtain ⟨V,o,m,u,v,e,t,k⟩ := l x hx
  refine ⟨V,o,m,?_⟩
  filter_upwards [h.localGamma_rep d o e,h.localGamma_rep d o t,
    ae_restrict_of_ae (h.formGamma_trunc d p k)] with y h1 h2 h3
  change h.localGamma d g y ≤ _
  rwa [h1,h2]

end
end LiYau.FormData.IsDirichlet
