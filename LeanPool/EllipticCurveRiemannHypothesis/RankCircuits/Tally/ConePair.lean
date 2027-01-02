/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Chord
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.NSA

/-! # Pairs of cone relations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure

variable {I : Obj} (μ : HMeasure I) [HMeasure.SlimSupport μ]

theorem heval_cone_pair {f g : I → ℝˢ} (lf : Legal f) (lg : Legal g) :
    (heval μ f = 0 ∧ heval μ g = 0) ∨
    ∃ i ∈ supp μ, ∃ j ∈ supp μ, ∃ a b : ℝˢ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ mass μ ∧
      heval μ f = a * f i + b * f j ∧ heval μ g = a * g i + b * g j := by
  obtain ⟨f,hf⟩ := lf.on_supp μ
  obtain ⟨g,hg⟩ := lg.on_supp μ
  rw [← heval_congr μ (by legal) lf hf, ← heval_congr μ (by legal) lg hg]
  have t : (heval μ f = 0 ∧ heval μ g = 0) ∨
      ∃ i ∈ supp μ, ∃ j ∈ supp μ, ∃ a b : ℝˢ,
        0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ mass μ ∧
        heval μ f = a * f i + b * f j ∧ heval μ g = a * g i + b * g j := by
    standardize
    exact μ.cone_pair f g
  apply t.imp_right
  rintro ⟨i,hi,j,hj,a,b,t⟩
  exact ⟨i,hi,j,hj,a,b,by rwa [← hf i hi, ← hf j hj, ← hg i hi, ← hg j hj]⟩

theorem reval_cone_pair {G : Scale} [G.ModMass μ]
    {f g : I → G.R} (lf : Legal f) (lg : Legal g) :
    (reval μ f = 0 ∧ reval μ g = 0) ∨
    ∃ i ∈ supp μ, ∃ j ∈ supp μ, ∃ a b : G.R,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ G.res (mass μ) ∧
      reval μ f = a * f i + b * f j ∧ reval μ g = a * g i + b * g j := by
  obtain ⟨f,hf⟩ := lf.approxRes_on μ
  obtain ⟨g,hg⟩ := lg.approxRes_on μ
  have mf : ∀ i ∈ supp μ, G.Mod (f i) := fun i hi => by rtrop only [hf i hi]
  have mg : ∀ i ∈ supp μ, G.Mod (g i) := fun i hi => by rtrop only [hg i hi]
  rw [← Scale.res_eq (reval_approx_on μ (by legal) hf),
    ← Scale.res_eq (reval_approx_on μ (by legal) hg)]
  rcases heval_cone_pair μ (f:=f) (g:=g) (by legal) (by legal) with ⟨x,y⟩|h
  · rw [x,y,Scale.res_zero]; exact .inl ⟨rfl,rfl⟩
  right
  obtain ⟨i,hi,j,hj,a,b,p,q,s,x,y⟩ := h
  have m := G.mod_mass μ
  have am : G.Mod a := by rtrop
  have bm : G.Mod b := by rtrop
  refine ⟨i,hi,j,hj,G.res a,G.res b,by rtrop,by rtrop,by rtrop,?_,?_⟩
  · rw [x,Scale.res_add (am.mul (mf i hi)) (bm.mul (mf j hj)), Scale.res_mul am (mf i hi),
      Scale.res_mul bm (mf j hj), Scale.res_eq (hf i hi), Scale.res_eq (hf j hj)]
  · rw [y,Scale.res_add (am.mul (mg i hi)) (bm.mul (mg j hj)), Scale.res_mul am (mg i hi),
      Scale.res_mul bm (mg j hj), Scale.res_eq (hg i hi), Scale.res_eq (hg j hj)]

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.Tally
open NSA

/-- Cone criterion for ascending a binary relation. -/
structure ConeRel {K : Type*} [Field K] [LinearOrder K] (R : K → K → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x y u v}, R x y → R u v → R (x + u) (y + v)
  scale : ∀ {a x y}, 0 ≤ a → R x y → R (a*x) (a*y)

namespace ConeRel
variable {I : Obj} {μ : HMeasure I} [HMeasure.SlimSupport μ] {s} [h : Support μ s]

/-- The ascend structure for `heval μ` along a cone relation `c`, reducing to sums over the support
of two summands. -/
abbrev ascendH {R} (c : ConeRel R) : Ascend (heval μ) R where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {_ _} lf lg ok := by
    rcases heval_cone_pair μ lf lg with ⟨x,y⟩|p
    · rw [x,y]
      exact c.zero
    · obtain ⟨i,hi,j,hj,a,b,u,v,_,x,y⟩ := p
      rw [x,y]
      rw [h.eq] at hi hj
      exact c.add (c.scale u (ok i hi)) (c.scale v (ok j hj))

/-- The ascend structure for `reval μ` along a cone relation `c`, reducing to sums over the support
of two summands. -/
abbrev ascendR {G} [Scale.ModMass G μ] {R} (c : ConeRel R) :
    Ascend (reval (G:=G) μ) R where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {_ _} lf lg ok := by
    rcases reval_cone_pair μ lf lg with ⟨x,y⟩|p
    · rw [x,y]
      exact c.zero
    · obtain ⟨i,hi,j,hj,a,b,u,v,_,x,y⟩ := p
      rw [x,y]
      rw [h.eq] at hi hj
      exact c.add (c.scale u (ok i hi)) (c.scale v (ok j hj))

end ConeRel
end OAI.NumberTheory.RankCircuits.Tally
