/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Term
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Border
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Analysis
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.VariationProof

/-! # Consequences of `Variation` -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace Term

variable {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s : Finset ℕ} {c : Carrier C} {u : Ev C.Cut}

theorem tendsto_dec_of_tendsto (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P)
    {α : Type*} {l : Filter α} {h : α → ℝ} {m : α → HMat ℕ}
    (hh : Tendsto h l (𝓝[>] 0))
    (hm : Tendsto m l (𝓝 P)) (he : ∀ᶠ a in l, W.Valid s (m a)) :
    Tendsto (fun a => (len (u s ∅ (A - h a • m a)) - len (u s ∅ A)) / h a) l
      (𝓝 (dec u s A P)) := by
  have hz : Tendsto m l (𝓝[{Q | W.Valid s Q}] P) := tendsto_nhdsWithin_iff.mpr ⟨hm, he⟩
  have start := hh.prodMk hz
  exact ((hu.tendsto_dec_joint ha hp nn).comp start : _)

theorem tendsto_dec (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P) :
    Tendsto (fun h : ℝ => (len (u s ∅ (A - h • P)) - len (u s ∅ A)) / h)
      (𝓝[>] 0) (𝓝 (dec u s A P)) :=
  hu.tendsto_dec_of_tendsto ha hp nn tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ =>
    hp)

end Term
end OAI.NumberTheory.BSD.RADCOM.C05.Post
