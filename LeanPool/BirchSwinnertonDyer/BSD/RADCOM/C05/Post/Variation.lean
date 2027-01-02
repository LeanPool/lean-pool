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

/-! # First variation of kernel lengths -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

/-- Length variation and extension for PP terms. -/
class Variation : Prop where

  continuous_len {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u) :
    ContinuousOn (fun A => len (u s ∅ A)) {A | W.Valid s A}

  len_mono {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {A B} (ha : W.Valid s A) (hb : W.Valid s B) (le : A ≤ B) :
    len (u s ∅ A) ≤ len (u s ∅ B)

  fraction {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {l : Lane C} {u} (hu : Term W s l.single u)
    {A B} (ha : W.Valid s A) (hb : W.Valid s B) (le : A ≤ B) :
    len (u s ∅ A) * (l.X W s ∅ B).rk ≤ len (u s ∅ B) * (l.X W s ∅ A).rk

  tendsto_dec_joint {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P) :
    Tendsto (fun z : ℝ × HMat ℕ =>
        (len (u s ∅ (A - z.1 • z.2)) - len (u s ∅ A)) / z.1)
      (𝓝[>] 0 ×ˢ 𝓝[{Q | W.Valid s Q}] P)
      (𝓝 (dec u s A P))

  dec_add {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {A P Q} (ha : W.Valid s A) (hp : W.Valid s P) (hq : W.Valid s Q)
    (nn : 0 ≤ P) (nn' : 0 ≤ Q) :
    dec u s A (P + Q) = dec u s A P + dec u s A Q

  dec_smul {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {A P} (ha : W.Valid s A) (hp : W.Valid s P) (nn : 0 ≤ P)
    {a : ℝ} (h : 0 ≤ a) :
    dec u s A (a • P) = a * dec u s A P

  schur {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {t F A B M} (hd : Disjoint s t) (hf : W.At t F B)
    (ha : W.Valid s A) (hm : W.k.Cross s t M) :
    len (u (s ∪ t) F (A + B + (2 : ℝ) • M.herm)) =
      (HMat.diagId t).capacity F.cost B *
      len (u s ∅ (A - ((HMat.diagId t).tinv F.cost B).push M))

namespace Term

export Variation (continuous_len len_mono fraction tendsto_dec_joint dec_add dec_smul schur)

variable {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s : Finset ℕ} {c : Carrier C} {u : Ev C.Cut}

end Term
end OAI.NumberTheory.BSD.RADCOM.C05.Post
