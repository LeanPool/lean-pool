/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Extend
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Single.AxisTest
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Single.DB
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.RatReal

/-!
# Single pair theory, arithmetic setting

Assuming a family of unary horizontal threads with the ordinary
(two-horizontal-axis) geometry, and the diagonal bound for a vertical
thread against them all, derive the mixed geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Single Sheet

variable {W : Coh} [W.Here] {Ps : GoodSet} {s : CombStage W Ps} {Λ : Type*}

/-- A monomorphism `f` exhibiting `z'` as `z` shortened by `d` in the packet direction `g`. -/
structure Weft.Shortens (z z' : Weft s Λ) (g : Λ) (d : ℝ) (f : s.S.Arr) : Prop where
  on : f :ₒ s.F.ob z'.obj ⟶ s.F.ob z.obj
  mono : f.Mono
  im : f.im = z.pkt g d
  same (x) : f.comap (z.pkt g x) = z'.pkt g (x-d)
  other {i} : i ≠ g → ∀ x, f.comap (z.pkt i x) = z'.pkt i x

/-- Directness of the two packet axes on the tensor product of the objects of the wefts `j` and `z`,
at widths `a`, `c`. -/
def Weft.Axes (j z : Weft s Λ) (a c : ℝ) : Prop :=
  AxisDirect ⊥ (s.hi (j.obj * z.obj)) s.q a c
    (j.right z.obj).pkt (z.left j.obj).pkt

/-- A family of wefts indexed by rational width, good, of rank `c`, closed under shortening and
direct in pairs. -/
structure Shuttle (z : ℝ → Weft s Λ) : Prop where
  good ⦃c⦄ : RatReal c → 0 < c → (z c).Good c
  rank ⦃c⦄ : RatReal c → 0 < c → W.r (z c).obj = c
  shorten ⦃c d⦄ : RatReal c → RatReal d → 0 ≤ d → d < c →
    ∀ g, ∃ f, (z c).Shortens (z (c-d)) g d f
  axes ⦃a c⦄ : RatReal a → 0 < a → RatReal c → 0 < c → (z a).Axes (z c) a c

/-- A good warp and a shuttle of wefts satisfying the diagonal bound at every positive rational
width. -/
structure Weaves (v : Warp W Λ) (z : ℝ → Weft s Λ) (a : ℝ) : Prop where
  good : v.Good Ps a
  shuttle : Shuttle z
  db ⦃c⦄ : RatReal c → 0 < c →
    (v.frame (z c)).DB v.B s.q (v.mass s (z c).obj) a c

/-- The property that a warp woven with a shuttle satisfies the single-pair frame law at every
rational width. -/
class ThreadTheory : Prop where
  law {W : Coh} [W.Here] [W.TorComplete] {Ps : GoodSet} {s : CombStage W Ps}
    {Λ : Type*} [Infinite Λ]
    {v : Warp W Λ} {z : ℝ → Weft s Λ} {a c : ℝ}
    (h : Weaves v z a) (rc : RatReal c) (hc : 0 < c) :
    (v.frame (z c)).Law v.B s.q (v.mass s (z c).obj) a c

end OAI.NumberTheory.BSD.RADCOM.Cones
