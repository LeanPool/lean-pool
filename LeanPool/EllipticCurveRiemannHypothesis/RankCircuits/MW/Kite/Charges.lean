/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Kite.Basic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.Arithmetic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Average

/-! # Kites with weights and charges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

/-- A kite at scale `G`: a nonempty small index type with weights, charges and interaction charges,
all legal. -/
structure Kite (G : Scale) where
  /-- The small nonempty index object of the kite. -/
  I : NSA.Obj.{0}
  [small : G.Small I]
  [ne : Nonempty I]
  /-- Weights -/
  w : I → G.R
  /-- Charges -/
  r : I → G.R
  /-- Interaction charges -/
  t : I → I → G.R
  legal_w : Legal w
  legal_r : Legal r
  legal_t : Legal t

namespace Kite
attribute [legal] legal_w legal_r legal_t
attribute [instance] small ne

variable (k : Kite G) (b : G.R)

instance : HFinite k.I := G.small_hFinite _

/-- The total weight of the kite, `Scale.sum k.w`. -/
def mass := Scale.sum k.w
/-- The bid of the kite, the sum of `k.w i * k.r i`. -/
def bid := Scale.sum fun i => k.w i * k.r i
/-- The mix at `i`: `k.mass * k.r i + k.bid`. -/
def mix (i) := k.mass * k.r i + k.bid

@[legal] theorem legal_mix : Legal k.mix := by unfold mix; legal

/-- A kite is good at `b` when its count, weights, charges and interactions are nonnegative and
modest, interactions symmetric with zero diagonal, the bid at least `1`, and weighted interactions
equal the mix. -/
structure Good : Prop where
  count : G.res (hcard k.I) ≼ₐ[b] 1
  w (i) : 0 ≤ k.w i ∧ k.w i ≼ₐ[b] 1
  r (i) : 0 ≤ k.r i ∧ k.r i ≼ₐ[b] 1
  t (i j) : 0 ≤ k.t i j ∧ k.t i j ≼ₐ[b] 1
  comm (i j) : k.t i j = k.t j i
  self (i) : k.t i i = 0
  unit : 1 ≼ₐ[b] k.bid
  center (i) : Scale.sum (fun j => k.w j * k.t i j) =ₐ[b] k.mix i

variable (F : k.I → V.Flag) (H E : Levy V)

/-- The target at the flag `X`: the cost `H.cost X` plus the sum of `k.w i * k.r i * sqDist X (F i)
/ 2`. -/
def target (X : V.Flag) :=
  H.cost X + Scale.sum fun i => k.w i * k.r i * sqDist X (F i) / 2

/-- The bridge: the sum over `i, j` of `k.w i * k.w j * k.t i j * sqDist (F i) (F j) / 4`. -/
def bridge :=
  Scale.sum fun i => Scale.sum fun j =>
    k.w i * k.w j * k.t i j * sqDist (F i) (F j) / 4

/-- The radius at `X`: the sum of `k.w i * k.mix i * sqDist X (F i) / 2`. -/
def radius (X : V.Flag) :=
  Scale.sum fun i => k.w i * k.mix i * sqDist X (F i) / 2

/--
The rooted BG conclusion for given input budget (“bank” = total weighted
height paid). A flag winning (essentially) the prox tournament and earning
the BG bound at precision b; written here in its distance form. One can
convert to polarized expressions around any origin *in range* of precision.
-/
structure Wins (a c : ℝˢ) (bank : G.R) (X : V.Flag) : Prop where
  fits : X.Within a c
  prox (Y) : Y.Within a c → k.target F H X ≤ₐ[b] k.target F H Y
  main :
    k.mass * H.cost X + k.bid * E.cost X + k.radius F X - k.bridge F ≤ₐ[b] bank

namespace Good
variable {k b} (h : k.Good b)
include h

theorem sum_mod {f : k.I → G.R} (m : ∀ i, f i ≼ₐ[b] 1) (hf : Legal f := by legal) :
    Scale.sum f ≼ₐ[b] 1 := by
  rw [sum_avg f]
  trop only [avg_grow m hf,h.count]

theorem sum {f : k.I → G.R} (m : ∀ i, 0 ≤ f i ∧ f i ≼ₐ[b] 1)
    (hf : Legal f := by legal) :
    0 ≤ Scale.sum f ∧ Scale.sum f ≼ₐ[b] 1 := by
  refine ⟨?_,h.sum_mod (fun i => (m i).2) hf⟩
  focus_sum; exact fun i => (m i).1

theorem mass : 0 ≤ k.mass ∧ k.mass ≼ₐ[b] 1 := h.sum h.w
theorem wr (i) : 0 ≤ k.w i * k.r i ∧ k.w i * k.r i ≼ₐ[b] 1 := by
  trop only [h.w i,h.r i]
theorem bid : 0 ≤ k.bid ∧ k.bid ≼ₐ[b] 1 := h.sum h.wr
theorem pos : 0 < k.bid := by trop only [h.bid,h.unit]
theorem mix (i) : 0 ≤ k.mix i ∧ k.mix i ≼ₐ[b] 1 := by
  unfold Kite.mix; trop only [h.bid,h.r i,h.mass]

end Good

namespace Wins
variable {k b F H E}
variable {bank : G.R} {a c : ℝˢ} {X : V.Flag}

theorem clamp (w : k.Wins b F H E a c bank X) (h : k.Good b) {l r}
    (al : a ≤ l) (lr : l ≤ r) (rc : r ≤ c) (hf : ∀ i, (F i).Within l r)
    (legalF : Legal F) {ml mr} :
    k.Wins b F H E l r bank (X.clamp l r ml mr) where
  fits := Flag.clamp_within lr
  prox Y y := by
    refine AlmostLE.trans ?_ (w.prox Y (y.mono al rc))
    exact .of_le <| add_le_add (H.clamp X l r) (by
      focus_sum
      intro i
      gcongr
      · exact (h.wr i).1
      · exact sqDist_clamp X (F i) (hf i))
  main := by
    refine AlmostLE.trans ?_ w.main
    apply AlmostLE.of_le
    gcongr
    · exact h.mass.1
    · exact H.clamp ..
    · exact h.bid.1
    · exact E.clamp ..
    · unfold radius; focus_sum
      intro i
      gcongr
      · exact mul_nonneg (h.w i).1 (h.mix i).1
      · exact sqDist_clamp X (F i) (hf i)

/-- Change score origin by a common translation. -/
theorem shift (w : k.Wins b F H E a c bank X)
    (s : ℝˢ) (m : G.Mod s := by score_mod) :
    k.Wins b (fun i => (F i).shift s m) H E (a+s) (c+s) bank (X.shift s m) where
  fits := w.fits.shift s m

  main := by simpa [bridge,radius] using w.main
  prox Y y := by
    have y' := y.shift (-s) m.neg
    simp only [add_neg_cancel_right] at y'
    rw [show Y = (Y.shift (-s) m.neg).shift s m by simp]
    simpa only [target,sqDist_shift, Levy.shift] using w.prox _ y'

end Wins
end Kite
end OAI.NumberTheory.RankCircuits.MW
