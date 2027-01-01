/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Stock
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Panel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Press.Song

/-! # Gaps, bars and firings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

variable {z : Input}

open scoped Classical in
/-- The internal form of the discount `δ v d`. -/
@[internal] def gap (v : Mode z) (d : ℝˢ) : ℝˢ := ★(δ v d)
open scoped Classical in
/-- The internal form of the hurdle of the frame at mode `v`. -/
@[internal] def bar (v : Mode z) : ℝˢ := ★[F := z.f](hurdle F v)

open scoped Classical in
@[trop_trigger gap] theorem gap_cases (v : Mode z) (d : ℝˢ) :
    |gap v d| ≤ |d| := by standardize; cases v <;> simp [δ]

open scoped Classical in
@[trop_trigger bar] theorem bar_mod (v : Mode z) : z.G.Mod (bar v) := by
  rcases show bar v = 1 ∨ bar v = z.D from by
    standardize; cases v <;> simp [hurdle]
    with h|h <;> rw [h] <;> trop

open scoped Classical in
/-- The internal form of the bed `temper v j` of key `j`. -/
@[internal] def fuel (v : Mode z) (j : Key (abc z)) : Bed z := ★(temper v j)

open scoped Classical in
theorem mirror_fuel (ω : Oracle.Eye) (v) {j} (h : (stock z).OpenKey j) :
    (fuel v j).Mirror ω := by
  rw [show fuel v j = raw j.tag (gap v j.time) from by standardize; rfl]
  exact h.1.2 _ _ (by trop [h.2])

open scoped Classical in
/-- The internal form of the roots of the guard `g`. -/
@[internal] def root (g : Guard (abc z)) : HFinset (keys (abc z)) := ★(roots g)

open scoped Classical in
theorem fits_root {g} (h : (stock z).Ok g) : (stock z).Fits (root g) := by
  rw [show root g = splice g (opack fun c => (Claim.expr c).support) from by
      standardize; ext; simp [roots]]
  refine (stock z).fits_splice _ _ h.1 fun c m => ?_
  rw [show (opack fun c => (Claim.expr c).support) c = (Claim.expr c).support
      from by standardize; rfl]
  exact (h.2 c m).2.2.1

open scoped Classical in
/-- The internal object of firings, the assignments on the bed `x`. -/
@[internal] def firings (x : Bed z) : Obj.{1} := ★(Assign x)

open scoped Classical in
/-- Internal assignment. -/
abbrev Firing (x : Bed z) : Type 1 := firings x

namespace Firing
variable {x y : Bed z} (p : Firing x) (v : Mode z)

open scoped Classical in
/-- The internal form of the link `p j` of the firing `p` at key `j`. -/
@[internal] def send (j : Key (abc z)) : Link x (fuel v j) := ★(p j)

open scoped Classical in
/-- The internal form of the panel of `g` at mode `v`, a song on `x`. -/
@[internal] def panel (g : Guard (abc z)) : Song x v := ★(p.panel v g)

open scoped Classical in
/-- The internal form of `p.pre f`: the firing pulled back along the link `f`. -/
@[internal] def pre (f : Link y x) : Firing y := ★(p.pre f)

open scoped Classical in
theorem panel_pre (g) (f : Link y x) :
    (p.pre f).panel v g = (p.panel v g).pull f := by standardize; simp

open scoped Classical in
/-- The span of the claim `c` at mode `v`: `bar v` plus `gap v c.offset`. -/
@[internal] def span (v : Mode z) (c : Claim (abc z)) := bar v + gap v c.offset

open scoped Classical in
theorem good_panel (hx : x.Ready) {g} (hg : (stock z).Ok g) :
    (p.panel v g).Good := by
  have h : ∀ c ∈ g, Safe (Claim.sensor c) := fun c m => (hg.2 c m).1.2
  refine ⟨hx,?_,?_⟩
  · standardize with h
    exact ⟨Test.additive_sum (fun c m => ((h c m).additive v).pull _),
      Qualified.sum (fun c m => ((h c m).qualified v).pull)⟩
  obtain ⟨H,m,l⟩ : ∃ H, z.G.Mod H ∧ ∀ c ∈ g, span v c ≤ H := by
    by_cases h : ∃ c, c ∈ g
    · obtain ⟨c,m,l⟩ : ∃ c ∈ g, ∀ i ∈ g, span v i ≤ span v c := by
        standardize with h; exact Finset.exists_max_image _ _ h
      exact ⟨_, by unfold span; trop [(hg.2 c m).2.1], l⟩
    · exact ⟨0,z.G.mod_zero,by grind⟩
  refine ⟨H,m,?_⟩
  standardize with h l
  exact Test.bounded_sum.mpr fun c j =>
    Test.bounded_pull.mpr (((h c j).bounded v).mono (l c j))

open scoped Classical in
/-- The firings `p` and `q` agree on every key of `s`. -/
@[internal] def Agree (s : HFinset (keys (abc z))) (p q : Firing x) :=
  ★(∀ j ∈ s, p j = q j)

open scoped Classical in
theorem agree_iff (s) (q : Firing x) :
    Agree s p q ↔ ∀ j ∈ s, p.send v j = q.send v j := by standardize; rfl

open scoped Classical in
theorem panel_agree {s} {p q : Firing x} (h : Agree s p q) {g}
    (l : root g ≤ s) : p.panel v g = q.panel v g := by
  standardize with h l; exact Assign.panel_agree _ _ _ _ fun j m => h j (l m)

open scoped Classical in
/-- Admissible: sinks on open variables. -/
def Ok (ω : Oracle.Eye) (v : Mode z) (p : Firing x) :=
  x.Ready ∧ ∀ j, (stock z).OpenKey j → (p.send v j).Sink ω

open scoped Classical in
/-- Free on `s`: admissible; source mirror; other admissible assignments
factor on `s` via sink. -/
structure Free (ω : Oracle.Eye) (v : Mode z) (s : HFinset (keys (abc z)))
    (p : Firing x) : Prop where
  mirror : x.Mirror ω
  ok : p.Ok ω v
  lifts {y : Bed z} (q : Firing y) : q.Ok ω v → ∃ f : Link y x, f.Sink ω ∧ Agree s (p.pre f) q

end Firing
end OAI.NumberTheory.EllipticRank.Forge
