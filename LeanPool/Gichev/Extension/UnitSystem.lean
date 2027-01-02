/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.FiniteBranches

/-!
# Equations and derivatives for intersections on the unit sphere
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

/-- A point of real three-space represented as a triple. -/
abbrev Pt := ℝ × ℝ × ℝ
/-- A real perturbation parameter together with a point of three-space. -/
abbrev Param := ℝ × Pt

/-- The closed cube of triples with each coordinate between minus one and one. -/
def ball : Set Pt := box ×ˢ box ×ˢ box
theorem ball_compact : IsCompact ball :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma in_ball {x y t : ℝ} (h : Unit3 x y t) : (x, y, t) ∈ ball := by
  unfold Unit3 at h
  change x ∈ box ∧ y ∈ box ∧ t ∈ box
  simp only [box, Set.mem_Icc]
  constructor
  · constructor <;> nlinarith [sq_nonneg y, sq_nonneg t]
  constructor
  · constructor <;> nlinarith [sq_nonneg x, sq_nonneg t]
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- Evaluate a function of three real variables on a coordinate triple. -/
def read (f : V) (w : Pt) := f w.1 w.2.1 w.2.2
/-- Squared Euclidean norm minus one, vanishing on the unit sphere. -/
def sq (p : Pt) := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1
/-- Combine the unit sphere equation with two parameter-dependent equations. -/
def system (f g : ℝ → V) (w : Param) : Pt :=
  (sq w.2, read (f w.1) w.2, read (g w.1) w.2)

lemma root_eq (f g : ℝ → V) (w : Param) :
    system f g w = 0 ↔ PairSet (f w.1) (g w.1) w.2 := by
  simp only [system, Prod.mk_eq_zero, PairSet, sq, sub_eq_zero, Unit3, read]

/-- Regularity of a spherical intersection in triple coordinates. -/
def regAt (f g : V) (w : Pt) := Regular f g w.1 w.2.1 w.2.2

lemma system_deriv {f g : ℝ → V} (hf : ContDiff ℝ 1 (system f g))
    (p : Param) (v : Pt) :
    HasDerivAt (fun t : ℝ => system f g (p.1, p.2 + t • v)) (dx (system f g) p v) 0 := by
  have t : HasDerivAt (fun t : ℝ => (p.1, p.2 + t • v)) (0, v) 0 := by
    exact (hasDerivAt_const _ _).prodMk (by
      simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p.2))
  have D : HasFDerivAt (system f g) (fderiv ℝ (system f g) p)
      ((fun t : ℝ => (p.1, p.2 + t • v)) 0) := by
    simpa using ((hf.differentiable one_ne_zero) p).hasFDerivAt
  exact D.comp_hasDerivAt 0 t

lemma invertible_iff {f g : ℝ → V} (hf : ContDiff ℝ 1 (system f g))
    (p : Param) :
    (dx (system f g) p).IsInvertible ↔ regAt (f p.1) (g p.1) p.2 := by
  rcases p with ⟨e, x, y, t⟩
  let L := dx (system f g) (e, x, y, t)
  have D (i j k : ℝ) :
      2 * (x * i + y * j + t * k) = (L (i, j, k)).1 ∧
      HasDerivAt (Trace (f e) x y t i j k) (L (i, j, k)).2.1 0 ∧
      HasDerivAt (Trace (g e) x y t i j k) (L (i, j, k)).2.2 0 := by
    have H := system_deriv hf (e, x, y, t) (i, j, k)
    refine ⟨?_, H.snd.fst, H.snd.snd⟩
    have A := ((((line x i).pow 2).add ((line y j).pow 2)).add ((line t k).pow 2)).sub_const 1
    convert A.unique H.fst using 1
    ring
  constructor
  · intro hinv i j k ht a b
    obtain ⟨u, v, w⟩ := D i j k
    have z : L (i, j, k) = 0 := Prod.ext (by rw [←u, ht, mul_zero];rfl)
      (Prod.ext (v.unique a) (w.unique b))
    have r : (i, j, k) = (0 : Pt) := hinv.injective (z.trans (map_zero L).symm)
    simpa only [Prod.mk_eq_zero] using r
  intro h
  apply inv_of_ker
  rintro ⟨i, j, k⟩ hz
  obtain ⟨u, v, w⟩ := D i j k
  change L (i, j, k) = 0 at hz
  rw [hz] at u v w
  have ht := (mul_eq_zero.mp (show 2 * (x * i + y * j + t * k) = 0 from u)).resolve_left two_ne_zero
  obtain ⟨rfl, rfl, rfl⟩ := h i j k ht v w
  rfl

end SplitRoots.Joint
end
