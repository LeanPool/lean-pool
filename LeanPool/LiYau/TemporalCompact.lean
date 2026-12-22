/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.MetricSpace.Basic
public import LeanPool.LiYau.Temporal

/-! # The temporal estimate only needs a compact neighborhood of the cylinder -/

@[expose] public section

open Set Filter Topology Metric Real
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] {t s R r : ℝ} {x : X}

theorem cyl_lift (R : ℝ) (x : X) (p : 0 < R)
    {t s r : ℝ} (j : 0 ≤ r) {z : closedBall x (2 * R)}
    (i : cyl s z r ⊆ cyl t (⟨x, mem_closedBall_self (by linarith : 0 ≤ 2 * R)⟩ :
      closedBall x (2 * R)) R) : cyl s z.val r ⊆ cyl t x R := by
  have a := i (mem_cyl_self j)
  have b := i (show (s-r^2,z) ∈ cyl s z r from
    ⟨⟨le_rfl,by nlinarith⟩,mem_closedBall_self j⟩)
  have c : r ≤ R := by nlinarith [show s ≤ t from a.1.2,show t-R^2 ≤ s-r^2 from b.1.1]
  have d : dist z.val x ≤ R := mem_closedBall.mp a.2
  rintro ⟨u,y⟩ ⟨h,l⟩
  have m : y ∈ closedBall x (2 * R) :=
    mem_closedBall.mpr (by linarith [dist_triangle y z.val x,mem_closedBall.mp l])
  exact i (show (u,(⟨y,m⟩ : closedBall x (2 * R))) ∈ cyl s z r from ⟨h,l⟩)

theorem temporal_compact {b CH R t0 : ℝ} {x0 : X} (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hR : 0 < R)
    (k : IsCompact (closedBall x0 (2 * R)))
    {u ut : ℝ → X → ℝ}
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hcu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (cyl t0 x0 R))
    (hcut : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) (cyl t0 x0 R))
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z))
    {r : ℝ} (hr : 0 < r) (hrR : r < R) {q : ℝ × X} (hq : q ∈ cyl t0 x0 r) :
    -(theta0 b CH / (R - r) ^ 2) ≤ ut q.1 q.2 / u q.1 q.2 := by
  let K := closedBall x0 (2 * R)
  have : CompactSpace K := isCompact_iff_compactSpace.mp k
  let o : K := ⟨x0,mem_closedBall_self (by linarith : 0 ≤ 2*R)⟩
  let F : ℝ × K → ℝ × X := fun z => (z.1,z.2.val)
  have m : MapsTo F (cyl t0 o R) (cyl t0 x0 R) := fun _ hz => hz
  have c : Continuous F := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have z : q.2 ∈ K := mem_closedBall.mpr
    ((mem_closedBall.mp hq.2).trans (by linarith))
  refine temporal (X:=K) (x0:=o) (t0:=t0) (u:=fun s y => u s y.val)
    (ut:=fun s y => ut s y.val) hb hCH hR (fun w h => hpos _ (m h))
    (hcu.comp c.continuousOn m) (hcut.comp c.continuousOn m)
    (fun w h => hder _ (m h)) ?_ ?_ hr hrR (q:=(q.1,⟨q.2,z⟩)) hq
  · intro s y h p i
    exact hHu _ _ _ p (cyl_lift R x0 hR (mul_nonneg (by linarith) (sqrt_nonneg _)) i)
  intro w s y h p i n
  have a : 0 ≤ b * √h := mul_nonneg (by linarith) (sqrt_nonneg _)
  have j := cyl_lift R x0 hR a i
  apply hHw _ _ _ _ p j
  intro u hu
  have l : u.2 ∈ K := mem_closedBall.mpr
    ((mem_closedBall.mp (j hu).2).trans (by linarith))
  exact n (u.1,⟨u.2,l⟩) hu

end
end LiYau
