/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Anchors
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assembly
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The two consecutive prescribed crossings on each side of the completed center. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Concatenating the prescribed rows gives the incoming and outgoing walks and their
net reduced costs, with the two intermediate anchors shared exactly. -/
theorem upper_prescribed_row_walks (μ : PtNorm 1) (t r : ℝ) (L d s : ℕ) (o : Site)
    (S : Fin 4 → ℝ) (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1))
    (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ) (ω : Config 1)
    (hL : (L : ℝ) ≠ 0) (hr : r = 2 * s * L) (hQ : 0 < scaleR μ r t)
    (hW : scaleW μ r t ≠ 0)
    (hrows : RowsPrescribed μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω)
    (J : Cls) :
    let a := scaledCut L r o (-2)
    let b := scaledCut L r o (-1 / 2)
    let c := scaledCut L r o (1 / 2)
    let e := scaledCut L r o 2
    let x := fun i y => cutSite L i (upperAnchorHeight μ t r L d o i y)
    (∃ p : (latticeGraph 1).Walk (x a (y₁ J)) (x b (y₂ J)),
      IsLayeredWalk L a b p ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
          -x₁ J + x₂ J + (-S 0 - S 1 + 2 * εv) * scaleR μ r t) ∧
    (∃ p : (latticeGraph 1).Walk (x c y₃) (x e y₄),
      IsLayeredWalk L c e p ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
          z₃ - z₄ + (-S 2 - S 3 + 2 * εv) * scaleR μ r t) := by
  dsimp only
  let a := scaledCut L r o (-2)
  let b := scaledCut L r o (-1)
  let c := scaledCut L r o (-1 / 2)
  let e := scaledCut L r o (1 / 2)
  let f := scaledCut L r o 1
  let g := scaledCut L r o 2
  have ha : a = (o.1 : ℤ) - 4 * s := by
    unfold a
    convert upper_scaledCut_eq L (r := r) o (-2) (-4 * (s : ℤ)) hL (by rw [hr]; push_cast; ring)
    using 1
    omega
  have hb : b = (o.1 : ℤ) - 2 * s := by
    unfold b
    convert upper_scaledCut_eq L (r := r) o (-1) (-2 * (s : ℤ)) hL (by rw [hr]; push_cast; ring)
    using 1
    omega
  have hc : c = (o.1 : ℤ) - s := by
    unfold c
    convert upper_scaledCut_eq L (r := r) o (-1 / 2) (-(s : ℤ)) hL (by rw [hr]; push_cast; ring)
    using 1
    omega
  have he : e = (o.1 : ℤ) + s := upper_scaledCut_eq L o (1 / 2) s hL (by rw [hr]; push_cast; ring)
  have hf : f = (o.1 : ℤ) + 2 * s :=
    upper_scaledCut_eq L o 1 (2 * (s : ℤ)) hL (by rw [hr]; push_cast; ring)
  have hg : g = (o.1 : ℤ) + 4 * s :=
    upper_scaledCut_eq L o 2 (4 * (s : ℤ)) hL (by rw [hr]; push_cast; ring)
  have hlen (i : Fin 4) : rowLayers L r i = if i = 0 ∨ i = 3 then 2 * s else s := by
    apply upper_rowLayers_eq _ _ _ hL
    fin_cases i <;> norm_num [rowLength, hr] <;> ring
  have htime (i : Fin 4) : rowLength i * r = (rowLayers L r i : ℝ) * L := by
    rw [hlen]
    fin_cases i <;> norm_num [rowLength, hr] <;> ring
  have hab : rowCut L r o 0 + rowLayers L r 0 = b := by
    change a + rowLayers L r 0 = b
    rw [ha, hb, hlen]
    norm_num
    omega
  have hbc : rowCut L r o 1 + rowLayers L r 1 = c := by
    change b + rowLayers L r 1 = c
    rw [hb, hc, hlen]
    norm_num
    omega
  have hef : rowCut L r o 2 + rowLayers L r 2 = f := by
    change e + rowLayers L r 2 = f
    rw [he, hf, hlen]
    norm_num
    omega
  have hfg : rowCut L r o 3 + rowLayers L r 3 = g := by
    change f + rowLayers L r 3 = g
    rw [hf, hg, hlen]
    norm_num
    omega
  have hstart0 : rowCut L r o 0 = a := rfl
  have hstart1 : rowCut L r o 1 = b := rfl
  have hstart2 : rowCut L r o 2 = e := rfl
  have hstart3 : rowCut L r o 3 = f := rfl
  obtain ⟨h0, h1, h2, h3⟩ := hrows
  let l : Fin 2 := if J = .A then 0 else 1
  have hl : clsOf l = J := by cases J <;> decide
  have hWalk0 := upper_channel_crossing μ t r 1 (S 0) Hs εv L d o 0
    (fun l a => lerp (y₁ (clsOf l)) (sideHeight (clsOf l)) a)
    (fun l => -x₁ (clsOf l)) (box 0) ω hQ hW h0 (htime 0) l
  have hWalk1 := upper_channel_crossing μ t r (1 / 2) (S 1) Hs εv L d o 1
    (fun l a => lerp (sideHeight (clsOf l)) (y₂ (clsOf l)) (2 * a))
    (fun l => x₂ (clsOf l)) (box 1) ω hQ hW h1 (htime 1) l
  have hWalk2 := upper_channel_crossing μ t r (1 / 2) (S 2) Hs εv L d o 2
    (fun (_ : Fin 1) a => lerp y₃ 0 (2 * a)) (fun _ => z₃) (box 2) ω hQ hW h2 (htime 2) 0
  have hWalk3 := upper_channel_crossing μ t r 1 (S 3) Hs εv L d o 3
    (fun (_ : Fin 1) a => lerp 0 y₄ a) (fun _ => -z₄) (box 3) ω hQ hW h3 (htime 3) 0
  have hlerp0 (x y : ℝ) : lerp x y 0 = x := by simp [lerp]
  have hlerp1 (x y : ℝ) : lerp x y 1 = y := by simp [lerp]
  have hzero : (2 : ℝ) * 0 = 0 := mul_zero 2
  have hone : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hstart0] at hab
  rw [hstart1] at hbc
  rw [hstart2] at hef
  rw [hstart3] at hfg
  dsimp only at hWalk0 hWalk1 hWalk2 hWalk3
  rw [hstart0, hab, hl, hlerp0, hlerp1] at hWalk0
  rw [hstart1, hbc, hl, hzero, hone, hlerp0, hlerp1] at hWalk1
  rw [hstart2, hef, hzero, hone, hlerp0, hlerp1] at hWalk2
  rw [hstart3, hfg, hlerp0, hlerp1] at hWalk3
  obtain ⟨p0, hp0, hcost0⟩ := hWalk0
  obtain ⟨p1, hp1, hcost1⟩ := hWalk1
  obtain ⟨p2, hp2, hcost2⟩ := hWalk2
  obtain ⟨p3, hp3, hcost3⟩ := hWalk3
  have hab' : a ≤ b := by rw [ha, hb]; omega
  have hbc' : b ≤ c := by rw [hb, hc]; omega
  have hef' : e ≤ f := by rw [he, hf]; omega
  have hfg' : f ≤ g := by rw [hf, hg]; omega
  refine ⟨⟨p0.append p1, upper_layered_append hab' hbc' hp0 hp1, ?_⟩,
    ⟨p2.append p3, upper_layered_append hef' hfg' hp2 hp3, ?_⟩⟩
  · rw [reducedCost_append]
    linarith only [hcost0, hcost1]
  · rw [reducedCost_append]
    linarith only [hcost2, hcost3]

end FPPCurvature
