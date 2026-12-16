/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ScPen.Estimates

/-! Half-turn of the strip, with the two endpoint penalties exchanged. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The lattice half-turn taking the left face to the right face. -/
@[expose] def scBalLimitRotate (N : ℕ) (m : ℤ) : latticeGraph 1 ≃g latticeGraph 1 :=
  (signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)).trans
    (latticeShift (vtx N m))

theorem sc_bal_limit_rotate_apply (N : ℕ) (m : ℤ) (u : Vertex 1) :
    scBalLimitRotate N m u = vtx N m - u := by
  have hn : signedPerm (Equiv.refl _) (fun _ => -1) u = -u := by
    ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord]
  change signedPerm (Equiv.refl _) (fun _ => -1) u + vtx N m = _
  rw [hn, sub_eq_add_neg, add_comm]

private theorem sc_bal_limit_rotated_edge_iff (N : ℕ) (m : ℤ) (d : (latticeGraph 1).Dart) :
    (⟨((scBalLimitRotate N m).toHom.mapDart d).edge,
      ((scBalLimitRotate N m).toHom.mapDart d).edge_mem⟩ : Edge 1) ∈ stripEdgeSet 0 N ↔
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet 0 N := by
  have he (e : (latticeGraph 1).Dart) :
      (⟨e.edge, e.edge_mem⟩ : Edge 1) ∈ stripEdgeSet 0 N ↔
      (0 ≤ e.fst.1 ∧ e.fst.1 ≤ (N : ℤ)) ∧ (0 ≤ e.snd.1 ∧ e.snd.1 ≤ (N : ℤ)) ∧
      ¬ (e.fst.1 = 0 ∧ e.snd.1 = 0) ∧ ¬ (e.fst.1 = (N : ℤ) ∧ e.snd.1 = (N : ℤ)) := by
    constructor
    · intro h
      have hl := Sym2.mem_mk_left e.fst e.snd
      have hr := Sym2.mem_mk_right e.fst e.snd
      refine ⟨h.1 _ hl, h.1 _ hr, fun ha => h.2 ⟨0, Or.inl rfl, ?_⟩,
        fun hb => h.2 ⟨N, Or.inr rfl, ?_⟩⟩
      · intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ha.1
        · exact ha.2
      · intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hb.1
        · exact hb.2
    · rintro ⟨hl, hr, ha, hb⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hl
        · exact hr
      · rintro ⟨c, hc, h⟩
        have hends := And.intro (h _ (Sym2.mem_mk_left _ _)) (h _ (Sym2.mem_mk_right _ _))
        rcases hc with hc | hc
        · change c = 0 at hc
          exact ha (hc ▸ hends)
        · change c = (N : ℤ) at hc
          exact hb (hc ▸ hends)
  rw [he, he]
  have hf : ((scBalLimitRotate N m).toHom.mapDart d).fst.1 = (N : ℤ) - d.fst.1 := by
    change (scBalLimitRotate N m d.fst).1 = _
    rw [sc_bal_limit_rotate_apply]
    rfl
  have hs : ((scBalLimitRotate N m).toHom.mapDart d).snd.1 = (N : ℤ) - d.snd.1 := by
    change (scBalLimitRotate N m d.snd).1 = _
    rw [sc_bal_limit_rotate_apply]
    rfl
  rw [hf, hs]
  omega

private theorem sc_bal_limit_stripTime_rotate (N : ℕ) (m : ℤ) (ω : Config 1)
    (u v : Vertex 1) :
    stripTime 0 N (transport (scBalLimitRotate N m) ω) u v =
      stripTime 0 N ω (scBalLimitRotate N m u) (scBalLimitRotate N m v) := by
  let Φ := scBalLimitRotate N m
  have hwalk (p : (latticeGraph 1).Walk u v) :
      IsStripWalk 0 N (p.map Φ.toHom) ↔ IsStripWalk 0 N p := by
    constructor
    · intro hp d hd
      apply (sc_bal_limit_rotated_edge_iff N m d).mp
      apply hp
      rw [Walk.darts_map]
      exact List.mem_map_of_mem hd
    · intro hp d hd
      rw [Walk.darts_map, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      exact (sc_bal_limit_rotated_edge_iff N m d').mpr (hp d' hd')
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun p hp => ?_)
  · obtain ⟨p, hp⟩ := (walkIsoEquiv Φ u v).surjective q
    change p.map Φ.toHom = q at hp
    subst q
    rw [walkCost_map_iso]
    exact stripTime_le_walkCost 0 N (transport Φ ω) p ((hwalk p).mp hq)
  · rw [← walkCost_map_iso]
    exact stripTime_le_walkCost 0 N ω _ ((hwalk p).mpr hp)

/-- Linear reflection exchanging the coordinates and reversing their signs. -/
@[expose] def scBalLimitReflect (z : Plane) : Plane :=
  WithLp.toLp 2 fun i : Fin 2 => -z (1 - i)

theorem sc_bal_limit_reflect_zero (z : Plane) : scBalLimitReflect z 0 = -z 1 := rfl
theorem sc_bal_limit_reflect_one (z : Plane) : scBalLimitReflect z 1 = -z 0 := rfl

theorem sc_bal_limit_reflect_continuous : Continuous scBalLimitReflect := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => (PiLp.continuous_apply 2 _ _).neg

theorem sc_bal_limit_penalized_rotate (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (mode : ScPenaltyChoice) (lam : ℝ) (m : ℤ) (ω : Config 1) (z : Plane) :
    b.penalized μ 0 N (b.penalty μ mode lam) (transport (scBalLimitRotate N m) ω) z =
    b.penalized μ 0 N (b.penalty μ mode lam) ω
      (scBalLimitReflect z + (((m : ℝ) - b.t * N) / b.width μ) •
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) := by
  let s := ((m : ℝ) - b.t * N) / b.width μ
  let z' := scBalLimitReflect z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hz0 : z' 0 = -z 1 + s := by simp [z', sc_bal_limit_reflect_zero, PiLp.add_apply,
    PiLp.smul_apply]
  have hz1 : z' 1 = -z 0 + s := by simp [z', sc_bal_limit_reflect_one, PiLp.add_apply,
    PiLp.smul_apply]
  let φ := b.penalty μ mode lam
  have hpair (i k : ℤ) :
      b.penaltyPair μ 0 N φ (transport (scBalLimitRotate N m) ω) z i k =
        b.penaltyPair μ 0 N φ ω z' (m - k) (m - i) := by
    have hs : b.startHeight μ (m - k) - z' 0 = -(b.endHeight μ N k - z 1) := by
      rw [hz0]
      simp only [ScStripFrame.startHeight, ScStripFrame.endHeight, Int.cast_sub, s, sub_div]
      ring
    have he : b.endHeight μ N (m - i) - z' 1 = -(b.startHeight μ i - z 0) := by
      rw [hz1]
      simp only [ScStripFrame.startHeight, ScStripFrame.endHeight, Int.cast_sub, s, sub_div]
      ring
    have hk : b.stripKernel μ 0 N (transport (scBalLimitRotate N m) ω) i k =
        b.stripKernel μ 0 N ω (m - k) (m - i) := by
      simp only [ScStripFrame.stripKernel, Prod.fst_zero, zero_add, sc_bal_limit_stripTime_rotate,
        sc_bal_limit_rotate_apply]
      rw [show vtx N m - vtx 0 i = vtx N (m - i) by ext j <;> simp [vtx],
        show vtx N m - vtx N k = vtx 0 (m - k) by ext j <;> simp [vtx],
        stripTime_symm 0 N ω (vtx N (m - i)), show m - i - (m - k) = k - i by omega]
    simp only [ScStripFrame.penaltyPair, hk, hs, he, φ]
    rw [← sc_penalty_reflect b μ mode lam (b.startHeight μ i - z 0),
      sc_penalty_reflect b μ mode lam (-(b.endHeight μ N k - z 1)), neg_neg]
    congr 2
    exact add_comm _ _
  change (⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ 0 N φ
    (transport (scBalLimitRotate N m) ω) z i k) =
      ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ 0 N φ ω z' i k
  simp_rw [hpair]
  have hsur : Function.Surjective fun i : ℤ => m - i := fun i => ⟨m - i, sub_sub_cancel m i⟩
  calc
    (⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ 0 N φ ω z' (m - k) (m - i)) =
        ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ 0 N φ ω z' k (m - i) :=
      iInf_congr fun i => hsur.iInf_comp (fun k => b.penaltyPair μ 0 N φ ω z' k (m - i))
    _ = ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ 0 N φ ω z' k i :=
      hsur.iInf_comp (fun i => ⨅ k, b.penaltyPair μ 0 N φ ω z' k i)
    _ = _ := iInf_comm

end FPPLattice
