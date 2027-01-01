/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Laminate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Shed
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.ClonePM

/-! # Table matrices and roles on coordinates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX

namespace Params
variable (z : Params)

open scoped Classical in
theorem table_pm (f : HPerm z.L) :
    z.table (z.k.pm f) = z.prism (pprod f 1) := by
  have h := z.k.ok_pm f
  zstd z with h
  refine kit.table_eq fun x => ?_
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (f.prodCongr (Equiv.refl _)).surjective i
  have e := congrFun (Track.coe_act h x) (f a)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, algebraMap.coe_inj,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
      id_eq, Equiv.symm_apply_apply] at e ⊢
  exact congrArg (fun y => kit.b.equivFun y b) e.symm

open scoped Classical in
/-- The predicate on coordinates given by applying `d` to the first component. -/
@[internal] def role (d : IPred z.L) : IPred z.coords := ★(fun i => d i.1)

open scoped Classical in
theorem table_panelMask (d : IPred z.L) :
    z.table (z.k.panelMask d) = z.slat (z.role d) := by
  have h := z.k.ok_panelMask d
  zstd z with h
  refine kit.table_eq fun x => ?_
  funext i
  rcases i with ⟨a,b⟩
  have e := congrFun (Track.coe_act h x) a
  by_cases g : d a <;> simp only [Matrix.mulVec_diagonal, g, ↓reduceIte, one_mul,
      algebraMap.coe_inj, zero_mul, FaithfulSMul.algebraMap_eq_zero_iff] at e ⊢
  · exact congrArg (fun y => kit.b.equivFun y b) e.symm
  · simp [Kit.coord,e]

end Params

namespace Station
variable (z : Station) {s : Slot} (hs : s.Good z.u)

open scoped Classical in
theorem ver_table {A} (g : z.Pass s.mu s.mu A) (t : z.Thin (z.table A)) :
    z.ver s A = (z.windowScope hs).head (z.table A) := by
  have live := z.live hs.1
  have e := z.ev_vx live g
  rw [z.ev_self live, Hom.comp_id, Hom.id_comp] at e
  rw [← e]
  ext x
  rw [← Zone.val_inj,z.vx_val g, ← z.grid.strut_table g.ok]
  exact (z.windowScope hs).head_thin t x

open scoped Classical in
theorem play_pm (f : HPerm z.L) :
    z.ver s (z.k.pm f) = ((z.windowScope hs).tint (pprod f 1)).hom := by
  have live := z.live hs.1
  rw [Scope.tint_hom, ← z.table_pm]
  refine z.ver_table hs ⟨live.mu,live.mu,z.k.ok_pm f,?_⟩ (by rw [z.table_pm]; exact z.prism_thin _)
  unfold Params.ht; rw [z.k.ht_pm]; trop

open scoped Classical in
theorem play_panel (d : IPred z.L) :
    z.ver s (z.k.panelMask d) = (z.windowScope hs).shade (z.role d) := by
  have live := z.live hs.1
  rw [Scope.shade, ← z.table_panelMask]
  refine z.ver_table hs ⟨live.mu,live.mu,z.k.ok_panelMask d,?_⟩
    (by rw [z.table_panelMask]; exact z.slat_thin _)
  unfold Params.ht; rw [z.k.ht_panelMask]; trop

end Station
end OAI.NumberTheory.RankCircuits.Square
