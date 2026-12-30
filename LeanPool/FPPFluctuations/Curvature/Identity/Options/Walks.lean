/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Ring

/-! Splitting and pricing layer crossings, including walks at zero layer width. -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem options_iInf_add {α : Type*} (f : α → EReal) (a : EReal)
    (hb : a = ⊥ → Nonempty α) (ht : a = ⊤ → (⨅ x, f x) ≠ ⊥) :
    (⨅ x, f x) + a = ⨅ x, f x + a := by
  cases a with
  | bot =>
    have := hb rfl
    simp only [EReal.add_bot, iInf_const]
  | coe r =>
    let e : EReal ≃o EReal :=
      { toFun := fun x => x + (r : EReal)
        invFun := fun x => x - (r : EReal)
        left_inv := fun _ => EReal.add_sub_cancel_right
        right_inv := fun _ => EReal.sub_add_cancel
        map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right }
    exact e.map_iInf f
  | top =>
    rw [EReal.add_top_of_ne_bot (ht rfl)]
    symm
    apply top_unique
    exact le_iInf fun x =>
      (EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot (ht rfl) (iInf_le f x))).ge

theorem options_iInf_add_coe {α : Type*} (f : α → EReal) (a : ℝ) :
    (⨅ x, f x) + (a : EReal) = ⨅ x, f x + (a : EReal) :=
  options_iInf_add f _ (fun h => (EReal.coe_ne_bot a h).elim)
    (fun h => (EReal.coe_ne_top a h).elim)

theorem options_add_iInf_of_ne_bot {α β : Type*} (f : α → EReal) (g : β → EReal)
    (hf : (⨅ x, f x) ≠ ⊥) (hg : (⨅ y, g y) ≠ ⊥) :
    (⨅ x, f x) + (⨅ y, g y) = ⨅ x, ⨅ y, f x + g y := by
  rw [options_iInf_add f _ (fun h => (hg h).elim) (fun _ => hf)]
  congr 1
  funext x
  have hx := ne_bot_of_le_ne_bot hf (iInf_le f x)
  rw [add_comm, options_iInf_add g _ (fun h => (hx h).elim) (fun _ => hg)]
  simp only [add_comm]

/-- The walks between two specified sites that use only their prescribed layers. -/
abbrev OptionsLayerWalk (L : ℕ) (i j y w : ℤ) :=
  {p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w) // IsLayeredWalk L i j p}

theorem options_walk_iInf {α : Type*} [CompleteLattice α] {L : ℕ} {i j y w : ℤ}
    (f : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w) → α) :
    (⨅ p : OptionsLayerWalk L i j y w, f p.val) = ⨅ (p) (_ : IsLayeredWalk L i j p), f p :=
  iInf_subtype (f := fun p : OptionsLayerWalk L i j y w => f p.val)

private theorem options_coe_ennreal_iInf {α : Type*} (f : α → ℝ≥0∞) :
    ((⨅ x, f x : ℝ≥0∞) : EReal) = ⨅ x, (f x : EReal) := by
  apply le_antisymm
  · exact le_iInf fun x => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f x)
  · have h : (0 : EReal) ≤ ⨅ x, (f x : EReal) :=
      le_iInf fun x => EReal.coe_ennreal_nonneg _
    rw [← EReal.coe_toENNReal h]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iInf fun x => (EReal.toENNReal_coe (x := f x)) ▸
        EReal.toENNReal_le_toENNReal (iInf_le (fun z => (f z : EReal)) x))

theorem options_kernelPrice_cutSite (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j y w : ℤ) :
    kernelPrice μ t (cutSite L j w - cutSite L i y) =
      dualSlopeCost μ (deriv (slopeCost μ) t) * (((j - i : ℤ) : ℝ) * L) +
        deriv (slopeCost μ) t * ((w : ℝ) - y) := by
  change _ * (((j * (L : ℤ) - i * L : ℤ) : ℝ)) + _ * ((w - y : ℤ) : ℝ) = _
  push_cast
  ring

theorem options_layerKernel_eq (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i : ℤ)
    (ω : Config 1) (y w : ℤ) :
    layerKernel μ t L i ω y w =
      ⨅ p : OptionsLayerWalk L i (i + 1) y w, (kernelCost μ t ω p.val : EReal) := by
  have he : cutSite L (i + 1) w - cutSite L i y = vtx L (w - y) := by
    apply Prod.ext
    · change (i + 1) * (L : ℤ) - i * L = L
      ring
    · rfl
  unfold layerKernel
  rw [layeredTime, ← options_walk_iInf, options_coe_ennreal_iInf, sub_eq_add_neg, ← EReal.coe_neg,
    options_iInf_add_coe]
  simp only [kernelCost, he, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, sub_eq_add_neg]

theorem options_kernelCost_append (μ : PtNorm 1) (t : ℝ) (ω : Config 1) {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v) :
    kernelCost μ t ω (p.append q) = kernelCost μ t ω p + kernelCost μ t ω q := by
  simp only [kernelCost, walkCost_append, NNReal.coe_add, kernelPrice, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Int.cast_sub]
  ring

theorem options_layerWalk_nil_range {L : ℕ} (i j : ℤ) (x : Vertex 1) :
    IsLayeredWalk L i j (.nil : (latticeGraph 1).Walk x x) := by
  simp [IsLayeredWalk]

theorem options_kernelCost_nil (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (x : Vertex 1) :
    kernelCost μ t ω (.nil : (latticeGraph 1).Walk x x) = 0 := by
  simp [kernelCost, kernelPrice, walkCost]

theorem options_layerWalk_same_cut {L : ℕ} {i : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i i p) :
    ∃ h : u = v, p = (Walk.nil : (latticeGraph 1).Walk u u).copy rfl h := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons h p =>
    have hd := hp.1 ⟨(_, _), h⟩ List.mem_cons_self
    exact (not_lt_of_ge hd.2.1 hd.2.2).elim

theorem options_layerWalk_split {L : ℕ} {i j k y w : ℤ} (hij : i ≤ j) (hjk : j ≤ k)
    (p : OptionsLayerWalk L i k y w) :
    ∃ (x : ℤ) (a : OptionsLayerWalk L i j y x) (b : OptionsLayerWalk L j k x w),
      p.val = a.val.append b.val := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hcut (a b : ℤ) : cutSite 0 a b = vtx 0 b := by
      change vtx (a * (0 : ℤ)) b = _
      rw [mul_zero]
    by_cases hj : j ≤ 0
    · refine ⟨y, ?_⟩
      unfold OptionsLayerWalk
      generalize he : cutSite 0 j y = u
      have hu : u = cutSite 0 i y := he.symm.trans ((hcut j y).trans (hcut i y).symm)
      clear he
      subst u
      refine ⟨⟨.nil, options_layerWalk_nil_range i j _⟩, ⟨p.val, ⟨?_, p.property.2⟩⟩, rfl⟩
      intro d hd
      have hh := p.property.1 d hd
      exact ⟨hh.1, by simpa only [layerOf, Nat.cast_zero, Int.ediv_zero] using hj, hh.2.2⟩
    · refine ⟨w, ?_⟩
      unfold OptionsLayerWalk
      generalize he : cutSite 0 j w = u
      have hu : u = cutSite 0 k w := he.symm.trans ((hcut j w).trans (hcut k w).symm)
      clear he
      subst u
      refine ⟨⟨p.val, ⟨?_, p.property.2⟩⟩, ⟨.nil, options_layerWalk_nil_range j k _⟩, ?_⟩
      · intro d hd
        have hh := p.property.1 d hd
        refine ⟨hh.1, hh.2.1, ?_⟩
        simpa only [layerOf, Nat.cast_zero, Int.ediv_zero] using lt_of_not_ge hj
      · rw [Walk.append_nil]
  · obtain ⟨a, b, hab, ha, hb⟩ := exists_append_walkCutHeight hL hij hjk p.val p.property
    exact ⟨_, ⟨a, ha⟩, ⟨b, hb⟩, hab⟩

theorem options_layerWalk_nonempty {L : ℕ} (hL : 2 ≤ L) (i y w : ℤ) :
    Nonempty (OptionsLayerWalk L i (i + 1) y w) := by
  by_contra! h
  have htop : layeredTime L i (i + 1) (fun _ => 0) y w = ⊤ := by
    rw [layeredTime, ← options_walk_iInf]
    exact top_unique (le_iInf fun p : OptionsLayerWalk L i (i + 1) y w => (h.false p).elim)
  rw [layeredTime_succ (by omega)] at htop
  have he : (i + 1) * (L : ℤ) = i * L + L := by rw [add_mul, one_mul]
  have hw : i * (L : ℤ) + 2 ≤ (i + 1) * L := by omega
  apply (stripTime_lt_top hw (fun _ => 0) ?_ ?_).ne htop
  · change i * (L : ℤ) ≤ i * L ∧ i * (L : ℤ) ≤ (i + 1) * L
    exact ⟨le_rfl, by omega⟩
  · change i * (L : ℤ) ≤ (i + 1) * L ∧ (i + 1) * (L : ℤ) ≤ (i + 1) * L
    exact ⟨by omega, le_rfl⟩

theorem options_layerWalk_height_eq {L : ℕ} {i j : ℤ} (hL : L < 2) (hi : 1 ≤ i)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p) :
    u.2 0 = v.2 0 := by
  induction p with
  | nil => rfl
  | @cons u x v h p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, x), h⟩
    have hd := hp.1 d List.mem_cons_self
    have hu : u.2 0 = x.2 0 := by
      have hcases : L = 0 ∨ L = 1 := by omega
      rcases hcases with rfl | rfl
      · have hz : layerOf 0 ⟨d.edge, d.edge_mem⟩ = 0 := by simp [layerOf]
        rw [hz] at hd
        omega
      · have hne : u.1 ≠ x.1 := fun hh => hd.1 ⟨hh, one_dvd _⟩
        rcases latticeGraph_adj.mp h with rfl | rfl | ⟨_, rfl | rfl⟩
        · simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
        · simp only [Prod.snd_sub, Pi.sub_apply, Pi.zero_apply, sub_zero]
        · exact (hne (add_zero _).symm).elim
        · exact (hne (sub_zero _).symm).elim
    apply hu.trans (ih ⟨fun e he => hp.1 e (List.mem_cons_of_mem _ he), ?_⟩)
    exact (List.pairwise_cons.mp hp.2).2

end FPPCurvature
