/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairReal
public import LeanPool.GeneralizedRiemannHypothesis.Lib.ClassField.HeckeCharacter.LineParabolic

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM
field (known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Tame Hecke character on determinants of integral adelic points is product of residue
characters. -/

@[expose] public section

namespace GRH

namespace AutChar.HasWeight

open Matrix Prod IsIntMatrix
variable {E n} [Field E] [CMType E] [Fintype n] {μ : AutChar E} {e ψ} {s : n → _}

/-- Let μ have weight e and tame part ψ, trivial outside finitely many distinct places w_i. For
k in the stabiliser K₀ of the standard lattice, μ(det k) = ∏_i ψ_{w_i}(det(k mod w_i)). -/
lemma apply_det_eq_prod (h : μ.HasWeight e ψ) {ι} [Fintype ι] {w : ι → _} (hw : w.Injective) (hψ :
  ∀ u ∉ Set.range w, ψ u = 1) k : μ.val (detFin s k.val) = ∏ i,
  ψ (w i) (Kf.reduceAt _ k).val.det := by
  simp +contextual only [detFin, ↓G.det_snd, det_mem (mem_Kf.1 k.property), h.apply_eq, ↓det_fst,
      Pi.one_apply,
    OneMemClass.coe_one, Units.val_one, one_classical, det_one, _root_.one_zpow,
    Finset.prod_const_one, Finset.top_eq_univ, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and, not_exists, Set.mem_range, exists_false,
    not_false_eq_true, implies_true, ↓finprod_tame_eq_prod_reduceU1 (S := .map ⟨w, hw⟩ ⊤),
    reduceU1, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_toHomUnits, MonoidHom.coe_comp,
    MonoidHom.coe_ofClass, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, G.coe_det,
    snd_det, Finset.prod_map, one_mul, hψ]
  congr!; convert! RingHom.map_det ..
  simp [det_apply']; rfl

lemma apply_det_eq_one (h : μ.HasWeight e 1) {k} (hk : k ∈ Kf ..) : μ.val (detFin s k) = 1 := by
  ext; simp [h.apply_eq, det_mem (mem_Kf.1 hk), ↓finprod_tame_eq_prod_reduceU1 (S := ∅)]

end AutChar.HasWeight

end GRH
