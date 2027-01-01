/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.JordanKernel

/-! # Functoriality of the Jordan components for intertwiners and derivations -/

@[expose] public section

open Set Polynomial
namespace LiYau
noncomputable section
namespace Jordan
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S D : Module.End ℝ E} {T N : Module.End ℝ F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem intertwines (s : S.IsSemisimple) (d : IsNilpotent D) (c : Commute S D)
    (t : T.IsSemisimple) (n : IsNilpotent N) (b : Commute T N)
    (L : E →ₗ[ℝ] F) (e : ∀ v, T (L v) + N (L v) = L (S v + D v)) (v : E) :
    T (L v) = L (S v) := by
  have a : (post E T - pre F S) L + (post E N - pre F D) L = 0 := by
    ext x
    change T (L x) - L (S x) + (N (L x) - L (D x)) = 0
    rw [sub_add_sub_comm,e,map_add,sub_self]
  exact sub_eq_zero.mp (DFunLike.congr_fun
    (kernel_add (semisimple s t) (nil d n) (commute c b) a) v)

theorem derivation (s : S.IsSemisimple) (d : IsNilpotent D) (c : Commute S D)
    (L : E →ₗ[ℝ] Module.End ℝ E)
    (e : ∀ v w, (S + D) (L v w) = L ((S + D) v) w + L v ((S + D) w)) (v w : E) :
    S (L v w) = L (S v) w + L v (S w) := by
  have a := intertwines s d c (semisimple s s) (nil d d) (commute c c) L
  have b (x) : (post E S - pre E S) (L x) + (post E D - pre E D) (L x) = L (S x + D x) := by
    ext y
    change S (L x y) - L x (S y) + (D (L x y) - L x (D y)) = _
    rw [sub_add_sub_comm,← map_add]
    change (S+D) (L x y) - L x ((S+D) y) = L ((S+D) x) y
    rw [e,add_sub_cancel_right]
  exact sub_eq_iff_eq_add.mp (DFunLike.congr_fun (a b v) w)

end Jordan
end
end LiYau
