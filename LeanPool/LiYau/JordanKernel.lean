/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.JordanHom

/-! # Semisimplicity and the kernel of a commuting sum -/

@[expose] public section

open Set Polynomial
namespace LiYau
noncomputable section
namespace Jordan
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S D : Module.End ℝ E} {T N : Module.End ℝ F}

theorem nil (d : IsNilpotent D) (n : IsNilpotent N) :
    IsNilpotent (post E N - pre F D) := by
  apply (show Commute (post E N) (pre F D) from rfl).isNilpotent_sub
  · obtain ⟨k,e⟩ := n
    exact ⟨k,by ext g v;rw [post_pow,e];rfl⟩
  obtain ⟨k,e⟩ := d
  exact ⟨k,by ext g v;rw [pre_pow,e];simp⟩

theorem commute (c : Commute S D) (b : Commute T N) :
    Commute (post E T - pre F S) (post E N - pre F D) := by
  refine Commute.sub_left (Commute.sub_right ?_ rfl) (Commute.sub_right rfl ?_)
  · change post E T * post E N = post E N * post E T
    ext g v
    exact DFunLike.congr_fun b.eq (g v)
  · change pre F S * pre F D = pre F D * pre F S
    ext g v
    exact congrArg g (DFunLike.congr_fun c.eq.symm v)

theorem kernel (s : S.IsSemisimple) (v : E) (h : S (S v) = 0) : S v = 0 := by
  have i : LinearMap.ker S ∈ S.invtSubmodule := by
    apply (Module.End.mem_invtSubmodule S).mpr
    intro w j
    change S w = 0 at j
    change S (S w) = 0
    rw [j,map_zero]
  obtain ⟨W,a,c⟩ := Module.End.isSemisimple_iff.mp s _ i
  obtain ⟨x,l,y,k,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ LinearMap.ker S ⊔ W by rw [c.sup_eq_top];trivial)
  apply Submodule.disjoint_def.mp c.disjoint _ h
  change S x = 0 at l
  rw [map_add,l,zero_add]
  exact (Module.End.mem_invtSubmodule _).mp a k

theorem kernel_power (s : S.IsSemisimple) {m : ℕ} (v : E) (h : (S ^ m) v = 0) :
    S v = 0 := by
  induction m generalizing v with
  | zero => change v = 0 at h; rw [h,map_zero]
  | succ m ih => rw [pow_succ] at h; exact kernel s _ (ih _ h)

theorem kernel_add (s : S.IsSemisimple) (d : IsNilpotent D) (c : Commute S D)
    {v : E} (h : S v + D v = 0) : S v = 0 := by
  have e : S v = (-D) v := eq_neg_of_add_eq_zero_left h
  have k (n : ℕ) : (S^n) v = ((-D)^n) v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ,mul_apply_eq_comp,ih,← mul_apply_eq_comp,
        (c.neg_right.pow_right n).eq,mul_apply_eq_comp,e]
      rfl
  obtain ⟨n,i⟩ := d.neg
  exact kernel_power s v (m:=n) (by rw [k,i];rfl)

end Jordan
end
end LiYau
