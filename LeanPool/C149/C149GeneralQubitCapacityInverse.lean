/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitSixBranches

/-! The printed rational radical is the actual inverse, including well-defined
nonzero denominator, on the source capacity interval. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma Cap_radical (z : ℝ) :
    2*P.Cap z=(P.alpha+P.beta)*z+
      (P.beta-P.alpha)*Real.sqrt (z*(z-P.d)) := by
  change 2*(P.alpha*z+(P.beta-P.alpha)*P.m z)=_
  rw [P.m_formula]
  ring
lemma Cap_pos (z : ℝ) (hz : P.d ≤ z) : 0<P.Cap z := by
  have hz0 : 0<z := lt_of_lt_of_le P.d_pos hz
  exact lt_of_lt_of_le (mul_pos P.ha hz0) (P.Cap_ge z hz)
lemma inverse_at_capacity (z : ℝ) (hz : P.d ≤ z) : P.capInv (P.Cap z)=z := by
  let x := P.Cap z
  let D := (P.alpha+P.beta)*x-(P.beta-P.alpha)^2*P.d/4
  let R := Real.sqrt (z*(z-P.d))
  have hz0 : 0<z := lt_of_lt_of_le P.d_pos hz
  have hx0 : 0<x := P.Cap_pos z hz
  have hg : 0≤P.beta-P.alpha := sub_nonneg.mpr P.hab
  have hA : 0<P.alpha+P.beta := add_pos P.ha P.beta_pos
  have hR : 0≤R := Real.sqrt_nonneg _
  have hRsq : R^2=z*(z-P.d) := Real.sq_sqrt (mul_nonneg hz0.le (sub_nonneg.mpr hz))
  have hcap : 2*x=(P.alpha+P.beta)*z+(P.beta-P.alpha)*R := P.Cap_radical z
  have hquad : P.alpha*P.beta*z^2-D*z+x^2=0 := by
    dsimp [D]
    linear_combination ((2*x-(P.alpha+P.beta)*z+(P.beta-P.alpha)*R)/4)*hcap+
      ((P.beta-P.alpha)^2/4)*hRsq
  have hsignEq : D-2*P.alpha*P.beta*z=
      (P.beta-P.alpha)^2*(2*z-P.d)/4+
        (P.alpha+P.beta)*(P.beta-P.alpha)*R/2 := by
    dsimp [D]
    linear_combination ((P.alpha+P.beta)/2)*hcap
  have hsign : 0≤D-2*P.alpha*P.beta*z := by
    rw [hsignEq]
    have hzd : 0≤2*z-P.d := by linarith
    positivity
  have hdisc : D^2-4*P.alpha*P.beta*x^2=(D-2*P.alpha*P.beta*z)^2 := by
    linear_combination (-4*P.alpha*P.beta)*hquad
  have hroot : Real.sqrt (D^2-4*P.alpha*P.beta*x^2)=D-2*P.alpha*P.beta*z := by
    rw [hdisc,Real.sqrt_sq hsign]
  have hden : D+(D-2*P.alpha*P.beta*z)≠0 := by
    intro he
    have hx2 := sq_pos_of_pos hx0
    nlinarith [hquad]
  change 2*x^2/(D+Real.sqrt (D^2-4*P.alpha*P.beta*x^2))=z
  rw [hroot]
  apply (div_eq_iff hden).2
  nlinarith [hquad]
lemma capInv_mem (xi : ℝ) (hxi : xi ∈ Set.Icc (P.Cap P.d) (P.Cap 1)) :
    P.capInv xi∈Set.Icc P.d 1 := by
  obtain ⟨z,hz,he⟩ := P.exists_capacity xi hxi
  rw [←he,P.inverse_at_capacity z hz.1]
  exact hz
lemma Cap_capInv (xi : ℝ) (hxi : xi ∈ Set.Icc (P.Cap P.d) (P.Cap 1)) :
    P.Cap (P.capInv xi)=xi := by
  obtain ⟨z,hz,he⟩ := P.exists_capacity xi hxi
  rw [←he,P.inverse_at_capacity z hz.1]
lemma capInv_mem_late (xi : ℝ) (hxi : xi ∈ Set.Icc (P.Cap P.zs) (P.Cap 1)) :
    P.capInv xi∈Set.Icc P.zs 1 := by
  have hCd := P.Cap_strictMono.monotoneOn (by change P.d≤P.d; rfl) P.zs_mem.1 P.zs_mem.1
  have hxall : xi∈Set.Icc (P.Cap P.d) (P.Cap 1) := ⟨le_trans hCd hxi.1,hxi.2⟩
  have hm := P.capInv_mem xi hxall
  have he := P.Cap_capInv xi hxall
  refine ⟨?_,hm.2⟩
  by_contra hh
  have hlt : P.capInv xi<P.zs := lt_of_not_ge hh
  have hc := P.Cap_strictMono hm.1 P.zs_mem.1 hlt
  rw [he] at hc
  linarith [hxi.1]
lemma H_curved (xi : ℝ) (hxi : xi ∈ Set.Icc (P.Cap P.zs) (P.Cap 1)) :
    P.H xi=P.a*xi+P.alpha*P.L (P.capInv xi) := by
  have hm := P.capInv_mem_late xi hxi
  have hCd := P.Cap_strictMono.monotoneOn (by change P.d≤P.d; rfl) P.zs_mem.1 P.zs_mem.1
  have he := P.Cap_capInv xi ⟨le_trans hCd hxi.1,hxi.2⟩
  have h := P.H_curved_at_capacity (P.capInv xi) hm
  rwa [he] at h

end C149.GeneralQubitScalar.Params
