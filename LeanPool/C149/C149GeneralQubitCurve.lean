/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitSpecialCases

/-! Complete printed six-branch evaluation of the literal scalar optimization.
This is the scalar side of Section 4; the physical optimizer equality is a
separate theorem, and no all-helper envelope claim is made here. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

/-- The six-branch qubit value at budget `xi`, with saturation at `a * beta` above `beta`. -/
def sixBranchValue (xi : ℝ) : ℝ :=
  if xi≤P.alpha*P.d then P.B P.d*xi else
  if xi≤P.alpha*P.zs then P.alpha*P.w (xi/P.alpha) else
  if xi≤P.Cap P.zs then P.a*xi+P.alpha*P.L P.zs else
  if xi≤P.Cap 1 then P.a*xi+P.alpha*P.L (P.capInv xi) else
  if xi≤P.beta then P.a*xi else P.a*P.beta

lemma branch_thresholds :
    0<P.alpha*P.d ∧ P.alpha*P.d≤P.alpha*P.zs ∧
    P.alpha*P.zs≤P.Cap P.zs ∧ P.Cap P.zs≤P.Cap 1 ∧ P.Cap 1≤P.beta := by
  refine ⟨mul_pos P.ha P.d_pos,
    mul_le_mul_of_nonneg_left P.zs_mem.1 P.ha.le,
    P.Cap_ge P.zs P.zs_mem.1,?_,P.Cap_one_le_beta⟩
  exact P.Cap_strictMono.monotoneOn P.zs_mem.1 P.d_le_one P.zs_mem.2

/-- The branch formula is an unconditional evaluation for every nonnegative
input under the physical control hypotheses in Params. -/
theorem H_eq_sixBranchValue (xi : ℝ) (hxi : 0 ≤ xi) : P.H xi=P.sixBranchValue xi := by
  unfold sixBranchValue
  split_ifs with h1 h2 h3 h4 h5
  · exact P.H_initial xi ⟨hxi,h1⟩
  · exact P.H_matched xi ⟨le_of_not_ge h1,h2⟩
  · exact P.H_linear xi ⟨le_of_not_ge h2,h3⟩
  · exact P.H_curved xi ⟨le_of_not_ge h3,h4⟩
  · exact P.H_product xi ⟨le_of_not_ge h4,h5⟩
  · exact P.H_plateau xi (le_of_not_ge h5)

/-- Simultaneous source-interval version; coinciding endpoints cause no
undefined expression or branch ambiguity. -/
theorem six_source_branches :
    (∀ xi∈Set.Icc 0 (P.alpha*P.d), P.H xi=P.B P.d*xi) ∧
    (∀ xi∈Set.Icc (P.alpha*P.d) (P.alpha*P.zs),
      P.H xi=P.alpha*P.w (xi/P.alpha)) ∧
    (∀ xi∈Set.Icc (P.alpha*P.zs) (P.Cap P.zs),
      P.H xi=P.a*xi+P.alpha*P.L P.zs) ∧
    (∀ xi∈Set.Icc (P.Cap P.zs) (P.Cap 1),
      P.H xi=P.a*xi+P.alpha*P.L (P.capInv xi)) ∧
    (∀ xi∈Set.Icc (P.Cap 1) P.beta,P.H xi=P.a*xi) ∧
    (∀ xi,P.beta≤xi→P.H xi=P.a*P.beta) :=
  ⟨P.H_initial,P.H_matched,P.H_linear,P.H_curved,P.H_product,P.H_plateau⟩

/-- Source strict hypotheses permit a genuinely nonempty matched-rate
second branch whenever d lies strictly below the interior L maximizer. -/
theorem second_branch_nonempty (hdt : P.d < P.t) :
    P.alpha*P.d<P.alpha*P.zs := by
  have hzs : P.zs=P.t := max_eq_right hdt.le
  rw [hzs]
  exact mul_lt_mul_of_pos_left hdt P.ha

end C149.GeneralQubitScalar.Params
