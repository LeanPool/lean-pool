/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Loss

/-! # Interval test for the retained-shift inequality -/

public section
namespace Lieb.Response
namespace Bound
open Real Scalar

/-- The exact rational scale of the first response component. -/
@[expose] def A : Frac := ⟨926,100,by decide⟩
/-- The exact rational scale of the second response component. -/
@[expose] def P : Frac := ⟨1014,1000,by decide⟩
/-- The rational normalized mixture scale in the checker. -/
@[expose] def B : Frac := ⟨7050072,3750000,by decide⟩
/-- The exact rational coefficient of the retention-ratio correction. -/
@[expose] def K : Frac := ⟨1399245243,25000000000,by decide⟩
/-- The exact weight of the second response term. -/
@[expose] def T : Frac := ⟨268,1000,by decide⟩
/-- The complementary weight of the first response term. -/
@[expose] def S : Frac := ⟨732,1000,by decide⟩
/-- The largest slope parameter allowed in the finite response checker. -/
@[expose] def M : Frac := ⟨15,4,by decide⟩
/-- The rational expression for the retention ratio. -/
@[expose] def ratio (q : Frac) := 2/(1+q*q)
/-- The rational quadratic penalty in the response comparison. -/
@[expose] def penalty (q : Frac) := (⟨2442,10000,by decide⟩ : Frac)*q*(M-q)

theorem A_eq : A.val = a := by norm_num [A,a,Frac.val_mk]
theorem P_eq : P.val = p := by norm_num [P,p,Frac.val_mk]
theorem B_eq : B.val = b := by norm_num [B,b,a,p,θ,Frac.val_mk]
theorem K_eq : K.val = α := by norm_num [K,α,κ,θ,D,Frac.val_mk]
theorem T_eq : T.val = θ := by norm_num [T,θ,Frac.val_mk]
theorem S_eq : S.val = 1-θ := by norm_num [S,θ,Frac.val_mk]
theorem M_eq : M.val = 15/4 := by norm_num [M,Frac.val_mk]

theorem ratio_eq (q : Frac) : (ratio q).val = Frame.ratio q.val := by
  have hp : 0 < (1+q*q).val := by rw [Frac.val_add, Frac.one, Frac.val_mul, ← sq]; positivity
  rw [ratio, Frac.val_div _ hp, Frac.val_add, Frac.val_mul, Frac.one, Frac.two, Frame.ratio, sq]

theorem penalty_eq {q : Frac} (hq : q.val ≤ 1) : (penalty q).val = L q.val := by
  have ht : q.val ≤ M.val := hq.trans (by rw [M_eq]; norm_num)
  rw [penalty, Frac.val_mul, Frac.val_mul, Frac.val_sub ht, M_eq]
  norm_num [Frac.val_mk,L,κ]

/-- Endpoints for the shift, retention and product of the two. -/
structure Box where
  /-- The lower endpoint of the response argument. -/
  x : Frac
  /-- The upper endpoint of the response argument. -/
  y : Frac
  /-- The lower endpoint of the slope parameter. -/
  l : Frac
  /-- The upper endpoint of the slope parameter. -/
  h : Frac
  /-- An upper bound on the linear cost input over the box. -/
  cost : Frac

namespace Box

variable (d : Box)

/-- The lower response estimate obtained from the two mixture terms. -/
@[expose] def gain := S*mass (A*d.x) 0 + T*mass (P*d.x) (penalty d.h)

/-- The upper cost estimate including the retention correction and the truncated loss. -/
@[expose] def price :=
  B*d.cost + K*(ratio d.l*ratio d.l-1)*d.h*(M-d.h) +
    S*retained*penalty d.h*loss d.h (A*d.y)

/-- Checks the directed-rounding conditions for the response bound on the box. -/
@[expose] def check : Bool :=
  d.price.valid && d.price.up.le (d.l * ratio d.h * d.gain.down)

/-- The domain and bounding inequalities relating a real input to a checked box. -/
structure Contains (x q : ℝ) : Prop where
  hp : 0 < d.x.val
  hx : d.x.val ≤ x
  hy : x ≤ d.y.val
  hq : 0 < d.l.val
  hl : d.l.val ≤ q
  hh : q ≤ d.h.val
  hu : d.h.val ≤ 1
  hw : x*q ≤ d.cost.val

variable {d} {x q : ℝ}

theorem Contains.gain_le (h : d.Contains x q) :
    d.gain.val ≤ (1-θ)*ψ 0 (a*x) + θ*ψ (L q) (p*x) := by
  have ha : 0 < a := by norm_num [a]
  have hp : 0 < p := by norm_num [p]
  have hi : 0 < (A*d.x).val := by rw [Frac.val_mul,A_eq]; exact mul_pos ha h.hp
  have hj : 0 < (P*d.x).val := by rw [Frac.val_mul,P_eq]; exact mul_pos hp h.hp
  have h₁ := mass_le _ 0 hi
  have h₂ := mass_le _ (penalty d.h) hj
  rw [Frac.val_mul,A_eq,Frac.zero] at h₁
  rw [Frac.val_mul,P_eq,penalty_eq h.hu] at h₂
  rw [gain, Frac.val_add, Frac.val_mul, Frac.val_mul, S_eq, T_eq]
  refine add_le_add (mul_le_mul_of_nonneg_left (h₁.trans ?_) (by norm_num [θ]))
    (mul_le_mul_of_nonneg_left (h₂.trans ?_) (by norm_num [θ]))
  · exact ψ_mono le_rfl le_rfl (mul_pos ha h.hp).le (mul_le_mul_of_nonneg_left h.hx ha.le)
  · exact ψ_mono (L_nonneg (h.hq.le.trans h.hl) (h.hh.trans h.hu)) (L_mono h.hh h.hu)
      (mul_pos hp h.hp).le (mul_le_mul_of_nonneg_left h.hx hp.le)

theorem Contains.penalty_ge (h : d.Contains x q) :
    α*(Frame.ratio q^2-1)*q*(15/4-q) ≤
      (K*(ratio d.l*ratio d.l-1)*d.h*(M-d.h)).val := by
  have hq := h.hq.le.trans h.hl
  have hr := ratio_ge hq (h.hh.trans h.hu)
  have hs := ratio_anti h.hq.le h.hl
  have ht : (1:Frac).val ≤ (ratio d.l*ratio d.l).val := by
    rw [Frac.val_mul, Frac.one, ratio_eq]
    nlinarith
  have hm : d.h.val ≤ M.val := h.hu.trans (by rw [M_eq]; norm_num)
  rw [Frac.val_mul, Frac.val_mul, Frac.val_mul, Frac.val_sub ht, Frac.val_sub hm, K_eq,
    Frac.val_mul, ratio_eq, Frac.one, M_eq, ← sq]
  rw [mul_assoc _ q, mul_assoc _ d.h.val]
  have hα : 0 < α := by norm_num [α,κ,D,θ]
  have hc : q*(15/4-q) ≤ d.h.val*(15/4-d.h.val) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.hh) (show 0 ≤ 15/4-q-d.h.val by
      linarith [h.hh,h.hu])]
  have hratio : Frame.ratio q ^ 2 - 1 ≤ Frame.ratio d.l.val ^ 2 - 1 := by nlinarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hratio hα.le) hc
    (mul_nonneg hq (by linarith [h.hh,h.hu])) (mul_nonneg hα.le (by nlinarith))

theorem Contains.loss_ge (h : d.Contains x q) :
    (1-θ)*D*L q*Δ q (a*x) ≤ (S*retained*penalty d.h*loss d.h (A*d.y)).val := by
  have hq := h.hq.trans_le h.hl
  have ha : 0 < a := by norm_num [a]
  have ht : 0 < (A*d.y).val := by
    rw [Frac.val_mul, A_eq]
    exact mul_pos ha (h.hp.trans_le (h.hx.trans h.hy))
  have hd := Bound.loss_ge (hq.trans_le h.hh) h.hu ht
  rw [Frac.val_mul, A_eq] at hd
  rw [Frac.val_mul, Frac.val_mul, Frac.val_mul, S_eq, retained_eq, penalty_eq h.hu]
  have hs : 0 ≤ (1-θ)*D := by norm_num [θ,D]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (L_mono h.hh h.hu) hs)
    ((Δ_mono hq h.hh (mul_le_mul_of_nonneg_left h.hy ha.le)).trans hd)
    (Δ_nonneg _ _) (mul_nonneg hs (L_nonneg (hq.le.trans h.hh) h.hu))

theorem Contains.sound (h : d.Contains x q) (ht : d.check = true) : Holds x q := by
  obtain ⟨hv,he⟩ := Bool.and_eq_true_iff.mp ht
  have hm := (Frac.exp_up hv).trans (Frac.le_iff.mp he)
  rw [Frac.val_mul, Frac.val_mul, ratio_eq] at hm
  have hq := h.hq.trans_le h.hl
  have hf : d.l.val * Frame.ratio d.h.val ≤ Phase.retention q := by
    rw [Frame.retention_eq]
    exact mul_le_mul h.hl (ratio_anti hq.le h.hh)
      ((ratio d.h).nonneg.trans_eq (ratio_eq _)) hq.le
  have hi := hm.trans (mul_le_mul hf (Frac.down_exp d.gain) d.gain.down.nonneg
    (Phase.retention_pos hq).le)
  rw [← exp_log (Phase.retention_pos hq), ← exp_add, exp_le_exp] at hi
  rw [price, Frac.val_add, Frac.val_add, Frac.val_mul] at hi
  have hb : 0 ≤ b := by norm_num [b,a,p,θ]
  rw [B_eq] at hi
  unfold Holds
  linarith only [hi, h.gain_le, h.penalty_ge, h.loss_ge, mul_le_mul_of_nonneg_left h.hw hb]

end Box
end Bound
end Lieb.Response
