/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Gain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.OneBand
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.OneBand
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Gain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Thin
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Gain.Consequences

/-! # Consequences of `Quota`, `ThinGain` -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite

open Filter OAI.NumberTheory.HeckeWeil.AR Topology

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ} {K : Kite W E}
  (h : K.Laws Ps B a)
include h

private theorem exact_estimate (hs : S ≤ Ps) (R : E.Point KB) (t : Step) (p q : Move E) :
    ∃ C, ∀ n, let P := p.point n; let Q := q.point n
    Triple S P Q R → ∀ T,
      excess K.amb T (K.atDepth a P t.y) - excess K.amb T (K.atDepth a P (t.y-t.s)) ≤
      C + K.rank * t.error T (quotaAt B a P) (quotaAt B a Q)
        (feeAt S B a P Q) (feeAt S B a P R) (feeAt S B a Q R) := by
  obtain ⟨g,hg⟩ := h.gain hs t R
  obtain ⟨c,hc⟩ := rate_at h p t.ypos t.y_lt
  obtain ⟨d,hd⟩ := rate_at h q t.zpos t.z_lt
  refine ⟨g+c+d,?_⟩
  intro n P Q ht T
  refine excess_incr (h.reg_at ht.pmem _) (h.reg_at ht.pmem _)
    (h.anti_at ht.pmem (sub_le_self _ t.spos.le)) ?_
  intro D hr hl hu
  have ho : K.cod (K.atDepth a P t.y) = t.y * K.rank := by
    rw [h.cod_at ht.pmem, unitCut_of_mem ⟨t.ypos.le,t.y_lt.le⟩, mul_comm]
  have hl' : (t.y-t.s)*K.rank ≤ K.cod D := by
    refine le_trans ?_ (K.cod_anti hu)
    rw [h.cod_at ht.pmem, unitCut_of_mem ⟨sub_nonneg.mpr t.sy,
      (sub_le_self _ t.spos.le).trans t.y_lt.le⟩, mul_comm]
  have hu' : K.cod D ≤ t.y*K.rank := (K.cod_anti hl).trans ho.le
  rw [show len D - len (K.atDepth a P t.y) = t.y*K.rank - K.cod D by
    rw [← ho]; exact (sub_sub_sub_cancel_left ..).symm]
  refine le_trans ?_ (add_le_add le_rfl (t.error_bound hl' hu' ..))
  specialize hg P Q ht D hr hl hu
  have ha : award S B a t P Q R K.rank (K.cod D) =
      t.gain (feeAt S B a P Q) (feeAt S B a P R) (feeAt S B a Q R) K.rank (K.cod D) := rfl
  rw [ha] at hg
  linear_combination hg + hc n + hd n

/-- Depth-step estimate summed through a packet depth. -/
theorem oneBand (m : Move E) {d : ℚ} (hd : 0 < (d : ℝ)) (hd' : (d : ℝ) < 1)
    {n : ℕ} (hn : 0 < n) {C : ℝ} (hl : B.nuLo * a ≤ C)
    (hw : B.nuHi * a - B.nuLo * a ≤ C * ((n : ℝ)⁻¹) ^ 2) :
    Upper (fun i => excess K.amb (C * m.height i)
      (K.atDepth a (m.point i) d) / m.height i)
      highFilter (K.rank * (Step.cap d * C * (n:ℝ)⁻¹)) := by
  apply Step.iterate (fun x i => excess K.amb (C*m.height i)
    (K.atDepth a (m.point i) x)) m.height n hn d hd hd'
  · apply Upper.of_tendsto
    refine tendsto_const_nhds.congr fun i => ?_
    rw [atDepth, mul_zero, h.full (m.mem i) le_rfl, excess_full h.bundle, zero_div]
  intro t hy hs
  obtain ⟨S,hS,ht⟩ := m.mate_triple Ps t
  obtain ⟨c,hc⟩ := exact_estimate h hS m.origin t m (m.mate t)
  exact t.asymptotic (mul_nonneg B.nuLo_pos.le h.apos.le) hl hw hy hd' hs
    K.rank_nonneg m.high (scaled_one _ m.height_limit) (scaled _ (m.mate_height_limit t))
    (scaled _ (m.joint_fee_limit t S)) (scaled_one _ (m.fee_limit S m.origin))
    (scaled _ (m.mate_fee_limit t S m.origin)) ⟨c, ht.mono fun i h => hc i h _⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
