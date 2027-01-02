/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Move
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Slice
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Contacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Accounts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Quota.Consequences

/-! # Consequences of `Quota` -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Zonal] {A : W.C.Ob} {E : Curve} {X Y : W.G.Cut}
variable {ι : Type} [Fintype ι]

private theorem loss_le (hx : W.Reg A X) :
    ∃ c, ∀ Y, W.Reg A Y → ∀ T, loss A X Y ≤ c + excess A T Y + gap X Y * T := by
  obtain ⟨l,hl⟩ := cost_floor hx.bundle
  refine ⟨W.qdeg A X - l,fun Y hy T => ?_⟩
  rw [loss, gap_eq_sup]
  linear_combination le_excess hy (hx.sup hy) le_sup_right T + hl _ (hx.inf hy)

/-- Anchors drive the miss dimension to zero. -/
theorem anchor_gap (hx : W.Reg A X)
    (Ps : GoodSet) (R : ι → E.Point KB) (hr : Function.Injective R) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) {L : ℝ} (hs : L < ∑ i, d i)
    {m : Move E} {Y : ℕ → W.G.Cut} (hy : ∀ n, W.Reg A (Y n))
    (hl : Light A L m Y)
    (hc : ∀ i n (F : NF), m.point n ∈ E.rational F → R i ∈ E.rational F →
      ∀ p ∈ Ps, ∀ (s : Sector F (some p)) l, 0 < l →
        E.contact s.lift (m.point n - R i) = l →
        let Z : Slice W := ⟨some p,F,s,d i*l⟩
        Z.take A X ≤ Z.take A (Y n)) :
    Tendsto (fun n => gap X (Y n)) highFilter (𝓝 0) := by
  obtain ⟨S,hS,hdisj⟩ := anchors Ps hr
  let g n := gap X (Y n)
  let w n := ∑ i, d i * (fee S (m.point n) (R i)).deg
  have hbound n : g n * w n ≤ loss A X (Y n) := by
    simp only [w, Finset.mul_sum, ← mul_assoc]
    refine pay_many hx (hy n) S (fun _ => m.point n) R (fun i => g n * d i)
      (fun p hp v => hdisj p hp v (m.point n)) ?_
    intro i _
    filter_upwards [eventually_rational (m.point n), eventually_rational (R i)]
      with F hm hr p hp s l hl he
    rw [mul_assoc, mul_comm]
    exact Slice.claim (⟨some p,F,s,d i*l⟩ : Slice W) (mul_pos (hd i) hl)
      (hc i n F hm hr p (hS hp) s l hl he)
  have hw : Tendsto (fun n => w n / m.height n) highFilter (𝓝 (∑ i, d i)) := by
    simpa only [w, Finset.sum_div, mul_div_assoc, mul_one] using
      (tendsto_finsetSum Finset.univ fun i _ => (m.fee_limit S (R i)).const_mul (d i))
  obtain ⟨c,hupper⟩ := loss_le hx
  have ht := ((tendsto_const_nhds (x := c)).div_atTop m.high).add hl
  have ht' := ht.div (hw.sub_const L) (sub_pos.mpr hs).ne'
  rw [add_zero, zero_div] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => gap_nonneg ..) ?_
  filter_upwards [hw.eventually (lt_mem_nhds hs), m.high.eventually (eventually_gt_atTop 0)]
    with n hn hpos
  apply (le_div_iff₀ (sub_pos.mpr hn)).mpr
  dsimp only
  rw [mul_sub, ← mul_div_assoc, ← add_div]
  rw [sub_le_iff_le_add, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne',
    mul_assoc]
  exact (hbound n).trans (hupper _ (hy n) _)

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
