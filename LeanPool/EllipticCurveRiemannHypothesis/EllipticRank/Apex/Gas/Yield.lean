/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Gas.Long
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Gas.Cylinder
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Witness

/-! # Rounds and yield shifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis
    OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
variable (g : Gas S σ) (P : Price W v)

open scoped Classical in
/-- The function on `σ` equal to `base + d` at `s` and to `base` at every other `s'`. -/
def shift (base : ℝ) (s : σ) (d : ℝ) (s' : σ) :=
  base + if s = s' then d else 0

open scoped Classical in
/-- Monomial gas price, center list all monomials with linear scores. -/
def baseline (c : σ → ℝ) := (g.steam K id (linear c)).price P

open scoped Classical in
lemma shift_total (base : ℝ) (s : σ) (d : ℝ) [Fintype I] {D : σ → ℕ}
    (m : Reg I D) :
    total (linear (shift base s d)) m =
      total (linear (fun _ => base)) m + d * D s := by
  simp [total_linear,shift,add_mul,Finset.sum_add_distrib]

open scoped Classical in
/-- Many-copy trial data: register totals in center leg and price lower
bound valid even with uniform score addition r on register. -/
structure Round (base x : ℝ) where
  /-- The finite nonempty type indexing the copies in the round. -/
  I : Type
  [fin : Fintype I]
  [nz : Nonempty I]
  /-- The natural number attached to each variable, giving the register dimensions of `Reg I D`. -/
  D : σ → ℕ
  high (r : ℝ) (p : Reg I D → ℝ) :
    (∀ m, p m = total (linear (fun _ => base)) m + r) →
    (Fintype.card I * x + r : ℝ) < (g.reg K p).price P

open scoped Classical in
attribute [instance] Round.fin Round.nz

open scoped Classical in
/-- From long histogram trial, which lives on one register. -/
lemma round {base x : ℝ} (hx : (x : EReal) < g.baseline P (fun _ => base)) (N : ℕ) :
    ∃ r : g.Round P base x, N ≤ Fintype.card r.I := by
  obtain ⟨t,len,ht,a,nz,gap⟩ := long P
    (g.steam K id (linear (fun _ => base))).isScore hx N
  refine ⟨{ I := t.I
            D s := ∑ i, (t.word a i).2.2 s
            high := ?_ }, len⟩
  intro c p h
  refine lt_of_lt_of_le ?_ (g.reg_lower P _ t ht a nz _ (fun _ => rfl) c p h)
  rw [EReal.coe_lt_coe_iff,add_lt_add_iff_right,mul_comm _ x]
  exact mul_lt_mul_of_pos_right gap t.cast_len_pos

variable {g P}
variable {base x : ℝ}

open scoped Classical in
/-- Perturbing slot score bounds register total (d positive: upper
bound; d negative: lower bound). -/
lemma Round.slope (r : g.Round P base x) (s : σ) (d z : ℝ)
    (h : g.baseline P (shift base s d) ≤ (x + d * z : ℝ)) :
    d * r.D s < d * (Fintype.card r.I * z) := by
  have gap := (r.high _ _ (shift_total base s d)).trans_le (g.reg_upper P _ h)
  rwa [EReal.coe_lt_coe_iff, mul_add, add_lt_add_iff_left,mul_left_comm] at gap

open scoped Classical in
/-- Linear scores plus monomial bonuses. -/
def boosted (base : ℝ) (bonus : (σ →₀ ℕ) → ℝ) (a : σ →₀ ℕ) :=
  linear (fun _ => base) a + bonus a

open scoped Classical in
/-- Improved price bound with bonuses: get a register-average
bonus (less loss). Key: `flash` to uniformize register scores,
then `r.high` with that uniform score. -/
lemma Round.boost (r : g.Round P base x)
    (bonus : (σ →₀ ℕ) → ℝ) (b e : ℝ)
    (loss : ∀ m : Reg r.I r.D, Real.exp (-(e*Fintype.card r.I)) ≤ v (m.mult : K))
    (avg : ∀ i, b ≤ (∑ m : Reg r.I r.D, bonus (piece m i)) /
      Fintype.card (Reg r.I r.D)) :
    (x + (b-e) : ℝ) < (g.steam K id (boosted base bonus)).price P := by
  let gain := Fintype.card r.I * (b-e)
  let linearPart := ∑ s, base * r.D s
  by_contra! le
  refine (r.high gain (fun _ => linearPart + gain) (fun m => by rw [total_linear])).not_ge ?_
  rw [show Fintype.card r.I*x + gain = Fintype.card r.I*(x+(b-e)) from (mul_add ..).symm]
  refine g.flash P _ _ (g.reg_upper P _ le) loss ?_
  have split (m : Reg r.I r.D) : total (boosted base bonus) m =
      linearPart + ∑ i, bonus (piece m i) := by
    rw [←show total (linear (fun _ => base)) m = linearPart from total_linear _ _]
    simp [total,boosted,Finset.sum_add_distrib]
  have count : (Fintype.card (Reg r.I r.D) : ℝ) ≠ 0 := by positivity
  simp_rw [split]
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    add_div,nsmul_eq_mul,mul_div_cancel_left₀ _ count,add_assoc,add_le_add_iff_left,
    Finset.sum_comm, Finset.sum_div]
  exact le_trans (show _ ≤ ∑ _ : r.I, b by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold gain
    exact le_of_eq (by ring)) (Finset.sum_le_sum fun i _ => avg i)

variable {F : Fleet}
variable (G : Gas S F.Slot) (P)
open Aero

open scoped Classical in
/-- Center taps on variables and matrix-product outputs. -/
def pot (base : ℝ) (h : F.I → ℝ) :
    Asset (sectorMarket P) (MvPolynomial F.Slot K) :=
  (∑ s, port P ⟨G.core,base⟩ (X s)) +
    ∑ j, port P ⟨G.core,2*base+h j.1⟩ (F.quad K j)

open scoped Classical in
/-- Price with walls, variables and quadratics tapped. -/
def gross (base : ℝ) (h : F.I → ℝ) :=
  run (G.out K) (G.walls P + G.pot P base h)

open scoped Classical in
/-- Gross gas supplies polynomial witnesses with boosted scores;
degenerate to monomial gas at these scores by `lead`. -/
lemma gross_lower (base : ℝ) (h : F.I → ℝ) :
    (G.steam K id (boosted base (fun a => F.income h a))).price P ≤ G.gross P base h := by
  have sx := stock_sum (s := Finset.univ)
    (fun s : F.Slot => fun _ => stock_port P ⟨G.core,base⟩ (X s : MvPolynomial F.Slot K))
  have sz := stock_sum (s := Finset.univ)
    (fun j : F.Entry => fun _ => stock_port P ⟨G.core,2*base+h j.1⟩ (F.quad K j))
  let fuel := furnace G.core (sx.add sz)
  have var s : fuel.ok base (X s) := by
    refine le_trans ?_ (le_add_of_nonneg_right sz.pos)
    exact Finset.single_le_sum (fun s _ =>
      (stock_port P ⟨G.core,base⟩ (X s : MvPolynomial F.Slot K)).pos) (Finset.mem_univ s)
  have out j : fuel.ok (2*base+h j.1) (F.quad K j) := by
    refine le_trans ?_ (le_add_of_nonneg_left sx.pos)
    exact Finset.single_le_sum (fun j _ =>
      (stock_port P ⟨G.core,2*base+h j.1⟩ (F.quad K j)).pos) (Finset.mem_univ j)
  choose p lead fireable using F.witness fuel base h var out
  refine le_trans (G.lead P id p _ F.weight lead) ?_
  rw [scene_price]
  exact run_le_run _ (add_le_add le_rfl (fire (sx.add sz) _ _ fireable))

open scoped Classical in
/-- Classical decidability of equality of slots of `F`. -/
local instance (priority := high) (a b : F.Slot) : Decidable (a=b) := Classical.propDecidable _

open scoped Classical in
/-- Gross price lower bound including bonus. Baseline estimate (`x`)
yields long round; shifted estimates (`upper`, `lower`) control
totals via `slope`. Thus `loss` applies to the register, and
`survey` puts register-average bonuses above any target strictly
below `T * payoff` (pick length depending on target).
Finish by `boost` and `gross_lower`. -/
theorem yield_est (R : F.Slot → ℝ) (q : ℝ) (wet : F.Wet R q)
    (T : ℝ) (pos : 0 < T) (high : ∀ s, 1 / q ≤ T * R s)
    (h : F.I → ℝ) (hn : ∀ i, 0 ≤ h i)
    (base x : ℝ)
    (hx : (x : EReal) < G.baseline P (fun _ => base))
    (M : F.Slot → ℝ) (d : ℝ) (dp : 0 < d)
    (upper : ∀ s, G.baseline P (shift base s d) ≤ (x + d * M s : ℝ))
    (lower : ∀ s, G.baseline P (shift base s (-d)) ≤
      (x + (-d) * (T * R s + 1) : ℝ))
    (e : ℝ)
    (loss : ∀ (J : Type) [Fintype J] (D : F.Slot → ℕ),
      (∀ s, (D s : ℝ) ≤ M s * Fintype.card J) →
      ∀ m : Reg J D, Real.exp (-(e * Fintype.card J)) ≤ v (m.mult : K)) :
    (x + (T * F.payoff R q h - e) : ℝ) ≤ G.gross P base h := by
  by_contra! short
  obtain ⟨z,lo,hi⟩ := EReal.exists_between_coe_real short
  rw [EReal.coe_lt_coe_iff] at hi
  let b := z - x + e
  obtain ⟨N,survey⟩ := wet.survey pos high hn (show b < _ by unfold b; linarith)
  obtain ⟨r,len⟩ := G.round P hx N
  have small s : (r.D s : ℝ) ≤ M s * Fintype.card r.I := by
    rw [mul_comm]
    exact ((mul_lt_mul_iff_right₀ dp).mp (r.slope _ _ _ (upper s))).le
  have big s : Fintype.card r.I * (T * R s) + N ≤ (r.D s : ℝ) := by
    have gt := r.slope _ _ _ (lower s)
    rw [neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ dp,mul_add,mul_one] at gt
    exact le_trans (add_le_add le_rfl (Nat.cast_le.mpr len)) gt.le
  have earn := (r.boost (fun a => F.income h a) b e (loss r.I r.D small)
    (fun i => survey r.I i r.D big)).trans_le (G.gross_lower P base h)
  rw [show x + (b-e) = z by unfold b; ring] at earn
  exact lo.not_ge earn.le

end Gas
end OAI.NumberTheory.EllipticRank.Apex
