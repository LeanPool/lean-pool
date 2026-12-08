/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegIter
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformBarringtonWords

/-!
# Uniform Height Reg
-/

@[expose] public section

namespace Agafonov.Holzer

private def halveNat (x : ℕ) : ℕ := x / 2

private def halveStep (_a : Fin 1 → ℕ) (x : ℕ) : ℕ := halveNat x

private def barringtonLogTest (y : Fin 2 → ℕ) : ℕ :=
  if (halveNat^[y (Fin.last 1)]) ((Fin.init y) 0 + 1) = 1 then 1 else 0

private theorem iterate_halve_le (m i : ℕ) :
    (halveNat^[i]) m ≤ m := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (Nat.div_le_self _ _).trans ih

private theorem iterate_halve_div (m i : ℕ) :
    (halveNat^[i]) m = m / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      calc
        (m / 2 ^ i) / 2 = m / (2 ^ i * 2) := Nat.div_div_eq_div_mul m (2 ^ i) 2
        _ = m / 2 ^ (i + 1) := by rw [pow_succ]

private theorem iterate_halve_eq_one_iff (m i : ℕ) (hm : m ≠ 0) :
    (halveNat^[i]) m = 1 ↔ i = Nat.log 2 m := by
  rw [iterate_halve_div]
  let H := Nat.log 2 m
  constructor
  · intro h
    by_cases hlt : i < H
    · have hlogq : Nat.log 2 (m / 2 ^ i) = H - i := by
        simpa [H] using (Nat.log_div_base_pow 2 m i)
      have hlogpos : 0 < Nat.log 2 (m / 2 ^ i) := by
        rw [hlogq]
        omega
      have hlarge : 2 ≤ m / 2 ^ i := (Nat.log_pos_iff).mp hlogpos |>.1
      omega
    · by_cases heq : i = H
      · exact heq
      · have hgt : H < i := by omega
        have hpowlt : m < 2 ^ i := by
          calc
            m < 2 ^ (H + 1) := Nat.lt_pow_succ_log_self (by decide) m
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hzero : m / 2 ^ i = 0 :=
          (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).2 hpowlt
        omega
  · intro hi
    subst i
    have hlogq : Nat.log 2 (m / 2 ^ H) = 0 := by
      simpa [H] using (Nat.log_div_base_pow 2 m H)
    have hsmall : m / 2 ^ H < 2 := by
      have hq := (Nat.log_eq_zero_iff (b := 2) (n := m / 2 ^ H)).mp hlogq
      omega
    have hpow : 2 ^ H ≤ m := Nat.pow_log_le_self 2 hm
    have hpos : 0 < m / 2 ^ H :=
      Nat.div_pos hpow (Nat.pow_pos (by decide))
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hsmall) hpos

private theorem barringtonLogTest_snoc (a : Fin 1 → ℕ) (j : ℕ) :
    barringtonLogTest (Fin.snoc a j) =
      if (halveNat^[j]) (a 0 + 1) = 1 then 1 else 0 := by
  unfold barringtonLogTest
  rw [Fin.init_snoc, Fin.snoc_last]

private theorem holzerIndexSearch_log (a : Fin 1 → ℕ) :
    holzerIndexSearch (fun x => x 0 + 1) barringtonLogTest a =
      Nat.log 2 (a 0 + 1) := by
  classical
  let m := a 0 + 1
  let H := Nat.log 2 m
  have hm : m ≠ 0 := by
    dsimp [m]
    omega
  have hbound : H ≤ m := by
    dsimp [H]
    exact Nat.log_le_self 2 m
  have htrue : barringtonLogTest (Fin.snoc a H) ≠ 0 := by
    have hiter : (halveNat^[H]) m = 1 :=
      (iterate_halve_eq_one_iff m H hm).2 rfl
    rw [barringtonLogTest_snoc, ite_eq_left hiter]
    exact one_ne_zero
  have hex : ∃ j, j ≤ a 0 + 1 ∧ barringtonLogTest (Fin.snoc a j) ≠ 0 := by
    exact ⟨H, by simpa [m] using hbound, htrue⟩
  have hfind : Nat.find hex = H := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by simpa [m] using hbound, htrue⟩, ?_⟩
    intro j hj hpred
    have hnot : (halveNat^[j]) m ≠ 1 := by
      intro heq
      have hindex := (iterate_halve_eq_one_iff m j hm).mp heq
      omega
    have hzero : barringtonLogTest (Fin.snoc a j) = 0 := by
      rw [barringtonLogTest_snoc, ite_eq_right hnot]
    exact hpred.2 hzero
  unfold holzerIndexSearch
  rw [dite_eq_left hex, hfind]

/-- The binary logarithm is obtained by bounded search over iterated halving
(Holzer, 2002, Theorem 8). -/
theorem regComp_barringtonLog :
    RegComp 1 (fun a => Nat.log 2 (a 0 + 1)) := by
  have hs : RegComp 2
      (fun y => halveStep (Fin.init y) (y (Fin.last 1))) := by
    change RegComp 2 (fun y => y (Fin.last 1) / 2)
    exact RegComp.div (RegComp.coord 2 (Fin.last 1)) (RegComp.const 2 2)
  have h0 : RegComp 1 (fun a => a 0 + 1) :=
    RegComp.add (RegComp.coord 1 0) (RegComp.const 1 1)
  have hbd : ∀ (a : Fin 1 → ℕ) (t i : ℕ), i ≤ t →
      (halveStep a)^[i] (a 0 + 1) <
        rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) ^ 1 := by
    intro a t i _hi
    have hle := iterate_halve_le (a 0 + 1) i
    have hbase : a 0 + 1 < rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) := by
      rw [rBase_snoc]
      have hcoord := lt_rBase a 0
      omega
    exact lt_of_le_of_lt (show (halveStep a)^[i] (a 0 + 1) ≤ a 0 + 1 from hle)
      (by simpa using hbase)
  have hiter : RegComp 2 (fun y =>
      (halveStep (Fin.init y))^[y (Fin.last 1)] ((Fin.init y) 0 + 1)) :=
    RegComp.iter hs h0 1 (by omega) hbd
  have htest : RegComp 2 barringtonLogTest :=
    RegComp.of_eq (fun _ => rfl) (RegComp.indEq hiter (RegComp.const 2 1))
  have hbound : RegComp 1 (fun a => a 0 + 1) := h0
  exact RegComp.of_eq (fun a => holzerIndexSearch_log a)
    (RegComp.search hbound htest)

/-- The logarithmic padding height is register computable
(Holzer, 2002, Theorem 8). -/
theorem regComp_barringtonHeight (C : ℕ) :
    RegComp 1 (fun a => uniformBarringtonHeight C (a 0)) := by
  unfold uniformBarringtonHeight
  exact RegComp.mul (RegComp.const 1 C)
    (RegComp.add regComp_barringtonLog (RegComp.const 1 1))

private def barringtonPowerCap (C : ℕ) (a : Fin 1 → ℕ) : ℕ :=
  8 ^ C * (a 0 + 1) ^ (3 * C)

private def saturatingStep (cap x : ℕ) : ℕ :=
  if 8 * x ≤ cap then 8 * x else x

private def barringtonPowerStep (C : ℕ) (a : Fin 1 → ℕ) : ℕ → ℕ :=
  saturatingStep (barringtonPowerCap C a)

private def barringtonPowerIter (C : ℕ) (y : Fin 2 → ℕ) : ℕ :=
  (barringtonPowerStep C (Fin.init y))^[y (Fin.last 1)] 1

private theorem saturatingStep_arithmetic (cap x : ℕ) :
    saturatingStep cap x =
      x + (if 8 * x < cap + 1 then 1 else 0) * (7 * x) := by
  by_cases h : 8 * x ≤ cap
  · have h' : 8 * x < cap + 1 := by omega
    simp [saturatingStep, h, h']
    omega
  · have h' : ¬ 8 * x < cap + 1 := by omega
    simp [saturatingStep, h, h']

private theorem barringtonPowerCap_le_base (C : ℕ) (a : Fin 1 → ℕ) :
    barringtonPowerCap C a ≤ rBase a ^ (5 * C) := by
  have hbase := rBase_ge a
  have h8 : 8 ≤ rBase a ^ 2 := by
    have hsq : 3 * 3 ≤ rBase a * rBase a := Nat.mul_le_mul hbase hbase
    rw [pow_two]
    omega
  have hinput : a 0 + 1 ≤ rBase a := by
    have hcoord := lt_rBase a 0
    omega
  have hpow8 : 8 ^ C ≤ rBase a ^ (2 * C) := by
    calc
      8 ^ C ≤ (rBase a ^ 2) ^ C := Nat.pow_le_pow_left h8 _
      _ = rBase a ^ (2 * C) := by rw [pow_mul]
  have hpowInput : (a 0 + 1) ^ (3 * C) ≤ rBase a ^ (3 * C) :=
    Nat.pow_le_pow_left hinput _
  calc
    barringtonPowerCap C a =
        8 ^ C * (a 0 + 1) ^ (3 * C) := rfl
    _ ≤ rBase a ^ (2 * C) * rBase a ^ (3 * C) :=
      Nat.mul_le_mul hpow8 hpowInput
    _ = rBase a ^ (5 * C) := by
      rw [← pow_add]
      congr 1
      omega

private theorem barringtonPowerCap_lt_iterBase (C : ℕ)
    (a : Fin 1 → ℕ) (t : ℕ) :
    barringtonPowerCap C a <
      rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) ^ (5 * C + 1) := by
  have hbase : rBase a ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) := by
    rw [rBase_snoc]
    omega
  calc
    barringtonPowerCap C a ≤ rBase a ^ (5 * C) :=
      barringtonPowerCap_le_base C a
    _ ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) ^ (5 * C) :=
      Nat.pow_le_pow_left hbase _
    _ < rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) ^ (5 * C + 1) :=
      Nat.pow_lt_pow_right (by have := rBase_ge (Fin.snoc a t); omega) (by omega)

private theorem saturatingIter_le (cap i : ℕ) (hcap : 1 ≤ cap) :
    (saturatingStep cap)^[i] 1 ≤ cap := by
  induction i with
  | zero => simpa using hcap
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      simp only [saturatingStep]
      split_ifs with h
      · exact h
      · exact ih

private theorem saturatingIter_eq (cap t : ℕ) (hcap : 8 ^ t ≤ cap) :
    (saturatingStep cap)^[t] 1 = 8 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hprev : 8 ^ t ≤ cap :=
        (Nat.pow_le_pow_right (by decide : 0 < (8 : ℕ)) (Nat.le_succ t)).trans hcap
      have hnext : 8 * 8 ^ t ≤ cap := by
        calc
          8 * 8 ^ t = 8 ^ t * 8 := Nat.mul_comm _ _
          _ = 8 ^ (t + 1) := (pow_succ 8 t).symm
          _ = 8 ^ Nat.succ t := rfl
          _ ≤ cap := hcap
      rw [Function.iterate_succ_apply', ih hprev]
      simp only [saturatingStep, ite_eq_left hnext]
      rw [pow_succ]
      exact Nat.mul_comm _ _

private theorem finOne_const (a : Fin 1 → ℕ) :
    (fun _ : Fin 1 => a 0) = a := by
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]

private theorem vecTwo_snoc (x y : ℕ) :
    ![x, y] = Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 1 => x) y := by
  funext i
  induction i using Fin.lastCases with
  | cast j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      rfl
  | last => rfl

private theorem barringtonPowerIter_pair (C : ℕ) (a : Fin 1 → ℕ) :
    barringtonPowerIter C (![a 0, uniformBarringtonHeight C (a 0)]) =
      (barringtonPowerStep C a)^[uniformBarringtonHeight C (a 0)] 1 := by
  rw [vecTwo_snoc]
  simp only [barringtonPowerIter, Fin.init_snoc, Fin.snoc_last]
  rw [finOne_const a]

/-- A polynomially capped iteration computes the eight-power at the
logarithmic fuel (Holzer, 2002, Theorem 8). -/
theorem regComp_barringtonPower (C : ℕ) :
    RegComp 1 (fun a => 8 ^ uniformBarringtonHeight C (a 0)) := by
  have hcapBase : RegComp 1 (barringtonPowerCap C) := by
    change RegComp 1 (fun a => 8 ^ C * (a 0 + 1) ^ (3 * C))
    exact RegComp.mul (RegComp.const 1 (8 ^ C))
      (RegComp.powc
        (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 1)) (3 * C))
  have hcapLift : RegComp 2 (fun y => barringtonPowerCap C (Fin.init y)) :=
    RegComp.of_eq (fun _ => rfl)
      (RegComp.comp hcapBase (fun i => RegComp.coord 2 i.castSucc))
  have hx : RegComp 2 (fun y => y (Fin.last 1)) :=
    RegComp.coord 2 (Fin.last 1)
  have h8x : RegComp 2 (fun y => 8 * y (Fin.last 1)) :=
    RegComp.mul (RegComp.const 2 8) hx
  have hcapPlus : RegComp 2 (fun y => barringtonPowerCap C (Fin.init y) + 1) :=
    RegComp.add hcapLift (RegComp.const 2 1)
  have hcond : RegComp 2
      (fun y => if 8 * y (Fin.last 1) < barringtonPowerCap C (Fin.init y) + 1
        then 1 else 0) :=
    RegComp.indLt h8x hcapPlus
  have h7x : RegComp 2 (fun y => 7 * y (Fin.last 1)) :=
    RegComp.mul (RegComp.const 2 7) hx
  have hformula : RegComp 2 (fun y =>
      y (Fin.last 1) +
        (if 8 * y (Fin.last 1) < barringtonPowerCap C (Fin.init y) + 1
          then 1 else 0) * (7 * y (Fin.last 1))) :=
    RegComp.add hx (RegComp.mul hcond h7x)
  have hstep : RegComp 2
      (fun y => barringtonPowerStep C (Fin.init y) (y (Fin.last 1))) :=
    RegComp.of_eq
      (fun y => (saturatingStep_arithmetic
        (barringtonPowerCap C (Fin.init y)) (y (Fin.last 1))).symm)
      hformula
  have hbd : ∀ (a : Fin 1 → ℕ) (t i : ℕ), i ≤ t →
      (barringtonPowerStep C a)^[i] 1 <
        rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 2 → ℕ) ^ (5 * C + 1) := by
    intro a t i _hi
    have hcapOne : 1 ≤ barringtonPowerCap C a := by
      dsimp [barringtonPowerCap]
      have h1 : 1 ≤ 8 ^ C := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (a 0 + 1) ^ (3 * C) := Nat.one_le_pow _ _ (by omega)
      calc
        1 = 1 * 1 := rfl
        _ ≤ 8 ^ C * (a 0 + 1) ^ (3 * C) := Nat.mul_le_mul h1 h2
    have hle : (barringtonPowerStep C a)^[i] 1 ≤ barringtonPowerCap C a := by
      change (saturatingStep (barringtonPowerCap C a))^[i] 1 ≤ _
      exact saturatingIter_le _ _ hcapOne
    exact lt_of_le_of_lt hle (barringtonPowerCap_lt_iterBase C a t)
  have hiter : RegComp 2 (barringtonPowerIter C) := by
    change RegComp 2 (fun y =>
      (barringtonPowerStep C (Fin.init y))^[y (Fin.last 1)] 1)
    exact RegComp.iter hstep (RegComp.const 1 1) (5 * C + 1) (by omega) hbd
  have hcomposed : RegComp 1 (fun a =>
      (barringtonPowerStep C a)^[uniformBarringtonHeight C (a 0)] 1) :=
    RegComp.of_eq (fun a => barringtonPowerIter_pair C a)
      (RegComp.comp2 hiter (RegComp.coord 1 0) (regComp_barringtonHeight C))
  exact RegComp.of_eq (fun a =>
    saturatingIter_eq (barringtonPowerCap C a) (uniformBarringtonHeight C (a 0))
      (by simpa [barringtonPowerCap] using
        uniformBarringtonHeight_polynomial C (a 0))) hcomposed


end Agafonov.Holzer
