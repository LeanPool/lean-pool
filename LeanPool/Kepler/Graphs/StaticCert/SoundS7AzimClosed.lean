/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-`Init` Soundness Equivalence for the Closed-Only Fast Kernel
  (`Kepler.Graphs.StaticCert.SoundS7AzimClosed`).

  Shared `PackedRep` / `azRep64` / `azClose*` lemmas plus
  `pruneAzimTauS7AClosed_imp : pruneAzimTauS7AClosed maxFace P D mb stream = true → pruneAzimTauS7A = true`
  when `P.holes = []` and validation passes.
  Every `kind` step lemma is factored separately to keep kernel replay time & RSS minimal.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7AzimFast

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Pure-`Init` Arithmetic, Bit-Packing & `Bool` Helpers -/

theorem az_nzero_add (a : Nat) : Nat.add 0 a = a := Nat.zero_add a
theorem az_nadd_zero (a : Nat) : Nat.add a 0 = a := Nat.add_zero a
theorem az_nadd_assoc (a b c : Nat) : Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c) := Nat.add_assoc a b c
theorem az_nmul_one (a : Nat) : Nat.mul a 1 = a := Nat.mul_one a
theorem az_nmul_zero (a : Nat) : Nat.mul a 0 = 0 := Nat.mul_zero a
theorem az_shl_zero (s : Nat) : Nat.shiftLeft 0 s = 0 := by change 0 <<< s = 0; rw [Nat.shiftLeft_eq, Nat.zero_mul]
theorem az_blt_zero_zero : Nat.blt 0 0 = false := rfl

theorem az_bool_rec_eq_ite {α : Type} (c : Bool) (t f : α) : Bool.rec f t c = if c = true then t else f := by cases c <;> rfl
theorem az_bool_casesOn_eq_ite {α : Type} (c : Bool) (t f : α) : Bool.casesOn c f t = if c = true then t else f := by cases c <;> rfl
theorem az_option_rec_eq_match {α β : Type} (o : Option α) (n : β) (s : α → β) : Option.rec n s o = match o with | none => n | some a => s a := by cases o <;> rfl
theorem az_ble_eq_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
theorem az_ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases hb : Nat.ble a b with
  | false => symm; exact decide_eq_false fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb
  | true => symm; exact decide_eq_true (Nat.ble_eq.mp hb)
theorem az_beq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases hb : Nat.beq a b with
  | false => symm; exact decide_eq_false fun h => by rw [Nat.beq_eq.mpr h] at hb; cases hb
  | true => symm; exact decide_eq_true (Nat.beq_eq.mp hb)
theorem az_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.beq_eq.mp hb) h
theorem az_nat_mul_shiftLeft_one (c s : Nat) : Nat.mul c (Nat.shiftLeft 1 s) = Nat.shiftLeft c s := by
  change c * (1 <<< s) = c <<< s; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
theorem az_nat_shl_add_shl (x a b : Nat) : Nat.shiftLeft (Nat.shiftLeft x (Nat.shiftLeft a 6)) (Nat.shiftLeft b 6) = Nat.shiftLeft x (Nat.shiftLeft (Nat.add a b) 6) := by
  change (x <<< (a <<< 6)) <<< (b <<< 6) = x <<< ((a + b) <<< 6); rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.pow_add, Nat.mul_assoc]
theorem az_nat_blt_add_eq (a b : Nat) (h : Bool) : ((h || Nat.blt 0 a) || Nat.blt 0 b) = (h || Nat.blt 0 (Nat.add a b)) := by
  cases h with | false => cases a <;> cases b <;> rfl | true => rfl

theorem az_nat_land_mask_eq_mod (x s : Nat) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 s) 1) = x % 2 ^ s := by
  change x &&& ((1 <<< s) - 1) = x % 2 ^ s
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem az_two_pow_add_lt {a b : Nat} (ha : a < 2 ^ b) : a + 2 ^ b < 2 ^ (b + 1) := by
  rw [Nat.pow_succ]; omega

theorem az_pow_le_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem az_listLenAux_eq_len {α : Type} (l : List α) (acc : Nat) :
    listLenAux l acc = acc + l.length := by
  induction l generalizing acc with
  | nil => simp [listLenAux]
  | cons _ xs ih =>
    simp only [listLenAux, List.length_cons]
    rw [ih]; omega

theorem az_shl_1_64_eq (col : Nat) :
    Nat.shiftLeft 1 (Nat.shiftLeft col 6) = 2 ^ (col * 64) := by
  change 1 <<< (col <<< 6) = 2 ^ (col * 64)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq]

theorem az_shl_u_add_col (u sM col : Nat) :
    Nat.shiftLeft (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) (Nat.mul u sM) =
    Nat.shiftLeft 1 (Nat.add (Nat.mul u sM) (Nat.shiftLeft col 6)) := by
  change (1 <<< (col <<< 6)) <<< (u * sM) = 1 <<< (u * sM + col <<< 6)
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add, Nat.mul_comm]

theorem az_shr_eq_div_pow (x s : Nat) : Nat.shiftRight x s = x / 2 ^ s := Nat.shiftRight_eq_div_pow x s
theorem az_shl_eq_mul_pow (x s : Nat) : Nat.shiftLeft x s = x * 2 ^ s := Nat.shiftLeft_eq x s
theorem az_beq_false_iff_ne {a b : Nat} : Nat.beq a b = false ↔ a ≠ b :=
  ⟨fun h heq => by rw [Nat.beq_eq.mpr heq] at h; contradiction, az_beq_false_of_ne⟩
theorem az_and_two_pow (x u : Nat) :
    Nat.land x (Nat.shiftLeft 1 u) = if (x / 2 ^ u) % 2 = 1 then 2 ^ u else 0 := by
  change x &&& (1 <<< u) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hiu : i = u
  · subst hiu; rw [Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hb : (x / 2 ^ i) % 2 = 1
    · simp [hb, Nat.testBit_two_pow_self]
    · simp [hb]
  · have hne : decide (u = i) = false := decide_eq_false (Ne.symm hiu)
    rw [Nat.testBit_two_pow, hne, Bool.and_false]; split <;> simp [Nat.testBit_two_pow, hne]

private theorem az_add_pow_two_lt {x u n : Nat} (hx : x < 2 ^ n) (hu : u < n)
    (hbit : (x / 2 ^ u) % 2 = 0) : x + 2 ^ u < 2 ^ n := by
  induction n generalizing x u with
  | zero => omega
  | succ n ih =>
    cases u with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one] at hbit
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    | succ u' =>
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_u : 2 ^ (u' + 1) = 2 * 2 ^ u' := by rw [Nat.pow_succ, Nat.mul_comm]
      have hx' : x / 2 < 2 ^ n := by omega
      have hbit' : (x / 2 / 2 ^ u') % 2 = 0 := by
        rw [Nat.div_div_eq_div_mul, ← hpow_u]; exact hbit
      have hih := ih hx' (by omega) hbit'
      omega

theorem az_shl_add_mul (x b s : Nat) :
    Nat.shiftLeft x (Nat.add (Nat.shiftLeft b 6) (Nat.shiftLeft s 6)) =
    Nat.shiftLeft x (Nat.shiftLeft (Nat.add b s) 6) := by
  change x <<< (b <<< 6 + s <<< 6) = x <<< ((b + s) <<< 6)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← Nat.add_mul]

theorem az_shl_add_mul3 (x b off j : Nat) :
    Nat.shiftLeft x (Nat.add (Nat.shiftLeft b 6) (Nat.add (Nat.shiftLeft off 6) (Nat.shiftLeft j 6))) =
    Nat.shiftLeft x (Nat.shiftLeft (Nat.add (Nat.add b off) j) 6) := by
  change x <<< (b <<< 6 + (off <<< 6 + j <<< 6)) = x <<< ((b + off + j) <<< 6)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  congr 1; rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]

theorem az_shl_mul_add (c fm b : Nat) :
    Nat.mul c (Nat.shiftLeft fm (Nat.shiftLeft b 6)) =
    Nat.shiftLeft (Nat.mul c fm) (Nat.shiftLeft b 6) := by
  change c * (fm <<< (b <<< 6)) = (c * fm) <<< (b <<< 6)
  simp only [Nat.shiftLeft_eq, Nat.mul_assoc]

theorem az_eIdx64_eq (u v : Nat) : azEIdx64 u v = Nat.shiftLeft (azEIdx u v) 6 := by
  have heven : ∀ n : Nat, (n * (n - 1) / 2) * 64 = n * (n - 1) * 32 := fun n => by
    have hmod : n * (n - 1) % 2 = 0 := by
      cases n with | zero => rfl | succ m =>
        have : ∀ k, k * (k + 1) % 2 = 0 := fun k => by
          induction k with | zero => rfl | succ k ih =>
            have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (k + 1), show k * (k + 2) = k * (k + 1) + k by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, show k * 2 = k + k by omega]; omega, Nat.mul_add, Nat.mul_one]; omega
            rw [h1]; omega
        rw [Nat.add_sub_cancel, Nat.mul_comm]; exact this m
    have hd : n * (n - 1) / 2 * 2 = n * (n - 1) := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    calc (n * (n - 1) / 2) * 64 = (n * (n - 1) / 2 * 2) * 32 := by omega
      _ = n * (n - 1) * 32 := by rw [hd]
  unfold azEIdx64 azEIdx; cases hb : Nat.ble u v <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change (u * (u - 1)) <<< 5 + v <<< 6 = (u * (u - 1) / 2 + v) <<< 6; simp only [Nat.shiftLeft_eq, Nat.add_mul, show (2 : Nat) ^ 5 = 32 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]; rw [heven u]
  · change (v * (v - 1)) <<< 5 + u <<< 6 = (v * (v - 1) / 2 + u) <<< 6; simp only [Nat.shiftLeft_eq, Nat.add_mul, show (2 : Nat) ^ 5 = 32 from rfl, show (2 : Nat) ^ 6 = 64 from rfl]; rw [heven v]

theorem azBuildOff_props (ls : List (List Nat)) (acc : Nat) :
    (azBuildOff ls acc).1 = acc + (ls.map List.length).sum ∧
    (azBuildOff ls acc).2.length = ls.length := by
  induction ls generalizing acc with
  | nil => simp [azBuildOff]
  | cons x xs ih =>
    have h := ih (Nat.add acc (listLenAux x 0))
    rw [az_listLenAux_eq_len, Nat.zero_add] at h
    simp only [azBuildOff, az_listLenAux_eq_len, Nat.zero_add, List.map_cons, List.sum_cons, List.length_cons]
    exact ⟨by rw [h.1]; change acc + x.length + _ = acc + (x.length + _); omega, congrArg Nat.succ h.2⟩

theorem azBuildOff_head (x : List Nat) (xs : List (List Nat)) (acc : Nat) :
    (azBuildOff (x :: xs) acc).2 = acc :: (azBuildOff xs (acc + x.length)).2 := by
  simp only [azBuildOff, az_listLenAux_eq_len, Nat.zero_add]; rfl

/-! ## §2 `azRep64`, `PackedRep` & `azFinishClosed` Equivalence -/

theorem azAddRangeP_eq_rep (base c n a t : Nat) (cont : Nat → Nat → Bool) :
    azAddRangeP base c n a t cont =
    cont (Nat.add a (Nat.shiftLeft (Nat.mul c (azRep64 n)) (Nat.shiftLeft base 6)))
         (Nat.add t (Nat.mul c n)) := by
  induction n generalizing base a t with
  | zero =>
    unfold azAddRangeP azRep64
    rw [show Nat.mul c 0 = 0 from Nat.mul_zero c,
      show Nat.shiftLeft 0 (Nat.shiftLeft base 6) = 0 from by
        change 0 <<< _ = 0; rw [Nat.shiftLeft_eq, Nat.zero_mul],
      az_nadd_zero, az_nadd_zero]
  | succ n ih =>
    simp only [azAddRangeP, azAddSlot]
    rw [ih]
    congr 1
    · change a + c <<< (base <<< 6) + (c * azRep64 n) <<< ((base + 1) <<< 6) =
        a + (c * (1 + azRep64 n <<< 64)) <<< (base <<< 6)
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, Nat.pow_add,
        Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_assoc]
      congr 1; congr 1
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show (2 : Nat) ^ 6 = 64 from rfl]
    · change t + c + c * n = t + c * (n + 1)
      rw [Nat.mul_succ]; omega

/-- Relate a packed word to its bounded sequence of decoded entries. -/
def PackedRep (s : Nat) (f : Nat → Nat) (p : Nat) : Prop :=
  (∀ v, f v < 2 ^ s) ∧
  (∀ v, (p / 2 ^ (v * s)) % 2 ^ s = f v)

theorem packedRep_zero (s : Nat) : PackedRep s (fun _ => 0) 0 :=
  ⟨fun _ => Nat.two_pow_pos s, fun _ => by simp⟩

theorem packedRep_getSlice {s : Nat} {f : Nat → Nat} {p : Nat} (h : PackedRep s f p) (v : Nat) :
    azGetSlice p v s (Nat.sub (Nat.shiftLeft 1 s) 1) = f v := by
  unfold azGetSlice
  rw [az_nat_land_mask_eq_mod]
  change (p >>> (v * s)) % 2 ^ s = f v
  rw [Nat.shiftRight_eq_div_pow]
  exact h.2 v

theorem packedRep_getCnt {f : Nat → Nat} {p : Nat} (h : PackedRep 9 f p) (v : Nat) :
    azGetCnt p v = f v := by
  unfold azGetCnt
  change (p >>> (v * 9)) &&& 511 = f v
  rw [Nat.shiftRight_eq_div_pow, show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h.2 v

theorem packedRep_add {s : Nat} {f : Nat → Nat} {p : Nat} (h : PackedRep s f p)
    (u bit : Nat) (hbit : f u + bit < 2 ^ s) :
    PackedRep s (fun v => if v = u then f v + bit else f v)
      (Nat.add p (Nat.shiftLeft bit (Nat.mul u s))) := by
  change PackedRep s _ (p + bit <<< (u * s))
  rw [Nat.shiftLeft_eq]
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  refine ⟨fun v => by by_cases hvu : v = u; subst hvu; simp [hbit]; simp [hvu, h.1 v], fun v => ?_⟩
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte]
    rw [Nat.add_mul_div_right p bit (Nat.two_pow_pos (v * s))]
    rw [Nat.add_mod, h.2 v, Nat.mod_eq_of_lt (by omega : bit < 2 ^ s), Nat.mod_eq_of_lt hbit]
  · simp only [hvu, ↓reduceIte]
    by_cases hlt : v < u
    · have hgap : u * s = v * s + (s + (u - v - 1) * s) := by
        calc u * s = (v + (1 + (u - v - 1))) * s := by rw [show v + (1 + (u - v - 1)) = u by omega]
          _ = v * s + (s + (u - v - 1) * s) := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hpow : 2 ^ (u * s) = 2 ^ ((u - v - 1) * s) * 2 ^ s * 2 ^ (v * s) := by
        rw [hgap, Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ s)]; exact Nat.mul_comm (2 ^ (v * s)) _
      rw [hpow, show bit * (2 ^ ((u - v - 1) * s) * 2 ^ s * 2 ^ (v * s)) = (bit * 2 ^ ((u - v - 1) * s) * 2 ^ s) * 2 ^ (v * s) by simp only [Nat.mul_assoc],
          Nat.add_mul_div_right p _ (Nat.two_pow_pos (v * s)), Nat.add_mul_mod_self_right]; exact h.2 v
    · have hgt : u < v := by omega
      have hgap : v * s = (u + 1) * s + (v - u - 1) * s := by
        calc v * s = ((u + 1) + (v - u - 1)) * s := by rw [show (u + 1) + (v - u - 1) = v by omega]
          _ = (u + 1) * s + (v - u - 1) * s := Nat.add_mul _ _ _
      have hsplit : (p + bit * 2 ^ (u * s)) / 2 ^ ((u + 1) * s) = p / 2 ^ ((u + 1) * s) := by
        have hpu : 2 ^ ((u + 1) * s) = 2 ^ s * 2 ^ (u * s) := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        have hdiv : ∀ x, x / 2 ^ ((u + 1) * s) = (x / 2 ^ (u * s)) / 2 ^ s := fun x => by rw [hpu, Nat.mul_comm (2 ^ s), Nat.div_div_eq_div_mul]
        rw [hdiv p, hdiv _, Nat.add_mul_div_right p bit (Nat.two_pow_pos (u * s))]
        have hq := Nat.div_add_mod (p / 2 ^ (u * s)) (2 ^ s); rw [h.2 u] at hq
        calc (p / 2 ^ (u * s) + bit) / 2 ^ s = ((2 ^ s * (p / 2 ^ (u * s) / 2 ^ s) + f u) + bit) / 2 ^ s := by rw [hq]
          _ = ((f u + bit) + 2 ^ s * (p / 2 ^ (u * s) / 2 ^ s)) / 2 ^ s := by rw [Nat.add_assoc, Nat.add_comm]
          _ = p / 2 ^ (u * s) / 2 ^ s := by rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hbit, Nat.zero_add]
      have hdiv_v : ∀ x, x / 2 ^ (v * s) = (x / 2 ^ ((u + 1) * s)) / 2 ^ ((v - u - 1) * s) := fun x => by rw [hgap, Nat.pow_add, Nat.div_div_eq_div_mul]
      rw [hdiv_v (p + bit * 2 ^ (u * s)), hsplit, ← hdiv_v p]; exact h.2 v

theorem packedRep_ext {s : Nat} {f g : Nat → Nat} {p : Nat}
    (h : PackedRep s f p) (heq : ∀ v, f v = g v) : PackedRep s g p :=
  ⟨fun v => heq v ▸ h.1 v, fun v => heq v ▸ h.2 v⟩

private theorem azCloseConst_zero (n lo hi : Nat) (hasHi : Bool) (gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) :
    azCloseConst n lo hi hasHi 0 0 0 gp gn k = k 0 0 gp gn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [azCloseConst, azCloseOne, show Nat.land 0 azMask64 = 0 from rfl,
      show Nat.shiftRight 0 64 = 0 from rfl, az_nadd_zero, show Nat.ble 0 0 = true from rfl,
      show Nat.sub 0 0 = 0 from rfl, show Nat.mul 0 lo = 0 from Nat.zero_mul lo, ↓reduceIte]
    exact ih

private theorem azCloseConst_add (a b lo hi : Nat) (hasHi : Bool) (dSh aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) :
    azCloseConst (a + b) lo hi hasHi dSh aP aN gp gn k =
    azCloseConst a lo hi hasHi dSh aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseConst b lo hi hasHi dSh aP' aN' gp' gn' k := by
  induction a generalizing aP aN gp gn with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    unfold azCloseConst
    dsimp only
    congr 1; funext aP' aN' gp' gn'
    exact ih _ _ _ _

private theorem azCloseOne_eq_posneg (lo hi dSh aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) :
    azCloseOne lo hi true dSh aP aN gp gn k =
    let pos := Nat.land aP azMask64
    let neg := Nat.add (Nat.land aN azMask64) dSh
    if pos = neg then k (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp gn
    else if pos ≤ neg then k (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) (Nat.add gp (Nat.mul (Nat.sub neg pos) lo)) gn
    else k (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp (Nat.add gn (Nat.mul (Nat.sub pos neg) hi)) := by
  unfold azCloseOne
  dsimp only
  rw [az_ble_decide]
  by_cases heq : Nat.land aP azMask64 = Nat.add (Nat.land aN azMask64) dSh
  · rw [heq]; simp only [Nat.le_refl, decide_true, ↓reduceIte]
    rw [show Nat.sub (Nat.add (Nat.land aN azMask64) dSh) (Nat.add (Nat.land aN azMask64) dSh) = 0 from Nat.sub_self _,
        show Nat.mul 0 lo = 0 from Nat.zero_mul lo, az_nadd_zero]
  · simp only [heq, ↓reduceIte]
    by_cases hle : Nat.land aP azMask64 ≤ Nat.add (Nat.land aN azMask64) dSh
    · simp only [hle, decide_true, ↓reduceIte]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## §2b Zero-Tuple CPS Finish Helpers (`AzD4`) & Exact Closed-Vertex Weight Proof -/

theorem azScanFinalsU_eq (fs : List (List Nat)) (fi nd fsq fTbl vcPack : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) :
    azScanFinalsU fs fi nd fTbl vcPack k =
      let r := azScanFinalsC fs fi nd fsq fTbl vcPack
      k r.1 r.2.1 r.2.2.2.1 r.2.2.2.2 := by
  induction fs generalizing fi nd fsq fTbl vcPack with
  | nil => rfl
  | cons f fs ih =>
    unfold azScanFinalsU azScanFinalsC
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | htail⟩⟩⟩⟩⟩⟩ <;>
      exact ih ..

theorem azPackMasksU_eq (sF sT : Nat) (fs : List (List Nat))
    (fi64 off64 fM aC tM tC : Nat) (k : Nat → Nat → Nat → Nat → Bool) :
    azPackMasksU sF sT fs fi64 off64 fM aC tM tC k =
      let r := azPackMasksC sF sT fs fi64 off64 fM aC tM tC
      k r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction fs generalizing fi64 off64 fM aC tM tC with
  | nil => rfl
  | cons f fs ih =>
    unfold azPackMasksU azPackMasksC
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | htail⟩⟩⟩⟩⟩⟩ <;>
      exact ih ..

private theorem sqV0FastS7A_chk_s :
    (List.range 8).all (fun t => (List.range 5).all (fun q =>
      Nat.beq (sqV0FastS7A t q) (squanderVertexFast t q))) = true := by decide +kernel

private theorem sqExactRFastS7A_chk_s :
    (List.range 7).all (fun t => (List.range 4).all (fun q => (List.range 4).all (fun r5 =>
      (List.range 3).all (fun r6 =>
        if r5 + r6 = 0 then true
        else Nat.beq (sqExactRFastS7A t q r5 r6 (r5 + r6) (t + q + (r5 + r6))) (squanderVertexS7Exact t q r5 r6))))) = true := by
  decide +kernel

theorem squanderVertexS7ExactFastK_eq_minW0 (eff t q r5 r6 : Nat) :
    squanderVertexS7ExactFastK t q r5 r6 = minVertexWeightS7 eff ⟨t, q, r5, r6⟩ 0 := by
  unfold squanderVertexS7ExactFastK minVertexWeightS7; dsimp only
  have hdeg_eq : t + q + r5 + r6 + 0 = t + q + (r5 + r6) := by omega
  have hdeg_eq2 : Nat.add (Nat.add t q) (Nat.add r5 r6) = t + q + (r5 + r6) := rfl
  rw [hdeg_eq, hdeg_eq2]
  cases hr0 : Nat.beq (Nat.add r5 r6) 0 with
  | true =>
    have hz : r5 + r6 = 0 := Nat.beq_eq.mp hr0
    have h5 : r5 = 0 := by omega
    have h6 : r6 = 0 := by omega
    subst h5; subst h6
    simp only [Nat.add_zero, show Nat.blt 0 0 = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.beq_refl, squanderVertexS7Exact]
    by_cases h7 : t + q ≤ 7
    · have hnb7 : Nat.blt 7 (t + q) = false := by cases h : Nat.blt 7 _; rfl; have := Nat.blt_eq.mp h; omega
      simp only [hnb7, Bool.false_eq_true, ↓reduceIte]
      by_cases hq4 : q ≤ 4
      · exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sqV0FastS7A_chk_s t (List.mem_range.mpr (by omega))) q (List.mem_range.mpr (by omega)))
      · have hq4f : Nat.ble q 4 = false := az_ble_eq_false (by omega)
        have hq_c : q = 5 ∨ q = 6 ∨ q = 7 := by omega
        unfold sqV0FastS7A; rw [hq4f]; rcases hq_c with rfl | rfl | rfl
        · have hc : (List.range 3).all (fun t => Nat.beq (squanderVertexFast t 5) 15410) = true := by decide +kernel
          have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc t (List.mem_range.mpr (by omega))); cases Nat.ble t 7 <;> exact this.symm
        · have hc : (List.range 2).all (fun t => Nat.beq (squanderVertexFast t 6) 15410) = true := by decide +kernel
          have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc t (List.mem_range.mpr (by omega))); cases Nat.ble t 7 <;> exact this.symm
        · have : t = 0 := by omega
          subst this; decide +kernel
    · have hblt7 : Nat.blt 7 (t + q) = true := Nat.blt_eq.mpr (by omega)
      simp only [hblt7, ↓reduceIte]; unfold sqV0FastS7A
      by_cases ht7 : t ≤ 7
      · by_cases hq4 : q ≤ 4
        · have hc : (List.range 8).all (fun t => (List.range 5).all (fun q => if 7 < t + q then Nat.beq (sqV0FastS7A t q) 15410 else true)) = true := by decide +kernel
          have h := List.all_eq_true.mp (List.all_eq_true.mp hc t (List.mem_range.mpr (by omega))) q (List.mem_range.mpr (by omega))
          have hlt7 : (7 < t + q) = True := eq_true (by omega)
          simp only [hlt7, ↓reduceIte] at h; unfold sqV0FastS7A at h; exact Nat.eq_of_beq_eq_true h
        · rw [show Nat.ble t 7 = true from Nat.ble_eq.mpr ht7, show Nat.ble q 4 = false from az_ble_eq_false (by change 4 < q; omega)]; rfl
      · rw [show Nat.ble t 7 = false from az_ble_eq_false (by change 7 < t; omega)]; rfl
  | false =>
    have hnz : r5 + r6 ≠ 0 := az_beq_false_iff_ne.mp hr0
    have hrpos : Nat.blt 0 (r5 + r6) = true := Nat.blt_eq.mpr (by omega)
    simp only [hrpos, Bool.true_and, Nat.beq_refl, ↓reduceIte]
    by_cases h6 : t + q + (r5 + r6) ≤ 6
    · have hnb7 : Nat.blt 7 (t + q + (r5 + r6)) = false := by cases h : Nat.blt 7 _; rfl; have := Nat.blt_eq.mp h; omega
      have hnb6 : Nat.blt 6 (t + q + (r5 + r6)) = false := by cases h : Nat.blt 6 _; rfl; have := Nat.blt_eq.mp h; omega
      simp only [hnb7, hnb6, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : 3 ≤ t + q + (r5 + r6)
      · have hdef_all : ∀ (a b c d : Nat), (3 < b ∨ 3 < c + d ∨ 2 < d) →
            ((if Nat.beq (a + b + (c + d)) 6 = true then
                match a, b, c, d with | 5, 0, 1, 0 => 12160 | 5, 0, 0, 1 => 13415 | _, _, _, _ => 15410
              else
                match a, b, c, d with
                  | 2, 0, 1, 0 => 6553 | 2, 0, 0, 1 => 8854 | 3, 1, 1, 0 => 8963 | 3, 1, 0, 1 => 10284
                  | 2, 2, 1, 0 => 13466 | 2, 2, 0, 1 => 14787 | 2, 1, 2, 0 => 14392 | 2, 1, 1, 1 => 15410
                  | 2, 1, 0, 2 => 15410 | 1, 3, 1, 0 => 15410 | 1, 3, 0, 1 => 15410 | 4, 0, 1, 0 => 5915
                  | 4, 0, 0, 1 => 7655 | 3, 0, 2, 0 => 11819 | 2, 0, 2, 0 => 9916 | 2, 0, 3, 0 => 15410
                  | 3, 0, 1, 1 => 12714 | 0, 3, 1, 0 => 11555 | _, _, _, _ => 2058 * b + 4819 * c + 7120 * d) =
              Bool.rec (2058 * b + 4819 * c + 7120 * d) 15410 (Nat.beq (a + b + (c + d)) 6)) := by
          intro a b c d hout
          cases Nat.beq (a + b + (c + d)) 6 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> (split <;> first | rfl | omega)
        have hout_eq : ∀ (hout : 3 < q ∨ 3 < r5 + r6 ∨ 2 < r6),
            sqExactRFastS7A t q r5 r6 (Nat.add r5 r6) (Nat.add (Nat.add t q) (Nat.add r5 r6)) =
              Bool.rec (2058 * q + 4819 * r5 + 7120 * r6) 15410 (Nat.beq (t + q + (r5 + r6)) 6) := by
          intro hout
          have ht5 : Nat.beq t 5 = false := az_beq_false_of_ne (by omega)
          have hcond : Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.ble r6 2) (Nat.ble (Nat.add r5 r6) 3)) (Nat.ble q 3) = false := by
            rcases hout with hq | hr | hr6
            · rw [az_ble_eq_false hq]
            · change Bool.rec false (Bool.rec false (Nat.ble r6 2) (Nat.ble (r5 + r6) 3)) (Nat.ble q 3) = false
              rw [az_ble_eq_false hr]; cases Nat.ble q 3 <;> rfl
            · change Bool.rec false (Bool.rec false (Nat.ble r6 2) (Nat.ble (r5 + r6) 3)) (Nat.ble q 3) = false
              rw [az_ble_eq_false hr6]; cases Nat.ble q 3 <;> cases Nat.ble (r5 + r6) 3 <;> rfl
          have hcond6 : Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.add r5 r6) 1) (Nat.beq q 0)) (Nat.beq t 5) = false := by rw [ht5]
          unfold sqExactRFastS7A
          rw [show Nat.ble 3 (Nat.add (Nat.add t q) (Nat.add r5 r6)) = true from Nat.ble_eq.mpr h3,
              show Nat.ble (Nat.add (Nat.add t q) (Nat.add r5 r6)) 6 = true from Nat.ble_eq.mpr h6, hcond, hcond6]
          rfl
        have hblt3 : Nat.blt (t + q + (r5 + r6)) 3 = false := by cases h : Nat.blt _ 3; rfl; have := Nat.blt_eq.mp h; omega
        have hgt6 : Nat.blt 6 (t + q + (r5 + r6)) = false := by cases h : Nat.blt 6 _; rfl; have := Nat.blt_eq.mp h; omega
        have hsolve : ∀ (hout : 3 < q ∨ 3 < r5 + r6 ∨ 2 < r6),
            sqExactRFastS7A t q r5 r6 (Nat.add r5 r6) (Nat.add (Nat.add t q) (Nat.add r5 r6)) = squanderVertexS7Exact t q r5 r6 := by
          intro hout; rw [hout_eq hout, ← hdef_all t q r5 r6 hout]; unfold squanderVertexS7Exact
          cases r5 <;> cases r6 <;> try exact absurd rfl hnz
          all_goals simp only [hblt3, hgt6, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
        by_cases hq3 : q ≤ 3
        · by_cases hr3 : r5 + r6 ≤ 3
          · by_cases hr6 : r6 ≤ 2
            · have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sqExactRFastS7A_chk_s
                t (List.mem_range.mpr (by omega))) q (List.mem_range.mpr (by omega))) r5 (List.mem_range.mpr (by omega))) r6 (List.mem_range.mpr (by omega))
              have hne : (r5 + r6 = 0) = False := eq_false hnz
              simp only [hne, ↓reduceIte] at hchk; exact Nat.eq_of_beq_eq_true hchk
            · exact hsolve (Or.inr (Or.inr (by omega)))
          · exact hsolve (Or.inr (Or.inl (by omega)))
        · exact hsolve (Or.inl (by omega))
      · unfold sqExactRFastS7A squanderVertexS7Exact
        have hlt3 : Nat.ble 3 (t + q + (r5 + r6)) = false := az_ble_eq_false (by omega)
        have hblt3 : Nat.blt (t + q + (r5 + r6)) 3 = true := Nat.blt_eq.mpr (by omega)
        rw [show Nat.ble 3 (t + q + (r5 + r6)) = false from hlt3]
        cases r5 <;> cases r6 <;> simp only [Nat.add_zero, Bool.true_or, ↓reduceIte, hblt3] at * <;> try exact absurd rfl hnz
        all_goals rfl
    · have hgt6 : 6 < t + q + (r5 + r6) := by omega
      have hnb6 : Nat.ble (t + q + (r5 + r6)) 6 = false := az_ble_eq_false hgt6
      have hr_rhs : (if Nat.blt 7 (t + q + (r5 + r6)) = true then squanderTarget else if Nat.blt 6 (t + q + (r5 + r6)) = true then squanderTarget else squanderVertexS7Exact t q r5 r6) = 15410 := by
        rw [show Nat.blt 6 (t + q + (r5 + r6)) = true from Nat.blt_eq.mpr hgt6]; cases Nat.blt 7 (t + q + (r5 + r6)) <;> rfl
      rw [hr_rhs]; unfold sqExactRFastS7A; rw [show Nat.ble (t + q + (r5 + r6)) 6 = false from hnb6]; cases Nat.ble 3 (t + q + (r5 + r6)) <;> rfl

/-! ## §2c `azD1C` / `azCl*C` / `azCloseConstSumD4` / `azCloseTauFD4` / `azCloseDartsD4` Equivalences -/

private theorem azD1C_eq (pos neg sp sn : Nat) (k : Nat → Nat → Bool) :
    azD1C pos neg sp sn k =
      if pos ≤ neg then k (sp + (neg - pos)) sn else k sp (sn + (pos - neg)) := by
  unfold azD1C; by_cases heq : pos = neg
  · subst heq; simp [Nat.beq_refl]
  · rw [az_beq_false_of_ne heq]; cases hle : Nat.ble neg pos
    · have hlt : pos < neg := by
        cases Nat.lt_or_ge pos neg with
        | inl h => exact h
        | inr h => have := Nat.ble_eq.mpr h; rw [this] at hle; cases hle
      simp [Nat.le_of_lt hlt]
    · have hle' : neg ≤ pos := Nat.ble_eq.mp hle
      have hgt : ¬ pos ≤ neg := by omega
      simp [hgt]

private theorem azLand_mask_of_lt {x s : Nat} (hx : x < 2 ^ s) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 s) 1) = x := by
  rw [az_nat_land_mask_eq_mod, Nat.mod_eq_of_lt hx]

private theorem azShr_lt {x a b : Nat} (hx : x < 2 ^ (a + b)) :
    Nat.shiftRight x a < 2 ^ b := by
  rw [az_shr_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)]
  rwa [Nat.mul_comm, ← Nat.pow_add]

private theorem azLand_mask64_of_lt {x : Nat} (hx : x < 2 ^ 64) :
    Nat.land x azMask64 = x :=
  azLand_mask_of_lt hx

private theorem azShr_zero_of_lt {x s : Nat} (hx : x < 2 ^ s) :
    Nat.shiftRight x s = 0 := by
  rw [az_shr_eq_div_pow]; exact Nat.div_eq_of_lt hx

theorem azShr_add (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  rw [az_shr_eq_div_pow, az_shr_eq_div_pow, az_shr_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private def azColSumGo : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | 0, p, nv, sp, sn, k => k p nv sp sn
  | m + 1, p, nv, sp, sn, k =>
    if Nat.land p azMask64 ≤ Nat.land nv azMask64 then
      azColSumGo m (Nat.shiftRight p 64) (Nat.shiftRight nv 64) (sp + (Nat.land nv azMask64 - Nat.land p azMask64)) sn k
    else
      azColSumGo m (Nat.shiftRight p 64) (Nat.shiftRight nv 64) sp (sn + (Nat.land p azMask64 - Nat.land nv azMask64)) k

private theorem azCloseConst_to_colSum (n lo hi aP aN gp gn : Nat) (k : Nat → Nat → Nat → Nat → Bool) :
    azCloseConst n lo hi true 0 aP aN gp gn k =
      azColSumGo n aP aN 0 0 fun p nv sp sn => k p nv (gp + sp * lo) (gn + sn * hi) := by
  have hgen : ∀ n aP aN sp sn,
      azCloseConst n lo hi true 0 aP aN (gp + sp * lo) (gn + sn * hi) k =
        azColSumGo n aP aN sp sn fun p nv sp sn => k p nv (gp + sp * lo) (gn + sn * hi) := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro aP aN sp sn
      change azCloseOne lo hi true 0 aP aN (gp + sp * lo) (gn + sn * hi) _ = _
      rw [azCloseOne_eq_posneg]; simp only [az_nadd_zero, azColSumGo]
      split
      · rename_i heq; rw [ite_eq_left (Nat.le_of_eq heq), heq, Nat.sub_self, Nat.add_zero]; exact ih _ _ _ _
      · split
        · change azCloseConst n lo hi true 0 _ _ ((gp + sp * lo) + _ * lo) _ k = _
          rw [Nat.add_assoc, ← Nat.add_mul]; exact ih (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) (sp + (Nat.land aN azMask64 - Nat.land aP azMask64)) sn
        · change azCloseConst n lo hi true 0 _ _ _ ((gn + sn * hi) + _ * hi) k = _
          rw [Nat.add_assoc, ← Nat.add_mul]; exact ih (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) sp (sn + (Nat.land aP azMask64 - Nat.land aN azMask64))
  simpa using hgen n aP aN 0 0

private theorem azColSumGo_add (m n aP aN sp sn : Nat) (k : Nat → Nat → Nat → Nat → Bool) :
    azColSumGo (m + n) aP aN sp sn k =
      azColSumGo m aP aN sp sn fun p nv sp sn => azColSumGo n p nv sp sn k := by
  induction m generalizing aP aN sp sn with
  | zero => simp [azColSumGo]
  | succ m ih => rw [Nat.succ_add]; simp only [azColSumGo]; split <;> exact ih _ _ _ _

private theorem azColSumGo_eq (m aP aN sp sn : Nat) (heq : aP = aN) (k : Nat → Nat → Nat → Nat → Bool) :
    azColSumGo m aP aN sp sn k = k (Nat.shiftRight aP (m * 64)) (Nat.shiftRight aN (m * 64)) sp sn := by
  subst heq; induction m generalizing aP with
  | zero => simp [azColSumGo, Nat.shiftRight_zero]
  | succ m ih =>
    simp only [azColSumGo, Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.add_zero, ih, azShr_add]
    rw [show 64 + m * 64 = (m + 1) * 64 by omega]

private theorem azColSumGo_mask_eq (m aP aN sp sn : Nat) (k : Nat → Nat → Nat → Nat → Bool)
    (hk : ∀ p1 n1 p2 n2 sp sn, k p1 n1 sp sn = k p2 n2 sp sn) :
    azColSumGo m (Nat.land aP (Nat.sub (Nat.shiftLeft 1 (m * 64)) 1))
                  (Nat.land aN (Nat.sub (Nat.shiftLeft 1 (m * 64)) 1)) sp sn k =
      azColSumGo m aP aN sp sn k := by
  induction m generalizing aP aN sp sn with
  | zero => exact hk _ _ _ _ _ _
  | succ m ih =>
    have hmod : ∀ x, Nat.land (Nat.land x (Nat.sub (Nat.shiftLeft 1 ((m + 1) * 64)) 1)) azMask64 = Nat.land x azMask64 := fun x => by
      have hm : azMask64 = Nat.sub (Nat.shiftLeft 1 64) 1 := rfl
      rw [hm, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod,
          show (m + 1) * 64 = 64 + m * 64 by omega, Nat.pow_add, Nat.mod_mul_right_mod]
    have hshr : ∀ x, Nat.shiftRight (Nat.land x (Nat.sub (Nat.shiftLeft 1 ((m + 1) * 64)) 1)) 64 =
        Nat.land (Nat.shiftRight x 64) (Nat.sub (Nat.shiftLeft 1 (m * 64)) 1) := fun x => by
      rw [az_nat_land_mask_eq_mod, az_shr_eq_div_pow, az_shr_eq_div_pow, az_nat_land_mask_eq_mod,
          show (m + 1) * 64 = 64 + m * 64 by omega, Nat.pow_add, Nat.mod_mul_right_div_self]
    simp only [azColSumGo, hmod, hshr]; split <;> exact ih _ _ _ _

private theorem azCl3C_eq (aP aN sp sn : Nat) (hP : aP < 2 ^ 192) (hN : aN < 2 ^ 192) (k : Nat → Nat → Bool) :
    azCl3C aP aN sp sn k = azColSumGo 3 aP aN sp sn (fun _ _ => k) := by
  have h1s : ∀ p n a b, Nat.land (Nat.shiftRight (Nat.shiftRight p 64) 64) azMask64 = Nat.shiftRight (Nat.shiftRight p 64) 64 →
      Nat.land (Nat.shiftRight (Nat.shiftRight n 64) 64) azMask64 = Nat.shiftRight (Nat.shiftRight n 64) 64 →
      azD1C (Nat.shiftRight (Nat.shiftRight p 64) 64) (Nat.shiftRight (Nat.shiftRight n 64) 64) a b k =
      azColSumGo 1 (Nat.shiftRight (Nat.shiftRight p 64) 64) (Nat.shiftRight (Nat.shiftRight n 64) 64) a b (fun _ _ => k) := fun _ _ _ _ hp hn => by
    rw [azD1C_eq, azColSumGo, hp, hn]; split <;> rfl
  have hp2 : Nat.land (Nat.shiftRight (Nat.shiftRight aP 64) 64) azMask64 = Nat.shiftRight (Nat.shiftRight aP 64) 64 :=
    azLand_mask64_of_lt (by rw [azShr_add]; exact azShr_lt (a := 128) (b := 64) hP)
  have hn2 : Nat.land (Nat.shiftRight (Nat.shiftRight aN 64) 64) azMask64 = Nat.shiftRight (Nat.shiftRight aN 64) 64 :=
    azLand_mask64_of_lt (by rw [azShr_add]; exact azShr_lt (a := 128) (b := 64) hN)
  have h2s : ∀ a b, Bool.casesOn (Nat.beq (Nat.shiftRight aP 64) (Nat.shiftRight aN 64))
      (azD1C (Nat.land (Nat.shiftRight aP 64) azMask64) (Nat.land (Nat.shiftRight aN 64) azMask64) a b fun a' b' =>
        azD1C (Nat.shiftRight (Nat.shiftRight aP 64) 64) (Nat.shiftRight (Nat.shiftRight aN 64) 64) a' b' k) (k a b) =
      azColSumGo 2 (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) a b (fun _ _ => k) := fun a b => by
    cases h1 : Nat.beq (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) with
    | true => change k a b = _; exact (azColSumGo_eq 2 _ _ a b (Nat.beq_eq.mp h1) (fun _ _ => k)).symm
    | false => dsimp only; rw [azD1C_eq]; simp only [azColSumGo]; split <;> exact h1s aP aN _ _ hp2 hn2
  unfold azCl3C; rw [azD1C_eq]; simp only [azColSumGo]; split <;> exact h2s _ _

private theorem azCl4C_eq (aP aN sp sn : Nat) (hP : aP < 2 ^ 256) (hN : aN < 2 ^ 256) (k : Nat → Nat → Bool) :
    azCl4C aP aN sp sn k = azColSumGo 4 aP aN sp sn (fun _ _ => k) := by
  have hp3 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP 64) 64) 64) azMask64 = Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP 64) 64) 64 :=
    azLand_mask64_of_lt (by rw [azShr_add, azShr_add]; exact azShr_lt hP)
  have hn3 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN 64) 64) 64) azMask64 = Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN 64) 64) 64 :=
    azLand_mask64_of_lt (by rw [azShr_add, azShr_add]; exact azShr_lt hN)
  have h1s : ∀ a b, azD1C (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP 64) 64) 64) (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN 64) 64) 64) a b k =
      azColSumGo 1 (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP 64) 64) 64) (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN 64) 64) 64) a b (fun _ _ => k) := fun a b => by
    rw [azD1C_eq, azColSumGo, hp3, hn3]; split <;> rfl
  have h2s : ∀ a b, Bool.casesOn (Nat.beq (Nat.shiftRight (Nat.shiftRight aP 64) 64) (Nat.shiftRight (Nat.shiftRight aN 64) 64))
      (azD1C (Nat.land (Nat.shiftRight (Nat.shiftRight aP 64) 64) azMask64) (Nat.land (Nat.shiftRight (Nat.shiftRight aN 64) 64) azMask64) a b fun a' b' =>
        azD1C (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP 64) 64) 64) (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN 64) 64) 64) a' b' k) (k a b) =
      azColSumGo 2 (Nat.shiftRight (Nat.shiftRight aP 64) 64) (Nat.shiftRight (Nat.shiftRight aN 64) 64) a b (fun _ _ => k) := fun a b => by
    cases h2 : Nat.beq (Nat.shiftRight (Nat.shiftRight aP 64) 64) (Nat.shiftRight (Nat.shiftRight aN 64) 64) with
    | true => change k a b = _; exact (azColSumGo_eq 2 _ _ a b (Nat.beq_eq.mp h2) (fun _ _ => k)).symm
    | false => dsimp only; rw [azD1C_eq]; simp only [azColSumGo]; split <;> exact h1s _ _
  have h3s : ∀ a b, Bool.casesOn (Nat.beq (Nat.shiftRight aP 64) (Nat.shiftRight aN 64))
      (azD1C (Nat.land (Nat.shiftRight aP 64) azMask64) (Nat.land (Nat.shiftRight aN 64) azMask64) a b fun a' b' =>
        Bool.casesOn (Nat.beq (Nat.shiftRight (Nat.shiftRight aP 64) 64) (Nat.shiftRight (Nat.shiftRight aN 64) 64))
          (azD1C (Nat.land (Nat.shiftRight (Nat.shiftRight aP 64) 64) azMask64) (Nat.land (Nat.shiftRight (Nat.shiftRight aN 64) 64) azMask64) a' b' fun a'' b'' =>
            azD1C (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP 64) 64) 64) (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN 64) 64) 64) a'' b'' k) (k a' b')) (k a b) =
      azColSumGo 3 (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) a b (fun _ _ => k) := fun a b => by
    cases h1 : Nat.beq (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) with
    | true => change k a b = _; exact (azColSumGo_eq 3 _ _ a b (Nat.beq_eq.mp h1) (fun _ _ => k)).symm
    | false => dsimp only; rw [azD1C_eq]; simp only [azColSumGo]; split <;> exact h2s _ _
  unfold azCl4C
  cases h0 : Nat.beq aP aN with
  | true => change k sp sn = _; exact (azColSumGo_eq 4 _ _ sp sn (Nat.beq_eq.mp h0) (fun _ _ => k)).symm
  | false => dsimp only; rw [azD1C_eq]; simp only [azColSumGo]; split <;> exact h3s _ _

private theorem azColSumGo_fix_pn (m x y sp sn : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    azColSumGo m x y sp sn f =
      azColSumGo m x y sp sn (fun _ _ a b => f (Nat.shiftRight x (m * 64)) (Nat.shiftRight y (m * 64)) a b) := by
  induction m generalizing x y sp sn f with
  | zero => simp [azColSumGo, Nat.shiftRight_zero]
  | succ m ih =>
    simp only [azColSumGo]; split <;>
      (rw [ih]; congr 1; funext _ _ a b; simp only [azShr_add, show 64 + m * 64 = (m + 1) * 64 by omega])

private theorem azCl5C_eq (aP aN sp sn : Nat) (hP : aP < 2 ^ 320) (hN : aN < 2 ^ 320) (k : Nat → Nat → Bool) :
    azCl5C aP aN sp sn k = azColSumGo 5 aP aN sp sn (fun _ _ => k) := by
  unfold azCl5C
  have hl : ∀ x, Nat.land x azMask256 < 2 ^ 256 := fun x => by
    rw [show azMask256 = Nat.sub (Nat.shiftLeft 1 256) 1 from rfl, az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos 256)
  rw [azCl4C_eq _ _ _ _ (hl aP) (hl aN), show (5 : Nat) = 4 + 1 from rfl, azColSumGo_add 4 1,
      show Nat.land aP azMask256 = Nat.land aP (Nat.sub (Nat.shiftLeft 1 (4 * 64)) 1) from rfl,
      show Nat.land aN azMask256 = Nat.land aN (Nat.sub (Nat.shiftLeft 1 (4 * 64)) 1) from rfl,
      azColSumGo_mask_eq 4 aP aN sp sn _ (fun _ _ _ _ _ _ => rfl)]
  conv => rhs; rw [azColSumGo_fix_pn 4 aP aN sp sn]
  congr 1; funext _ _ sp' sn'
  have hp : Nat.shiftRight aP 256 < 2 ^ 64 := azShr_lt (a := 256) (b := 64) (by rw [show 256 + 64 = 320 by rfl]; exact hP)
  have hn : Nat.shiftRight aN 256 < 2 ^ 64 := azShr_lt (a := 256) (b := 64) (by rw [show 256 + 64 = 320 by rfl]; exact hN)
  rw [azD1C_eq, azColSumGo, azLand_mask64_of_lt hp, azLand_mask64_of_lt hn]
  split <;> rfl

private theorem azCl6C_eq (aP aN sp sn : Nat) (hP : aP < 2 ^ 384) (hN : aN < 2 ^ 384) (k : Nat → Nat → Bool) :
    azCl6C aP aN sp sn k = azColSumGo 6 aP aN sp sn (fun _ _ => k) := by
  unfold azCl6C
  have hl : ∀ x, Nat.land x azMask256 < 2 ^ 256 := fun x => by
    rw [show azMask256 = Nat.sub (Nat.shiftLeft 1 256) 1 from rfl, az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos 256)
  rw [azCl4C_eq _ _ _ _ (hl aP) (hl aN), show (6 : Nat) = 4 + 2 from rfl, azColSumGo_add 4 2,
      show Nat.land aP azMask256 = Nat.land aP (Nat.sub (Nat.shiftLeft 1 (4 * 64)) 1) from rfl,
      show Nat.land aN azMask256 = Nat.land aN (Nat.sub (Nat.shiftLeft 1 (4 * 64)) 1) from rfl,
      azColSumGo_mask_eq 4 aP aN sp sn _ (fun _ _ _ _ _ _ => rfl)]
  conv => rhs; rw [azColSumGo_fix_pn 4 aP aN sp sn]
  congr 1; funext _ _ sp' sn'
  have hp5 : Nat.land (Nat.shiftRight (Nat.shiftRight aP 256) 64) azMask64 = Nat.shiftRight (Nat.shiftRight aP 256) 64 :=
    azLand_mask64_of_lt (by rw [azShr_add]; exact azShr_lt (a := 320) (b := 64) (by rw [show 320 + 64 = 384 by rfl]; exact hP))
  have hn5 : Nat.land (Nat.shiftRight (Nat.shiftRight aN 256) 64) azMask64 = Nat.shiftRight (Nat.shiftRight aN 256) 64 :=
    azLand_mask64_of_lt (by rw [azShr_add]; exact azShr_lt (a := 320) (b := 64) (by rw [show 320 + 64 = 384 by rfl]; exact hN))
  rw [azD1C_eq]
  change (if _ then azD1C _ _ _ _ k else azD1C _ _ _ _ k) =
    (if _ then azColSumGo 1 _ _ _ _ (fun _ _ => k) else azColSumGo 1 _ _ _ _ (fun _ _ => k))
  split <;> (rw [azD1C_eq]; unfold azColSumGo; rw [hp5, hn5]; split <;> rfl)

private theorem azCloseConstSumD4_eq (n aP aN : Nat) (k : Nat → Nat → Bool) :
    azCloseConstSumD4 n aP aN k = azColSumGo n aP aN 0 0 (fun _ _ => k) := by
  unfold azCloseConstSumD4
  have hrem_lt : Nat.land n 3 < 4 := by
    rw [show (3 : Nat) = Nat.sub (Nat.shiftLeft 1 2) 1 from rfl, az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hn : n = Nat.shiftRight n 2 * 4 + Nat.land n 3 := by
    change n = (n >>> 2) * 4 + (n &&& 3)
    rw [Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change n = n / 4 * 4 + n % 4; omega
  have hm_lt : ∀ x m, m < 4 → Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft m 6)) 1) < 2 ^ 256 := fun x m hm => by
    rw [az_nat_land_mask_eq_mod]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (az_pow_le_pow (by change m <<< 6 ≤ 256; rw [Nat.shiftLeft_eq]; omega))
  have htail : ∀ p nv sp sn,
      Bool.casesOn (Nat.beq (Nat.land n 3) 0)
        (let m := Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.land n 3) 6)) 1
         azCl4C (Nat.land p m) (Nat.land nv m) sp sn k) (k sp sn) =
      azColSumGo (Nat.land n 3) p nv sp sn (fun _ _ => k) := fun p nv sp sn => by
    cases hr : Nat.beq (Nat.land n 3) 0 with
    | true => rw [Nat.beq_eq.mp hr]; rfl
    | false =>
      dsimp only; rw [azCl4C_eq _ _ _ _ (hm_lt p _ hrem_lt) (hm_lt nv _ hrem_lt)]
      have hpad : ∀ r, r ≤ 4 → ∀ x y s1 s2,
          x < 2 ^ (r * 64) → y < 2 ^ (r * 64) →
          azColSumGo 4 x y s1 s2 (fun _ _ => k) = azColSumGo r x y s1 s2 (fun _ _ => k) := by
        intro r hle x y s1 s2 hx hy
        rw [show (4 : Nat) = r + (4 - r) by omega, azColSumGo_add r (4 - r)]
        have hgo0 : ∀ d x' y' s1' s2', x' = 0 → y' = 0 → azColSumGo d x' y' s1' s2' (fun _ _ => k) = k s1' s2' := by
          intro d; induction d with | zero => intros; rfl | succ d ih => intro _ _ _ _ hx' hy'; subst hx'; subst hy'; simp [azColSumGo]; exact ih 0 0 _ _ rfl rfl
        have hshr_bnd : ∀ r' x' y' s1' s2', x' < 2 ^ (r' * 64) → y' < 2 ^ (r' * 64) →
            azColSumGo r' x' y' s1' s2' (fun p' n' a b => azColSumGo (4 - r) p' n' a b (fun _ _ => k)) =
            azColSumGo r' x' y' s1' s2' (fun _ _ => k) := by
          intro r'; induction r' with
          | zero => intro x' y' s1' s2' hx' hy'; simp at hx' hy'; simp [azColSumGo, hgo0 _ _ _ _ _ hx' hy']
          | succ r' ih =>
            intro x' y' s1' s2' hx' hy'
            have hsx : Nat.shiftRight x' 64 < 2 ^ (r' * 64) := azShr_lt (by rwa [show 64 + r' * 64 = (r' + 1) * 64 by omega])
            have hsy : Nat.shiftRight y' 64 < 2 ^ (r' * 64) := azShr_lt (by rwa [show 64 + r' * 64 = (r' + 1) * 64 by omega])
            simp only [azColSumGo]; split <;> exact ih _ _ _ _ hsx hsy
        exact hshr_bnd r x y s1 s2 hx hy
      have hm_eq : Nat.shiftLeft (Nat.land n 3) 6 = Nat.land n 3 * 64 := by change (n &&& 3) <<< 6 = (n &&& 3) * 64; rw [Nat.shiftLeft_eq]
      rw [hm_eq, hpad (Nat.land n 3) (Nat.le_of_lt hrem_lt) _ _ _ _
            (by rw [az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
            (by rw [az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
      exact azColSumGo_mask_eq (Nat.land n 3) p nv sp sn _ (fun _ _ _ _ _ _ => rfl)
  have hsh4 : ∀ x y s1 s2 (f : Nat → Nat → Nat → Nat → Bool),
      azColSumGo 4 x y s1 s2 f = azColSumGo 4 x y s1 s2 (fun _ _ a b => f (Nat.shiftRight x 256) (Nat.shiftRight y 256) a b) := by
    have hsh : ∀ m x y s1 s2 (f : Nat → Nat → Nat → Nat → Bool),
        azColSumGo m x y s1 s2 f = azColSumGo m x y s1 s2 (fun _ _ a b => f (Nat.shiftRight x (m * 64)) (Nat.shiftRight y (m * 64)) a b) := by
      intro m; induction m with
      | zero => intros; simp [azColSumGo, Nat.shiftRight_zero]
      | succ m ihm =>
        intro x y s1 s2 f; simp only [azColSumGo]; split <;> (rw [ihm]; congr 1; funext _ _ a b; simp only [azShr_add, show 64 + m * 64 = (m + 1) * 64 by omega])
    exact hsh 4
  have hblk : ∀ b p nv sp sn,
      Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
        (fun p nv sp sn => Bool.casesOn (Nat.beq (Nat.land n 3) 0) (let m := Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.land n 3) 6)) 1; azCl4C (Nat.land p m) (Nat.land nv m) sp sn k) (k sp sn))
        (fun _ ih p nv sp sn =>
          Bool.casesOn (Nat.beq p nv)
            (let pL := Nat.land p azMask256; let nL := Nat.land nv azMask256; let pR := Nat.shiftRight p 256; let nR := Nat.shiftRight nv 256
             Bool.casesOn (Nat.beq pL nL) (azCl4C pL nL sp sn (ih pR nR)) (ih pR nR sp sn)) (k sp sn)) b p nv sp sn =
      azColSumGo (b * 4 + Nat.land n 3) p nv sp sn (fun _ _ => k) := by
    intro b; induction b with
    | zero => intro p nv sp sn; simp only [Nat.zero_mul, Nat.zero_add]; exact htail p nv sp sn
    | succ b ih =>
      intro p nv sp sn
      rw [show (b + 1) * 4 + Nat.land n 3 = 4 + (b * 4 + Nat.land n 3) by omega, azColSumGo_add 4]
      dsimp only
      cases hp : Nat.beq p nv with
      | true =>
        dsimp only; rw [azColSumGo_eq 4 _ _ _ _ (Nat.beq_eq.mp hp)]
        have hsh_eq : Nat.shiftRight p (4 * 64) = Nat.shiftRight nv (4 * 64) := by rw [Nat.beq_eq.mp hp]
        exact (azColSumGo_eq (b * 4 + Nat.land n 3) _ _ sp sn hsh_eq (fun _ _ => k)).symm
      | false =>
        dsimp only
        have hm : azMask256 = Nat.sub (Nat.shiftLeft 1 (4 * 64)) 1 := rfl
        have hl : ∀ x, Nat.land x azMask256 < 2 ^ 256 := fun x => by rw [hm, az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos 256)
        have hrest_eq : azColSumGo 4 p nv sp sn (fun p' n' a b' => azColSumGo (b * 4 + Nat.land n 3) p' n' a b' (fun _ _ => k)) =
            azColSumGo 4 p nv sp sn (fun _ _ a b' =>
              Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
                (fun p nv sp sn => Bool.casesOn (Nat.beq (Nat.land n 3) 0) (let m := Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.land n 3) 6)) 1; azCl4C (Nat.land p m) (Nat.land nv m) sp sn k) (k sp sn))
                (fun _ ih p nv sp sn =>
                  Bool.casesOn (Nat.beq p nv)
                    (let pL := Nat.land p azMask256; let nL := Nat.land nv azMask256; let pR := Nat.shiftRight p 256; let nR := Nat.shiftRight nv 256
                     Bool.casesOn (Nat.beq pL nL) (azCl4C pL nL sp sn (ih pR nR)) (ih pR nR sp sn)) (k sp sn))
                b (Nat.shiftRight p 256) (Nat.shiftRight nv 256) a b') := by
          rw [hsh4 p nv sp sn]; congr 1; funext _ _ a b'; exact (ih _ _ a b').symm
        rw [hrest_eq]
        cases hL : Nat.beq (Nat.land p azMask256) (Nat.land nv azMask256) with
        | true =>
          dsimp only; rw [← azColSumGo_mask_eq 4 p nv sp sn _ (fun _ _ _ _ _ _ => rfl), ← hm,
                          azColSumGo_eq 4 _ _ sp sn (Nat.beq_eq.mp hL)]
        | false =>
          dsimp only; rw [azCl4C_eq _ _ sp sn (hl p) (hl nv), hm,
                          azColSumGo_mask_eq 4 p nv sp sn _ (fun _ _ _ _ _ _ => rfl)]
  have hblk_eq : azColSumGo (Nat.shiftRight n 2 * 4 + Nat.land n 3) aP aN 0 0 (fun _ _ => k) = _ :=
    (hblk (Nat.shiftRight n 2) aP aN 0 0).symm
  rw [← hn] at hblk_eq; exact hblk_eq.symm

/-! ## §3 Closed Face Table `fTbl` & Vertex Counter `vcPack` Specifications -/

/-- Pack the oriented perimeter darts of a triangle for azimuth lookup. -/
def azRing3 (a b c : Nat) : Nat :=
  Nat.add c (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
    (Nat.add (Nat.shiftLeft c 12) (Nat.shiftLeft a 16))))

/-- Pack the oriented perimeter darts of a quadrilateral for azimuth lookup. -/
def azRing4 (a b c d : Nat) : Nat :=
  Nat.add d (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
    (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.shiftLeft a 20)))))

/-- Pack the oriented perimeter darts of a pentagon for azimuth lookup. -/
def azRing5 (a b c d e : Nat) : Nat :=
  Nat.add e (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
    (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20) (Nat.shiftLeft a 24))))))

/-- Pack the oriented perimeter darts of a hexagon for azimuth lookup. -/
def azRing6 (a b c d e g : Nat) : Nat :=
  Nat.add g (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
    (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20)
      (Nat.add (Nat.shiftLeft g 24) (Nat.shiftLeft a 28)))))))

/-- Pack the oriented perimeter darts of a supported face. -/
def azRingOf : List Nat → Nat
  | [a, b, c] => azRing3 a b c
  | [a, b, c, d] => azRing4 a b c d
  | [a, b, c, d, e] => azRing5 a b c d e
  | [a, b, c, d, e, g] => azRing6 a b c d e g
  | _ => 0

/-- Encode one face and its offset for the packed azimuth tables. -/
def azFaceEntry (f : List Nat) (off : Nat) : Nat :=
  Nat.add f.length (Nat.add (Nat.shiftLeft (Nat.shiftLeft off 6) 3) (Nat.shiftLeft (azRingOf f) 20))

private theorem azRingOf_lt (f : List Nat) (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6)
    (hlt : ∀ v ∈ f, v < 15) : azRingOf f < 2 ^ 32 := by
  match f with
  | [a, b, c] =>
    have ha := hlt a (by simp); have hb := hlt b (by simp); have hc := hlt c (by simp)
    unfold azRingOf azRing3; change c + (a <<< 4 + (b <<< 8 + (c <<< 12 + a <<< 16))) < 2 ^ 32
    simp only [Nat.shiftLeft_eq]; omega
  | [a, b, c, d] =>
    have ha := hlt a (by simp); have hb := hlt b (by simp); have hc := hlt c (by simp); have hd := hlt d (by simp)
    unfold azRingOf azRing4; change d + (a <<< 4 + (b <<< 8 + (c <<< 12 + (d <<< 16 + a <<< 20)))) < 2 ^ 32
    simp only [Nat.shiftLeft_eq]; omega
  | [a, b, c, d, e] =>
    have ha := hlt a (by simp); have hb := hlt b (by simp); have hc := hlt c (by simp)
    have hd := hlt d (by simp); have he := hlt e (by simp)
    unfold azRingOf azRing5; change e + (a <<< 4 + (b <<< 8 + (c <<< 12 + (d <<< 16 + (e <<< 20 + a <<< 24))))) < 2 ^ 32
    simp only [Nat.shiftLeft_eq]; omega
  | [a, b, c, d, e, g] =>
    have ha := hlt a (by simp); have hb := hlt b (by simp); have hc := hlt c (by simp)
    have hd := hlt d (by simp); have he := hlt e (by simp); have hg := hlt g (by simp)
    unfold azRingOf azRing6; change g + (a <<< 4 + (b <<< 8 + (c <<< 12 + (d <<< 16 + (e <<< 20 + (g <<< 24 + a <<< 28)))))) < 2 ^ 32
    simp only [Nat.shiftLeft_eq]; omega
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h3 h6

theorem azFaceEntry_lt (f : List Nat) (off : Nat) (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6)
    (hoff : off ≤ 186) (hlt : ∀ v ∈ f, v < 15) : azFaceEntry f off < 2 ^ 64 := by
  have hr := azRingOf_lt f h3 h6 hlt
  unfold azFaceEntry
  change f.length + ((off <<< 6) <<< 3 + azRingOf f <<< 20) < 2 ^ 64
  simp only [Nat.shiftLeft_eq]; omega

theorem azFaceEntry_len (f : List Nat) (off : Nat) (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6) :
    Nat.land (azFaceEntry f off) 7 = f.length := by
  change (f.length + ((off <<< 6) <<< 3 + azRingOf f <<< 20)) &&& 7 = f.length
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftLeft_eq]; omega

theorem azFaceEntry_off64 (f : List Nat) (off : Nat) (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6)
    (hoff : off ≤ 186) :
    Nat.land (Nat.shiftRight (azFaceEntry f off) 3) 16383 = Nat.shiftLeft off 6 := by
  change ((f.length + ((off <<< 6) <<< 3 + azRingOf f <<< 20)) >>> 3) &&& 16383 = off <<< 6
  rw [Nat.shiftRight_eq_div_pow, show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftLeft_eq]; omega

private def azPackNib : List Nat → Nat
  | [] => 0
  | x :: xs => x + 16 * azPackNib xs

private theorem azPackNib_at (l : List Nat) (hl : ∀ x ∈ l, x < 16) (k : Nat) :
    (azPackNib l / 2 ^ (4 * k)) % 16 = azGetNat l k := by
  induction l generalizing k with
  | nil => simp [azPackNib, azGetNat]
  | cons x xs ih =>
    have hx : x < 16 := hl x (by simp)
    have hxs : ∀ y ∈ xs, y < 16 := fun y hy => hl y (by simp [hy])
    cases k with
    | zero =>
      simp only [azPackNib, Nat.mul_zero, Nat.pow_zero, Nat.div_one, azGetNat]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ k' =>
      simp only [azPackNib, azGetNat, show 4 * (k' + 1) = 4 + 4 * k' by omega, Nat.pow_add,
        show (2 : Nat) ^ 4 = 16 from rfl, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add, ih hxs k']

private theorem az_nib_r (x : Nat) :
    x * 16 * 16 = x * 256 ∧ x * 16 * 16 * 16 = x * 4096 ∧ x * 16 * 16 * 16 * 16 = x * 65536 ∧
    x * 16 * 16 * 16 * 16 * 16 = x * 1048576 ∧ x * 16 * 16 * 16 * 16 * 16 * 16 = x * 16777216 ∧
    x * 16 * 16 * 16 * 16 * 16 * 16 * 16 = x * 268435456 := by omega

private theorem azRing3_at {a b c j : Nat} (ha : a < 15) (hb : b < 15) (hc : c < 15) (hj : j < 3) :
    (azRing3 a b c / 2 ^ (4 * j)) % 16 = azGetNat [a, b, c] ((j + 2) % 3) ∧
    (azRing3 a b c / 2 ^ (4 * (j + 1))) % 16 = azGetNat [a, b, c] j ∧
    (azRing3 a b c / 2 ^ (4 * (j + 2))) % 16 = azGetNat [a, b, c] ((j + 1) % 3) := by
  have heq : azRing3 a b c = azPackNib [c, a, b, c, a] := by
    unfold azRing3; simp only [azPackNib, Nat.add_eq, az_shl_eq_mul_pow, show (2:Nat)^4=16 from rfl,
      show (2:Nat)^8=256 from rfl, show (2:Nat)^12=4096 from rfl, show (2:Nat)^16=65536 from rfl,
      Nat.add_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_comm 16, az_nib_r]; omega
  have hL : ∀ x ∈ [c, a, b, c, a], x < 16 := by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
  rw [heq, azPackNib_at _ hL, azPackNib_at _ hL, azPackNib_at _ hL]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem azRing4_at {a b c d j : Nat} (ha : a < 15) (hb : b < 15) (hc : c < 15) (hd : d < 15) (hj : j < 4) :
    (azRing4 a b c d / 2 ^ (4 * j)) % 16 = azGetNat [a, b, c, d] ((j + 3) % 4) ∧
    (azRing4 a b c d / 2 ^ (4 * (j + 1))) % 16 = azGetNat [a, b, c, d] j ∧
    (azRing4 a b c d / 2 ^ (4 * (j + 2))) % 16 = azGetNat [a, b, c, d] ((j + 1) % 4) := by
  have heq : azRing4 a b c d = azPackNib [d, a, b, c, d, a] := by
    unfold azRing4; simp only [azPackNib, Nat.add_eq, az_shl_eq_mul_pow, show (2:Nat)^4=16 from rfl,
      show (2:Nat)^8=256 from rfl, show (2:Nat)^12=4096 from rfl, show (2:Nat)^16=65536 from rfl,
      show (2:Nat)^20=1048576 from rfl, Nat.add_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_comm 16, az_nib_r]; omega
  have hL : ∀ x ∈ [d, a, b, c, d, a], x < 16 := by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [heq, azPackNib_at _ hL, azPackNib_at _ hL, azPackNib_at _ hL]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem azRing5_at {a b c d e j : Nat} (ha : a < 15) (hb : b < 15) (hc : c < 15) (hd : d < 15) (he : e < 15) (hj : j < 5) :
    (azRing5 a b c d e / 2 ^ (4 * j)) % 16 = azGetNat [a, b, c, d, e] ((j + 4) % 5) ∧
    (azRing5 a b c d e / 2 ^ (4 * (j + 1))) % 16 = azGetNat [a, b, c, d, e] j ∧
    (azRing5 a b c d e / 2 ^ (4 * (j + 2))) % 16 = azGetNat [a, b, c, d, e] ((j + 1) % 5) := by
  have heq : azRing5 a b c d e = azPackNib [e, a, b, c, d, e, a] := by
    unfold azRing5; simp only [azPackNib, Nat.add_eq, az_shl_eq_mul_pow, show (2:Nat)^4=16 from rfl,
      show (2:Nat)^8=256 from rfl, show (2:Nat)^12=4096 from rfl, show (2:Nat)^16=65536 from rfl,
      show (2:Nat)^20=1048576 from rfl, show (2:Nat)^24=16777216 from rfl, Nat.add_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_comm 16, az_nib_r]; omega
  have hL : ∀ x ∈ [e, a, b, c, d, e, a], x < 16 := by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [heq, azPackNib_at _ hL, azPackNib_at _ hL, azPackNib_at _ hL]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem azRing6_at {a b c d e g j : Nat} (ha : a < 15) (hb : b < 15) (hc : c < 15) (hd : d < 15) (he : e < 15) (hg : g < 15) (hj : j < 6) :
    (azRing6 a b c d e g / 2 ^ (4 * j)) % 16 = azGetNat [a, b, c, d, e, g] ((j + 5) % 6) ∧
    (azRing6 a b c d e g / 2 ^ (4 * (j + 1))) % 16 = azGetNat [a, b, c, d, e, g] j ∧
    (azRing6 a b c d e g / 2 ^ (4 * (j + 2))) % 16 = azGetNat [a, b, c, d, e, g] ((j + 1) % 6) := by
  have heq : azRing6 a b c d e g = azPackNib [g, a, b, c, d, e, g, a] := by
    unfold azRing6; simp only [azPackNib, Nat.add_eq, az_shl_eq_mul_pow, show (2:Nat)^4=16 from rfl,
      show (2:Nat)^8=256 from rfl, show (2:Nat)^12=4096 from rfl, show (2:Nat)^16=65536 from rfl,
      show (2:Nat)^20=1048576 from rfl, show (2:Nat)^24=16777216 from rfl, show (2:Nat)^28=268435456 from rfl,
      Nat.add_mul, Nat.zero_mul, Nat.add_zero, Nat.mul_comm 16, az_nib_r]; omega
  have hL : ∀ x ∈ [g, a, b, c, d, e, g, a], x < 16 := by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [heq, azPackNib_at _ hL, azPackNib_at _ hL, azPackNib_at _ hL]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem azFaceEntry_ring (f : List Nat) (off j : Nat) (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6)
    (hoff : off ≤ 186) (hlt : ∀ v ∈ f, v < 15) (hj : j < f.length) :
    let sh := Nat.shiftRight (azFaceEntry f off) (Nat.add 20 (Nat.shiftLeft j 2))
    Nat.land sh 15 = azGetNat f (Nat.mod (Nat.add j (Nat.sub f.length 1)) f.length) ∧
    Nat.land (Nat.shiftRight sh 4) 15 = azGetNat f j ∧
    Nat.land (Nat.shiftRight sh 8) 15 = azGetNat f (Nat.mod (Nat.add j 1) f.length) := by
  have h15 : ∀ x, Nat.land x 15 = x % 16 := fun x => by
    change x &&& (2 ^ 4 - 1) = x % 16; rw [Nat.and_two_pow_sub_one_eq_mod]
  have hbase : ∀ k, (azFaceEntry f off / 2 ^ (20 + 4 * k)) % 16 = (azRingOf f / 2 ^ (4 * k)) % 16 := by
    intro k
    have hlow : f.length + ((off <<< 6) <<< 3) < 2 ^ 20 := by simp only [Nat.shiftLeft_eq]; omega
    have he : azFaceEntry f off = (f.length + (off <<< 6) <<< 3) + azRingOf f * 2 ^ 20 := by
      unfold azFaceEntry; rw [az_shl_eq_mul_pow (azRingOf f) 20, Nat.add_assoc]; rfl
    rw [he, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 20),
      Nat.div_eq_of_lt hlow, Nat.zero_add]
  dsimp only
  simp only [h15, az_shr_eq_div_pow, show ∀ k, Nat.add 20 (Nat.shiftLeft k 2) = 20 + 4 * k from fun k => by
    change 20 + k <<< 2 = 20 + 4 * k; rw [Nat.shiftLeft_eq]; omega, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [show 20 + 4 * j + 4 = 20 + 4 * (j + 1) by omega,
      show 20 + 4 * j + 8 = 20 + 4 * (j + 2) by omega,
      hbase j, hbase (j + 1), hbase (j + 2)]
  match f with
  | [a, b, c] => exact azRing3_at (hlt a (by simp)) (hlt b (by simp)) (hlt c (by simp)) hj
  | [a, b, c, d] => exact azRing4_at (hlt a (by simp)) (hlt b (by simp)) (hlt c (by simp)) (hlt d (by simp)) hj
  | [a, b, c, d, e] => exact azRing5_at (hlt a (by simp)) (hlt b (by simp)) (hlt c (by simp)) (hlt d (by simp)) (hlt e (by simp)) hj
  | [a, b, c, d, e, g] => exact azRing6_at (hlt a (by simp)) (hlt b (by simp)) (hlt c (by simp)) (hlt d (by simp)) (hlt e (by simp)) (hlt g (by simp)) hj
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h3 h6

theorem azFaceEntry_v (f : List Nat) (off j : Nat) (h3 : 3 ≤ f.length) (h6 : f.length ≤ 6)
    (hoff : off ≤ 186) (hlt : ∀ v ∈ f, v < 15) (hj : j < f.length) :
    Nat.land (Nat.shiftRight (azFaceEntry f off) (Nat.add 24 (Nat.shiftLeft j 2))) 15 = azGetNat f j := by
  have h := (azFaceEntry_ring f off j h3 h6 hoff hlt hj).2.1
  rwa [az_shr_eq_div_pow, az_shr_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show Nat.add 20 (Nat.shiftLeft j 2) + 4 = Nat.add 24 (Nat.shiftLeft j 2) by change 20 + _ + 4 = 24 + _; omega,
    ← az_shr_eq_div_pow] at h

/-- Relate the packed incidence profile to the four face counts at each vertex. -/
def VCPackRep (ct cq cr5 cr6 : Nat → Nat) (p : Nat) : Prop :=
  (∀ v, ct v + cq v + cr5 v + cr6 v ≤ 255) ∧
  PackedRep 32 (fun v => ct v + cq v * 2 ^ 8 + cr5 v * 2 ^ 16 + cr6 v * 2 ^ 24) p

theorem azGetVCC_eq {ct cq cr5 cr6 : Nat → Nat} {p : Nat} (h : VCPackRep ct cq cr5 cr6 p) (v : Nat) :
    azGetVCC p v = ⟨ct v, cq v, cr5 v, cr6 v⟩ := by
  have hbd := h.1 v
  have hp := h.2.2 v
  have hsh : Nat.shiftRight p (Nat.shiftLeft v 5) = p / 2 ^ (v * 32) := by
    change p >>> (v <<< 5) = _; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : (p / 2 ^ (v * 32)) % 2 ^ 32 = ct v + cq v * 2 ^ 8 + cr5 v * 2 ^ 16 + cr6 v * 2 ^ 24 := hp
  have h255 : ∀ x, Nat.land x 255 = x % 256 := fun x => by
    change x &&& (2 ^ 8 - 1) = x % 256; rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold azGetVCC; dsimp only; rw [hsh]
  simp only [h255, az_shr_eq_div_pow]
  have heq_m : ∀ k, k ≤ 24 → ((p / 2 ^ (v * 32)) / 2 ^ k) % 256 =
      (((p / 2 ^ (v * 32)) % 2 ^ 32) / 2 ^ k) % 256 := fun k hk => by
    have hsplit : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hq : 2 ^ (32 - k) = 256 * 2 ^ (24 - k) := by
      change _ = 2 ^ 8 * _; rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, Nat.mod_mul_right_div_self, hq, Nat.mod_mul_right_mod]
  have h0 := heq_m 0 (by omega); simp only [Nat.pow_zero, Nat.div_one] at h0
  rw [h0, heq_m 8 (by omega), heq_m 16 (by omega), heq_m 24 (by omega), hmod]
  rw [show (2:Nat)^8=256 from rfl, show (2:Nat)^16=65536 from rfl, show (2:Nat)^24=16777216 from rfl]
  have e1 : (ct v + cq v * 256 + cr5 v * 65536 + cr6 v * 16777216) % 256 = ct v := by omega
  have e2 : (ct v + cq v * 256 + cr5 v * 65536 + cr6 v * 16777216) / 256 % 256 = cq v := by omega
  have e3 : (ct v + cq v * 256 + cr5 v * 65536 + cr6 v * 16777216) / 65536 % 256 = cr5 v := by omega
  have e4 : (ct v + cq v * 256 + cr5 v * 65536 + cr6 v * 16777216) / 16777216 % 256 = cr6 v := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, e3, e4]

private theorem azVCAdd_spec {ct cq cr5 cr6 : Nat → Nat} {p : Nat} (h : VCPackRep ct cq cr5 cr6 p)
    (u sh : Nat) (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24)
    (hcap : ct u + cq u + cr5 u + cr6 u + 1 ≤ 255) :
    VCPackRep
      (fun v => if v = u ∧ sh = 0 then ct v + 1 else ct v)
      (fun v => if v = u ∧ sh = 8 then cq v + 1 else cq v)
      (fun v => if v = u ∧ sh = 16 then cr5 v + 1 else cr5 v)
      (fun v => if v = u ∧ sh = 24 then cr6 v + 1 else cr6 v)
      (azVCAdd p u sh) := by
  have hval : Nat.shiftLeft 1 (Nat.add (Nat.shiftLeft u 5) sh) = Nat.shiftLeft (2 ^ sh) (Nat.mul u 32) := by
    change 1 <<< (u <<< 5 + sh) = (2 ^ sh) <<< (u * 32)
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have hbd_u := h.1 u
  have hlt : ct u + cq u * 2 ^ 8 + cr5 u * 2 ^ 16 + cr6 u * 2 ^ 24 + 2 ^ sh < 2 ^ 32 := by
    rcases hsh with rfl | rfl | rfl | rfl <;> omega
  have hrep := packedRep_add h.2 u (2 ^ sh) hlt
  refine ⟨fun v => by
    by_cases hvu : v = u
    · subst hvu; rcases hsh with rfl | rfl | rfl | rfl <;> simp <;> omega
    · simp only [hvu, false_and, ↓reduceIte]; exact h.1 v, ?_⟩
  unfold azVCAdd; rw [hval]
  refine packedRep_ext hrep fun v => ?_
  by_cases hvu : v = u
  · subst hvu; rcases hsh with rfl | rfl | rfl | rfl <;> simp <;> omega
  · simp [hvu]

private theorem azVC_inc_if (dup : Bool) (u v x : Nat) :
    (if (!dup && decide (v = u)) = true then x + 1 else x) = x + if (!dup && Nat.beq v u) = true then 1 else 0 := by
  cases dup <;> by_cases h : v = u <;> simp [h, Nat.beq_refl, az_beq_false_of_ne]
private theorem az_fresh_step (s dup h : Bool) (heq : h = true → dup = s) :
    (if s = true then 1 else 0) + (if (!dup && h) = true then 1 else 0) = if (s || h) = true then 1 else 0 := by
  cases h with | false => cases s <;> cases dup <;> rfl | true => rw [heq rfl]; cases s <;> rfl
private theorem azScanFinalsC_k3 (fs : List (List Nat)) (a b c fi nd fsq fTbl vcPack : Nat) :
    azScanFinalsC ([a, b, c] :: fs) fi nd fsq fTbl vcPack = azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 3) (Nat.add fsq 0) (Nat.add fTbl (Nat.shiftLeft (azFaceEntry [a, b, c] nd) (Nat.shiftLeft fi 6))) (azVCAdd (azVCAdd (azVCAdd vcPack a 0) b 0) c 0) := rfl
private theorem azScanFinalsC_k4 (fs : List (List Nat)) (a b c d fi nd fsq fTbl vcPack : Nat) :
    azScanFinalsC ([a, b, c, d] :: fs) fi nd fsq fTbl vcPack = azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 4) (Nat.add fsq 2058) (Nat.add fTbl (Nat.shiftLeft (azFaceEntry [a, b, c, d] nd) (Nat.shiftLeft fi 6))) (azVCAddIf (Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 8) b 8) c 8) d 8) := rfl
private theorem azScanFinalsC_k5 (fs : List (List Nat)) (a b c d e fi nd fsq fTbl vcPack : Nat) :
    azScanFinalsC ([a, b, c, d, e] :: fs) fi nd fsq fTbl vcPack = azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 5) (Nat.add fsq 4819) (Nat.add fTbl (Nat.shiftLeft (azFaceEntry [a, b, c, d, e] nd) (Nat.shiftLeft fi 6))) (azVCAddIf (Nat.beq e b || Nat.beq e c) (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 16) b 16) c 16) d 16) e 16) := rfl
private theorem azScanFinalsC_k6 (fs : List (List Nat)) (a b c d e g fi nd fsq fTbl vcPack : Nat) :
    azScanFinalsC ([a, b, c, d, e, g] :: fs) fi nd fsq fTbl vcPack = azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 6) (Nat.add fsq 7120) (Nat.add fTbl (Nat.shiftLeft (azFaceEntry [a, b, c, d, e, g] nd) (Nat.shiftLeft fi 6))) (azVCAddIf (Nat.beq g b || Nat.beq g c || Nat.beq g d) (azVCAddIf (Nat.beq e a || Nat.beq e b || Nat.beq e c) (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 24) b 24) c 24) d 24) e 24) g 24) := rfl

theorem azScanFinalsC_spec (nv : Nat) (fs : List (List Nat)) (fi nd fsq fTbl vcPack : Nat)
    (hvf : azValidFinals nv fs = true) (hnv : nv ≤ 15)
    (hfi : fi + fs.length ≤ 31) (hnd : nd + (fs.map List.length).sum ≤ 186)
    (fFn : Nat → Nat) (hrFT : PackedRep 64 fFn fTbl)
    (hFTz : ∀ j, fi ≤ j → fFn j = 0)
    (ct cq cr5 cr6 : Nat → Nat) (hrVC : VCPackRep ct cq cr5 cr6 vcPack)
    (hcb : ∀ v, ct v + cq v + cr5 v + cr6 v ≤ nd) :
    let res := azScanFinalsC fs fi nd fsq fTbl vcPack
    ∃ (fFn' ct' cq' cr5' cr6' : Nat → Nat),
      res.1 = fi + fs.length ∧
      res.2.1 = nd + (fs.map List.length).sum ∧
      res.2.2.1 = fsq + faceSqSum fs ∧
      PackedRep 64 fFn' res.2.2.2.1 ∧
      (∀ j, j < fi → fFn' j = fFn j) ∧
      (∀ i (hi : i < fs.length), fFn' (fi + i) = azFaceEntry (fs[i]'hi) (nd + ((fs.take i).map List.length).sum)) ∧
      (∀ j, fi + fs.length ≤ j → fFn' j = 0) ∧
      VCPackRep ct' cq' cr5' cr6' res.2.2.2.2 ∧
      (∀ v, ⟨ct' v, cq' v, cr5' v, cr6' v⟩ = vCountFinalsAux v fs (ct v) (cq v) (cr5 v) (cr6 v)) := by
  induction fs generalizing fi nd fsq fTbl vcPack fFn ct cq cr5 cr6 with
  | nil =>
    exact ⟨fFn, ct, cq, cr5, cr6, rfl, rfl, (Nat.add_zero fsq).symm, hrFT,
      fun _ _ => rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), hFTz, hrVC, fun _ => rfl⟩
  | cons f fs ih =>
    have hvf1 := hvf
    cases f with | nil => cases hvf | cons fx fxs =>
      simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add] at hvf1
      have h3 : 3 ≤ (fx :: fxs).length := hvf1.1.1.1.1
      have h6 : (fx :: fxs).length ≤ 6 := hvf1.1.1.1.2
      have hall : azAllLt nv (fx :: fxs) = true := hvf1.1.1.2
      have hnadj : azNoAdjEq (fx :: fxs) fx = true := hvf1.1.2
      have hvf' : azValidFinals nv fs = true := hvf1.2
      let f := fx :: fxs
      have hflt : ∀ v ∈ f, v < 15 := fun v hv => by
        have haux : ∀ l, azAllLt nv l = true → ∀ x ∈ l, x < nv := fun l => by
          induction l with | nil => intros _ _ hx; cases hx | cons y ys ih' =>
            intro h x hx; simp only [azAllLt, Bool.and_eq_true, Nat.blt_eq] at h
            rcases List.mem_cons.mp hx with rfl | hx'; exact h.1; exact ih' h.2 x hx'
        exact Nat.lt_of_lt_of_le (haux f hall v hv) hnv
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hfi hnd
      have hfe_lt : azFaceEntry f nd < 2 ^ 64 := azFaceEntry_lt f nd h3 h6 (by omega) hflt
      have hrFT1 : PackedRep 64 (fun j => if j = fi then azFaceEntry f nd else fFn j)
          (Nat.add fTbl (Nat.shiftLeft (azFaceEntry f nd) (Nat.shiftLeft fi 6))) := by
        have := packedRep_add hrFT fi (azFaceEntry f nd) (by rw [hFTz fi (Nat.le_refl _), Nat.zero_add]; exact hfe_lt)
        have hsh : Nat.shiftLeft fi 6 = Nat.mul fi 64 := by change fi <<< 6 = fi * 64; rw [Nat.shiftLeft_eq]
        rw [hsh]; exact packedRep_ext this fun j => by by_cases hj : j = fi; subst hj; simp [hFTz _ (Nat.le_refl _)]; simp [hj]
      have hfsq_add : ∀ (l : List (List Nat)) (a b : Nat), faceSqSumAux l (a + b) = a + faceSqSumAux l b := by
        intro l; induction l with | nil => intros; rfl | cons x xs ih' =>
          intro a b; match x with
          | [_,_,_] => exact ih' a b
          | [_,_,_,_] => simpa only [faceSqSumAux, Nat.add_assoc] using ih' a (b + 2058)
          | [_,_,_,_,_] => simpa only [faceSqSumAux, Nat.add_assoc] using ih' a (b + 4819)
          | [_,_,_,_,_,_] => simpa only [faceSqSumAux, Nat.add_assoc] using ih' a (b + 7120)
          | [] | [_] | [_,_] | _::_::_::_::_::_::_::_ => simpa only [faceSqSumAux, Nat.add_assoc] using ih' a (b + squanderFaceFast (listLenAux _ 0))
      have hgo : ∀ (fwt : Nat) (ct1 cq1 cr51 cr61 : Nat → Nat) (vc1 : Nat),
          faceSqSum [f] = fwt → VCPackRep ct1 cq1 cr51 cr61 vc1 →
          (∀ v, ct1 v + cq1 v + cr51 v + cr61 v ≤ nd + f.length) →
          (∀ v, ⟨ct1 v, cq1 v, cr51 v, cr61 v⟩ = vCountFinalsAux v [f] (ct v) (cq v) (cr5 v) (cr6 v)) →
          let res := azScanFinalsC fs (Nat.add fi 1) (Nat.add nd f.length) (Nat.add fsq fwt)
            (Nat.add fTbl (Nat.shiftLeft (azFaceEntry f nd) (Nat.shiftLeft fi 6))) vc1
          ∃ (fFn' ct' cq' cr5' cr6' : Nat → Nat),
            res.1 = fi + (fs.length + 1) ∧ res.2.1 = nd + (f.length + (fs.map List.length).sum) ∧
            res.2.2.1 = fsq + faceSqSum (f :: fs) ∧ PackedRep 64 fFn' res.2.2.2.1 ∧
            (∀ j, j < fi → fFn' j = fFn j) ∧
            (∀ i (hi : i < (f :: fs).length), fFn' (fi + i) = azFaceEntry ((f :: fs)[i]'hi) (nd + (((f :: fs).take i).map List.length).sum)) ∧
            (∀ j, fi + (fs.length + 1) ≤ j → fFn' j = 0) ∧ VCPackRep ct' cq' cr5' cr6' res.2.2.2.2 ∧
            (∀ v, ⟨ct' v, cq' v, cr5' v, cr6' v⟩ = vCountFinalsAux v (f :: fs) (ct v) (cq v) (cr5 v) (cr6 v)) := by
        intro fwt ct1 cq1 cr51 cr61 vc1 hfwt hrVC1 hcb1 hvc1
        obtain ⟨fFn', ct', cq', cr5', cr6', h1, h2, h3', h4, h5, h6', h7, h8, h9⟩ :=
          ih (Nat.add fi 1) (Nat.add nd f.length) (Nat.add fsq fwt)
            (Nat.add fTbl (Nat.shiftLeft (azFaceEntry f nd) (Nat.shiftLeft fi 6))) vc1
            hvf' (by simp only [Nat.add_eq] at hfi ⊢; omega)
            (by dsimp only [f] at *; simp only [Nat.add_eq, List.length_cons] at hnd ⊢; omega)
            _ hrFT1 (fun j hj => by
              have : j ≠ fi := by simp only [Nat.add_eq] at hj; omega
              simp only [this, ↓reduceIte]; exact hFTz j (by simp only [Nat.add_eq] at hj; omega))
            ct1 cq1 cr51 cr61 hrVC1 hcb1
        refine ⟨fFn', ct', cq', cr5', cr6',
          h1.trans (show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by simp only [Nat.add_eq]; omega),
          h2.trans (show Nat.add nd f.length + (fs.map List.length).sum = nd + (f.length + (fs.map List.length).sum) by simp only [Nat.add_eq]; omega),
          by rw [h3', ← hfwt, show Nat.add fsq (faceSqSum [f]) = fsq + faceSqSum [f] from rfl]
             have hstep_sq : ∀ (g : List Nat) (l : List (List Nat)), 3 ≤ g.length → g.length ≤ 6 → faceSqSum (g :: l) = faceSqSumAux l (faceSqSum [g]) := fun g l h1 h2 => by
               match g, h1, h2 with
               | [_,_,_], _, _ | [_,_,_,_], _, _ | [_,_,_,_,_], _, _ | [_,_,_,_,_,_], _, _ => rfl
               | [], h1, _ | [_], h1, _ | [_,_], h1, _ | _::_::_::_::_::_::_::_, _, h2 => simp only [List.length_cons, List.length_nil] at h1 h2; omega
             have h0 := hfsq_add fs (faceSqSum [f]) 0; rw [Nat.add_zero] at h0; rw [hstep_sq f fs h3 h6, h0]; exact Nat.add_assoc fsq (faceSqSum [f]) (faceSqSumAux fs 0),
          h4, fun j hj => by rw [h5 j (by simp only [Nat.add_eq]; omega)]; simp [Nat.ne_of_lt hj],
          fun i hi => by
            cases i with
            | zero => simp only [Nat.add_zero, List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil]; rw [h5 fi (by simp only [Nat.add_eq]; omega)]; simp
            | succ i' =>
              have hi' : i' < fs.length := by simp only [List.length_cons] at hi; omega
              have := h6' i' hi'
              rw [show Nat.add fi 1 + i' = fi + (i' + 1) by simp only [Nat.add_eq]; omega,
                  show Nat.add nd f.length + ((fs.take i').map List.length).sum = nd + (((f :: fs).take (i' + 1)).map List.length).sum by simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_eq]; omega] at this
              simpa only [List.getElem_cons_succ] using this,
          fun j hj => h7 j (by simp only [Nat.add_eq]; omega), h8,
          fun v => (h9 v).trans (by
            have hvc_cons : ∀ (g : List Nat), 3 ≤ g.length → g.length ≤ 6 →
                vCountFinalsAux v (g :: fs) (ct v) (cq v) (cr5 v) (cr6 v) =
                let p := vCountFinalsAux v [g] (ct v) (cq v) (cr5 v) (cr6 v)
                vCountFinalsAux v fs p.t p.q p.r5 p.r6 := fun g hg1 hg2 => by
              match g, hg1, hg2 with
              | [_,_,_], _, _ | [_,_,_,_], _, _ | [_,_,_,_,_], _, _ | [_,_,_,_,_,_], _, _ =>
                simp only [vCountFinalsAux]; split <;> rfl
              | [], h1, _ | [_], h1, _ | [_,_], h1, _ | _::_::_::_::_::_::_::_, _, h2 => simp only [List.length_cons, List.length_nil] at h1 h2; omega
            rw [hvc_cons f h3 h6, ← hvc1 v])⟩
      have hadd : ∀ (dup : Bool) (sh : Nat) (_ : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24) (c1 c2 c3 c4 : Nat → Nat) (p u k : Nat),
          VCPackRep c1 c2 c3 c4 p → (∀ v, c1 v + c2 v + c3 v + c4 v ≤ nd + k) → nd + k < 255 →
          VCPackRep (fun v => if (!dup && decide (v = u) && decide (sh = 0)) = true then c1 v + 1 else c1 v)
            (fun v => if (!dup && decide (v = u) && decide (sh = 8)) = true then c2 v + 1 else c2 v)
            (fun v => if (!dup && decide (v = u) && decide (sh = 16)) = true then c3 v + 1 else c3 v)
            (fun v => if (!dup && decide (v = u) && decide (sh = 24)) = true then c4 v + 1 else c4 v) (azVCAddIf dup p u sh) ∧
          (∀ v, (if (!dup && decide (v = u) && decide (sh = 0)) = true then c1 v + 1 else c1 v) +
                (if (!dup && decide (v = u) && decide (sh = 8)) = true then c2 v + 1 else c2 v) +
                (if (!dup && decide (v = u) && decide (sh = 16)) = true then c3 v + 1 else c3 v) +
                (if (!dup && decide (v = u) && decide (sh = 24)) = true then c4 v + 1 else c4 v) ≤ nd + (k + 1)) := by
        intro dup sh hsh c1 c2 c3 c4 p u k hp hbd hk; cases dup with
        | true => simp only [azVCAddIf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp, fun v => Nat.le_trans (hbd v) (by omega)⟩
        | false =>
          refine ⟨by simpa only [azVCAddIf, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] using azVCAdd_spec hp u sh hsh (by have := hbd u; omega), fun v => ?_⟩
          have := hbd v; by_cases hvu : v = u
          · subst hvu; rcases hsh with rfl | rfl | rfl | rfl <;> simp <;> omega
          · simp only [hvu, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
      have h0 : (0:Nat)=0 ∨ 0=8 ∨ 0=16 ∨ 0=24 := Or.inl rfl; have h8 : (8:Nat)=0 ∨ 8=8 ∨ 8=16 ∨ 8=24 := Or.inr (Or.inl rfl)
      have h16 : (16:Nat)=0 ∨ 16=8 ∨ 16=16 ∨ 16=24 := Or.inr (Or.inr (Or.inl rfl)); have h24 : (24:Nat)=0 ∨ 24=8 ∨ 24=16 ∨ 24=24 := Or.inr (Or.inr (Or.inr rfl))
      dsimp only [f] at *
      rcases fxs with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | htail⟩⟩⟩⟩⟩
      · simp at h3
      · simp at h3
      · simp only [azNoAdjEq, Bool.and_eq_true, Bool.not_eq_true', az_beq_false_iff_ne] at hnadj
        obtain ⟨r1, b1⟩ := hadd false 0 h0 ct cq cr5 cr6 vcPack fx 0 hrVC hcb (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r2, b2⟩ := hadd false 0 h0 _ _ _ _ _ b 1 r1 b1 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r3, b3⟩ := hadd false 0 h0 _ _ _ _ _ c 2 r2 b2 (by simp [List.length_cons] at hnd; omega)
        rw [azScanFinalsC_k3]; exact hgo 0 _ _ _ _ _ rfl r3 b3 (fun v => by
          simp only [vCountFinalsAux, decide_true, Bool.and_true, show decide ((0:Nat)=8)=false from rfl, show decide ((0:Nat)=16)=false from rfl, show decide ((0:Nat)=24)=false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, azVC_inc_if]
          have hsum : (if (!false && Nat.beq v fx) = true then 1 else 0) + (if (!false && Nat.beq v b) = true then 1 else 0) + (if (!false && Nat.beq v c) = true then 1 else 0) = if (Nat.beq v fx || Nat.beq v b || Nat.beq v c) = true then 1 else 0 := by
            rw [show (if (!false && Nat.beq v fx) = true then 1 else 0) = if Nat.beq v fx = true then 1 else 0 from rfl,
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2, az_beq_false_of_ne hnadj.2.1.symm])]
          rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (if (!false && _) = true then _ else _), hsum]; cases (Nat.beq v fx || Nat.beq v b || Nat.beq v c) <;> rfl)
      · simp only [azNoAdjEq, Bool.and_eq_true, Bool.not_eq_true', az_beq_false_iff_ne] at hnadj
        obtain ⟨r1, b1⟩ := hadd false 8 h8 ct cq cr5 cr6 vcPack fx 0 hrVC hcb (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r2, b2⟩ := hadd false 8 h8 _ _ _ _ _ b 1 r1 b1 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r3, b3⟩ := hadd (Nat.beq c fx) 8 h8 _ _ _ _ _ c 2 r2 b2 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r4, b4⟩ := hadd (Nat.beq d b) 8 h8 _ _ _ _ _ d 3 r3 b3 (by simp [List.length_cons] at hnd; omega)
        rw [azScanFinalsC_k4]; exact hgo 2058 _ _ _ _ _ rfl r4 b4 (fun v => by
          simp only [vCountFinalsAux, decide_true, Bool.and_true, show decide ((8:Nat)=0)=false from rfl, show decide ((8:Nat)=16)=false from rfl, show decide ((8:Nat)=24)=false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, azVC_inc_if]
          have hsum : (if (!false && Nat.beq v fx) = true then 1 else 0) + (if (!false && Nat.beq v b) = true then 1 else 0) + (if (!Nat.beq c fx && Nat.beq v c) = true then 1 else 0) + (if (!Nat.beq d b && Nat.beq v d) = true then 1 else 0) = if (Nat.beq v fx || Nat.beq v b || Nat.beq v c || Nat.beq v d) = true then 1 else 0 := by
            rw [show (if (!false && Nat.beq v fx) = true then 1 else 0) = if Nat.beq v fx = true then 1 else 0 from rfl,
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2.2, az_beq_false_of_ne hnadj.2.2.1.symm])]
          rw [show ∀ x a1 a2 a3 a4, (((x + a1) + a2) + a3) + a4 = x + (((a1 + a2) + a3) + a4) from fun _ _ _ _ _ => by omega, hsum]; cases (Nat.beq v fx || Nat.beq v b || Nat.beq v c || Nat.beq v d) <;> rfl)
      · simp only [azNoAdjEq, Bool.and_eq_true, Bool.not_eq_true', az_beq_false_iff_ne] at hnadj
        obtain ⟨r1, b1⟩ := hadd false 16 h16 ct cq cr5 cr6 vcPack fx 0 hrVC hcb (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r2, b2⟩ := hadd false 16 h16 _ _ _ _ _ b 1 r1 b1 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r3, b3⟩ := hadd (Nat.beq c fx) 16 h16 _ _ _ _ _ c 2 r2 b2 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r4, b4⟩ := hadd (Nat.beq d fx || Nat.beq d b) 16 h16 _ _ _ _ _ d 3 r3 b3 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r5, b5⟩ := hadd (Nat.beq e b || Nat.beq e c) 16 h16 _ _ _ _ _ e 4 r4 b4 (by simp [List.length_cons] at hnd; omega)
        rw [azScanFinalsC_k5]; exact hgo 4819 _ _ _ _ _ rfl r5 b5 (fun v => by
          simp only [vCountFinalsAux, decide_true, Bool.and_true, show decide ((16:Nat)=0)=false from rfl, show decide ((16:Nat)=8)=false from rfl, show decide ((16:Nat)=24)=false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, azVC_inc_if]
          have hsum : (if (!false && Nat.beq v fx) = true then 1 else 0) + (if (!false && Nat.beq v b) = true then 1 else 0) + (if (!Nat.beq c fx && Nat.beq v c) = true then 1 else 0) + (if (!(Nat.beq d fx || Nat.beq d b) && Nat.beq v d) = true then 1 else 0) + (if (!(Nat.beq e b || Nat.beq e c) && Nat.beq v e) = true then 1 else 0) = if (Nat.beq v fx || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) = true then 1 else 0 := by
            rw [show (if (!false && Nat.beq v fx) = true then 1 else 0) = if Nat.beq v fx = true then 1 else 0 from rfl,
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2.2.2, az_beq_false_of_ne hnadj.2.2.2.1.symm])]
          rw [show ∀ x a1 a2 a3 a4 a5, ((((x + a1) + a2) + a3) + a4) + a5 = x + ((((a1 + a2) + a3) + a4) + a5) from fun _ _ _ _ _ _ => by omega, hsum]; cases (Nat.beq v fx || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) <;> rfl)
      · simp only [azNoAdjEq, Bool.and_eq_true, Bool.not_eq_true', az_beq_false_iff_ne] at hnadj
        obtain ⟨r1, b1⟩ := hadd false 24 h24 ct cq cr5 cr6 vcPack fx 0 hrVC hcb (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r2, b2⟩ := hadd false 24 h24 _ _ _ _ _ b 1 r1 b1 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r3, b3⟩ := hadd (Nat.beq c fx) 24 h24 _ _ _ _ _ c 2 r2 b2 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r4, b4⟩ := hadd (Nat.beq d fx || Nat.beq d b) 24 h24 _ _ _ _ _ d 3 r3 b3 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r5, b5⟩ := hadd (Nat.beq e fx || Nat.beq e b || Nat.beq e c) 24 h24 _ _ _ _ _ e 4 r4 b4 (by simp [List.length_cons] at hnd; omega)
        obtain ⟨r6, b6⟩ := hadd (Nat.beq g b || Nat.beq g c || Nat.beq g d) 24 h24 _ _ _ _ _ g 5 r5 b5 (by simp [List.length_cons] at hnd; omega)
        rw [azScanFinalsC_k6]; exact hgo 7120 _ _ _ _ _ rfl r6 b6 (fun v => by
          simp only [vCountFinalsAux, decide_true, Bool.and_true, show decide ((24:Nat)=0)=false from rfl, show decide ((24:Nat)=8)=false from rfl, show decide ((24:Nat)=16)=false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte, azVC_inc_if]
          have hsum : (if (!false && Nat.beq v fx) = true then 1 else 0) + (if (!false && Nat.beq v b) = true then 1 else 0) + (if (!Nat.beq c fx && Nat.beq v c) = true then 1 else 0) + (if (!(Nat.beq d fx || Nat.beq d b) && Nat.beq v d) = true then 1 else 0) + (if (!(Nat.beq e fx || Nat.beq e b || Nat.beq e c) && Nat.beq v e) = true then 1 else 0) + (if (!(Nat.beq g b || Nat.beq g c || Nat.beq g d) && Nat.beq v g) = true then 1 else 0) = if (Nat.beq v fx || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g) = true then 1 else 0 := by
            rw [show (if (!false && Nat.beq v fx) = true then 1 else 0) = if Nat.beq v fx = true then 1 else 0 from rfl,
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2.2.1.symm]),
              az_fresh_step _ _ _ (fun h => by simp [Nat.eq_of_beq_eq_true h, az_beq_false_of_ne hnadj.2.2.2.2.2, az_beq_false_of_ne hnadj.2.2.2.2.1.symm])]
          rw [show ∀ x a1 a2 a3 a4 a5 a6, (((((x + a1) + a2) + a3) + a4) + a5) + a6 = x + (((((a1 + a2) + a3) + a4) + a5) + a6) from fun _ _ _ _ _ _ _ => by omega, hsum]; cases (Nat.beq v fx || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g) <;> rfl)
      · simp [List.length_cons] at h6

/-! ## §4 `azPackMasksC` Specification (Unrolled `k ∈ {3..6}` + Bitmask `seen` Dedup) -/

private def SeenMaskRep (seenL : List Nat) (seen : Nat) : Prop :=
  seen < 2 ^ 15 ∧ ∀ w, (seen / 2 ^ w) % 2 = if natContains w seenL then 1 else 0

private theorem seenMaskRep_zero : SeenMaskRep [] 0 :=
  ⟨Nat.two_pow_pos 15, fun _ => by simp [natContains]⟩

private theorem azAddDartC_spec {sF : Nat} {fD fC : Nat → Nat} {fM aC : Nat}
    (hrD : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC)
    (u col : Nat) (hcol : (col + 1) * 64 ≤ sF)
    (hDbd : fD u < 2 ^ (col * 64)) (hCbd : fC u + 1 < 2 ^ 9) :
    let res := azAddDartC sF u (Nat.shiftLeft col 6) fM aC
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    PackedRep sF (fun v => fD v + if v = u then bit else 0) res.1 ∧
    PackedRep 9 (fun v => fC v + if v = u then 1 else 0) res.2 ∧
    (∀ v, (fD v + if v = u then bit else 0) < 2 ^ ((col + 1) * 64) ∨ v ≠ u) := by
  dsimp only
  have hbit_lt : fD u + Nat.shiftLeft 1 (Nat.shiftLeft col 6) < 2 ^ ((col + 1) * 64) := by
    have h1 := az_two_pow_add_lt hDbd
    have h2 := az_pow_le_pow (show col * 64 + 1 ≤ (col + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [az_shl_1_64_eq]; omega
  have hltS : fD u + Nat.shiftLeft 1 (Nat.shiftLeft col 6) < 2 ^ sF :=
    Nat.lt_of_lt_of_le hbit_lt (az_pow_le_pow hcol)
  have hrD' := packedRep_add hrD u (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) hltS
  have hrC' := packedRep_add hrC u 1 hCbd
  refine ⟨?_, ?_, fun v => by by_cases hvu : v = u; subst hvu; exact Or.inl (by simpa using hbit_lt); exact Or.inr hvu⟩
  · unfold azAddDartC; dsimp only; rw [← az_shl_u_add_col]
    exact packedRep_ext hrD' fun v => by by_cases hvu : v = u <;> simp [hvu]
  · unfold azAddDartC; dsimp only
    exact packedRep_ext hrC' fun v => by by_cases hvu : v = u <;> simp [hvu]

private theorem azAddTau1C_spec {sT : Nat} {fT fTC : Nat → Nat} {tM tC seen : Nat} {seenL : List Nat}
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC) (hsRep : SeenMaskRep seenL seen)
    (u fi : Nat) (hu : u < 15) (hcol : (fi + 1) * 64 ≤ sT)
    (hTbd : fT u < 2 ^ (fi * 64)) (hCbd : fTC u + 1 < 2 ^ 9) :
    let res := azAddTau1C sT u (Nat.shiftLeft fi 6) seen tM tC
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft fi 6)
    let fresh := !natContains u seenL
    SeenMaskRep (if fresh then u :: seenL else seenL) res.1 ∧
    PackedRep sT (fun v => fT v + if fresh && decide (v = u) then bit else 0) res.2.1 ∧
    PackedRep 9 (fun v => fTC v + if fresh && decide (v = u) then 1 else 0) res.2.2 ∧
    (∀ v, (fT v + if fresh && decide (v = u) then bit else 0) < 2 ^ ((fi + 1) * 64) ∨ v ≠ u) ∧
    (∀ v, (fTC v + if fresh && decide (v = u) then 1 else 0) ≤ fTC v + 1) := by
  dsimp only
  have htest : Nat.beq (Nat.land seen (Nat.shiftLeft 1 u)) 0 = !natContains u seenL := by
    rw [az_and_two_pow seen u, hsRep.2 u]; have hpos : 2 ^ u ≠ 0 := by have := Nat.two_pow_pos u; omega
    cases natContains u seenL
    · rfl
    · simp only [↓reduceIte, Bool.not_true]
      exact az_beq_false_of_ne hpos
  unfold azAddTau1C; dsimp only; rw [htest]; cases hc : natContains u seenL with
  | true => simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ⟨hsRep, hrT, hrTC, fun v => by by_cases h : v = u; subst h; exact Or.inl (Nat.lt_of_lt_of_le hTbd (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))); exact Or.inr h, fun _ => Nat.le_succ _⟩
  | false =>
    simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
    have hbit_lt : fT u + Nat.shiftLeft 1 (Nat.shiftLeft fi 6) < 2 ^ ((fi + 1) * 64) := by
      have h1 := az_two_pow_add_lt hTbd; have h2 := az_pow_le_pow (show fi * 64 + 1 ≤ (fi + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega); rw [az_shl_1_64_eq]; omega
    have hltS : fT u + Nat.shiftLeft 1 (Nat.shiftLeft fi 6) < 2 ^ sT := Nat.lt_of_lt_of_le hbit_lt (az_pow_le_pow hcol)
    have hseen_bit : (seen / 2 ^ u) % 2 = 0 := by rw [hsRep.2 u, hc]; rfl
    have hsum_eq : ∀ w, ((seen + 2 ^ u) / 2 ^ w) % 2 = if natContains w (u :: seenL) then 1 else 0 := by
      have hpack : PackedRep 1 (fun w => if natContains w seenL then 1 else 0) seen := ⟨fun w => by dsimp only; cases natContains w seenL <;> decide, fun w => by simpa [Nat.mul_one] using hsRep.2 w⟩
      have hadd := packedRep_add hpack u 1 (by simp [hc])
      rw [show Nat.add seen (Nat.shiftLeft 1 (Nat.mul u 1)) = seen + 2 ^ u by change seen + 1 <<< (u * 1) = _; rw [Nat.mul_one, Nat.shiftLeft_eq, Nat.one_mul]] at hadd
      intro w; have hw := hadd.2 w; simp only [Nat.mul_one, Nat.pow_one] at hw; rw [hw]
      by_cases hwu : w = u; subst hwu; simp [hc, natContains, Nat.beq_refl]; simp [hwu, natContains, az_beq_false_of_ne hwu]
    have hseen_lt : seen + 2 ^ u < 2 ^ 15 := az_add_pow_two_lt hsRep.1 hu hseen_bit
    have hrT' := packedRep_add hrT u (Nat.shiftLeft 1 (Nat.shiftLeft fi 6)) hltS; have hrTC' := packedRep_add hrTC u 1 hCbd
    refine ⟨⟨by change seen + 1 <<< u < 2 ^ 15; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hseen_lt, by change ∀ w, ((seen + 1 <<< u) / 2 ^ w) % 2 = _; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hsum_eq⟩,
      by rw [← az_shl_u_add_col]; exact packedRep_ext hrT' fun v => by by_cases hvu : v = u <;> simp [hvu],
      packedRep_ext hrTC' fun v => by by_cases hvu : v = u <;> simp [hvu],
      fun v => by by_cases hvu : v = u; subst hvu; exact Or.inl (by simpa using hbit_lt); exact Or.inr hvu, fun v => by by_cases hvu : v = u <;> simp [hvu]⟩

private theorem azNoAdjEq_tri {a b c : Nat} (h : azNoAdjEq [a, b, c] a = true) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  simp only [azNoAdjEq, Bool.and_eq_true, Bool.not_eq_true', az_beq_false_iff_ne] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem azAddFaceVertSlot_cons (v base col mult u : Nat) (us : List Nat) (a0 t0 : Nat) (hit : Bool)
    (k : Nat → Nat → Bool → Bool) :
    let c := Nat.mul mult azSC
    azAddFaceVertSlot v (Nat.add base 0) col mult (u :: us) a0 t0 hit k =
      azAddFaceVertSlot v (Nat.add base 0) (Nat.add col 1) mult us
        (Nat.add a0 (Nat.shiftLeft (Nat.mul c (if v = u then Nat.shiftLeft 1 (Nat.shiftLeft col 6) else 0)) (Nat.shiftLeft base 6)))
        (Nat.add t0 (Nat.mul c (if v = u then 1 else 0)))
        (hit || decide (v = u)) k := by
  dsimp only
  simp only [azAddFaceVertSlot]
  by_cases hvu : v = u
  · subst hvu
    simp only [Nat.beq_refl, ↓reduceIte, decide_true, Bool.or_true, azAddSlot]
    congr 1
    · congr 1
      change (mult * azSC) <<< ((base + 0 + col) <<< 6) =
        (mult * azSC * (1 <<< (col <<< 6))) <<< (base <<< 6)
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_zero, Nat.add_mul, Nat.pow_add,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show (2 : Nat) ^ 6 = 64 from rfl]
    · exact congrArg (Nat.add t0) (Nat.mul_one _).symm
  · have hbf : Nat.beq u v = false := az_beq_false_of_ne (Ne.symm hvu)
    simp only [hbf, hvu, Bool.false_eq_true, ↓reduceIte, decide_false, Bool.or_false,
      az_nadd_zero, show Nat.mul (Nat.mul mult azSC) 0 = 0 from Nat.mul_zero _,
      show Nat.shiftLeft 0 (Nat.shiftLeft base 6) = 0 from by change 0 <<< _ = 0; rw [Nat.shiftLeft_eq, Nat.zero_mul]]

private theorem azAddFaceVertSlot_base_c (v base off col mult : Nat) (us : List Nat) (a0 t0 : Nat) (hit : Bool)
    (k : Nat → Nat → Bool → Bool) :
    azAddFaceVertSlot v (Nat.add base off) col mult us a0 t0 hit k =
    azAddFaceVertSlot v (Nat.add base 0) (Nat.add off col) mult us a0 t0 hit k := by
  induction us generalizing col a0 t0 hit with
  | nil => rfl
  | cons u us ih =>
    simp only [azAddFaceVertSlot, show Nat.add (Nat.add base off) col = Nat.add (Nat.add base 0) (Nat.add off col) by
      change base + off + col = base + 0 + (off + col); omega]
    have hstep : ∀ a' t' h',
        azAddFaceVertSlot v (Nat.add base off) (Nat.add col 1) mult us a' t' h' k =
        azAddFaceVertSlot v (Nat.add base 0) (Nat.add (Nat.add off col) 1) mult us a' t' h' k := by
      intro a' t' h'
      rw [ih (Nat.add col 1) a' t' h',
        show Nat.add off (Nat.add col 1) = Nat.add (Nat.add off col) 1 by change off + (col + 1) = off + col + 1; omega]
    cases Nat.beq u v <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hstep _ _ _

private theorem azCombShl (base mult x y z : Nat) :
    Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft base 6)))
      (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft base 6)) =
    Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) (y + z)) (Nat.shiftLeft base 6)) := by
  change x + (mult * azSC * y) <<< (base <<< 6) + (mult * azSC * z) <<< (base <<< 6) =
    x + (mult * azSC * (y + z)) <<< (base <<< 6)
  simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_mul, Nat.add_assoc]

private theorem azCombC (mult x y z : Nat) :
    Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
    Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := by
  change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z)
  rw [Nat.mul_add, Nat.add_assoc]

private theorem azTauStepEq (cond : Bool) (col mult aP tP : Nat) (hit : Bool) (dT dC : Nat)
    (k : Nat → Nat → Bool → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    let c := Nat.mul mult azSC
    k (Nat.add (if cond = true then Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft col 6)) else aP) (Nat.mul c dT))
      (Nat.add (if cond = true then Nat.add tP c else tP) (Nat.mul c dC))
      ((if cond = true then true else hit) || Nat.blt 0 dC) =
    k (Nat.add aP (Nat.mul c ((if cond = true then bit else 0) + dT)))
      (Nat.add tP (Nat.mul c ((if cond = true then 1 else 0) + dC)))
      (hit || Nat.blt 0 ((if cond = true then 1 else 0) + dC)) := by
  cases cond
  · simp
  · simp only [↓reduceIte, az_nadd_assoc]
    congr 1
    · change aP + ((mult * azSC) <<< (col <<< 6) + mult * azSC * dT) =
        aP + mult * azSC * (1 <<< (col <<< 6) + dT)
      rw [Nat.mul_add]; congr 1; congr 1
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_assoc]
    · change tP + (mult * azSC + mult * azSC * dC) = tP + mult * azSC * (1 + dC)
      rw [Nat.mul_add, Nat.mul_one]
    · rw [show Nat.blt 0 (1 + dC) = true from Nat.blt_eq.mpr (by omega), Bool.or_true, Bool.true_or]

private def azFaceDMask (col : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | u :: us, v => (if v = u then Nat.shiftLeft 1 (Nat.shiftLeft col 6) else 0) + azFaceDMask (col + 1) us v

private def azFaceCMask : List Nat → Nat → Nat
  | [], _ => 0
  | u :: us, v => (if v = u then 1 else 0) + azFaceCMask us v

private noncomputable def azAddDartsL (sF : Nat) : Nat → List Nat → Nat × Nat → Nat × Nat
  | _, [], p => p
  | col, u :: us, p => azAddDartsL sF (col + 1) us (azAddDartC sF u (Nat.shiftLeft col 6) p.1 p.2)

private theorem azAddDartsL_spec {sF : Nat} (us : List Nat) (col cBound : Nat)
    {fD fC : Nat → Nat} {fM aC : Nat}
    (hrD : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC)
    (hcol : (col + us.length) * 64 ≤ sF) (hbD : ∀ v, fD v < 2 ^ (col * 64))
    (hcC : ∀ v, fC v ≤ cBound) (hcCap : cBound + us.length ≤ 511) :
    let r := azAddDartsL sF col us (fM, aC)
    PackedRep sF (fun v => fD v + azFaceDMask col us v) r.1 ∧
    PackedRep 9 (fun v => fC v + azFaceCMask us v) r.2 ∧
    (∀ v, fD v + azFaceDMask col us v < 2 ^ ((col + us.length) * 64)) ∧
    (∀ v, fC v + azFaceCMask us v ≤ cBound + us.length) := by
  induction us generalizing col cBound fD fC fM aC with
  | nil =>
    exact ⟨packedRep_ext hrD fun _ => (Nat.add_zero _).symm, packedRep_ext hrC fun _ => (Nat.add_zero _).symm,
      fun v => by simpa [azFaceDMask] using hbD v, fun v => by simpa [azFaceCMask] using hcC v⟩
  | cons u us ih =>
    simp only [List.length_cons] at hcol hcCap
    obtain ⟨r1, r2, hb1⟩ := azAddDartC_spec hrD hrC u col
      (Nat.le_trans (Nat.mul_le_mul_right 64 (by omega)) hcol) (hbD u) (by have := hcC u; rw [show (2:Nat)^9=512 from rfl]; omega)
    obtain ⟨o1, o2, ob1, ob2⟩ := ih (col + 1) (cBound + 1) r1 r2
      (by rwa [show col + 1 + us.length = col + (us.length + 1) by omega])
      (fun v => (hb1 v).elim id fun hne => by
        simp only [hne, ↓reduceIte, Nat.add_zero]; exact Nat.lt_of_lt_of_le (hbD v) (az_pow_le_pow (Nat.mul_le_mul_right 64 (Nat.le_succ col))))
      (fun v => by have := hcC v; by_cases hvu : v = u; subst hvu; simp; omega; simp [hvu]; omega) (by omega)
    refine ⟨packedRep_ext o1 fun _ => by simp only [azFaceDMask, Nat.add_assoc],
      packedRep_ext o2 fun _ => by simp only [azFaceCMask, Nat.add_assoc],
      fun v => by have h := ob1 v; rw [show col + 1 + us.length = col + (us.length + 1) by omega] at h; simpa only [azFaceDMask, Nat.add_assoc, List.length_cons] using h,
      fun v => by have h := ob2 v; rw [show cBound + 1 + us.length = cBound + (us.length + 1) by omega] at h; simpa only [azFaceCMask, Nat.add_assoc, List.length_cons] using h⟩

private theorem azAddFaceVertSlot_eq_masks (v base col mult : Nat) (us : List Nat) (a0 t0 : Nat) (hit : Bool)
    (k : Nat → Nat → Bool → Bool) :
    azAddFaceVertSlot v (Nat.add base 0) col mult us a0 t0 hit k =
    k (Nat.add a0 (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) (azFaceDMask col us v)) (Nat.shiftLeft base 6)))
      (Nat.add t0 (Nat.mul (Nat.mul mult azSC) (azFaceCMask us v))) (hit || Nat.blt 0 (azFaceCMask us v)) := by
  induction us generalizing col a0 t0 hit with
  | nil =>
    rw [azAddFaceVertSlot, azFaceDMask, azFaceCMask, az_nmul_zero, az_shl_zero,
      az_nadd_zero, az_nadd_zero, az_blt_zero_zero, Bool.or_false]
  | cons u us ih =>
    rw [azAddFaceVertSlot_cons, ih (col + 1)]
    have hadd_b : ∀ (h c : Bool) (n : Nat), ((h || c) || Nat.blt 0 n) = (h || Nat.blt 0 ((if c = true then 1 else 0) + n)) := by
      intro h c n; cases h <;> cases c <;> cases n <;> rfl
    simp only [azFaceDMask, azFaceCMask]
    rw [azCombShl, azCombC, show (if v = u then 1 else 0) = if decide (v = u) = true then 1 else 0 by by_cases h : v = u <;> simp [h],
        ← hadd_b hit (decide (v = u)) (azFaceCMask us v)]

theorem azPackMasksC_spec (nv sF sT : Nat) (fs : List (List Nat)) (fi acc : Nat)
    (hvf : azValidFinals nv fs = true) (hnv : nv ≤ 15)
    (hcolF : (acc + (fs.map List.length).sum) * 64 ≤ sF) (hcolT : (fi + fs.length) * 64 ≤ sT)
    (fD fC fT fTC : Nat → Nat) (fM aC tM tC cBound cTBound : Nat)
    (hrD : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC) (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hbD : ∀ v, fD v < 2 ^ (acc * 64)) (hbT : ∀ v, fT v < 2 ^ (fi * 64))
    (hcC : ∀ v, fC v ≤ cBound) (hcCap : cBound + (fs.map List.length).sum ≤ 511)
    (hcT : ∀ v, fTC v ≤ cTBound) (hcTCap : cTBound + fs.length ≤ 511) :
    let res := azPackMasksC sF sT fs (Nat.shiftLeft fi 6) (Nat.shiftLeft acc 6) fM aC tM tC
    ∃ (gD gC gT gTC : Nat → Nat),
      PackedRep sF (fun v => fD v + gD v) res.1 ∧ PackedRep 9 (fun v => fC v + gC v) res.2.1 ∧
      PackedRep sT (fun v => fT v + gT v) res.2.2.1 ∧ PackedRep 9 (fun v => fTC v + gTC v) res.2.2.2 ∧
      ∀ (m : AzMeta) (v mult aP aN tP tN gp gn : Nat) (hit : Bool) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAccumFinalsV m 0 v mult fs (azBuildOff fs acc).2 fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) aN (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 1 v mult fs (azBuildOff fs acc).2 fi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) tP (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 2 v mult fs (azBuildOff fs acc).2 fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) aN (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 3 v mult fs (azBuildOff fs acc).2 fi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) tP (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 4 v mult fs (azBuildOff fs acc).2 fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gT v))) aN (Nat.add tP (Nat.mul c (gTC v))) tN gp gn (hit || Nat.blt 0 (gTC v)) := by
  induction fs generalizing fi acc fD fC fT fTC fM aC tM tC cBound cTBound with
  | nil =>
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      packedRep_ext hrD fun _ => (Nat.add_zero _).symm, packedRep_ext hrC fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrT fun _ => (Nat.add_zero _).symm, packedRep_ext hrTC fun _ => (Nat.add_zero _).symm,
      fun _ _ _ _ _ _ _ _ _ _ _ => by
        dsimp only [azAccumFinalsV]; simp only [az_nmul_zero, az_shl_zero, az_nadd_zero, az_blt_zero_zero, Bool.or_false, and_self]⟩
  | cons f fs ih =>
    have hvf1 := hvf
    cases f with | nil => cases hvf | cons fx fxs =>
    simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, az_listLenAux_eq_len, Nat.zero_add] at hvf1
    have h3 : 3 ≤ (fx :: fxs).length := hvf1.1.1.1.1; have h6 : (fx :: fxs).length ≤ 6 := hvf1.1.1.1.2
    have hall : azAllLt nv (fx :: fxs) = true := hvf1.1.1.2
    have hnadj : azNoAdjEq (fx :: fxs) fx = true := hvf1.1.2; have hvf' : azValidFinals nv fs = true := hvf1.2
    let f := fx :: fxs
    have hflt : ∀ v ∈ f, v < 15 := fun v hv => by
      have haux : ∀ l, azAllLt nv l = true → ∀ x ∈ l, x < nv := fun l => by
        induction l with | nil => intros _ _ hx; cases hx | cons y ys ih' =>
          intro h x hx; simp only [azAllLt, Bool.and_eq_true, Nat.blt_eq] at h
          rcases List.mem_cons.mp hx with rfl | hx'; exact h.1; exact ih' h.2 x hx'
      exact Nat.lt_of_lt_of_le (haux f hall v hv) hnv
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcolF hcolT hcCap hcTCap
    have hD := azAddDartsL_spec f acc cBound hrD hrC
      (Nat.le_trans (Nat.mul_le_mul_right 64 (by dsimp only [f] at *; simp only [List.length_cons] at hcolF ⊢; omega)) hcolF) hbD hcC (by dsimp only [f] at *; simp only [List.length_cons] at hcCap ⊢; omega)
    have hfinish : ∀ (tM1 tC1 : Nat),
        PackedRep sT (fun v => fT v + if natContains v f then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) tM1 →
        PackedRep 9 (fun v => fTC v + if natContains v f then 1 else 0) tC1 →
        let res := azPackMasksC sF sT fs (Nat.add (Nat.shiftLeft fi 6) 64) (Nat.add (Nat.shiftLeft acc 6) (Nat.shiftLeft f.length 6)) (azAddDartsL sF acc f (fM, aC)).1 (azAddDartsL sF acc f (fM, aC)).2 tM1 tC1
        ∃ (gD gC gT gTC : Nat → Nat),
          PackedRep sF (fun v => fD v + gD v) res.1 ∧ PackedRep 9 (fun v => fC v + gC v) res.2.1 ∧
          PackedRep sT (fun v => fT v + gT v) res.2.2.1 ∧ PackedRep 9 (fun v => fTC v + gTC v) res.2.2.2 ∧
          ∀ (m : AzMeta) (v mult aP aN tP tN gp gn : Nat) (hit : Bool) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
            let c := Nat.mul mult azSC
            azAccumFinalsV m 0 v mult (f :: fs) (azBuildOff (f :: fs) acc).2 fi aP aN tP tN gp gn hit k =
              k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) aN (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
            azAccumFinalsV m 1 v mult (f :: fs) (azBuildOff (f :: fs) acc).2 fi aP aN tP tN gp gn hit k =
              k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) tP (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
            azAccumFinalsV m 2 v mult (f :: fs) (azBuildOff (f :: fs) acc).2 fi aP aN tP tN gp gn hit k =
              k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) aN (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
            azAccumFinalsV m 3 v mult (f :: fs) (azBuildOff (f :: fs) acc).2 fi aP aN tP tN gp gn hit k =
              k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) tP (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
            azAccumFinalsV m 4 v mult (f :: fs) (azBuildOff (f :: fs) acc).2 fi aP aN tP tN gp gn hit k =
              k (Nat.add aP (Nat.mul c (gT v))) aN (Nat.add tP (Nat.mul c (gTC v))) tN gp gn (hit || Nat.blt 0 (gTC v)) := by
      intro tM1 tC1 rT1 rTC1
      have bT1 : ∀ v, fT v + (if natContains v f then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) < 2 ^ ((fi + 1) * 64) := fun v => by
        cases hm : natContains v f
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.lt_of_lt_of_le (hbT v) (az_pow_le_pow (Nat.mul_le_mul_right 64 (by omega)))
        · simp only [↓reduceIte]; have h1 := az_two_pow_add_lt (hbT v)
          have h2 := az_pow_le_pow (show fi * 64 + 1 ≤ (fi + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega); rw [az_shl_1_64_eq]; omega
      have cT1 : ∀ v, fTC v + (if natContains v f then 1 else 0) ≤ cTBound + 1 := fun v => by
        have := hcT v; cases natContains v f <;> simp <;> omega
      rw [show Nat.add (Nat.shiftLeft fi 6) 64 = Nat.shiftLeft (Nat.add fi 1) 6 by change fi <<< 6 + 64 = (fi + 1) <<< 6; simp only [Nat.shiftLeft_eq]; omega,
          show Nat.add (Nat.shiftLeft acc 6) (Nat.shiftLeft f.length 6) = Nat.shiftLeft (acc + f.length) 6 by change acc <<< 6 + f.length <<< 6 = (acc + f.length) <<< 6; simp only [Nat.shiftLeft_eq]; omega]
      obtain ⟨gD2, gC2, gT2, gTC2, rD2, rC2, rT2, rTC2, hrestk⟩ :=
        ih (Nat.add fi 1) (acc + f.length) hvf' (by rw [Nat.add_assoc]; exact hcolF)
          (by rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by simp only [Nat.add_eq]; omega]; exact hcolT)
          _ _ _ _ _ _ _ _ (cBound + f.length) (cTBound + 1) hD.1 hD.2.1 rT1 rTC1 hD.2.2.1 bT1 hD.2.2.2 (by dsimp only [f] at *; simp only [List.length_cons] at hcCap ⊢; omega) cT1 (by omega)
      refine ⟨fun v => azFaceDMask acc f v + gD2 v, fun v => azFaceCMask f v + gC2 v,
        fun v => (if natContains v f then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) + gT2 v,
        fun v => (if natContains v f then 1 else 0) + gTC2 v,
        packedRep_ext rD2 fun _ => Nat.add_assoc _ _ _, packedRep_ext rC2 fun _ => Nat.add_assoc _ _ _,
        packedRep_ext rT2 fun _ => Nat.add_assoc _ _ _, packedRep_ext rTC2 fun _ => Nat.add_assoc _ _ _,
        fun m v mult aP aN tP tN gp gn hit k => ?_⟩
      rw [azBuildOff_head]; have hr := hrestk m v mult
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [azAccumFinalsV, show Nat.beq 0 4 = false from rfl, show Nat.beq 0 5 = false from rfl, show Nat.beq 0 6 = false from rfl, show Nat.beq 0 0 = true from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [azAddFaceVertSlot_base_c, show Nat.add acc 0 = acc from Nat.add_zero acc, azAddFaceVertSlot_eq_masks, (hr _ _ _ _ _ _ _ k).1, azCombShl, azCombC, az_nat_blt_add_eq]; rfl
      · simp only [azAccumFinalsV, show Nat.beq 1 4 = false from rfl, show Nat.beq 1 5 = false from rfl, show Nat.beq 1 6 = false from rfl, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [azAddFaceVertSlot_base_c, show Nat.add acc 0 = acc from Nat.add_zero acc, azAddFaceVertSlot_eq_masks, (hr _ _ _ _ _ _ _ k).2.1, azCombShl, azCombC, az_nat_blt_add_eq]; rfl
      · simp only [azAccumFinalsV, show Nat.beq 2 4 = false from rfl, show Nat.beq 2 5 = false from rfl, show Nat.beq 2 6 = false from rfl, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [azAddFaceVertSlot_base_c, show Nat.add acc 0 = acc from Nat.add_zero acc, azAddFaceVertSlot_eq_masks, (hr _ _ _ _ _ _ _ k).2.2.1, azCombShl, azCombC, az_nat_blt_add_eq]; rfl
      · simp only [azAccumFinalsV, show Nat.beq 3 4 = false from rfl, show Nat.beq 3 5 = false from rfl, show Nat.beq 3 6 = false from rfl, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [azAddFaceVertSlot_base_c, show Nat.add acc 0 = acc from Nat.add_zero acc, azAddFaceVertSlot_eq_masks, (hr _ _ _ _ _ _ _ k).2.2.2.1, azCombShl, azCombC, az_nat_blt_add_eq]; rfl
      · simp only [azAccumFinalsV, show Nat.beq 4 4 = true from rfl, ↓reduceIte]
        have heq := azTauStepEq (natContains v f) fi mult aP tP hit (gT2 v) (gTC2 v) (fun a t h => k a aN t tN gp gn h)
        cases hfT : natContains v f <;> simp only [hfT, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        · rw [(hr aP aN tP tN gp gn hit k).2.2.2.2]; exact heq
        · rw [(hr _ aN _ tN gp gn true k).2.2.2.2]; exact heq
    have htau_pack : ∀ (us : List Nat), (∀ u ∈ us, u < 15) → ∀ (dT dTC : Nat → Nat) (pT pTC seen : Nat) (seenL : List Nat),
        PackedRep sT dT pT → PackedRep 9 dTC pTC → SeenMaskRep seenL seen →
        (∀ v, if natContains v seenL then dT v < 2 ^ ((fi + 1) * 64) else dT v < 2 ^ (fi * 64)) →
        (∀ v, if natContains v seenL then dTC v ≤ cTBound + 1 else dTC v ≤ cTBound) →
        let res := us.foldl (fun (st : Nat × Nat × Nat) u => azAddTau1C sT u (Nat.shiftLeft fi 6) st.1 st.2.1 st.2.2) (seen, pT, pTC)
        PackedRep sT (fun v => dT v + if natContains v us && !natContains v seenL then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) res.2.1 ∧
        PackedRep 9 (fun v => dTC v + if natContains v us && !natContains v seenL then 1 else 0) res.2.2 := by
      intro us; induction us with
      | nil => intro _ _ _ _ _ _ _ r1 r2 _ _ _; exact ⟨packedRep_ext r1 fun _ => by simp [natContains], packedRep_ext r2 fun _ => by simp [natContains]⟩
      | cons u us ih' =>
        intro hu dT dTC pT pTC seen seenL r1 r2 hs b1 b2
        have hsl_mem : ∀ v, natContains v (if !natContains u seenL then u :: seenL else seenL) = (decide (v = u) || natContains v seenL) := fun v => by
          cases hu' : natContains u seenL <;> by_cases hvu : v = u <;> simp [hu', hvu, natContains, az_beq_false_of_ne]
        have hstep1 : let r := azAddTau1C sT u (Nat.shiftLeft fi 6) seen pT pTC
            let fresh := !natContains u seenL; let seenL' := if fresh then u :: seenL else seenL
            SeenMaskRep seenL' r.1 ∧
            PackedRep sT (fun v => dT v + if fresh && decide (v = u) then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) r.2.1 ∧
            PackedRep 9 (fun v => dTC v + if fresh && decide (v = u) then 1 else 0) r.2.2 ∧
            (∀ v, if natContains v seenL' then (dT v + if fresh && decide (v = u) then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) < 2 ^ ((fi + 1) * 64)
                  else (dT v + if fresh && decide (v = u) then Nat.shiftLeft 1 (Nat.shiftLeft fi 6) else 0) < 2 ^ (fi * 64)) ∧
            (∀ v, if natContains v seenL' then (dTC v + if fresh && decide (v = u) then 1 else 0) ≤ cTBound + 1
                  else (dTC v + if fresh && decide (v = u) then 1 else 0) ≤ cTBound) := by
          cases hc : natContains u seenL with
          | true =>
            have hbeq : Nat.beq (Nat.land seen (Nat.shiftLeft 1 u)) 0 = false := by
              rw [az_and_two_pow seen u, hs.2 u, hc]; simp only [↓reduceIte]; exact az_beq_false_of_ne (by have := Nat.two_pow_pos u; omega)
            simp only [azAddTau1C, hbeq, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ⟨hs, r1, r2, b1, b2⟩
          | false =>
            obtain ⟨hs', rT', rTC', hbT', _⟩ := azAddTau1C_spec r1 r2 hs u fi (hu u (by simp))
              (Nat.le_trans (Nat.mul_le_mul_right 64 (by omega)) hcolT) (by have := b1 u; simp [hc] at this; exact this) (by have := b2 u; simp [hc] at this; omega)
            simp only [hc, Bool.not_false, Bool.true_and, ↓reduceIte] at hs' rT' rTC' hbT' ⊢
            refine ⟨hs', rT', rTC', fun v => ?_, fun v => ?_⟩
            · by_cases hvu : v = u
              · subst hvu; simp [natContains, Nat.beq_refl]; simpa using (hbT' v).resolve_right (fun h => h rfl)
              · simpa [hvu, natContains, az_beq_false_of_ne hvu] using b1 v
            · by_cases hvu : v = u; subst hvu; simp [natContains, Nat.beq_refl]; have := b2 v; simp [hc] at this; omega
              simpa [hvu, natContains, az_beq_false_of_ne hvu] using b2 v
        obtain ⟨o1, o2⟩ := ih' (fun x hx => hu x (by simp [hx])) _ _ _ _ _ _ hstep1.2.1 hstep1.2.2.1 hstep1.1 hstep1.2.2.2.1 hstep1.2.2.2.2
        have hinc : ∀ (x v : Nat), (if !natContains u seenL && decide (v = u) then x else 0) +
            (if natContains v us && !natContains v (if !natContains u seenL then u :: seenL else seenL) then x else 0) =
            (if natContains v (u :: us) && !natContains v seenL then x else 0) := by
          intro x v; rw [hsl_mem]; cases hc : natContains u seenL <;> by_cases hvu : v = u <;> simp [hc, hvu, natContains, az_beq_false_of_ne]
        exact ⟨packedRep_ext o1 fun _ => by rw [Nat.add_assoc, hinc], packedRep_ext o2 fun _ => by rw [Nat.add_assoc, hinc]⟩
    have hsh' : ∀ n : Nat, Nat.add (Nat.shiftLeft acc 6) (n * 64) = Nat.shiftLeft (acc + n) 6 := fun n => by
      change acc <<< 6 + n * 64 = (acc + n) <<< 6; simp only [Nat.shiftLeft_eq]; omega
    dsimp only [f] at *
    rcases fxs with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | htail⟩⟩⟩⟩⟩
    · simp at h3
    · simp at h3
    · obtain ⟨hab, hbc, hca⟩ := azNoAdjEq_tri hnadj
      let bit := Nat.shiftLeft 1 (Nat.shiftLeft fi 6)
      have hb1 : ∀ u, fT u + bit < 2 ^ sT := fun u =>
        Nat.lt_of_lt_of_le (by
          rw [show bit = 2 ^ (fi * 64) from az_shl_1_64_eq fi]
          exact Nat.lt_of_lt_of_le (az_two_pow_add_lt (hbT u))
            (az_pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (by decide) _)))
          (az_pow_le_pow (Nat.le_trans (Nat.mul_le_mul_right 64 (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)) hcolT))
      have r1 := packedRep_add hrT fx bit (hb1 fx); have r2 := packedRep_add r1 b bit (by simp only [Ne.symm hab, ↓reduceIte]; exact hb1 b)
      have r3 := packedRep_add r2 c bit (by simp only [hca, Ne.symm hbc, ↓reduceIte]; exact hb1 c)
      have q1 := packedRep_add hrTC fx 1 (by have := hcT fx; omega); have q2 := packedRep_add q1 b 1 (by simp only [Ne.symm hab, ↓reduceIte]; have := hcT b; omega)
      have q3 := packedRep_add q2 c 1 (by simp only [hca, Ne.symm hbc, ↓reduceIte]; have := hcT c; omega)
      have htri := hfinish _ _ (packedRep_ext r3 fun v => by by_cases h1 : v = fx <;> by_cases h2 : v = b <;> by_cases h3 : v = c <;> simp [bit, h1, h2, h3, hab, Ne.symm hab, hbc, Ne.symm hbc, hca, Ne.symm hca, natContains, Nat.beq_refl, az_beq_false_of_ne])
        (packedRep_ext q3 fun v => by by_cases h1 : v = fx <;> by_cases h2 : v = b <;> by_cases h3 : v = c <;> simp [h1, h2, h3, hab, Ne.symm hab, hbc, Ne.symm hbc, hca, Ne.symm hca, natContains, Nat.beq_refl, az_beq_false_of_ne])
      have ha1 : Nat.add (Nat.shiftLeft acc 6) 64 = Nat.shiftLeft (acc + 1) 6 := by simpa using hsh' 1
      have ha2 : Nat.add (Nat.shiftLeft acc 6) 128 = Nat.shiftLeft (acc + 1 + 1) 6 := by rw [show acc + 1 + 1 = acc + 2 by omega]; simpa using hsh' 2
      simpa only [azPackMasksC, azAddDartsL, List.length_cons, List.length_nil, ha1, ha2, show Nat.shiftLeft 3 6 = 192 from rfl, bit, ← az_shl_u_add_col, show Nat.add acc 1 = acc + 1 from rfl, show Nat.add (acc + 1) 1 = acc + 1 + 1 from rfl] using htri
    · obtain ⟨rT', rTC'⟩ := htau_pack [fx, b, c, d] hflt fT fTC tM tC 0 [] hrT hrTC seenMaskRep_zero (by simpa [natContains] using hbT) (by simpa [natContains] using hcT)
      have hres := hfinish _ _ (packedRep_ext rT' fun _ => by simp [natContains]) (packedRep_ext rTC' fun _ => by simp [natContains])
      have ha1 : Nat.add (Nat.shiftLeft acc 6) 64 = Nat.shiftLeft (acc + 1) 6 := by simpa using hsh' 1
      have ha2 : Nat.add (Nat.shiftLeft acc 6) 128 = Nat.shiftLeft (acc + 1 + 1) 6 := by rw [show acc + 1 + 1 = acc + 2 by omega]; simpa using hsh' 2
      have ha3 : Nat.add (Nat.shiftLeft acc 6) 192 = Nat.shiftLeft (acc + 1 + 1 + 1) 6 := by rw [show acc + 1 + 1 + 1 = acc + 3 by omega]; simpa using hsh' 3
      dsimp only [azPackMasksC, azAddDartsL, List.foldl_cons, List.foldl_nil] at hres ⊢
      simpa only [List.length_cons, List.length_nil, ha1, ha2, ha3, show Nat.shiftLeft 4 6 = 256 from rfl] using hres
    · obtain ⟨rT', rTC'⟩ := htau_pack [fx, b, c, d, e] hflt fT fTC tM tC 0 [] hrT hrTC seenMaskRep_zero (by simpa [natContains] using hbT) (by simpa [natContains] using hcT)
      have hres := hfinish _ _ (packedRep_ext rT' fun _ => by simp [natContains]) (packedRep_ext rTC' fun _ => by simp [natContains])
      have ha1 : Nat.add (Nat.shiftLeft acc 6) 64 = Nat.shiftLeft (acc + 1) 6 := by simpa using hsh' 1
      have ha2 : Nat.add (Nat.shiftLeft acc 6) 128 = Nat.shiftLeft (acc + 1 + 1) 6 := by rw [show acc + 1 + 1 = acc + 2 by omega]; simpa using hsh' 2
      have ha3 : Nat.add (Nat.shiftLeft acc 6) 192 = Nat.shiftLeft (acc + 1 + 1 + 1) 6 := by rw [show acc + 1 + 1 + 1 = acc + 3 by omega]; simpa using hsh' 3
      have ha4 : Nat.add (Nat.shiftLeft acc 6) 256 = Nat.shiftLeft (acc + 1 + 1 + 1 + 1) 6 := by rw [show acc + 1 + 1 + 1 + 1 = acc + 4 by omega]; simpa using hsh' 4
      dsimp only [azPackMasksC, azAddDartsL, List.foldl_cons, List.foldl_nil] at hres ⊢
      simpa only [List.length_cons, List.length_nil, ha1, ha2, ha3, ha4, show Nat.shiftLeft 5 6 = 320 from rfl] using hres
    · obtain ⟨rT', rTC'⟩ := htau_pack [fx, b, c, d, e, g] hflt fT fTC tM tC 0 [] hrT hrTC seenMaskRep_zero (by simpa [natContains] using hbT) (by simpa [natContains] using hcT)
      have hres := hfinish _ _ (packedRep_ext rT' fun _ => by simp [natContains]) (packedRep_ext rTC' fun _ => by simp [natContains])
      have ha1 : Nat.add (Nat.shiftLeft acc 6) 64 = Nat.shiftLeft (acc + 1) 6 := by simpa using hsh' 1
      have ha2 : Nat.add (Nat.shiftLeft acc 6) 128 = Nat.shiftLeft (acc + 1 + 1) 6 := by rw [show acc + 1 + 1 = acc + 2 by omega]; simpa using hsh' 2
      have ha3 : Nat.add (Nat.shiftLeft acc 6) 192 = Nat.shiftLeft (acc + 1 + 1 + 1) 6 := by rw [show acc + 1 + 1 + 1 = acc + 3 by omega]; simpa using hsh' 3
      have ha4 : Nat.add (Nat.shiftLeft acc 6) 256 = Nat.shiftLeft (acc + 1 + 1 + 1 + 1) 6 := by rw [show acc + 1 + 1 + 1 + 1 = acc + 4 by omega]; simpa using hsh' 4
      have ha5 : Nat.add (Nat.shiftLeft acc 6) 320 = Nat.shiftLeft (acc + 1 + 1 + 1 + 1 + 1) 6 := by rw [show acc + 1 + 1 + 1 + 1 + 1 = acc + 5 by omega]; simpa using hsh' 5
      dsimp only [azPackMasksC, azAddDartsL, List.foldl_cons, List.foldl_nil] at hres ⊢
      simpa only [List.length_cons, List.length_nil, ha1, ha2, ha3, ha4, ha5, show Nat.shiftLeft 6 6 = 384 from rfl] using hres
    · simp [List.length_cons] at h6

/-! ## §5 `azFinishClosed` Equivalence -/

private theorem azCloseFaceDarts_zero (isR : Bool) (fs : List (List Nat)) (gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) :
    azCloseFaceDarts isR fs 0 0 gp gn k = k 0 0 gp gn := by
  induction fs generalizing gp gn with
  | nil => rfl
  | cons f fs ih =>
    unfold azCloseFaceDarts; dsimp only
    rw [azCloseConst_zero]; exact ih gp gn

private theorem azCloseTauFD4_eq (dSh : Nat) (fs : List (List Nat)) (fTbl aP aN gp gn : Nat)
    (k : Nat → Nat → Bool)
    (hlens : ∀ i (hi : i < fs.length), Nat.land (Nat.shiftRight fTbl (i * 64)) 7 = (fs[i]'hi).length) :
    azCloseTauFD4 dSh fs.length fTbl aP aN gp gn k =
    azCloseTauF dSh fs aP aN gp gn (fun _ _ gp' gn' => k gp' gn') := by
  have hgen : ∀ (fs : List (List Nat)) (fTbl aP aN gp sPos : Nat)
      (hl : ∀ i (hi : i < fs.length), Nat.land (Nat.shiftRight fTbl (i * 64)) 7 =
          (fs[i]'hi).length),
      Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
        (fun _ _ _ gp sPos => k gp (Nat.add gn (Nat.mul sPos azTgtSC)))
        (fun _ ih ft p nv gp sPos =>
          let pos := Nat.land p azMask64; let neg := Nat.add (Nat.land nv azMask64) dSh
          Bool.casesOn (Nat.beq pos neg)
            (Bool.casesOn (Nat.ble neg pos)
              (ih (Nat.shiftRight ft 64) (Nat.shiftRight p 64) (Nat.shiftRight nv 64) (Nat.add gp (Nat.mul (Nat.sub neg pos) (azFaceLoSC (Nat.land ft 7)))) sPos)
              (ih (Nat.shiftRight ft 64) (Nat.shiftRight p 64) (Nat.shiftRight nv 64) gp (Nat.add sPos (Nat.sub pos neg))))
            (ih (Nat.shiftRight ft 64) (Nat.shiftRight p 64) (Nat.shiftRight nv 64) gp sPos))
        fs.length fTbl aP aN gp sPos =
      azCloseTauF dSh fs aP aN gp (gn + sPos * azTgtSC) (fun _ _ gp' gn' => k gp' gn') := by
    intro fs; induction fs with
    | nil => intro _ _ _ gp sPos _; rfl
    | cons f fs ih =>
      intro fTbl aP aN gp sPos hl
      have h0 : Nat.land fTbl 7 = f.length := by
        have h := hl 0 (Nat.zero_lt_succ fs.length); simp only [Nat.zero_mul, List.getElem_cons_zero] at h; exact h
      have hrest : ∀ i (hi : i < fs.length), Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 64) (i * 64)) 7 = (fs[i]'hi).length := by
        intro i hi; have h1 := hl (i + 1) (by simp only [List.length_cons]; omega); simp only [List.getElem_cons_succ] at h1
        rwa [azShr_add, show 64 + i * 64 = (i + 1) * 64 by omega]
      simp only [List.length_cons, azCloseTauF, azCloseOne_eq_posneg, az_listLenAux_eq_len, Nat.zero_add, h0]
      by_cases hpn : Nat.land aP azMask64 = Nat.add (Nat.land aN azMask64) dSh
      · rw [Nat.beq_eq.mpr hpn, ite_eq_left hpn]; exact ih _ _ _ _ _ hrest
      · rw [az_beq_false_of_ne hpn, ite_eq_right hpn]; dsimp only
        cases hle : Nat.ble (Nat.add (Nat.land aN azMask64) dSh) (Nat.land aP azMask64)
        · have hlt : Nat.land aP azMask64 ≤ Nat.add (Nat.land aN azMask64) dSh := by
            cases Nat.lt_or_ge (Nat.add (Nat.land aN azMask64) dSh) (Nat.land aP azMask64) with
            | inl h => have := Nat.ble_eq.mpr (Nat.le_of_lt h); rw [this] at hle; cases hle
            | inr h => exact h
          rw [ite_eq_left hlt]; exact ih _ _ _ _ _ hrest
        · have hge : Nat.add (Nat.land aN azMask64) dSh ≤ Nat.land aP azMask64 := Nat.ble_eq.mp hle
          have hngt : ¬ Nat.land aP azMask64 ≤ Nat.add (Nat.land aN azMask64) dSh := by omega
          rw [ite_eq_right hngt]
          have h := ih (Nat.shiftRight fTbl 64) (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp (sPos + (Nat.land aP azMask64 - Nat.add (Nat.land aN azMask64) dSh)) hrest
          rw [Nat.add_mul, ← Nat.add_assoc] at h; exact h
  unfold azCloseTauFD4
  simpa using hgen fs fTbl aP aN gp 0 hlens

private theorem azColSumGo_shift_acc (m p nv x1 y1 x2 y2 : Nat) (f : Nat → Nat → Bool) :
    azColSumGo m p nv (x1 + x2) (y1 + y2) (fun _ _ a b => f a b) =
    azColSumGo m p nv x2 y2 (fun _ _ a b => f (x1 + a) (y1 + b)) := by
  induction m generalizing p nv x2 y2 with
  | zero => rfl
  | succ m ih => simp only [azColSumGo]; split <;> (simpa only [Nat.add_assoc] using ih ..)

private theorem azColSumGo_and_left (m x y s1 s2 : Nat) (P : Bool) (f : Nat → Nat → Bool) :
    azColSumGo m x y s1 s2 (fun _ _ a b => Bool.and P (f a b)) =
    Bool.and P (azColSumGo m x y s1 s2 (fun _ _ a b => f a b)) := by
  induction m generalizing x y s1 s2 with
  | zero => rfl
  | succ m ih => simp only [azColSumGo]; split <;> exact ih ..

private theorem azCloseDartsD4_eq (isR : Bool) (fs : List (List Nat)) (fTbl aP aN gp gn : Nat)
    (k : Nat → Nat → Bool)
    (hlens : ∀ i (hi : i < fs.length), Nat.land (Nat.shiftRight fTbl (i * 64)) 7 = (fs[i]'hi).length)
    (hbounds : ∀ i (hi : i < fs.length), 3 ≤ (fs[i]'hi).length ∧ (fs[i]'hi).length ≤ 6) :
    azCloseDartsD4 isR fs.length fTbl aP aN gp gn k =
    azCloseFaceDarts isR fs aP aN gp gn (fun _ _ gp' gn' => k gp' gn') := by
  let hi3 : Nat := Bool.casesOn isR 1893000 2226000
  let hiN : Nat := Bool.casesOn isR 3141593 3693000
  have hclo_step : ∀ (kk : Nat) (mk : Nat) (hm : mk = Nat.sub (Nat.shiftLeft 1 (kk * 64)) 1)
      (clFn : Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool)
      (hcl : ∀ p n s1 s2 f, p < 2 ^ (kk * 64) → n < 2 ^ (kk * 64) → clFn p n s1 s2 f = azColSumGo kk p n s1 s2 (fun _ _ => f))
      (x y s1 s2 : Nat) (cont : Nat → Nat → Bool),
      Bool.casesOn (Nat.beq (Nat.land x mk) (Nat.land y mk))
        (clFn (Nat.land x mk) (Nat.land y mk) s1 s2 cont) (cont s1 s2) =
      azColSumGo kk x y s1 s2 (fun _ _ => cont) := by
    intro kk mk hm clFn hcl x y s1 s2 cont
    have hl : ∀ z, Nat.land z mk < 2 ^ (kk * 64) := fun z => by rw [hm, az_nat_land_mask_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    cases hL : Nat.beq (Nat.land x mk) (Nat.land y mk) with
    | true =>
      dsimp only; rw [← azColSumGo_mask_eq kk x y s1 s2 (fun _ _ => cont) (fun _ _ _ _ _ _ => rfl), ← hm,
                      azColSumGo_eq kk _ _ _ _ (Nat.beq_eq.mp hL)]
    | false =>
      dsimp only; rw [hcl _ _ _ _ _ (hl x) (hl y), hm]
      exact azColSumGo_mask_eq kk x y s1 s2 _ (fun _ _ _ _ _ _ => rfl)
  have hgen : ∀ (fs : List (List Nat)) (fTbl aP aN sN3 sP3 sNN sPN : Nat)
      (hl : ∀ i (hi : i < fs.length), Nat.land (Nat.shiftRight fTbl (i * 64)) 7 = (fs[i]'hi).length)
      (hb : ∀ i (hi : i < fs.length), 3 ≤ (fs[i]'hi).length ∧ (fs[i]'hi).length ≤ 6),
      Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
        (fun _ _ _ sN3 sP3 sNN sPN =>
          k (Nat.add (Nat.add gp (Nat.mul sN3 852000)) (Nat.mul sNN 1150000))
            (Nat.add (Nat.add gn (Nat.mul sP3 hi3)) (Nat.mul sPN hiN)))
        (fun _ ih ft p nv sN3 sP3 sNN sPN =>
          Bool.casesOn (Nat.beq p nv)
            (let fk := Nat.land ft 7; let ft' := Nat.shiftRight ft 64
             Bool.casesOn (Nat.beq fk 3)
               (Bool.casesOn (Nat.beq fk 4)
                 (Bool.casesOn (Nat.beq fk 5)
                   (let pL := Nat.land p azMask384; let nL := Nat.land nv azMask384
                    Bool.casesOn (Nat.beq pL nL) (azCl6C pL nL sNN sPN (ih ft' (Nat.shiftRight p 384) (Nat.shiftRight nv 384) sN3 sP3)) (ih ft' (Nat.shiftRight p 384) (Nat.shiftRight nv 384) sN3 sP3 sNN sPN))
                   (let pL := Nat.land p azMask320; let nL := Nat.land nv azMask320
                    Bool.casesOn (Nat.beq pL nL) (azCl5C pL nL sNN sPN (ih ft' (Nat.shiftRight p 320) (Nat.shiftRight nv 320) sN3 sP3)) (ih ft' (Nat.shiftRight p 320) (Nat.shiftRight nv 320) sN3 sP3 sNN sPN)))
                 (let pL := Nat.land p azMask256; let nL := Nat.land nv azMask256
                  Bool.casesOn (Nat.beq pL nL) (azCl4C pL nL sNN sPN (ih ft' (Nat.shiftRight p 256) (Nat.shiftRight nv 256) sN3 sP3)) (ih ft' (Nat.shiftRight p 256) (Nat.shiftRight nv 256) sN3 sP3 sNN sPN)))
               (let pL := Nat.land p azMask192; let nL := Nat.land nv azMask192
                Bool.casesOn (Nat.beq pL nL) (azCl3C pL nL sN3 sP3 (fun a b => ih ft' (Nat.shiftRight p 192) (Nat.shiftRight nv 192) a b sNN sPN)) (ih ft' (Nat.shiftRight p 192) (Nat.shiftRight nv 192) sN3 sP3 sNN sPN)))
            (k (Nat.add (Nat.add gp (Nat.mul sN3 852000)) (Nat.mul sNN 1150000))
               (Nat.add (Nat.add gn (Nat.mul sP3 hi3)) (Nat.mul sPN hiN))))
        fs.length fTbl aP aN sN3 sP3 sNN sPN =
      azCloseFaceDarts isR fs aP aN (gp + sN3 * 852000 + sNN * 1150000) (gn + sP3 * hi3 + sPN * hiN) (fun _ _ gp' gn' => k gp' gn') := by
    intro fs; induction fs with
    | nil => intros; rfl
    | cons f fs ih =>
      intro fTbl aP aN sN3 sP3 sNN sPN hl hb
      have h0 : Nat.land fTbl 7 = f.length := by
        have h := hl 0 (Nat.zero_lt_succ fs.length); simp only [Nat.zero_mul, List.getElem_cons_zero] at h; exact h
      have h0b := hb 0 (Nat.zero_lt_succ fs.length); simp only [List.getElem_cons_zero] at h0b
      have hrest : ∀ i (hi : i < fs.length), Nat.land (Nat.shiftRight (Nat.shiftRight fTbl 64) (i * 64)) 7 = (fs[i]'hi).length := fun i hi => by
        have h1 := hl (i + 1) (by simp only [List.length_cons]; omega); simp only [List.getElem_cons_succ] at h1
        rwa [azShr_add, show 64 + i * 64 = (i + 1) * 64 by omega]
      have hrestb : ∀ i (hi : i < fs.length), 3 ≤ (fs[i]'hi).length ∧ (fs[i]'hi).length ≤ 6 := fun i hi => hb (i + 1) (by simp only [List.length_cons]; omega)
      simp only [List.length_cons]
      cases hpn : Nat.beq aP aN with
      | true =>
        have hskip : ∀ gs a g1 g2, azCloseFaceDarts isR gs a a g1 g2 (fun _ _ x y => k x y) = k g1 g2 := by
          intro gs; induction gs with | nil => intros; rfl | cons g gs ihg =>
            intro a g1 g2; unfold azCloseFaceDarts; dsimp only; rw [azCloseConst_to_colSum, azColSumGo_eq _ _ _ _ _ rfl]
            simpa only [Nat.zero_mul, Nat.add_zero] using ihg _ g1 g2
        change k _ _ = _; rw [Nat.beq_eq.mp hpn, hskip]; rfl
      | false =>
        unfold azCloseFaceDarts; simp only [az_listLenAux_eq_len, Nat.zero_add, azCloseConst_to_colSum]
        have hlo3 : Bool.rec 1150000 852000 true = 852000 := rfl
        have hloN : Bool.rec 1150000 852000 false = 1150000 := rfl
        have hhi3 : Bool.rec (Bool.rec 3141593 1893000 true) (Bool.rec 3693000 2226000 true) isR = hi3 := by cases isR <;> rfl
        have hhiN : Bool.rec (Bool.rec 3141593 1893000 false) (Bool.rec 3693000 2226000 false) isR = hiN := by cases isR <;> rfl
        have hfl_c : f.length = 3 ∨ f.length = 4 ∨ f.length = 5 ∨ f.length = 6 := by omega
        rcases hfl_c with hlen | hlen | hlen | hlen
        · have hfk : Nat.land fTbl 7 = 3 := h0.trans hlen
          rw [show Nat.land fTbl 7 = 3 from hfk, hlen]; simp only [Nat.beq_refl, ↓reduceIte, hlo3]
          have h1 : ∀ cont : Nat → Nat → Bool,
              Bool.rec (azCl3C (Nat.land aP azMask192) (Nat.land aN azMask192) sN3 sP3 cont) (cont sN3 sP3)
                (Nat.beq (Nat.land aP azMask192) (Nat.land aN azMask192)) =
              azColSumGo 3 aP aN sN3 sP3 (fun _ _ => cont) := fun cont =>
            hclo_step 3 azMask192 rfl azCl3C (fun p n s1 s2 f hp hn => azCl3C_eq p n s1 s2 hp hn f) aP aN sN3 sP3 cont
          rw [h1, azColSumGo_fix_pn 3 aP aN 0 0, ← Nat.add_zero sN3, ← Nat.add_zero sP3, azColSumGo_shift_acc 3 aP aN sN3 sP3 0 0]
          simp only [Nat.add_zero]; congr 1; funext _ _ a b
          rw [ih _ _ _ _ _ _ _ hrest hrestb]; simp only [Nat.add_mul]; congr 1 <;> (cases isR <;> (try dsimp only [hi3, hiN]) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> omega)
        · have hfk : Nat.land fTbl 7 = 4 := h0.trans hlen
          rw [show Nat.land fTbl 7 = 4 from hfk, hlen]; simp only [show Nat.beq 4 3 = false from rfl, Nat.beq_refl, hloN]
          have h1 : ∀ cont : Nat → Nat → Bool,
              Bool.rec (azCl4C (Nat.land aP azMask256) (Nat.land aN azMask256) sNN sPN cont) (cont sNN sPN)
                (Nat.beq (Nat.land aP azMask256) (Nat.land aN azMask256)) =
              azColSumGo 4 aP aN sNN sPN (fun _ _ => cont) := fun cont =>
            hclo_step 4 azMask256 rfl azCl4C (fun p n s1 s2 f hp hn => azCl4C_eq p n s1 s2 hp hn f) aP aN sNN sPN cont
          rw [h1, azColSumGo_fix_pn 4 aP aN 0 0, ← Nat.add_zero sNN, ← Nat.add_zero sPN, azColSumGo_shift_acc 4 aP aN sNN sPN 0 0]
          simp only [Nat.add_zero]; congr 1; funext _ _ a b
          rw [ih _ _ _ _ _ _ _ hrest hrestb]; simp only [Nat.add_mul, Bool.false_eq_true, ↓reduceIte]; congr 1 <;> (cases isR <;> (try dsimp only [hi3, hiN]) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> omega)
        · have hfk : Nat.land fTbl 7 = 5 := h0.trans hlen
          rw [show Nat.land fTbl 7 = 5 from hfk, hlen]; simp only [show Nat.beq 5 3 = false from rfl, show Nat.beq 5 4 = false from rfl, Nat.beq_refl, hloN]
          have h1 : ∀ cont : Nat → Nat → Bool,
              Bool.rec (azCl5C (Nat.land aP azMask320) (Nat.land aN azMask320) sNN sPN cont) (cont sNN sPN)
                (Nat.beq (Nat.land aP azMask320) (Nat.land aN azMask320)) =
              azColSumGo 5 aP aN sNN sPN (fun _ _ => cont) := fun cont =>
            hclo_step 5 azMask320 rfl azCl5C (fun p n s1 s2 f hp hn => azCl5C_eq p n s1 s2
              (by simpa only [Nat.reduceMul] using hp) (by simpa only [Nat.reduceMul] using hn) f) aP aN sNN sPN cont
          rw [h1, azColSumGo_fix_pn 5 aP aN 0 0, ← Nat.add_zero sNN, ← Nat.add_zero sPN, azColSumGo_shift_acc 5 aP aN sNN sPN 0 0]
          simp only [Nat.add_zero]; congr 1; funext _ _ a b
          rw [ih _ _ _ _ _ _ _ hrest hrestb]; simp only [Nat.add_mul, Bool.false_eq_true, ↓reduceIte]; congr 1 <;> (cases isR <;> (try dsimp only [hi3, hiN]) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> omega)
        · have hfk : Nat.land fTbl 7 = 6 := h0.trans hlen
          rw [show Nat.land fTbl 7 = 6 from hfk, hlen]; simp only [show Nat.beq 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl, hloN]
          have h1 : ∀ cont : Nat → Nat → Bool,
              Bool.rec (azCl6C (Nat.land aP azMask384) (Nat.land aN azMask384) sNN sPN cont) (cont sNN sPN)
                (Nat.beq (Nat.land aP azMask384) (Nat.land aN azMask384)) =
              azColSumGo 6 aP aN sNN sPN (fun _ _ => cont) := fun cont =>
            hclo_step 6 azMask384 rfl azCl6C (fun p n s1 s2 f hp hn => azCl6C_eq p n s1 s2
              (by simpa only [Nat.reduceMul] using hp) (by simpa only [Nat.reduceMul] using hn) f) aP aN sNN sPN cont
          rw [h1, azColSumGo_fix_pn 6 aP aN 0 0, ← Nat.add_zero sNN, ← Nat.add_zero sPN, azColSumGo_shift_acc 6 aP aN sNN sPN 0 0]
          simp only [Nat.add_zero]; congr 1; funext _ _ a b
          rw [ih _ _ _ _ _ _ _ hrest hrestb]; simp only [Nat.add_mul, Bool.false_eq_true, ↓reduceIte]; congr 1 <;> (cases isR <;> (try dsimp only [hi3, hiN]) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> omega)
  have h := hgen fs fTbl aP aN 0 0 0 0 hlens hbounds
  simp only [Nat.zero_mul, Nat.add_zero] at h
  exact h

private theorem azCloseTauF_mask (dSh : Nat) (fs : List (List Nat)) (aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) (hk : ∀ p1 n1 p2 n2 gp gn, k p1 n1 gp gn = k p2 n2 gp gn) :
    azCloseTauF dSh fs (Nat.land aP (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft fs.length 6)) 1))
                       (Nat.land aN (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft fs.length 6)) 1)) gp gn k =
    azCloseTauF dSh fs aP aN gp gn k := by
  induction fs generalizing aP aN gp gn with
  | nil => exact hk _ _ _ _ _ _
  | cons f fs ih =>
    have hmod : ∀ x, Nat.land (Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft (fs.length + 1) 6)) 1)) azMask64 = Nat.land x azMask64 := fun x => by
      have hm : azMask64 = Nat.sub (Nat.shiftLeft 1 64) 1 := rfl
      rw [hm, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod]
      change x % 2 ^ ((fs.length + 1) <<< 6) % 2 ^ 64 = x % 2 ^ 64
      rw [Nat.shiftLeft_eq, show (fs.length + 1) * 64 = 64 + fs.length * 64 by omega, Nat.pow_add, Nat.mod_mul_right_mod]
    have hshr : ∀ x, Nat.shiftRight (Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft (fs.length + 1) 6)) 1)) 64 =
        Nat.land (Nat.shiftRight x 64) (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft fs.length 6)) 1) := fun x => by
      rw [az_nat_land_mask_eq_mod, az_shr_eq_div_pow, az_shr_eq_div_pow, az_nat_land_mask_eq_mod]
      change x % 2 ^ ((fs.length + 1) <<< 6) / 2 ^ 64 = x / 2 ^ 64 % 2 ^ (fs.length <<< 6)
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (fs.length + 1) * 64 = 64 + fs.length * 64 by omega, Nat.pow_add, Nat.mod_mul_right_div_self]
    simp only [azCloseTauF, List.length_cons, azCloseOne_eq_posneg, hmod, hshr]
    split
    · exact ih _ _ _ _
    · split <;> exact ih _ _ _ _

private theorem azCloseFaceDarts_mask (isR : Bool) (fs : List (List Nat)) (aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) (hk : ∀ p1 n1 p2 n2 gp gn, k p1 n1 gp gn = k p2 n2 gp gn) :
    azCloseFaceDarts isR fs (Nat.land aP (Nat.sub (Nat.shiftLeft 1 ((fs.map List.length).sum * 64)) 1))
                            (Nat.land aN (Nat.sub (Nat.shiftLeft 1 ((fs.map List.length).sum * 64)) 1)) gp gn k =
    azCloseFaceDarts isR fs aP aN gp gn k := by
  induction fs generalizing aP aN gp gn with
  | nil => exact hk _ _ _ _ _ _
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, azCloseFaceDarts, az_listLenAux_eq_len, Nat.zero_add, azCloseConst_to_colSum]
    rw [show (f.length + (fs.map List.length).sum) * 64 = f.length * 64 + (fs.map List.length).sum * 64 by omega]
    have hsplit : ∀ (m b x y s1 s2 : Nat) (f' : Nat → Nat → Nat → Nat → Bool),
        azColSumGo m (Nat.land x (Nat.sub (Nat.shiftLeft 1 (m * 64 + b)) 1))
                     (Nat.land y (Nat.sub (Nat.shiftLeft 1 (m * 64 + b)) 1)) s1 s2 f' =
        azColSumGo m x y s1 s2 (fun _ _ u v => f' (Nat.land (Nat.shiftRight x (m * 64)) (Nat.sub (Nat.shiftLeft 1 b) 1))
                                                   (Nat.land (Nat.shiftRight y (m * 64)) (Nat.sub (Nat.shiftLeft 1 b) 1)) u v) := by
      intro m; induction m with
      | zero => intro b x y s1 s2 f'; simp [azColSumGo, Nat.shiftRight_zero]
      | succ m ihm =>
        intro b x y s1 s2 f'
        have hmod : ∀ z, Nat.land (Nat.land z (Nat.sub (Nat.shiftLeft 1 ((m + 1) * 64 + b)) 1)) azMask64 = Nat.land z azMask64 := fun z => by
          have hm : azMask64 = Nat.sub (Nat.shiftLeft 1 64) 1 := rfl
          rw [hm, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod, az_nat_land_mask_eq_mod,
              show (m + 1) * 64 + b = 64 + (m * 64 + b) by omega, Nat.pow_add, Nat.mod_mul_right_mod]
        have hshr : ∀ z, Nat.shiftRight (Nat.land z (Nat.sub (Nat.shiftLeft 1 ((m + 1) * 64 + b)) 1)) 64 =
            Nat.land (Nat.shiftRight z 64) (Nat.sub (Nat.shiftLeft 1 (m * 64 + b)) 1) := fun z => by
          rw [az_nat_land_mask_eq_mod, az_shr_eq_div_pow, az_shr_eq_div_pow, az_nat_land_mask_eq_mod,
              show (m + 1) * 64 + b = 64 + (m * 64 + b) by omega, Nat.pow_add, Nat.mod_mul_right_div_self]
        simp only [azColSumGo, hmod, hshr]; split <;> (rw [ihm]; congr 1; funext _ _ u v; simp only [azShr_add, show 64 + m * 64 = (m + 1) * 64 by omega])
    rw [hsplit f.length ((fs.map List.length).sum * 64) aP aN 0 0]
    conv => rhs; rw [azColSumGo_fix_pn f.length aP aN 0 0]
    congr 1; funext _ _ u v; exact ih (Nat.shiftRight aP (f.length * 64)) (Nat.shiftRight aN (f.length * 64)) _ _

theorem azFinishClosed_eq (P : PeelState) (m : AzMeta) (D fTbl aP aN tP tN gp gn : Nat)
    (hnh : m.nh = 0) (hnhv : m.nhv = 0) (hnf : m.nf = P.finals.length)
    (hlens : ∀ i (hi : i < P.finals.length), Nat.land (Nat.shiftRight fTbl (i * 64)) 7 = (P.finals[i]'hi).length)
    (hbounds : ∀ i (hi : i < P.finals.length), 3 ≤ (P.finals[i]'hi).length ∧ (P.finals[i]'hi).length ≤ 6)
    (hfTbl0 : P.finals = [] → fTbl = 0)
    (hbD_eq : ∀ (_ : 0 < P.finals.length),
      let fl := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft (Nat.sub P.finals.length 1) 6)) azMask64
      Nat.add (Nat.land (Nat.shiftRight fl 3) 16383) (Nat.shiftLeft (Nat.land fl 7) 6) = (P.finals.map List.length).sum * 64) :
    azFinishClosed D (Nat.mul D azSC) m.nf m.nv m.ne fTbl aP aN tP tN gp gn =
    azFinish P m D aP aN tP tN gp gn := by
  unfold azFinishClosed azFinish; rw [hnh, hnhv, hnf]
  cases Nat.ble (Nat.succ tP) azLim64 <;> cases Nat.ble (Nat.succ tN) azLim64 <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> try rfl
  let bT := Nat.shiftLeft P.finals.length 6; let nYE := Nat.add m.nv m.ne; let bYE := Nat.shiftLeft nYE 6
  let fl := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft (Nat.sub P.finals.length 1) 6)) azMask64
  let bD := Nat.add (Nat.land (Nat.shiftRight fl 3) 16383) (Nat.shiftLeft (Nat.land fl 7) 6)
  have hbD : bD = (P.finals.map List.length).sum * 64 := by
    by_cases hpos : 0 < P.finals.length
    · exact hbD_eq hpos
    · have hnil : P.finals = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hft := hfTbl0 hnil; rw [hnil] at *; simp [bD, fl, hft]
  let P_ok := Nat.beq (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aP bT) bYE) bD) bD) 0 &&
              Nat.beq (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight aN bT) bYE) bD) bD) 0
  have hpush_tau : ∀ fs u v a b (f : Nat → Nat → Bool) (Q : Bool),
      azCloseTauF (Nat.mul D azSC) fs u v a b (fun _ _ a' b' => Bool.and Q (f a' b')) =
      Bool.and Q (azCloseTauF (Nat.mul D azSC) fs u v a b (fun _ _ a' b' => f a' b')) := by
    intro fs; induction fs with | nil => intros; rfl | cons _ _ ih => intro u v a b f Q; simp only [azCloseTauF, azCloseOne_eq_posneg]; split <;> (try split) <;> exact ih ..
  have hpush_c : ∀ n u v a b (f : Nat → Nat → Bool) (Q : Bool),
      azCloseConst n 2000000 2520000 true 0 u v a b (fun _ _ a' b' => Bool.and Q (f a' b')) =
      Bool.and Q (azCloseConst n 2000000 2520000 true 0 u v a b (fun _ _ a' b' => f a' b')) := by
    intro n; induction n with | zero => intros; rfl | succ _ ih => intro u v a b f Q; simp only [azCloseConst, azCloseOne_eq_posneg]; split <;> (try split) <;> exact ih ..
  have hpush_d : ∀ isR fs u v a b (f : Nat → Nat → Bool) (Q : Bool),
      azCloseFaceDarts isR fs u v a b (fun _ _ a' b' => Bool.and Q (f a' b')) =
      Bool.and Q (azCloseFaceDarts isR fs u v a b (fun _ _ a' b' => f a' b')) := by
    intro isR fs; induction fs with | nil => intros; rfl | cons _ _ ih =>
      intro u v a b f Q; simp only [azCloseFaceDarts, azCloseConst_to_colSum]
      have hcs : ∀ (m p nv s1 s2 : Nat) (g : Nat → Nat → Nat → Nat → Bool),
          azColSumGo m p nv s1 s2 (fun p' n' x y => Bool.and Q (g p' n' x y)) = Bool.and Q (azColSumGo m p nv s1 s2 g) := by
        intro m; induction m with | zero => intros; rfl | succ _ ihm => intro p nv s1 s2 g; simp only [azColSumGo]; split <;> exact ihm ..
      exact (by simp only [ih]; exact hcs ..)
  have htau_sh : ∀ fs u v a b (f : Nat → Nat → Nat → Nat → Bool),
      azCloseTauF (Nat.mul D azSC) fs u v a b f =
      azCloseTauF (Nat.mul D azSC) fs u v a b (fun _ _ a' b' => f (Nat.shiftRight u (fs.length * 64)) (Nat.shiftRight v (fs.length * 64)) a' b') := by
    intro fs; induction fs with | nil => intros; simp [azCloseTauF, Nat.shiftRight_zero] | cons _ fs' ih =>
      intro u v a b f; simp only [azCloseTauF, azCloseOne_eq_posneg, List.length_cons]
      split <;> (try split) <;> (rw [ih]; congr 1; funext _ _ a' b'; simp only [azShr_add, show 64 + fs'.length * 64 = (fs'.length + 1) * 64 by omega])
  have hd_sh : ∀ isR fs u v a b (f : Nat → Nat → Nat → Nat → Bool),
      azCloseFaceDarts isR fs u v a b f =
      azCloseFaceDarts isR fs u v a b (fun _ _ a' b' => f (Nat.shiftRight u ((fs.map List.length).sum * 64)) (Nat.shiftRight v ((fs.map List.length).sum * 64)) a' b') := by
    intro isR fs; induction fs with | nil => intros; simp [azCloseFaceDarts, Nat.shiftRight_zero] | cons f' fs' ih =>
      intro u v a b f; simp only [azCloseFaceDarts, az_listLenAux_eq_len, Nat.zero_add, List.map_cons, List.sum_cons, azCloseConst_to_colSum]
      conv => lhs; rw [azColSumGo_fix_pn]
      conv => rhs; rw [azColSumGo_fix_pn]
      congr 1; funext _ _ s1 s2; conv => lhs; rw [ih]
      simp only [azShr_add, Nat.add_mul]
  simp only [azCloseConst, ← azCloseConst_add, show m.nv + m.ne = nYE from rfl]
  rw [htau_sh, show P.finals.length * 64 = bT by change _ = P.finals.length <<< 6; rw [Nat.shiftLeft_eq]]
  simp only [show ∀ u v a b f, azCloseConst nYE 2000000 2520000 true 0 u v a b f =
      azCloseConst nYE 2000000 2520000 true 0 u v a b (fun _ _ a' b' => f (Nat.shiftRight u bYE) (Nat.shiftRight v bYE) a' b')
    from fun u v a b f => by rw [azCloseConst_to_colSum, azCloseConst_to_colSum, azColSumGo_fix_pn, show nYE * 64 = bYE by change _ = nYE <<< 6; rw [Nat.shiftLeft_eq]]]
  simp only [hd_sh, ← hbD]
  have hpushQ : ∀ (Q : Bool) (g : Nat → Nat → Bool),
      azCloseTauF (Nat.mul D azSC) P.finals aP aN gp gn (fun _ _ a' b' =>
        azCloseConst nYE 2000000 2520000 true 0 (aP.shiftRight bT) (aN.shiftRight bT) a' b' (fun _ _ a' b' =>
          azCloseFaceDarts false P.finals ((aP.shiftRight bT).shiftRight bYE) ((aN.shiftRight bT).shiftRight bYE) a' b' (fun _ _ a' b' =>
            azCloseFaceDarts true P.finals (((aP.shiftRight bT).shiftRight bYE).shiftRight bD) (((aN.shiftRight bT).shiftRight bYE).shiftRight bD) a' b' (fun _ _ a' b' =>
              Q && g a' b')))) =
      Bool.and Q (azCloseTauF (Nat.mul D azSC) P.finals aP aN gp gn (fun _ _ a' b' =>
        azCloseConst nYE 2000000 2520000 true 0 (aP.shiftRight bT) (aN.shiftRight bT) a' b' (fun _ _ a' b' =>
          azCloseFaceDarts false P.finals ((aP.shiftRight bT).shiftRight bYE) ((aN.shiftRight bT).shiftRight bYE) a' b' (fun _ _ a' b' =>
            azCloseFaceDarts true P.finals (((aP.shiftRight bT).shiftRight bYE).shiftRight bD) (((aN.shiftRight bT).shiftRight bYE).shiftRight bD) a' b' (fun _ _ a' b' =>
              g a' b'))))) := by
    intro Q g; simp only [hpush_d, hpush_c, hpush_tau]
  rw [hpushQ P_ok (fun a' b' => (b'.add ((azTgtSC.mul D).mul azSC)).ble a')]
  have hok_lhs : ∀ x : Bool, Bool.rec false x P_ok = Bool.and P_ok x := fun x => by cases P_ok <;> rfl
  conv => rhs; rw [← hok_lhs]
  cases hok : P_ok with
  | false =>
    dsimp only [P_ok, bT, bYE, nYE, bD, fl] at hok; rw [hok]
  | true =>
    dsimp only [P_ok, bT, bYE, nYE, bD, fl] at hok; rw [hok]; dsimp only
    rw [azCloseTauFD4_eq _ P.finals fTbl _ _ _ _ _ hlens, azCloseTauF_mask _ P.finals _ _ _ _ _ (fun _ _ _ _ _ _ => rfl)]
    congr 1; funext _ _ g1 g2
    rw [azCloseConstSumD4_eq, azCloseConst_to_colSum,
        show Nat.shiftLeft (Nat.add m.nv m.ne) 6 = nYE * 64 by change nYE <<< 6 = _; rw [Nat.shiftLeft_eq],
        azColSumGo_mask_eq nYE _ _ 0 0 _ (fun _ _ _ _ _ _ => rfl)]
    simp only [show nYE * 64 = bYE by change _ = nYE <<< 6; rw [Nat.shiftLeft_eq]]
    congr 1; funext _ _ sp sn
    rw [azCloseDartsD4_eq false P.finals fTbl _ _ _ _ _ hlens hbounds,
        show Nat.sub (Nat.shiftLeft 1 bD) 1 = Nat.sub (Nat.shiftLeft 1 ((P.finals.map List.length).sum * 64)) 1 by rw [hbD],
        azCloseFaceDarts_mask false P.finals _ _ _ _ _ (fun _ _ _ _ _ _ => rfl)]
    congr 1; funext _ _ g3 g4
    exact azCloseDartsD4_eq true P.finals fTbl _ _ _ _ _ hlens hbounds

/-! ## §6 Factored Per-`kind` Step Lemmas & `pruneAzimTauS7AClosed_imp` -/

theorem azGetOpt_eq_getElem {α : Type} (l : List α) (i : Nat) :
    azGetOpt l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

theorem azGetNat_eq_getD (l : List Nat) (i : Nat) :
    azGetNat l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

theorem azBuildOff_getD (fs : List (List Nat)) (acc i : Nat) (hi : i < fs.length) :
    azGetNat (azBuildOff fs acc).2 i = acc + ((fs.take i).map List.length).sum := by
  induction fs generalizing acc i with
  | nil => simp at hi
  | cons f fs ih =>
    rw [azBuildOff_head]
    cases i with
    | zero => simp [azGetNat]
    | succ i' =>
      have hi' : i' < fs.length := by simp only [List.length_cons] at hi; omega
      simp only [azGetNat, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ih (acc + f.length) i' hi']; omega

theorem azFTbl_entry_eq {fFn : Nat → Nat} {fTbl : Nat} (hr : PackedRep 64 fFn fTbl) (fi : Nat) :
    Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft fi 6)) azMask64 = fFn fi := by
  have hm : azMask64 = Nat.sub (Nat.shiftLeft 1 64) 1 := rfl
  rw [hm, az_nat_land_mask_eq_mod]
  change (fTbl >>> (fi <<< 6)) % 2 ^ 64 = fFn fi
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact hr.2 fi

end Kepler.Graphs.StaticCert
