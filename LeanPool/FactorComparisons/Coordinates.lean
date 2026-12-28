/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Refine

/-!
# Compressed coordinates for visible residues

The coordinates of marker tests form a cyclic permutation of the visible residue classes.
-/

@[expose] public section

namespace MarkerWindows

/-- Common divisor used for compression at scale Q. -/
def g (p Q : ℕ) := p.gcd Q

/-- Modulus after removing the common divisor. -/
def modn (p Q : ℕ) := p / g p Q

/-- Scale after removing the common divisor. -/
def span (p Q : ℕ) := Q / g p Q

variable {p Q k m : ℕ}

theorem p_eq (p Q : ℕ) : g p Q * modn p Q = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem q_eq (p Q : ℕ) : g p Q * span p Q = Q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem gp (hp : 0 < p) (Q : ℕ) : 0 < g p Q := Nat.gcd_pos_of_pos_left Q hp

theorem mp (hp : 0 < p) (Q : ℕ) : 0 < modn p Q :=
  Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) (gp hp Q)

theorem sp (hq : 0 < Q) (p : ℕ) : 0 < span p Q :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right p hq)

theorem stride (p : ℕ) {q w : ℕ} (h : q ∣ w) : modn p w ∣ modn p q :=
  Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _)
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) h))

theorem unit_step (hp : 0 < p) (Q : ℕ) : (modn p Q).Coprime (span p Q) :=
  Nat.coprime_div_gcd_div_gcd (gp hp Q)

/-- Compressed residue of the scaled input with the chosen shift. -/
def coord (p Q b a : ℕ) := (b + span p Q * a) % modn p Q

theorem below (hp : 0 < p) (Q b a : ℕ) : coord p Q b a < modn p Q :=
  Nat.mod_lt _ (mp hp Q)

theorem compatibility (hp : 0 < p) (b x y : ℕ) (f : m ∣ modn p Q) :
    coord p Q b x ≡ coord p Q b y [MOD m] ↔ x ≡ y [MOD m] := by
  have e : m.Coprime (span p Q) := (unit_step hp Q).of_dvd_left f
  have hx : coord p Q b x ≡ b + span p Q * x [MOD m] := (Nat.mod_modEq _ _).of_dvd f
  have hy : coord p Q b y ≡ b + span p Q * y [MOD m] := (Nat.mod_modEq _ _).of_dvd f
  refine ⟨fun h => ?_, fun h => hx.trans (((h.mul_left _).add_left b).trans hy.symm)⟩
  exact Nat.ModEq.cancel_left_of_coprime e
    (Nat.ModEq.add_left_cancel' b (hx.symm.trans (h.trans hy)))

theorem coord_eq (hp : 0 < p) (Q b x y : ℕ) :
    coord p Q b x = coord p Q b y ↔ x ≡ y [MOD modn p Q] := by
  rw [← compatibility hp b x y (dvd_refl (modn p Q))]
  exact ⟨fun h => by rw [h], fun h => h.eq_of_lt_of_lt (below hp _ _ _) (below hp _ _ _)⟩

theorem realize (hp : 0 < p) (Q b i : ℕ) (hi : i < modn p Q) :
    ∃ a, coord p Q b a = i := by
  let f : Fin (modn p Q) → Fin (modn p Q) := fun a => ⟨coord p Q b a.val, below hp _ _ _⟩
  have inj : Function.Injective f := by
    intro x y e
    have h : coord p Q b x.val = coord p Q b y.val := congrArg Fin.val e
    exact Fin.ext (((coord_eq hp _ _ _ _).mp h).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨a, h⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩).2 ⟨i, hi⟩
  exact ⟨a.val, congrArg Fin.val h⟩

theorem signal (hp : 0 < p) (Q b a i : ℕ) :
    g p Q * i ≡ Q*a + g p Q*b [MOD p] ↔ i % modn p Q = coord p Q b a := by
  have e : Q*a + g p Q*b = g p Q * (b+span p Q*a) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, q_eq, Nat.add_comm]
  rw [e]
  constructor
  · intro h
    apply Nat.ModEq.mul_left_cancel' (gp hp Q).ne'
    rwa [p_eq]
  · intro h
    have z : i ≡ b+span p Q*a [MOD modn p Q] := h
    simpa only [p_eq] using z.mul_left' (g p Q)

theorem full (hp : 0 < p) (Q x y : ℕ) :
    Q*x ≡ Q*y [MOD p] ↔ x ≡ y [MOD modn p Q] := by
  have m : Q*x ≡ Q*y [MOD p] ↔ span p Q*x ≡ span p Q*y [MOD modn p Q] := by
    constructor
    · intro h
      apply Nat.ModEq.mul_left_cancel' (gp hp Q).ne'
      rwa [← Nat.mul_assoc, ← Nat.mul_assoc, p_eq, q_eq]
    · intro h
      simpa only [← Nat.mul_assoc, p_eq, q_eq] using h.mul_left' (g p Q)
  rw [m]
  exact ⟨Nat.ModEq.cancel_left_of_coprime (unit_step hp Q), fun h => h.mul_left _⟩

end MarkerWindows
