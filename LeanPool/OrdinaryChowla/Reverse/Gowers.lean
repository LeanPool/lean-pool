/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Reverse.Cubes
public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.Data.ZMod.Basic

/-! # The interval Gowers power as an ordinary average of Liouville products -/

@[expose] public section
open Filter OAI.Erdos3
open scoped Topology
namespace Chowla

/-- Local Gowers uniformity of Liouville, taking the start average before the length limit. -/
def LocalUniformity : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Finset.Ico X (2 * X), finiteSupportGowersNorm j (Finset.Ico 0 (H : ℤ))
        (fun x => (L (n + x.toNat) : ℂ))) / (X : ℝ) < ε

namespace Reverse

variable {j H : ℕ}

/-- Finite Gowers norm of the Liouville block starting at `n`. -/
noncomputable def blockNorm (j H n : ℕ) : ℝ :=
  finiteSupportGowersNorm j (window H) (fun x => (L (n + x.toNat) : ℂ))

/-- Product of Liouville values over all the translated vertices. -/
noncomputable def term (p : Cube j H) (n : ℕ) : ℝ :=
  ∏ ω, L (n + vertex p ω)

private theorem window_reflects (H : ℕ) :
    ReflectsPairSums (Int.castAddHom (ZMod (2 * H + 1))) (window H : Set ℤ) := by
  intro a ha b hb c hc d hd he
  have ha' := Finset.mem_Ico.mp ha
  have hb' := Finset.mem_Ico.mp hb
  have hc' := Finset.mem_Ico.mp hc
  have hd' := Finset.mem_Ico.mp hd
  have hab : 0 ≤ a + b ∧ a + b < ((2 * H + 1 : ℕ) : ℤ) := by omega
  have hcd : 0 ≤ c + d ∧ c + d < ((2 * H + 1 : ℕ) : ℤ) := by omega
  have he' : ((a + b : ℤ) : ZMod (2 * H + 1)) = ((c + d : ℤ) : ZMod (2 * H + 1)) := by
    rw [Int.cast_add, Int.cast_add]
    exact he
  have hm := (ZMod.intCast_eq_intCast_iff' _ _ _).mp he'
  rwa [Int.emod_eq_of_lt hab.1 hab.2, Int.emod_eq_of_lt hcd.1 hcd.2] at hm

theorem blockNorm_nonneg (hj : 0 < j) (H n : ℕ) : 0 ≤ blockNorm j H n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [blockNorm, finiteSupportGowersNorm_eq_restricted (window_reflects H)]
  exact restrictedGowersNorm_nonneg j _ _

private theorem conjugate_real (k : ℕ) (r : ℝ) :
    conjugationPower k (r : ℂ) = (r : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change star (conjugationPower k (r : ℂ)) = (r : ℂ)
    rw [ih]
    simp

theorem blockNorm_pow (hj : 0 < j) (H n : ℕ) :
    blockNorm j H n ^ (2 ^ j) =
      (∑ p : Cube j H, term p n) / Nat.card (Cube j H) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [blockNorm, finiteSupportGowersNorm_eq_restricted (window_reflects H),
    restrictedGowersNorm_imageExtension_pow (window_reflects H)]
  simp only [supportedCubeSum, Complex.re_sum, mixedCubeProduct, conjugate_real,
    ← Complex.ofReal_prod, Complex.ofReal_re, term, vertex]

private theorem abs_L_le (n : ℕ) : |L n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [L]
  · simp [L, ArithmeticFunction.liouville_apply hn.ne']

theorem term_le_one (p : Cube j H) (n : ℕ) : term p n ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [term, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_L_le _)

theorem term_limit (hc : ShiftChowla) {p : Cube j H} (hp : Function.Injective (vertex p)) :
    Tendsto (fun N => mean N (term p)) atTop (𝓝 0) := by
  have hs : (Finset.univ.image (vertex p)).Nonempty :=
    Finset.univ_nonempty.image _
  unfold term
  simpa only [Finset.prod_image hp.injOn] using hc _ hs

end Reverse
end Chowla
