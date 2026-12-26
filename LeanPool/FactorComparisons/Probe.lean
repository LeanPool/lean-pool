/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Signals

/-!
# Paired suffix probes at length zero

Length-one probes and general agreement in the zero layer.
-/

@[expose] public section

namespace MarkerWindows

variable {p Q a b c d : ℕ}

/-- Agreement of marker tests in the appended interval. -/
def matchAt (p Q a b x y z : ℕ) :=
  ∀ i < z, p ∣ Q*a+(x+i) ↔ p ∣ Q*b+(y+i)

/-- Agreement for all paired probes at scale Q. -/
def paired (p Q a b c d : ℕ) :=
  ∀ x < Q, ∀ y < Q, ∀ z < Q, matchAt p Q a b x y z ↔ matchAt p Q c d x y z

theorem paired.swap (h : paired p Q a b c d) : paired p Q b a d c := by
  intro x lx y ly z lz
  have e (u v : ℕ) : matchAt p Q u v x y z ↔ matchAt p Q v u y x z :=
    ⟨fun f i l => (f i l).symm, fun f i l => (f i l).symm⟩
  rw [e b a, e d c]
  exact h y ly x lx z lz

theorem paired.symm (h : paired p Q a b c d) : paired p Q c d a b :=
  fun x lx y ly z lz => (h x lx y ly z lz).symm

theorem offset.pair (u : offset p Q a c) (v : offset p Q b d) : paired p Q a b c d := by
  intro x lx y ly z lz
  unfold matchAt
  exact forall_congr' fun i => forall_congr' fun l =>
    iff_congr (u _ (by omega)) (v _ (by omega))

theorem paired.one (h : paired p Q a b c d) (hq : 1 < Q) {x y : ℕ}
    (hx : x < Q) (hy : y < Q) (mb : ¬ p ∣ Q * b + y) (md : ¬ p ∣ Q * d + y) :
    p ∣ Q * a + x ↔ p ∣ Q * c + x := by
  have e := h x hx y hy 1 hq
  apply not_iff_not.mp
  simpa [matchAt, Nat.lt_one_iff, mb, md] using e

/-- Distance to the first marker, counting a marker at the start as zero. -/
def first (p a : ℕ) := opp p a % p

theorem first_hit (hp : 0 < p) (a t : ℕ) :
    p ∣ a + t ↔ t % p = first p a := by
  rw [← Nat.modEq_zero_iff_dvd]
  change _ ↔ t ≡ opp p a [MOD p]
  exact ⟨fun h => Nat.ModEq.add_left_cancel' _ (h.trans (flip hp a).symm),
    fun h => (h.add_left a).trans (flip hp a)⟩

theorem paired.large (h : paired p Q a b c d) (hp : 3 ≤ p) (hq : p ≤ Q) :
    Q * a ≡ Q * c [MOD p] := by
  have pos : 0 < p := by omega
  let x := first p (Q*a)
  have sx : x < p := Nat.mod_lt _ pos
  obtain ⟨y, ly, nb, nd⟩ : ∃ y : ℕ, y < p ∧ y ≠ first p (Q*b) ∧ y ≠ first p (Q*d) := by
    by_cases z : 0 ≠ first p (Q*b) ∧ 0 ≠ first p (Q*d)
    · exact ⟨0, pos, z⟩
    by_cases w : 1 ≠ first p (Q*b) ∧ 1 ≠ first p (Q*d)
    · exact ⟨1, by omega, w⟩
    exact ⟨2, by omega, by omega⟩
  have e := h.one (by omega) (x:=x) (y:=y) (by omega) (by omega)
    (by rwa [first_hit pos, Nat.mod_eq_of_lt ly]) (by rwa [first_hit pos, Nat.mod_eq_of_lt ly])
  have w : p ∣ Q*a+x := by rw [first_hit pos, Nat.mod_eq_of_lt sx]
  exact Nat.ModEq.add_right_cancel' x ((Nat.modEq_zero_iff_dvd.mpr w).trans
    (Nat.modEq_zero_iff_dvd.mpr (e.mp w)).symm)

theorem scaled_dvd {a t : ℕ} (w : p ∣ Q * a + t) : g p Q ∣ t :=
  (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right p Q) a)).mp
    (dvd_trans (Nat.gcd_dvd_left p Q) w)

theorem paired.small (h : paired p Q a b c d) (hq : 1 < Q) (hg : 1 < g p Q) :
    ∀ x < Q, p ∣ Q * a + x ↔ p ∣ Q * c + x := by
  have e (a : ℕ) (w : p ∣ Q*a+1) : False :=
    (Nat.not_le_of_gt hg) (Nat.le_of_dvd (by decide : 0 < 1) (scaled_dvd w))
  exact fun _ hx => h.one hq hx hq (e b) (e d)

end MarkerWindows
