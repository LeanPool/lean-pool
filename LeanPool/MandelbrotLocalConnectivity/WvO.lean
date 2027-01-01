/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdH

/-!
# Waves, VII: the sides in the form of the two cases

* `Nst.cut`: the first levels of a nest; `bsh_sub_fill`: the bushes are in the filled set;
  `dvd_s0`: `q` divides `s₀ q`;
* **`case_sides`**: `obstSide` gives the hypotheses on `X₂`, `X₃` in `Case1` (`s = s₀ q`) and,
  with `s = 1`, `j = 0`, on `X₂` in `Case2` (`case_two`).
-/

public section

open Set

namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- the first `N` levels of a nest -/
lemma nst_cut {c : ℂ} {N N' : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
    (S : Nst c N' n t t' y y' K) (h0 : 1 ≤ N) (h : N ≤ N') : Nst c N n t t' y y' K :=
  ⟨h0, S.zero, fun k hk => S.lt k (by omega), fun k hk => S.dvd k (by omega), fun k h1 h2 =>
    S.lv k h1 (by omega), fun k h1 h2 => S.sat k h1 (by omega), fun k hk =>
    S.per k (by omega)⟩

lemma dvd_s0 (q : ℕ) : q ∣ Wd.s0 q := Dvd.intro _ rfl

/-- the bushes are in the filled Julia set -/
lemma bsh_sub_fill {c y y' : ℂ} {m : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c m t t' y y' K)
    (p i : ℕ) : Bsh c p m i ⊆ fill c := by
  intro z hz
  simp only [Bsh, mem_iUnion] at hz
  obtain ⟨k, -, w, hw, rfl⟩ := hz
  rw [L.kn] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact L.dyn.mem_iter (L.dyn.mem_iter (L.I.sub hu) _) _

end MLC.Wv
