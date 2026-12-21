/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Hypermap.Quotient

/-!
# Hypermap Ext

Kepler.Graphs.StaticPeel.HypermapExt — Minimal `Hypermap.Part01` extension
  extracting `orbitMap_pow_inj` and `Hypermap.IsNoDoubleJoins` from
  `Hypermap.Part02` so `Fan`, `TameLp`, and `TextCapstone` have ZERO
  transitive imports of `Hypermap.Part02`.

  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

open Classical

namespace Kepler.Text

section PermWindow

variable {α : Type*} {p : Equiv.Perm α}

/-- Orbit-window power injectivity: `a < b < |orbit|` and `(p^a) x = (p^b) x` is impossible. -/
theorem orbitMap_pow_inj {s : Finset α} (hp : PermutesOn p s)
    {x : α} {a b : ℕ} (hab : a < b) (hb : b < (orbitMap p x).ncard)
    (h : (p ^ a) x = (p ^ b) x) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  have hfix : (p ^ m) x = x := by
    have h2 : (p ^ (a + m)) x = (p ^ a) x := h.symm
    exact Perm.pow_apply_eq_pow_apply_cancel p h2
  rcases Nat.lt_or_ge m (orbitMap p x).ncard with hlt | hge
  · have hinj := (injOrbit_iff_pairwise p x m).mp (hp.injOrbit_of_lt_ncard hlt)
    have h0m : (0 : ℕ) = m :=
      hinj 0 m (by omega) (by omega)
        (by show (p ^ 0) x = (p ^ m) x; simpa using hfix.symm)
    omega
  · omega

end PermWindow

namespace Hypermap

variable {α : Type*} [DecidableEq α]

/-- `hypermap.hl`:10647 `is_no_double_joins`. -/
def IsNoDoubleJoins (H : Hypermap α) : Prop :=
  ∀ u v : α, u ∈ H.darts → v ∈ H.node u → H.edgeMap v ∈ H.node (H.edgeMap u) → u = v

end Hypermap

end Kepler.Text
