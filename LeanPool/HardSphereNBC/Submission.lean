/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HardSphereNBC.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_result :
    ∀ {k d : ℕ} (hk : 2 ≤ k),
      let _ : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)⟩
      (k.factorial : ℝ) * |HsVirial.hardSphereBk (k := k) (d := d)| =
        ∑ T ∈ HsVirial.treeUniverse (V := Fin k),
          HsVirial.hardSphereNBCVolumeFlat (k := k) (d := d) T :=
  _root_.PalomarHS.main_result

public theorem problem_nbc_region_real_volume_le_fork_factor :
    ∀ {k : ℕ} [NeZero k] {T : Finset (Sym2 (Fin k))},
      Membership.mem (γ := Finset (Finset (Sym2 (Fin k)))) HsVirial.treeUniverse T →
        HsVirial.hardSphereNBCVolume (d := 3) T ≤
          (17 / 32) ^ HsVirial.hardSphereNu T * HsVirial.hardSphereKappa ^ (k - 1) :=
  _root_.PalomarHS.nbc_region_real_volume_le_fork_factor
