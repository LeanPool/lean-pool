/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapAction
public import LeanPool.EffectiveBGT.GapInvariant
public import LeanPool.EffectiveBGT.GapLength
public import LeanPool.EffectiveBGT.GapPacking

/-! The qualitative lifting step and the one-scale theorem on the discrete radii. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {g : G} {S B : Finset G}
variable {u L r : ℕ}

theorem slow_lift (b : Alphabet B) (norm : g ∈ Subgroup.normalizer (gen B)) (v : Virtual (gen B))
    (rank : PowerRank (gen B) r) (slow : Slow B g (16 ^ r)) :
    Virtual (extendBy (gen B) g) := by
  have := gen_fg B
  obtain ⟨N, sub, fi, nil, n⟩ := invariant_virtual v norm
  have := fi.fg sub
  obtain ⟨k, unip⟩ := Characters.unipotent b n sub fi rank slow
  obtain ⟨t, ht, good⟩ := Characters.power_nilpotent n nil (Nat.factorial_pos _) unip
  have cov : Covers (extendBy N (g ^ t)) (gen B) := fi.mono (base_le _ _)
  exact ⟨_, extend_le (sub.trans (base_le _ _)) ((extendBy (gen B) g).pow_mem (extension_mem _ _)
      _),
    cov.cyclic norm ht (extension_mem _ _), good⟩


theorem cyclic_lift (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u) :
    CyclicLift S u L := by
  intro Y ys g gs norm rank v
  obtain ⟨B, b, e, slow⟩ := adapted_generators h s vol ys gs norm
  rw [← e] at norm rank v ⊢
  exact slow_lift b norm v rank slow

/-- The discrete form of the absolute one-scale growth gap. No generation
of the entire ambient group is needed. -/
theorem discrete_gap (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u) :
    PowerRank (gen S) (u ^ 4) ∧ Virtual (gen S) := by
  obtain ⟨n, hn, chain⟩ := short_series h s vol
  obtain ⟨rank, v⟩ := chain.lift h s vol (cyclic_lift h s vol) hn
  exact ⟨rank.mono (series_rank_bound h.big hn), v⟩

theorem discrete_generated (h : Scale u L) (s : Alphabet S) (top : gen S = ⊤)
    (vol : (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  obtain ⟨H, _, fi, nil⟩ := (discrete_gap h s vol).2
  rw [top] at fi
  exact ⟨H, fi.finiteIndex, nil⟩

end BGT.Gap
