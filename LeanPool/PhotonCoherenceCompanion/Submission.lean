/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

meta import LeanPoolLinters.Challenge

public import LeanPool.PhotonCoherenceCompanion.Basic
public import LeanPool.PhotonCoherenceCompanion.Identifiability
public import LeanPool.PhotonCoherenceCompanion.Interpolation
public import LeanPool.PhotonCoherenceCompanion.Rank
public import LeanPool.PhotonCoherenceCompanion.Spectral

namespace LeanPool.PhotonCoherenceCompanion

challenge_pair

theorem spectral_cap_purity_le :
    ∀ {w : Nat -> Rat} {n : Nat} {cap : Rat}
    (_hw : ∀ i, i < n -> 0 <= w i)
    (_hcap : ∀ i, i < n -> w i <= cap),
    purity w n <= cap * mass w n
      ∧ (mass w n = 1 -> purity w n <= cap)
    := LeanPool.PhotonCoherenceCompanion.spectral_cap_purity_le

theorem mass_one_purity_le_one :
    ∀ {w : Nat -> Rat} {n : Nat}
    (_hw : ∀ i, i < n -> 0 <= w i)
    (_hmass : mass w n = 1),
    purity w n <= 1
    := LeanPool.PhotonCoherenceCompanion.mass_one_purity_le_one

theorem mass_one_purity_eq_one_iff :
    ∀ {w : Nat -> Rat} {n : Nat}
    (_hw : ∀ i, i < n -> 0 <= w i)
    (_hmass : mass w n = 1),
    purity w n = 1
      ↔ ∀ i, i < n -> w i = 0 ∨ w i = 1
    := LeanPool.PhotonCoherenceCompanion.mass_one_purity_eq_one_iff

theorem coherence_floor_of_linear_sum :
    ∀ (c : Nat -> Rat) (n : Nat),
    coherenceSum c n * coherenceSum c n
      <= (n : Rat) * coherenceSq c n
    := LeanPool.PhotonCoherenceCompanion.coherence_floor_of_linear_sum

theorem purity_floor_mass_one :
    ∀ {w : Nat -> Rat} {n : Nat}
    (_hmass : mass w n = 1),
    1 <= (n : Rat) * purity w n
    := LeanPool.PhotonCoherenceCompanion.purity_floor_mass_one

theorem equal_packet_equality_floor :
    ∀ (a : Rat) (n : Nat),
    coherenceSum (fun _ => a) n
        * coherenceSum (fun _ => a) n
      = (n : Rat) * coherenceSq (fun _ => a) n
    ∧ coherenceSq (fun _ => a) n = (n : Rat) * (a * a)
    ∧ coherenceSum (fun _ => a) n = (n : Rat) * a
    := LeanPool.PhotonCoherenceCompanion.equal_packet_equality_floor

theorem rank_truncation_gap_eq_tail :
    ∀ (c : Nat -> Rat) (r n : Nat),
    coherenceSq c n
      = coherenceSq (truncPacket c r) n
        + truncationGap c r n
    := LeanPool.PhotonCoherenceCompanion.rank_truncation_gap_eq_tail

theorem truncation_gap_pos_iff :
    ∀ {c : Nat -> Rat} {r n : Nat},
    0 < truncationGap c r n
      ↔ ∃ i, r <= i ∧ i < n ∧ c i ≠ 0
    := LeanPool.PhotonCoherenceCompanion.truncation_gap_pos_iff

theorem truncation_gap_antitone :
    ∀ {c : Nat -> Rat} {r s n : Nat} (_hrs : r <= s),
    truncationGap c s n <= truncationGap c r n
      ∧ coherenceSq (truncPacket c r) n
        <= coherenceSq (truncPacket c s) n
    := LeanPool.PhotonCoherenceCompanion.truncation_gap_antitone

theorem rank_capture_floor :
    ∀ {c : Nat -> Rat} {r n : Nat}
    (_hrn : r <= n)
    (_hgap : truncationGap c r n = 0),
    coherenceSum c n * coherenceSum c n
      <= (r : Rat) * coherenceSq c n
    := LeanPool.PhotonCoherenceCompanion.rank_capture_floor

theorem budget_monotone :
    ∀ {c : Nat -> Rat} {n r : Nat}
    {budget budget' : Rat}
    (_h : WithinBudget c n budget),
    (budget <= budget' -> WithinBudget c n budget')
      ∧ WithinBudget (truncPacket c r) n budget
    := LeanPool.PhotonCoherenceCompanion.budget_monotone

theorem budget_extension_obstruction :
    ∀ {c : Nat -> Rat} {n : Nat} {budget : Rat}
    (_h : budget < coherenceSq c n),
    ∀ m, n <= m -> budget < coherenceSq c m
    := LeanPool.PhotonCoherenceCompanion.budget_extension_obstruction

theorem interpolation_coherence_convex :
    ∀ {a b : Nat -> Rat} {t : Rat} {n : Nat}
    (_ht0 : 0 <= t) (_ht1 : t <= 1),
    coherenceSq (mixPacket a b t) n
      <= (1 - t) * coherenceSq a n
        + t * coherenceSq b n
    := LeanPool.PhotonCoherenceCompanion.interpolation_coherence_convex

theorem identifiability_counterexample :
    (∃ a b : Nat -> Rat,
      mass a 2 = mass b 2 ∧ purity a 2 = purity b 2
        ∧ coherenceSum a 2 = coherenceSum b 2
        ∧ coherenceSq a 2 = coherenceSq b 2
        ∧ a 0 ≠ b 0)
    ∧ (∃ c d : Nat -> Rat,
      coherenceSq c 2 = coherenceSq d 2
        ∧ coherenceSum c 2 ≠ coherenceSum d 2)
    := LeanPool.PhotonCoherenceCompanion.identifiability_counterexample

theorem capstone_finite_coherence_floor :
    ∀ {w c a b : Nat -> Rat} {n r : Nat}
    {t budget : Rat}
    (_hw : ∀ i, i < n -> 0 <= w i)
    (_hmass : mass w n = 1)
    (_ht0 : 0 <= t) (_ht1 : t <= 1)
    (_ha : WithinBudget a n budget)
    (_hb : WithinBudget b n budget),
    (1 <= (n : Rat) * purity w n ∧ purity w n <= 1)
    ∧ coherenceSq c n
        = coherenceSq (truncPacket c r) n
          + truncationGap c r n
    ∧ WithinBudget (mixPacket a b t) n budget
    ∧ (budget < coherenceSq c n ->
        ∀ m, n <= m -> budget < coherenceSq c m)
    ∧ (∀ x : Rat,
        coherenceSum (fun _ => x) n
            * coherenceSum (fun _ => x) n
          = (n : Rat) * coherenceSq (fun _ => x) n)
    := LeanPool.PhotonCoherenceCompanion.capstone_finite_coherence_floor

end LeanPool.PhotonCoherenceCompanion
