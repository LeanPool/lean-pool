/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block198.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block198.Representatives0000.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/


@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block198.Representatives0000


open EN.Certificate.ReplayGluingRows.Block198

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 0)
    [(EN.Certificate.SharedKeys.v01437, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
      (EN.Certificate.SharedKeys.v02263, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 1. -/
noncomputable def representative1 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 1)
    [(EN.Certificate.SharedKeys.v01398, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
      (EN.Certificate.SharedKeys.v02184, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 2. -/
noncomputable def representative2 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 2)
    [(EN.Certificate.SharedKeys.v01361, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v02131, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 3. -/
noncomputable def representative3 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 3)
    [(EN.Certificate.SharedKeys.v02535, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩),
      (EN.Certificate.SharedKeys.v02739, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 4. -/
noncomputable def representative4 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 4)
    [(EN.Certificate.SharedKeys.v02546, ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩),
      (EN.Certificate.SharedKeys.v02752, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 5. -/
noncomputable def representative5 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 5)
    [(EN.Certificate.SharedKeys.v02542, ⟨#[3, 4, 1, 0, 2], #[3, 2, 4, 0, 1]⟩),
      (EN.Certificate.SharedKeys.v02676, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 6. -/
noncomputable def representative6 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 6)
    [(EN.Certificate.SharedKeys.v02699, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v03003, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 7. -/
noncomputable def representative7 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 7)
    [(EN.Certificate.SharedKeys.v02757, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v03077, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 8. -/
noncomputable def representative8 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 8)
    [(EN.Certificate.SharedKeys.v02610, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v02906, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 9. -/
noncomputable def representative9 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 0) (blockIndex 9)
    [(EN.Certificate.SharedKeys.v02754, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v02980, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 10. -/
noncomputable def representative10 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 1)
    [(EN.Certificate.SharedKeys.v01379, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
      (EN.Certificate.SharedKeys.v02152, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 11. -/
noncomputable def representative11 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 2)
    [(EN.Certificate.SharedKeys.v01319, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v02068, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 12. -/
noncomputable def representative12 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 3)
    [(EN.Certificate.SharedKeys.v02546, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩),
      (EN.Certificate.SharedKeys.v02752, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 13. -/
noncomputable def representative13 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 4)
    [(EN.Certificate.SharedKeys.v02521, ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩),
      (EN.Certificate.SharedKeys.v02773, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 14. -/
noncomputable def representative14 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 5)
    [(EN.Certificate.SharedKeys.v02530, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩),
      (EN.Certificate.SharedKeys.v02697, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 15. -/
noncomputable def representative15 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 6)
    [(EN.Certificate.SharedKeys.v02678, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v02982, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 16. -/
noncomputable def representative16 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 7)
    [(EN.Certificate.SharedKeys.v02723, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v03058, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 17. -/
noncomputable def representative17 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 8)
    [(EN.Certificate.SharedKeys.v02592, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v02885, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 18. -/
noncomputable def representative18 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 1) (blockIndex 9)
    [(EN.Certificate.SharedKeys.v02741, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v03001, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 19. -/
noncomputable def representative19 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 2)
    [(EN.Certificate.SharedKeys.v01300, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
      (EN.Certificate.SharedKeys.v02052, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 20. -/
noncomputable def representative20 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 3)
    [(EN.Certificate.SharedKeys.v02542, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v02676, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 21. -/
noncomputable def representative21 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 4)
    [(EN.Certificate.SharedKeys.v02530, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v02697, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 22. -/
noncomputable def representative22 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 5)
    [(EN.Certificate.SharedKeys.v02540, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩),
      (EN.Certificate.SharedKeys.v02663, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 23. -/
noncomputable def representative23 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 6)
    [(EN.Certificate.SharedKeys.v02665, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
      (EN.Certificate.SharedKeys.v02961, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 24. -/
noncomputable def representative24 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 7)
    [(EN.Certificate.SharedKeys.v02647, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v03037, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 25. -/
noncomputable def representative25 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 8)
    [(EN.Certificate.SharedKeys.v02571, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v02864, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 26. -/
noncomputable def representative26 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 2) (blockIndex 9)
    [(EN.Certificate.SharedKeys.v02681, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
      (EN.Certificate.SharedKeys.v02959, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 27. -/
noncomputable def representative27 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 6) (blockIndex 6)
    [(EN.Certificate.SharedKeys.v03235, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03481, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 28. -/
noncomputable def representative28 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 6) (blockIndex 7)
    [(EN.Certificate.SharedKeys.v03247, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03493, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 29. -/
noncomputable def representative29 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 6) (blockIndex 8)
    [(EN.Certificate.SharedKeys.v03177, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03423, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 30. -/
noncomputable def representative30 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 7) (blockIndex 7)
    [(EN.Certificate.SharedKeys.v03263, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03509, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 31. -/
noncomputable def representative31 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 7) (blockIndex 8)
    [(EN.Certificate.SharedKeys.v03198, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03444, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block198.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block198.Representatives0032


open EN.Certificate.ReplayGluingRows.Block198

/-- The checked representative for flag-pair orbit 32. -/
noncomputable def representative32 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 8) (blockIndex 8)
    [(EN.Certificate.SharedKeys.v03148, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03394, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩)] (by checked_rfl)

/-- The checked representative for flag-pair orbit 33. -/
noncomputable def representative33 : VerifiedFlagAction.Representative block root flagsPresent :=
  treeProgramRepresentative block root rootTree flagsPresent (blockIndex 8) (blockIndex 9)
    [(EN.Certificate.SharedKeys.v03164, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩),
      (EN.Certificate.SharedKeys.v03410, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩)] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block198.Representatives0032
end
