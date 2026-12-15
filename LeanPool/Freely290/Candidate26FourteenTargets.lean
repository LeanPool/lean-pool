/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenCore

/-! # Candidate 26 fourteen targets

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 fourteen target cross 0 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross0 : Array (Fin 3 → ℤ) :=
  #[![-2, -6, -8], ![-7, -2, 0], ![-7, -3, 2], ![-6, -4, -2], ![-7, -1, -1], ![-6, 0, -6],
    ![-6, -6, 4], ![-7, -3, 3], ![-6, -6, 5], ![0, -4, -12], ![-6, -6, 6], ![-5, -1, -8],
    ![-7, -2, 1], ![-7, 0, -1], ![-7, -3, 4], ![-7, -3, 5], ![-7, -1, 0], ![-6, -2, -4],
    ![-5, -3, -6], ![-5, -6, -1], ![-5, -5, -3], ![-7, -2, 2], ![-2, -2, -12],
    ![-7, 0, 0], ![-4, -8, 2], ![-7, -1, 1], ![-7, -2, 3], ![-6, -5, 2], ![-7, -2, 4],
    ![-5, 0, -8], ![-7, 0, 1], ![-7, -1, 2]]

/-- The candidate 26 fourteen target cross 1 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross1 : Array (Fin 3 → ℤ) :=
  #[![0, -10, 4], ![-5, -6, 0], ![-5, -4, -4], ![-6, -5, 3], ![-6, -4, 0], ![-7, -1, 3],
    ![-7, 0, 2], ![-7, -1, 4], ![-3, -1, -11], ![-7, 0, 3], ![-6, -5, 4], ![-4, -8, 4],
    ![-6, -5, 5], ![-5, -2, -6], ![-3, -8, 0], ![-4, -8, 6], ![-6, -4, 1], ![-6, -3, -1],
    ![-6, 0, -4], ![-3, -3, -9], ![0, -8, -4], ![-6, -2, -2], ![-6, -1, -3],
    ![-5, -4, -3], ![-6, -4, 2], ![-5, -5, -1], ![-5, -6, 2], ![-3, -8, 1], ![0, -7, -6],
    ![-4, -6, -2], ![-4, -5, -4], ![-6, -3, 0]]

/-- The candidate 26 fourteen target cross 2 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross2 : Array (Fin 3 → ℤ) :=
  #[![-3, -7, -2], ![-6, -4, 3], ![-5, -3, -4], ![-6, 0, -3], ![-6, -4, 4], ![-6, -4, 5],
    ![-6, -2, -1], ![-2, 0, -12], ![-6, -1, -2], ![-5, -6, 4], ![-6, -3, 1], ![-5, -6, 5],
    ![-5, -4, -2], ![-4, -6, -1], ![-4, -1, -8], ![-3, -2, -9], ![-5, 0, -6],
    ![-6, -3, 2], ![-6, 0, -2], ![-6, -2, 0], ![-4, -5, -3], ![-4, -2, -7], ![-1, -9, 5],
    ![-6, -1, -1], ![-3, -8, 5], ![-6, -3, 3], ![-6, -3, 4], ![-2, -4, -8], ![-5, -2, -4],
    ![-6, -2, 1], ![-4, -6, 0], ![-6, 0, -1]]

/-- The candidate 26 fourteen target cross 3 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross3 : Array (Fin 3 → ℤ) :=
  #[![-5, -5, 2], ![-4, 0, -8], ![-6, -1, 0], ![-4, -4, -4], ![-6, -2, 2], ![-5, -5, 3],
    ![-6, -2, 3], ![-6, 0, 0], ![-6, -2, 4], ![-6, -1, 1], ![-2, 0, -11], ![-5, -4, 0],
    ![-5, -5, 4], ![-5, -5, 5], ![-3, -7, 1], ![-4, -2, -6], ![-6, -1, 2], ![-6, 0, 1],
    ![-6, -1, 3], ![0, -4, -9], ![-6, 0, 2], ![-4, -6, 2], ![-6, 0, 3], ![-5, -4, 1],
    ![0, -8, 0], ![-4, -5, -1], ![-4, -4, -3], ![-5, -3, -1], ![-4, 0, -7], ![-5, 0, -4],
    ![-5, -4, 2], ![-3, -7, 3]]

/-- The candidate 26 fourteen target cross 4 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross4 : Array (Fin 3 → ℤ) :=
  #[![-4, -6, 4], ![-5, -2, -2], ![-4, -6, 5], ![-5, -1, -3], ![0, 0, -12], ![-4, -3, -4],
    ![-5, -4, 3], ![-4, -1, -6], ![-5, -3, 0], ![-5, -4, 4], ![-3, -5, -3], ![0, -8, 2],
    ![-3, -3, -6], ![-4, -4, -2], ![-3, -2, -7], ![-5, 0, -3], ![0, -8, 4], ![-5, -2, -1],
    ![-5, -3, 1], ![0, -4, -8], ![-5, -1, -2], ![-4, 0, -6], ![-2, -6, -2], ![-5, -3, 2],
    ![-3, -4, -4], ![-4, -5, 2], ![-5, -2, 0], ![-5, 0, -2], ![-5, -3, 3], ![-4, -2, -4],
    ![-5, -3, 4], ![-5, -1, -1]]

/-- The candidate 26 fourteen target cross 5 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross5 : Array (Fin 3 → ℤ) :=
  #[![-4, -5, 3], ![-1, -6, -3], ![-4, -5, 4], ![-5, -2, 1], ![-3, -2, -6], ![-5, 0, -1],
    ![-4, -4, 0], ![-5, -1, 0], ![-5, -2, 2], ![-3, -5, -1], ![-5, -2, 3], ![-3, -4, -3],
    ![-5, 0, 0], ![-5, -1, 1], ![-4, -4, 1], ![-3, 0, -7], ![0, -7, 1], ![-2, -6, 0],
    ![-5, -1, 2], ![-5, 0, 1], ![-5, -1, 3], ![-4, -3, -1], ![-5, 0, 2], ![-3, -3, -4],
    ![-4, -4, 2], ![-3, -1, -6], ![-4, 0, -4], ![-4, -4, 3], ![-3, -4, -2], ![-4, -4, 4],
    ![-4, -2, -2], ![-1, -6, -1]]

/-- The candidate 26 fourteen target cross 6 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross6 : Array (Fin 3 → ℤ) :=
  #[![-4, -1, -3], ![-2, -4, -4], ![-4, -3, 0], ![-2, 0, -8], ![-2, -6, 2], ![-3, -5, 2],
    ![-3, 0, -6], ![-2, -6, 4], ![-4, -3, 1], ![-4, 0, -3], ![-4, -2, -1], ![-3, -5, 3],
    ![-3, -5, 4], ![-4, -1, -2], ![-2, -2, -6], ![-4, -3, 2], ![-3, -2, -4], ![-4, -3, 3],
    ![-2, -4, -3], ![-4, -2, 0], ![-1, -2, -7], ![-3, -4, 0], ![-4, 0, -2], ![0, -5, -3],
    ![-1, -6, 2], ![-4, -1, -1], ![-2, 0, -7], ![-4, -2, 1], ![-3, -4, 1], ![-2, -3, -4],
    ![-4, -2, 2], ![-4, 0, -1]]

/-- The candidate 26 fourteen target cross 7 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross7 : Array (Fin 3 → ℤ) :=
  #[![-4, -2, 3], ![-4, -1, 0], ![-2, -4, -2], ![-2, -1, -6], ![-3, -4, 2], ![0, -1, -8],
    ![-3, -3, -1], ![-3, -4, 3], ![-4, -1, 1], ![-4, 0, 0], ![-4, -1, 2], ![0, -4, -4],
    ![-4, 0, 1], ![-3, 0, -4], ![-4, 0, 2], ![-3, -2, -2], ![-3, -3, 0], ![-2, 0, -6],
    ![-3, -1, -3], ![0, 0, -8], ![-2, -2, -4], ![-3, -3, 1], ![-1, 0, -7], ![-2, -4, 0],
    ![-1, -3, -4], ![-3, -2, -1], ![-3, 0, -3], ![-3, -3, 2], ![0, -2, -6], ![-3, -3, 3],
    ![-3, -1, -2], ![-1, -1, -6]]

/-- The candidate 26 fourteen target cross 8 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross8 : Array (Fin 3 → ℤ) :=
  #[![-2, -4, 1], ![0, -5, 2], ![-3, -2, 0], ![-2, -4, 2], ![-2, -4, 3], ![-3, 0, -2],
    ![0, -4, -2], ![-3, -1, -1], ![-3, -2, 1], ![-2, -3, -1], ![-3, -2, 2], ![-1, 0, -6],
    ![-3, 0, -1], ![-3, -1, 0], ![-1, -2, -4], ![-2, -3, 0], ![-2, 0, -4], ![-2, -2, -2],
    ![-3, -1, 1], ![-3, 0, 0], ![-3, -1, 2], ![-2, -1, -3], ![-3, 0, 1], ![-2, -3, 1],
    ![0, -4, 0], ![-2, -3, 2], ![0, 0, -6], ![0, -4, 1], ![-2, -2, -1], ![0, -4, 2],
    ![0, -2, -4], ![-2, 0, -3]]

/-- The candidate 26 fourteen target cross 9 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross9 : Array (Fin 3 → ℤ) :=
  #[![-1, -3, -1], ![-2, -1, -2], ![-2, -2, 0], ![-1, -3, 0], ![-2, -2, 1], ![-2, 0, -2],
    ![-2, -2, 2], ![-2, -1, -1], ![-1, -2, -2], ![-1, 0, -4], ![-1, -3, 1], ![-1, -3, 2],
    ![-1, -1, -3], ![-2, -1, 0], ![-2, 0, -1], ![-2, -1, 1], ![-1, -2, -1], ![-2, 0, 0],
    ![0, -2, -2], ![-2, 0, 1], ![-1, 0, -3], ![0, 0, -4], ![-1, -1, -2], ![-1, -2, 0],
    ![0, -1, -3], ![-1, -2, 1], ![0, -2, -1], ![-1, 0, -2], ![-1, -1, -1], ![0, -2, 0],
    ![0, 0, -3], ![0, -2, 1]]

/-- The candidate 26 fourteen target cross 10 data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross10 : Array (Fin 3 → ℤ) :=
  #[![0, -1, -2], ![-1, -1, 0], ![-1, 0, -1], ![-1, -1, 1], ![-1, 0, 0], ![0, -1, -1],
    ![0, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 0]]

/-- The candidate 26 fourteen target cross data used in the quadratic-form certificates. -/
def candidate26FourteenTargetCross (i : Fin 330) : Fin 3 → ℤ :=
  (if i.val < 160 then
    (if i.val < 64 then
      (if i.val < 32 then candidate26FourteenTargetCross0.getD (i.val - 0) 0
      else candidate26FourteenTargetCross1.getD (i.val - 32) 0)
    else
      (if i.val < 96 then candidate26FourteenTargetCross2.getD (i.val - 64) 0
      else
        (if i.val < 128 then candidate26FourteenTargetCross3.getD (i.val - 96) 0
        else candidate26FourteenTargetCross4.getD (i.val - 128) 0)))
  else
    (if i.val < 256 then
      (if i.val < 192 then candidate26FourteenTargetCross5.getD (i.val - 160) 0
      else
        (if i.val < 224 then candidate26FourteenTargetCross6.getD (i.val - 192) 0
        else candidate26FourteenTargetCross7.getD (i.val - 224) 0))
    else
      (if i.val < 288 then candidate26FourteenTargetCross8.getD (i.val - 256) 0
      else
        (if i.val < 320 then candidate26FourteenTargetCross9.getD (i.val - 288) 0
        else candidate26FourteenTargetCross10.getD (i.val - 320) 0))))

/-- The candidate 26 fourteen target data used in the quadratic-form certificates. -/
def candidate26FourteenTarget (i : Fin 330) : Matrix (Fin 4) (Fin 4) ℤ :=
  let c := candidate26FourteenTargetCross i
  ![![1, 0, -1, c 0], ![0, 2, -2, c 1], ![0, 0, 5, c 2], ![0, 0, 0, 14]]

/-- The supplied integer witnesses for candidate 26 fourteen. -/
abbrev Candidate26FourteenWitness :=
  Fin 330 × Matrix (Fin 4) (Fin 4) ℤ

/-- The candidate 26 fourteen lookup check table for finite certificate replay. -/
def candidate26FourteenLookupCheck (c : Candidate26FourteenCode)
    (w : Candidate26FourteenWitness) : Bool :=
  matrixChangeOfBasisCheck (candidate26FourteenMatrix c) (candidate26FourteenTarget w.1)
    w.2

end Freely290
