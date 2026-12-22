/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block001
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block003
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block004
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block005
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block006
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block009
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block011
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block012
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block013
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block014
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block015
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block016
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block017
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block018
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block019
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block020
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block021
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block022
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block023
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block024
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block025
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block026
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block027
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block028
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block029
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block030
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block031
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block032
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block033
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block037
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block038
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block039

/-! Check the canonical support of the coefficient rows for block 0. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block000 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block001



open EN.Certificate.ReplayVerifiedBlock.Block001

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block001.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block001

namespace EN.Certificate.ReplayCertifiedSupport.Block003



open EN.Certificate.ReplayVerifiedBlock.Block003

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block003.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block003

namespace EN.Certificate.ReplayCertifiedSupport.Block004



open EN.Certificate.ReplayVerifiedBlock.Block004

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block004.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block004

namespace EN.Certificate.ReplayCertifiedSupport.Block005



open EN.Certificate.ReplayVerifiedBlock.Block005

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block005.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block005

namespace EN.Certificate.ReplayCertifiedSupport.Block006



open EN.Certificate.ReplayVerifiedBlock.Block006

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block006.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block006
end

/- EN.Certificate.ReplayCertifiedSupport.Block008 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block009



open EN.Certificate.ReplayVerifiedBlock.Block009

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block009.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block009

namespace EN.Certificate.ReplayCertifiedSupport.Block011



open EN.Certificate.ReplayVerifiedBlock.Block011

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block011.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block011

namespace EN.Certificate.ReplayCertifiedSupport.Block012



open EN.Certificate.ReplayVerifiedBlock.Block012

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block012.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block012

namespace EN.Certificate.ReplayCertifiedSupport.Block013



open EN.Certificate.ReplayVerifiedBlock.Block013

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block013.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block013

namespace EN.Certificate.ReplayCertifiedSupport.Block014



open EN.Certificate.ReplayVerifiedBlock.Block014

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block014.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block014

namespace EN.Certificate.ReplayCertifiedSupport.Block015



open EN.Certificate.ReplayVerifiedBlock.Block015

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block015.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block015
end

/- EN.Certificate.ReplayCertifiedSupport.Block016 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block016



open EN.Certificate.ReplayVerifiedBlock.Block016

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block016.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block016

namespace EN.Certificate.ReplayCertifiedSupport.Block017



open EN.Certificate.ReplayVerifiedBlock.Block017

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block017.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block017

namespace EN.Certificate.ReplayCertifiedSupport.Block018



open EN.Certificate.ReplayVerifiedBlock.Block018

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block018.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block018

namespace EN.Certificate.ReplayCertifiedSupport.Block019



open EN.Certificate.ReplayVerifiedBlock.Block019

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block019.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block019

namespace EN.Certificate.ReplayCertifiedSupport.Block020



open EN.Certificate.ReplayVerifiedBlock.Block020

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block020.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block020

namespace EN.Certificate.ReplayCertifiedSupport.Block021



open EN.Certificate.ReplayVerifiedBlock.Block021

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block021.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block021

namespace EN.Certificate.ReplayCertifiedSupport.Block022



open EN.Certificate.ReplayVerifiedBlock.Block022

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block022.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block022

namespace EN.Certificate.ReplayCertifiedSupport.Block023



open EN.Certificate.ReplayVerifiedBlock.Block023

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block023.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block023
end

/- EN.Certificate.ReplayCertifiedSupport.Block024 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block024



open EN.Certificate.ReplayVerifiedBlock.Block024

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block024.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block024

namespace EN.Certificate.ReplayCertifiedSupport.Block025



open EN.Certificate.ReplayVerifiedBlock.Block025

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block025.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block025

namespace EN.Certificate.ReplayCertifiedSupport.Block026



open EN.Certificate.ReplayVerifiedBlock.Block026

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block026.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block026

namespace EN.Certificate.ReplayCertifiedSupport.Block027



open EN.Certificate.ReplayVerifiedBlock.Block027

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block027.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block027

namespace EN.Certificate.ReplayCertifiedSupport.Block028



open EN.Certificate.ReplayVerifiedBlock.Block028

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block028.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block028

namespace EN.Certificate.ReplayCertifiedSupport.Block029



open EN.Certificate.ReplayVerifiedBlock.Block029

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block029.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block029

namespace EN.Certificate.ReplayCertifiedSupport.Block030



open EN.Certificate.ReplayVerifiedBlock.Block030

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block030.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block030

namespace EN.Certificate.ReplayCertifiedSupport.Block031



open EN.Certificate.ReplayVerifiedBlock.Block031

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block031.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block031
end

/- EN.Certificate.ReplayCertifiedSupport.Block032 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block032



open EN.Certificate.ReplayVerifiedBlock.Block032

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block032.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block032

namespace EN.Certificate.ReplayCertifiedSupport.Block033



open EN.Certificate.ReplayVerifiedBlock.Block033

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block033.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block033

namespace EN.Certificate.ReplayCertifiedSupport.Block037



open EN.Certificate.ReplayVerifiedBlock.Block037

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block037.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block037

namespace EN.Certificate.ReplayCertifiedSupport.Block038



open EN.Certificate.ReplayVerifiedBlock.Block038

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block038.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block038

namespace EN.Certificate.ReplayCertifiedSupport.Block039



open EN.Certificate.ReplayVerifiedBlock.Block039

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block039.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block039
end
