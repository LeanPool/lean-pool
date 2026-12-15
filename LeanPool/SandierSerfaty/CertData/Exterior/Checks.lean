/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Exterior.Data
public import LeanPool.SandierSerfaty.Certificate.Query.Const
import LeanPool.SandierSerfaty.Certificate.Assemble.Lists

/-!
# The λ enclosure and the exterior test A6 (kernel shard)

The coarse quadrature is replayed in segments of eight terms, with kernel-checked partial sums.
The exterior test then checks the literal enclosure.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

private def coarseX₀ : IV 128 := IV.divPow2 dLit.r0 1

private def sumSegment (start : Nat) (initial : Option (IV 128)) : Nat → Option (IV 128)
  | 0 => initial
  | k + 1 =>
    match sumSegment start initial k, phiTerm iTbl dLit.p2 coarseX₀ 64 lamRad (start + k) with
    | some a, some b => some (IV.add a b)
    | _, _ => none

private theorem sum_split (start count : Nat) :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad (start + count) =
      sumSegment start (phiSum iTbl dLit.p2 coarseX₀ 64 lamRad start) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    exact congrArg (fun accumulated =>
      match accumulated, phiTerm iTbl dLit.p2 coarseX₀ 64 lamRad (start + count) with
      | some a, some b => some (IV.add a b)
      | _, _ => none) ih

private theorem sum_8 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 8 = some ⟨⟨true, 91746570800124041848451318325761013232⟩,
      ⟨true, 91291616148415099736941835188538499558⟩⟩ := by
  rw [show 8 = 0 + 8 by rfl, sum_split]
  apply optEqB_sound
  decide +kernel

private theorem sum_16 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 16 = some ⟨⟨true, 183104613658158293518118887847380193594⟩,
      ⟨true, 182113541268491605911642654671643320407⟩⟩ := by
  rw [show 16 = 8 + 8 by rfl, sum_split, sum_8]
  apply optEqB_sound
  decide +kernel

private theorem sum_24 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 24 = some ⟨⟨true, 273706316210186141172731298461325485786⟩,
      ⟨true, 272102672381760502251496937374768643083⟩⟩ := by
  rw [show 24 = 16 + 8 by rfl, sum_split, sum_16]
  apply optEqB_sound
  decide +kernel

private theorem sum_32 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 32 = some ⟨⟨true, 363306743724763900968153309324557562950⟩,
      ⟨true, 361017808862196228704969216881206741612⟩⟩ := by
  rw [show 32 = 24 + 8 by rfl, sum_split, sum_24]
  apply optEqB_sound
  decide +kernel

private theorem sum_40 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 40 = some ⟨⟨true, 451827873409138909915588985156629204462⟩,
      ⟨true, 448782875222052802416253358129082073261⟩⟩ := by
  rw [show 40 = 32 + 8 by rfl, sum_split, sum_32]
  apply optEqB_sound
  decide +kernel

private theorem sum_48 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 48 = some ⟨⟨true, 539404462308093471932824808406224370039⟩,
      ⟨true, 535522269913843714395646984861078483553⟩⟩ := by
  rw [show 48 = 40 + 8 by rfl, sum_split, sum_40]
  apply optEqB_sound
  decide +kernel

private theorem sum_56 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 56 = some ⟨⟨true, 626396120132892057106426688687969113396⟩,
      ⟨true, 621586560146182137669678043839458217372⟩⟩ := by
  rw [show 56 = 48 + 8 by rfl, sum_split, sum_48]
  apply optEqB_sound
  decide +kernel

private theorem sum_64 :
    phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 64 = some ⟨⟨true, 713412639440707679484296150024176454309⟩,
      ⟨true, 707571405663336035651199885201888262044⟩⟩ := by
  rw [show 64 = 56 + 8 by rfl, sum_split, sum_56]
  apply optEqB_sound
  decide +kernel

/-- The `λ` quadrature returns the literal enclosure. -/
theorem lam_ok : optEqB (lamEnc iTbl dLit 64 lamRad) lamLit = true := by
  unfold lamEnc
  change optEqB (lamDiv coarseX₀ (phiSum iTbl dLit.p2 coarseX₀ 64 lamRad 64)) lamLit = true
  rw [sum_64]
  decide +kernel

/-- The exterior test A6 on the node tuples at `l` (node `3848`) and `R₀` (node `2016`). -/
theorem a6_ok : a6Check dLit.pi dLit.r0 (IV.addRad (ntAt 3847).f0 lamRad) (IV.addRad (ntAt 2015).f0
  lamRad)
    (IV.addRad (ntAt 2015).e0 lamRad) (IV.addRad (basis dLit 5 (knotIV dLit 6)).bsum.c0 lamRad)
      lamLit = true := by
  decide +kernel

end SandierSerfaty.CertData
