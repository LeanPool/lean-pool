/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module

public import LeanPool.BrillNoetherGraphs.Utilities.Subdivision.ClosedRowProof.Tree

/-! The leaf witnesses for the genus-four atlas's row 096 certificate. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFourGeneratedRows.G4Row096

open Utilities

open MarkedGraphs.Certificate
open Utilities.Certificate
open Utilities.Certificate.ContractionForestCensusGeneral
open Utilities.Subdivision.ClosedRowProof

/-- Multiple-block leaf data for row 096: core divisor `[1, 0, 0, 0, 0, 1]`, 1 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def rw0 : RichWitness :=
  { divisorCore := [1, 0, 0, 0, 0, 1]
    chips := [(3, [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], 1)]
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          1, 0, 0, 0, 0, 0, 0, 0, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩]]
        headSlack := [0, 0, 0, 1, 0, 0, 0, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)], [], 1⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(6, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, ⟨1, [(11, 1)], [], 0⟩, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, -1, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
          []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 0, 0, 0, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0,
          0, -1], 1, 1⟩, ⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0,
          0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0,
          0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 1, 0, 0, 0, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(8, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1,
          [(11, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(6, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, ⟨1, [(11, 1)], [], 0⟩, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0,
          0, 0, -1], [0, -1, 0, 0, 1], []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 1], [0, 1, 0, 0,
          -1, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 1, 0, 0, 0, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 1)], [], 0⟩, ⟨1, [(9, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1,
          [(11, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(6, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, ⟨1, [(11, 1)], [], 0⟩, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0,
          0, 0, -1], [0, -1, 0, 0, 1], []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 1], [0, 1, 0, 0,
          -1, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 1, 0, 0, 0, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 1)], [], 0⟩, ⟨1, [(9, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1,
          [(11, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(6, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, ⟨1, [(11, 1)], [], 0⟩, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0,
          -1], [0, -1], []]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], 1, 1⟩, ⟨[0, 0,
          0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 1, 0, 0, 0, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)], [], 1⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(6, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, ⟨1, [(11, 1)], [], 0⟩, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          1, 0, 0, 0, 0, 0, 0, 0, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩]]
        headSlack := [0, 0, 0, 1, 0, 0, 0, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)], [], 1⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(6, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, ⟨1, [(11, 1)], [], 0⟩, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Single-block leaf data for row 096: core divisor `[1, 0, 0, 1, 0, 1]`, 0 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def w1 : Witness :=
  { divisorCore := [1, 0, 0, 1, 0, 1]
    chips := []
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, -1, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
          []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 0, 0, 0, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], 1, 1⟩],
          [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0,
          0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0,
          0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(12, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0,
          0, 0, -1], [0, -1, 0, 0, 1], []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 1, 0, 0, -1, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0,
          0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
          0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(12, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(9, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0,
          0, 0, -1], [0, -1, 0, 0, 1], []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 1, 0, 0, -1, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0,
          0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
          0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(12, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(9, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0,
          -1], [0, -1], []]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], 1, 1⟩], [⟨[0, 0, 0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(12, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(11, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Multiple-block leaf data for row 096: core divisor `[1, 0, 0, 0, 0, 1]`, 1 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def rw2 : RichWitness :=
  { divisorCore := [1, 0, 0, 0, 0, 1]
    chips := [(6, [0, -1, 0, 0, 1, 0, 0, 1, 0, 1], 1)]
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, -1, 0, 0, 1, 0, 0, 1, 0, 1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1), (13, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)],
          [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(11, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 1], [], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1], [], [0, 1]]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, -1, 0, 0, 1, 0, 0, 1, 0, 1], [], 0, 0⟩, ⟨[0, 0, 0,
          0, 0, 0, 0, 1], [0, -1, 0, 0, 1, 0, 0, 0, 0, 1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, -1, 0, 0, 1, 0, 0, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1), (13, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)],
          [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [(12, 1)], [], 1⟩,
          ⟨1, [(11, 1)], [], 1⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(11, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, -1, 0, 0, 1, 0, 0, 1, 0, 1], [], 0, 0⟩,
          ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(8, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1), (13, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩,
          ⟨⟨1, [(11, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(11, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, -1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, -1, 0, 0, 1], [0,
          -1, 0, 0, 1], []]
        blocks := [[⟨[0, 1], [0, -1, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, -1, 0, 0, 1, 0, 0, 1, 0, 1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0,
          0, 0, 1], [0, -1, 0, 0, 1, 0, 0, 0, 0, 1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
          -1, 0, 0, 1, 0, 0, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0,
          0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 1)], [], 0⟩, ⟨1, [(9, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1), (13, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩,
          ⟨⟨1, [(11, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [(12, 1)], [], 1⟩, ⟨1, [(11, 1)], [], 1⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1,
          [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(11, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 1], [], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1], [], [0, 1]]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, -1, 0, 0, 1, 0, 0, 1, 0, 1], [], 0, 0⟩, ⟨[0, 0, 0,
          0, 0, 0, 0, 1], [0, -1, 0, 0, 1, 0, 0, 0, 0, 1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, -1, 0, 0, 1, 0, 0, 0, 0, 1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1), (13, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)],
          [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [(12, 1)], [], 1⟩,
          ⟨1, [(11, 1)], [], 1⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(11, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, -1, 0, 0, 1, 0, 0, 1, 0, 1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1), (13, 1)], [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(11, 1)],
          [], 1⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(11, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Multiple-block leaf data for row 096: core divisor `[1, 0, 0, 0, 0, 1]`, 1 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def rw3 : RichWitness :=
  { divisorCore := [1, 0, 0, 0, 0, 1]
    chips := [(6, [0, 0, 0, 0, 0, 0, 0, 1, -1], 1)]
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0,
          1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -1, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [],
          0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0,
          0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(3, 1), (7, 1), (8, 1)],
          [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0,
          0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0,
          0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(8, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0,
          0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0,
          1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 1), (13, 1)], [], 0⟩, ⟨1, [(7, 1), (8, 1)],
          [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 1], [], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, -1,
          -1], [], [0, 1]]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, -1, -1], 1, 2⟩], [⟨[0, 0, 0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0,
          0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0,
          0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩⟩], [⟨⟨1, [(4,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Multiple-block leaf data for row 096: core divisor `[1, 0, 0, 0, 0, 1]`, 1 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def rw4 : RichWitness :=
  { divisorCore := [1, 0, 0, 0, 0, 1]
    chips := [(6, [0, 0, 0, 0, 0, 0, 0, 1, -1], 1)]
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(16, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0,
          1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -1, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [],
          0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0,
          0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 1), (13, 1)], [], 0⟩, ⟨1, [(3, 1), (7, 1),
          (8, 1)], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(16, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0,
          0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0,
          0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(8, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(16, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0,
          0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0,
          1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 2), (13, 1)], [], 0⟩, ⟨1, [(7, 1), (8, 1)],
          [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(16, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 1], [0, 1, 0, 0, -2, 0, 0, 0, -1, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1],
          [0, 1, 0, 0, 0, 0, 0, 0, -1, -1], [], [0, 1]]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 2], 2, 2⟩], [⟨[0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 2,
          0, 0, 0, 1, 1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 2, 0, 0, 0, 1, 1], -1,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1],
          -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [(14, 1),
          (15, 1)], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1,
          [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(16, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(16, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Multiple-block leaf data for row 096: core divisor `[1, 0, 0, 0, 0, 1]`, 1 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def rw5 : RichWitness :=
  { divisorCore := [1, 0, 0, 0, 0, 1]
    chips := [(6, [0, 0, 0, 0, 0, 0, 0, 1, -1], 1)]
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0,
          1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -1, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [],
          0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0,
          0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 1), (4, 1), (13, 1)], [], 0⟩, ⟨1, [(3, 1),
          (7, 1), (8, 1)], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩],
          [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0,
          0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0,
          0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(10, 1)], [], 0⟩, ⟨1, [(8, 1)], [], 0⟩⟩], [⟨⟨1,
          [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1,
          [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0,
          0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0,
          1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(3, 2), (4, 1), (13, 1)], [], 0⟩, ⟨1, [(7, 1),
          (8, 1)], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[0, 0, 0, 0, 2, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 1, 0, 0,
          1], [0, 0, 0, 0, 2, 1], [], [0, 0, 0, 0, 2, 1, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -2, -1, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 2], 2, 2⟩], [⟨[0, 0, 0, 0, 0,
          1], [0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, -1], -1, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1,
          -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(3, 2), (4, 1), (7, 1),
          (8, 1)], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2,
          1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5,
          1)], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(4, 1)], [], 0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩],
          [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1, -1], [], 0, 0⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := [0, 0, 0, 0, 0, 0, 1, 0, 0]
        tailSlack := [0, 0, 0, 0, 0, 0, 0, 0, 0]
        blockCert := [[⟨⟨1, [(0, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(1, 1)], [],
          0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(2, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(3, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(4, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(5, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(12, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩, ⟨⟨1, [(7, 1)], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩], [⟨⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [],
          0⟩⟩], [⟨⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩⟩]]
        tailSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt,
          Cert.dflt, Cert.dflt, Cert.dflt]
        headSlackCert := [Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, Cert.dflt, ⟨1,
          [(15, 1)], [], 0⟩, Cert.dflt, Cert.dflt]
        separationCert := [[[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt,
          Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt, Cert.dflt]],
          [[Cert.dflt, Cert.dflt], [Cert.dflt, Cert.dflt]], [[Cert.dflt, Cert.dflt], [Cert.dflt,
          Cert.dflt]]]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Single-block leaf data for row 096: core divisor `[1, 0, 0, 1, 0, 1]`, 0 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def w6 : Witness :=
  { divisorCore := [1, 0, 0, 1, 0, 1]
    chips := []
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0,
          1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -1, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
          0, 0, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0,
          -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(3, 1), (7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 1), (13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩]
      },
      { potential := [[0, 1], [], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 1, 0, 0, 0, 0, 0, 0, -1,
          -1], [], [0, 1]]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, -1, -1], 1, 2⟩], [⟨[0, 0, 0, 0, 0, 1],
          [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
          0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1,
          -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Single-block leaf data for row 096: core divisor `[1, 0, 0, 1, 0, 1]`, 0 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def w7 : Witness :=
  { divisorCore := [1, 0, 0, 1, 0, 1]
    chips := []
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0,
          1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -1, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
          0, 0, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0,
          -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 1), (13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(16, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(3, 1), (7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 2), (13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(16, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩]
      },
      { potential := [[0, 1], [0, 1, 0, 0, -2, 0, 0, 0, -1, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0, -1],
          [0, 1, 0, 0, 0, 0, 0, 0, -1, -1], [], [0, 1]]
        blocks := [[⟨[0, 1], [0, -1], -1, -1⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 2], 2, 2⟩], [⟨[0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 2,
          0, 0, 0, 1, 1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 2, 0, 0, 0, 1, 1], -1,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0,
          0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(14, 1)],
          [], 0⟩, ⟨1, [(14, 1), (15, 1)], [], 0⟩, ⟨1, [(16, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(13, 1)],
          [], 0⟩, ⟨1, [(13, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

/-- Single-block leaf data for row 096: core divisor `[1, 0, 0, 1, 0, 1]`, 0 positioned chip
terms, and six anchor firing plans with exact entailment receipts. -/
def w8 : Witness :=
  { divisorCore := [1, 0, 0, 1, 0, 1]
    chips := []
    anchors := [
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0,
          1], [], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -1, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], 1, 1⟩], [⟨[0, 0, 0, 0, 0,
          1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
          0, 0, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0,
          -1], -1, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 1), (4, 1), (13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩]
        hiCert := [⟨1, [(3, 1), (7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1,
          [], [], 0⟩]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(10, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
          0, 0, 0, 0, 0, 0, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], []]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
          0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(3, 2), (4, 1), (13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩]
        hiCert := [⟨1, [(7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩]
      },
      { potential := [[0, 0, 0, 0, 2, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 2, 1, 0, 0,
          1], [0, 0, 0, 0, 2, 1], [], [0, 0, 0, 0, 2, 1, 0, 0, 1, 1]]
        blocks := [[⟨[0, 1], [0, 0, 0, 0, -2, -1, 0, 0, -1, -1], -1, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩],
          [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 1], [0, 0, 0, 0, 2], 2, 2⟩], [⟨[0, 0, 0, 0, 0,
          1], [0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, -1], -1, 0⟩],
          [⟨[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0,
          0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1], -1, -1⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
          0, 0, 0, 0, 0, 0, 0, 1], 1, 1⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [(13, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [],
          [], 0⟩, ⟨1, [(14, 1)], [], 0⟩, ⟨1, [(15, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [(3, 2), (4, 1), (7, 1), (8, 1)], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(7, 1)], [], 0⟩, ⟨1, [], [],
          0⟩, ⟨1, [], [], 0⟩]
      },
      { potential := [[], [], [], [], [], []]
        blocks := [[⟨[0, 1], [], 0, 0⟩], [⟨[0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 1], [], 0, 0⟩], [⟨[0,
          0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 1], [],
          0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0,
          0⟩], [⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], 0, 0⟩]]
        headSlack := []
        tailSlack := []
        loCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
        hiCert := [⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩,
          ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩, ⟨1, [], [], 0⟩]
      }
    ]
    slotCert := [⟨1, [(0, 1)], [], 0⟩, ⟨1, [(1, 1)], [], 0⟩, ⟨1, [(2, 1)], [], 0⟩, ⟨1, [(3, 1)],
      [], 0⟩, ⟨1, [(4, 1)], [], 0⟩, ⟨1, [(5, 1)], [], 0⟩, ⟨1, [(6, 1)], [], 0⟩, ⟨1, [(7, 1)], [],
      0⟩, ⟨1, [(8, 1)], [], 0⟩] }

end AtanasovRanganathan.GenusFourGeneratedRows.G4Row096
