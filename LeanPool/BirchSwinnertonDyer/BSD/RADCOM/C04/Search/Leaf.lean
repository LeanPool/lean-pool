/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Packet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Sensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Rent
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! Deterministic interface for transcripts.

After constructing the leaves and verifying these conditions, one gets
an inequality with earned tax, using the probabilistic packet lemma and
the general two-test bound via scenes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

/-- Data of a transcript: candidate durations and information values, labels, bin, probes, markers
and central steps. -/
structure Leaf (L : Type 1) (g n k : ℕ) (C : Type) where
  /-- The duration of each candidate. -/
  time : C → Duration g n
  /-- The information value of each bid. -/
  info : Bid g C → ℝ
  /-- The labels on every axis. -/
  lab : Labs g n
  /-- The bin of the transcript. -/
  bin : Bin n
  /-- The probe sensor for each bid and step number. -/
  probe : Bid g C → ℕ → Sensor L (Factor g n)
  /-- The marker sensor of each bin. -/
  marker : Bin n → Sensor L (Factor g n)
  /-- The central step for each factor and cell. -/
  central : Factor g n → Cells g k → Step L

variable {g n k : ℕ} {L : Type 1} {C : Type}

/-- The quantity `(1 - η k) * T g n / sd n j`. -/
def beta (n k : ℕ) (j : Scale g) : ℝ :=
  (1 - η k) * T g n / sd n j

/-- `horizon g n + 1` for winning bids, and the candidate's duration for lost ones. -/
def outcome (time : C → Duration g n) : Bid g C → ℕ
  | .inl _ => horizon g n + 1
  | .inr c => (time c).val

namespace Leaf
variable (r : Leaf L g n k C)

/-- Probe ticks required for this bid (end at failure or horizon). -/
abbrev steps (d : Bid g C) := ticks (span r.time d)

/-- The load mass of the lost candidates' durations times the fee for `price`. -/
def charge [Fintype C] (price : ℝ) : ℝ :=
  Load.mass k (fun c => r.info (.inr c)) r.time * fee g k price

variable [RankLat L]

/-- The average over indices of the rent tax of the central steps. -/
def earn (j : Scale g) (rent : L → ℝ) : ℝ :=
  𝔼 i, tax n j rent (r.central i)

/-- Compatibility of a leaf with a decoder and targets: tracked targets, probes and markers on tape,
and sensor separation. -/
structure Ready (r : Leaf L g n k C) (j : Scale g) (f : Target g n L)
    (D : Decoder L (Factor g n)) : Prop where
  -- partition conditions (Decoder carries tracking)
  target (m) : f r.lab r.bin m ∈ D.targets
  probes (d) : ∀ q ∈ r.steps d, (r.probe d q).OnTape D.p
  markers (b) : (r.marker b).OnTape D.p
  cells (i x) : r.central i x ∈ D.p i
  -- sensor separation
  apart (d e) : ∀ q ∈ r.steps d, ∀ p ∈ r.steps e, (d ≠ e ∨ q ≠ p) →
    (r.probe d q).Apart (r.probe e p)
  separate (d) : ∀ q ∈ r.steps d, ∀ b, (r.probe d q).Apart (r.marker b)
  -- grade information for trial outcomes
  yes (i) : ∀ q ∈ r.steps (.inl i), ∀ m, (r.probe (.inl i) q).Solid (f r.lab r.bin m)
  same (i) : ∀ q ∈ r.steps (.inl i), ∀ m m',
    (r.probe (.inl i) q).Same (f r.lab r.bin m) (f r.lab r.bin m')
  no (c) : ∀ q ∈ r.steps (.inr c), ∀ m, (r.probe (.inr c) q).Dark (f r.lab r.bin m)
  lit (b) : r.bin ≤ b → ∀ m, (r.marker b).Solid (f r.lab r.bin m)
  dim (b) : ¬ r.bin ≤ b → ∀ m, (r.marker b).Dark (f r.lab r.bin m)
  -- parameters
  trial (d) : Trial g n (r.info d)
  power (d) : ∀ q ∈ r.steps d, beta n k j ^ 2 * (r.probe d q).energy = 2 * r.info d
  marker (b) : (r.marker b).energy / sizeN g n ∈ Set.Icc (T g n ^ (-0.3 : ℝ)) 1
  -- for the tax bound
  inj (i) : Function.Injective (r.central i)
  solid (i x m) : (r.central i x).Solid (f r.lab r.bin m) (credit g x)

/-- Some decoder makes the leaf `Ready`. -/
def Good (j : Scale g) (f : Target g n L) : Prop :=
  ∃ D, r.Ready j f D

end Leaf

/-- If a subfamily of transcript events admits no measurable separation on
common keys, we will have these consensus properties. The construction
must ensure they can hold only for the same transcript. -/
structure Consensus {U : Type*} {C : U → Type} (r : (u : U) → Leaf L g n k (C u)) : Prop where
  marker : (∀ u v, (r u).marker = (r v).marker) → ∀ u v, (r u).bin = (r v).bin
  probe (d : (u : U) → Bid g (C u)) :
    (∀ u v, (r u).info (d u) = (r v).info (d v)) →
    (∀ u v q, q ∈ (r u).steps (d u) → q ∈ (r v).steps (d v) →
      (r u).probe (d u) q = (r v).probe (d v) q) →
    ∀ u v, outcome (r u).time (d u) = outcome (r v).time (d v)

/-- Along any reindexed family with `Consensus`, leaves with the same image of `p` are
indistinguishable. -/
def Tree {U : Type} {C : U → Type} (r : (u : U) → Leaf L g n k (C u)) : Prop :=
  ∀ {V : Type} (p : V → U), Consensus (fun v => r (p v)) → ∀ x y, p x = p y

end OAI.NumberTheory.BSD.RADCOM.Find.Search
