/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPrimitiveReadback
public import LeanPool.ConservedThermalRegister.C200ComputedOuterPath
public import LeanPool.ConservedThermalRegister.C200P6RoutingReadback
public import LeanPool.ConservedThermalRegister.C200P6FusedReadback

/-! # storage and readout Front End Readback -/

@[expose] public section

namespace C200.P6.Implementation
open U3 C200.Coding C200.Coding.InnerBits C200.Coding.InnerBits.Maps
open C200.Coding.InnerScan C200.Coding.Resource.Binary C200.Protected.Gates

private theorem bitsOf_eq (h n : ℕ) : Public.Routing.bitsOf h n = word h n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp only [Public.Routing.bitsOf, word, ih]

private theorem value_eq (bits : List Bool) : Public.Routing.value bits = value bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [Public.Routing.value, value, ih]

private theorem add_eq (a b : List Bool) (c : Bool) :
    Public.Routing.add a b c = InnerBits.plus a b c :=
  Denotation.variant_add_exact a b c

private theorem compare_eq (a b : List Bool) (c : Bool) :
    Public.Routing.compareWords a b c = compareWords a b c :=
  Denotation.variant_compare_exact a b c

private theorem clamp_eq (h : ℕ) (a b : List Bool) :
    Public.Routing.clampTape h a b = clampTape h a b :=
  by
  simp only [Public.Routing.clampTape, clampTape, compare_eq, add_eq]
  rfl

private theorem minus_eq (h : ℕ) (a b : List Bool) :
    Public.Routing.minusMod h a b = minusMod h a b :=
  by
  simp only [Public.Routing.minusMod, minusMod, add_eq]
  rfl

private theorem limbs_eq (n : ℕ) (f : Fin n → List Bool) :
    Public.Routing.limbs n f = limbs n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Public.Routing.limbs, limbs, ih]

private theorem rom_eq (n : ℕ) (t : Fin (2 ^ n) → Bool) (bits : List Bool) :
    Public.Routing.wireRead n t bits = wireRead n t bits :=
  Denotation.variant_rom_exact n t bits

private theorem wide_eq (a H : ℕ) (t : Fin (2 ^ a) → List Bool) (bits : List Bool) :
    Public.Routing.wideROM a H t bits = wideROM a H t bits :=
  by
  simp only [Public.Routing.wideROM, wideROM, rom_eq]
  rfl

private theorem flag_eq {L k : ℕ} (tab : Vector Bool (nativeAlphabet L k).size)
    (v h : Bundle L k) (x : G L) : Public.Routing.flagW tab v h x = flagW tab v h x :=
  by
  simp only [Public.Routing.flagW, flagW, rom_eq, limbs_eq, bitsOf_eq, minus_eq]
  rfl

private theorem any_eq (test : A → Bool × ℕ) (rows : List A) :
    Public.Routing.anyWire test rows = anyWire test rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp only [Public.Routing.anyWire, anyWire, ih]

private theorem first_eq (test : A → Bool × ℕ) (rows : List A) :
    Public.Routing.firstWire test rows = firstWire test rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp only [Public.Routing.firstWire, firstWire, ih]

/-- The decoder consumes these exact materialized table fields. The setup
stage computes the rival numerators and set metadata. -/
def readTable (tab : Tables L k m) : Public.Routing.ReadTable L k m :=
  ⟨tab.carry, tab.fibers, tab.centers⟩

private theorem hard_eq (tab : Tables L k m) (v : Bundle L k) :
    Public.Routing.hardWire (readTable tab) v = hardWire tab v :=
  by
  simp only [Public.Routing.hardWire, hardWire, Public.Routing.candidateWire, candidateWire,
    readTable, any_eq, first_eq, flag_eq]
  rfl

private theorem alphabet_eq (w : ℕ) : Public.alphabet w = alphabet w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [Public.alphabet, alphabet, ih]

private def endpoint (r : EndpointWord) : Public.Routing.EndpointWord :=
  ⟨r.bits, r.pay⟩

private theorem eqBits_eq (a b : List Bool) : Public.Routing.eqBits a b = eqBits a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons a as ih => cases b <;> simp only [Public.Routing.eqBits, eqBits, ih]

private theorem rank_eq (h : ℕ) (flag : A → Bool) (check : A → Bool × ℕ) (rows : List A) :
    Public.Routing.rank h flag check rows = endpoint (rank h flag check rows) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    cases keep : (flag a && (check a).1)
    · simp only [Public.Routing.rank, rank, keep, Bool.false_eq_true, ite_false, ih, endpoint,
        add_eq]
    · simp only [Public.Routing.rank, rank, keep, ite_true]
      rfl

private theorem select_eq (h t : ℕ) (flag : A → Bool) (label : A → List Bool)
    (fallback : List Bool) (rows : List A) (key : List Bool) :
    Public.Routing.select h t flag label fallback rows key =
      endpoint (select h t flag label fallback rows key) :=
  by
  induction rows generalizing key with
  | nil => rfl
  | cons a rows
    ih =>
    simp only [Public.Routing.select, select, compare_eq, clamp_eq, ih]
    split
    · split <;> rfl
    · rfl

private theorem idBits_eq {w : ℕ} (i : Fin (2 * 2 ^ w)) :
    Public.Routing.idBits i = idBits i := by
  simp only [Public.Routing.idBits, idBits, bitsOf_eq]

private theorem rawRank_eq {w : ℕ} (a : Word w) :
    Public.Routing.rawRank a = endpoint (rawRank a) :=
  by
  simp only [Public.Routing.rawRank, rawRank, alphabet_eq, eqBits_eq, rank_eq]
  rfl

private theorem writeMap_eq {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (a : Word w) :
    Public.Routing.writeMap keep a = endpoint (writeMap keep a) :=
  by
  have idKey : Public.Routing.idBits (w := w) = idBits := funext idBits_eq
  simp only [Public.Routing.writeMap, writeMap, rawRank_eq, idKey, select_eq, endpoint]
  rfl

private theorem readMap_eq {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (i : Fin (2 * 2 ^ w)) :
    Public.Routing.readMap keep i = endpoint (readMap keep i) :=
  by
  simp only [Public.Routing.readMap, readMap, eqBits_eq, idBits_eq, rank_eq, select_eq,
    alphabet_eq, endpoint]
  rfl

private theorem node_eq (w : ℕ) (i : Fin n) : Public.Routing.nodeOut w i = nodeOut w i :=
  by
  simp only [Public.Routing.nodeOut, nodeOut, Public.Routing.nodeMap, nodeMap, alphabet_eq,
    select_eq, bitsOf_eq]
  rfl

private theorem hardSymbol_eq {w : ℕ} (hw : 0 < w) (keep : Vector Bool (2 * 2 ^ w))
    (i : Option (Fin (2 * 2 ^ w))) :
    Public.Routing.hardSymbol keep i = hardSymbol hw keep i := by
  cases i with
  | none =>
    simp only [Public.Routing.hardSymbol, hardSymbol, Prod.mk.injEq, and_true]
    ext j
    simp [Public.zeroWord]
  | some
    i =>
    simp only [Public.Routing.hardSymbol, hardSymbol, Public.Routing.decOut, decOut,
      readMap_eq, endpoint]
    rfl

private theorem center_eq {k L w : ℕ} (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (a : Word w) :
    Public.Routing.centerRead (readTable tab) keep a = centerRead tab keep a :=
  by
  simp only [Public.Routing.centerRead, centerRead, writeMap_eq, readTable, wide_eq,
    Public.Routing.inWord, inWord, bitsOf_eq, residue, value_eq, endpoint]
  rfl

/-- Exact all-input words and cost for the original fused native readout. -/
theorem computed_reader_exact {L k w n m b : ℕ} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : ℕ) (raw : Fin (k + 1) → List Bool) :
    Public.Routing.readReports (n := n) (m := m) (b := b) (readTable tab) keep z raw =
      computedMappedReader (n := n) (m := m) (b := b) hw tab keep z raw :=
  by
  have nodes : Public.Routing.nodeOut (n := n) w = nodeOut w := funext (node_eq w)
  have symbols : Public.Routing.hardSymbol keep = hardSymbol hw keep :=
    funext (hardSymbol_eq hw keep)
  simp only [Public.Routing.readReports, computedMappedReader, openExports_exact,
    window_exact, hard_eq, nodes, symbols]
  have vmap (f : Fin n → Word w × ℕ) :
    (Vector.ofFn f).map Prod.fst = Vector.ofFn (fun i => (Vector.ofFn f)[i].1) :=
    by
    apply Vector.ext
    intro i hi
    simp
  rw [vmap, vmap, publicFusedReadout_exact hw]
  rfl

private theorem horner_eq {w : ℕ} (hw : 0 < w) (m : ℕ) (msg : Fin m → Word w) (x : Word w) :
    letI := wordField hw
    Public.Routing.horner ((setupMeter w).1.getD (zeroWord w)) m msg x = hornerMsg m msg x :=
  by
  have := wordField hw
  induction m with
  | zero => rfl
  | succ m
    ih =>
    simp only [Public.Routing.horner, hornerMsg, binary_multiply_exact, ih]
    rfl

/-- Exact bits on the specimen and the complete original paid-writer fee. -/
theorem paid_writer_exact {L k w n m b : ℕ} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (msg : Fin m → Word w) :
    Public.Routing.writeCommand (n := n) (b := b) (readTable tab) keep msg =
      paidMappedWriter (n := n) (b := b) hw tab keep msg :=
  by
  have nodes : Public.Routing.nodeOut (n := n) w = nodeOut w := funext (node_eq w)
  simp only [Public.Routing.writeCommand, paidMappedWriter, binary_setup_exact, nodes]
  have nativeHorner (x : Word w) := horner_eq hw m msg x
  have zero_def : Public.zeroWord w = zeroWord w := rfl
  simp only [zero_def, nativeHorner, center_eq, place_exact]
  rfl

/-- Exact paid realization of every generated binary field label. -/
theorem wordLabels_exact (w : ℕ) : Public.Routing.wordLabels w = wordLabels w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [Public.Routing.wordLabels, wordLabels, ih]

/-- Native physical classification and reader, applied to the exact counter
reports themselves rather than a supplied precomputed observation. -/
theorem physical_reader_exact {L k w n m b : ℕ} (hw : 0 < w) (tab : Tables L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : ℕ) (reports : Fin (k + 1) → G (n * L + b)) :
    Public.Routing.readReports (n := n) (m := m) (b := b) (readTable tab) keep z
        (fun j => Public.Routing.bitsOf (n * L + b) (reports j).val) =
      computedMappedReader (n := n) (m := m) (b := b) hw tab keep z
        (C200.Physical.Patch.Array.readBits reports) :=
  by
  rw [reportBits_exact]
  exact computed_reader_exact hw tab keep z _

end C200.P6.Implementation
