/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200IntegerExpurgate
public import LeanPool.ConservedThermalRegister.C200ExactListCap

/-! # Materialized integer inner encoder and observed decoder for the frozen code -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k R m : ℕ} {X : Type*} [Fintype X]

/-- All held fiber memberships laid out by the mixed-radix native state index. -/
def bitmap (keep : Side L k → G L → Bool) : Vector Bool (nativeAlphabet L k).size :=
  Vector.ofFn fun i =>
    let v := (nativeAlphabet L k).label i;
    keep (differences v) (v 0)

/-- Fetch one scalar/side fiber membership from the stored bitmap. -/
def lookup (b : Vector Bool (nativeAlphabet L k).size) (s : Side L k) (x : G L) : Bool :=
  b[(nativeAlphabet L k).index (packReports s x)]

/-- The packed bitmap is an exact implementation even for unrealized observations. -/
theorem lookup_eq (keep : Side L k → G L → Bool) : lookup (bitmap keep) = keep :=
  by
  funext s x
  have d : differences (packReports s x) = s := by funext i; simp [differences, packReports]
  simp only [lookup, bitmap, packReports, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
    (nativeAlphabet L k).inverse, Fin.cons_zero]
  exact congrArg (fun t => keep t x) d

/-- Frozen working encoder/decoder data, built once per original block size. -/
structure Tables (L k m : ℕ) where
  /-- Native carry list used by the raw observable hard decision. -/
  carry : List (Bundle L k)
  /-- Integer-ranked fiber bitmap, containing no rational or hidden sample. -/
  fibers : Vector Bool (nativeAlphabet L k).size
  /-- Cached rival numerators, one per scalar displacement. -/
  rivals : Vector ℕ (2 ^ L)
  /-- Ordered greedy pre-book, with repeated words preserved until expurgation. -/
  centers : Vector (G L) (2 * m)
  /-- Exact subset used by the finite-field alphabet injection. -/
  kept : Finset (Fin (2 * m))

/-- Address into a materialized scalar table. -/
def addr (v : G L) : Fin (2 ^ L) :=
  ⟨v.val, v.val_lt⟩

/-- Run the actual preprocessing steps from per-site integer masses: joint DP,
dyadic-in-log threshold bisection, retained atom bits, carry list, rivals and
greedy expurgation. All intermediate tables are stored rather than recomputed. -/
def build (L k m : ℕ) (a : Fin R → X → ℕ) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den J : ℕ) (g₁ g₂ : G L) : Tables L k m :=
  let raw := nativeNumerators (L := L) a e blank read
  let b := bitmap (boolKeep raw (Resource.exactCap num den L))
  let hs := carryList k J g₁ g₂
  let ws : Vector ℕ (2 ^ L) :=
    Vector.ofFn fun i => rivalNumerator raw (lookup b) hs (i.val : G L)
  let W := fun z => ws[addr z]
  let c := intBook L W (2 * m)
  ⟨hs, b, ws, c, intRetained W (fun i => c[i])⟩

/-- The observed hard decision takes only lookup data and the actually observed
packet, never a physical preimage or a known-message label. -/
def decideBlock (b : Tables L k m) (v : Bundle L k) : Option (Fin (2 * m)) :=
  hardScan (fun i => b.centers[i]) (lookup b.fibers) b.carry v

/-- Every constructed address, every retained word and every hard decision,
including ties and out-of-radius words, agrees with the corresponding scientific
objects in certified_physical_code, using its exact real-ceiling threshold. -/
theorem build_exact (a : Fin R → X → ℕ) (p : Fin R → ℕ) (norm : ∀ j, ∑ x, a j x = 2 ^ (p j))
    (e : X → ℤ) (blank : Fin R) (read : Fin (k + 1) → Fin R) (num den J : ℕ) (hb : 0 < den)
    (hm : 0 < m) (g₁ g₂ : G L) :
    let b := build L k m a e blank read num den J g₁ g₂
    let Q := finiteReport R k L (fun j x => (a j x : ℚ) / 2 ^ (p j)) e blank read
    let A := fun s =>
      topList ⌈Real.exp ((L : ℝ) * ((num : ℝ) / den * Real.log 2))⌉₊
        (fun z => Q (packReports s z))
    let H := vectorWindow k J g₁ g₂
    let W := rivalTable Q A H
    let c := scannedBook L W (2 * m)
    (∀ i : Fin (2 * m), b.centers[i] = c i) ∧
      b.kept = retained W c ((2 * (m : ℚ) - 1) * (∑ z, W z) / Fintype.card (G L)) ∧
        (∀ v, decideBlock b v = hardIndex c A H v) :=
  by
  intro b Q A H W c
  let raw := nativeNumerators (L := L) a e blank read
  let keep := boolKeep raw (Resource.exactCap num den L)
  let run := carryList k J g₁ g₂
  let N := fun z => rivalNumerator raw keep run z
  have Dpos : 0 < commonDen L p := by unfold commonDen; positivity
  have sim := native_inner_exact a p norm e blank read (Resource.exactCap num den L) J g₁ g₂
  dsimp only at sim
  rw [Resource.exactCap_eq_printed num den L hb] at sim
  have repr : (fun z => (N z : ℚ) / commonDen L p) = W :=
    by
    funext z
    dsimp only [N, keep]; rw [Resource.exactCap_eq_printed num den L hb]
    exact (sim.2.1 z).1
  let book := intBook L N (2 * m)
  have ceq : (fun i : Fin (2 * m) => book[i]) = c := by
    dsimp only [book, c]; rw [← repr]
    exact funext (intBook_eq N _ Dpos _)
  have ce : b.centers = book := by simp [b, build, lookup_eq, addr, book, N, keep, run, raw]
  refine ⟨fun i => ce ▸ congrFun ceq i, ?_, ?_⟩
  · have re : b.kept = intRetained N (fun i : Fin (2 * m) => book[i]) := by
      simp [b, build, lookup_eq, addr, book, N, keep, run, raw]
    rw [re, ceq, intRetained_eq N _ Dpos hm, repr]
  · intro v
    change hardScan (fun i : Fin (2 * m) => b.centers[i]) (lookup (bitmap keep)) run v = _
    rw [ce, ceq, lookup_eq]
    dsimp only [keep]; rw [Resource.exactCap_eq_printed num den L hb]
    exact sim.2.2 c v

end C200.Coding.InnerScan
