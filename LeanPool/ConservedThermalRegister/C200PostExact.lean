/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PostFee

/-! # Every native preprocessing wire agrees with the original physical codebook -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Resource Finset

/-- Extensional characterization retaining every working table, not just its
best-message behavior. -/
theorem tables_same {L k m : ℕ} {a b : Tables L k m} (h₁ : a.carry = b.carry)
    (h₂ : a.fibers = b.fibers) (h₃ : a.rivals = b.rivals) (h₄ : a.centers = b.centers)
    (h₅ : a.kept = b.kept) : a = b := by
  cases a; cases b; cases h₁; cases h₂; cases h₃
  cases h₄; cases h₅; rfl

/-- No known-code, rival oracle, encoded-message, or target-error premise.
Normalization and widths are properties of the verified DP. All subsequent
stage closures pertain to the same literal frozen table and native flags. -/
theorem postWire_exact {L k : ℕ} (w H num den d : ℕ)
    (raw : Vector (List Bool) (nativeAlphabet L k).size) (g h : G L)
    (width : ∀ i : Fin (nativeAlphabet L k).size, raw[i].length ≤ H) (D : ℕ)
    (mass : ∑ v : Bundle L k, value raw[(nativeAlphabet L k).index v] = D) (fit : D < 2 ^ H)
    (hp : 0 < H) :
    let o := postWire w H num den d raw g h
    let orig := downstream L k (2 ^ w) num den d (raw.map value) g h
    o.table = orig ∧
      (∀ i : Fin (2 * 2 ^ w), o.flags[i] = decide (i ∈ orig.kept)) ∧
        o.cost ≤
          postFee L k H (greedyWidth L w H) num den (d ^ 2) (nativeAlphabet L k).size (2 ^ L)
            (2 * 2 ^ w) :=
  by
  intro o orig
  let W := greedyWidth L w H
  let N := (nativeAlphabet L k).size
  let tab := fun i : Fin N => (raw.map (pad H))[i]
  let n := fun v : Bundle L k => value (tab ((nativeAlphabet L k).index v))
  let th := thresholdW num den L; let cap := value th.1
  let bm := rankBitmap H cap tab
  let hs := wireCarries k (d ^ 2) g h
  let rs := rivalBitmap H tab bm.1 hs.1
  let rt := fun i : Fin (2 ^ L) => rs.1[i]
  let cb := bookGate H W rt (2 * 2 ^ w)
  let c := fun i : Fin (2 * 2 ^ w) => cb.1[i]
  let kept := retainedWire H W rt c
  have tw (i : Fin N) : (tab i).length = H := by simp [tab, (pad_spec ..).1]
  have nv : n = fun v => value raw[(nativeAlphabet L k).index v] := by
    funext v
    simp only [Fin.getElem_fin, Vector.getElem_map, n, tab]
    exact pad_value _ (width ((nativeAlphabet L k).index v))
  have nm : (∑ v, n v) = D := by rw [nv]; exact mass
  have t := thresholdW_spec num den L
  have bmS := rankBitmap_spec H cap tab tw
  have ca := wireCarries_spec (k := k) (d ^ 2) g h
  have cl : hs.1.length ≤ N := by dsimp only [hs]; rw [ca.1]; exact (carryList_spec ..).2
  have rv := rivalBitmap_spec H hp tab (fun i => (tw i).le) bm.1 hs.1 D nm fit
  have risk (z : G L) : riskNum rt z = rivalNumerator n (lookup bm.1) hs.1 z := by
    simpa only [riskNum, rt, rs, ZMod.natCast_zmod_val, n] using (rv.1 ⟨z.val, z.val_lt⟩).1
  have len (i : Fin (2 ^ L)) : (rt i).length = H := (rv.1 i).2
  have bd (z : G L) : riskNum rt z ≤ D :=
    (risk z).trans_le (rivalNumerator_le n D nm (lookup bm.1) hs.1 z)
  obtain ⟨wp, hw, bfit, afit, wfit, lc, rc⟩ := wide_room L w H D fit
  have bk := bookGate_spec H W (2 * 2 ^ w) wp hw rt len D bd bfit _ (le_refl _)
  have ke :=
    retainedWire_spec H W wp hw rt len c
      (fun i => (word_width (riskNum rt) D bd c i).trans_lt wfit)
      ((all_width (riskNum rt) D bd).trans_lt afit) lc rc
  let nn := fun v : Bundle L k => (raw.map value)[(nativeAlphabet L k).index v]
  have ne : n = nn := by simpa [nn] using nv
  let dt := Resource.firstPower den (2 ^ (num * L)) (num * L) 0 (2 ^ (num * L))
  let db := runBitmap nn dt.1
  let dh := runCarries k (d ^ 2) g h
  let dr := runRivals nn db.1 dh.1
  let dN := fun z : G L => dr.1[InnerScan.addr z]
  let dc := markedBook L dN (2 * 2 ^ w)
  let dk := keepMeter dN (fun i : Fin (2 * 2 ^ w) => dc.1[i])
  have cpeq : cap = dt.1 := t.1
  have mbe : bm.1 = db.1 :=
    bmS.1.trans
      (by
        rw [show (fun v => value (tab ((nativeAlphabet L k).index v))) = nn from ne, cpeq]
        exact (runBitmap_spec ..).1.symm)
  have che : hs.1 = dh.1 := ca.1.trans (by simp [dh, runCarries_spec])
  have rve : rs.1.map value = dr.1 := by
    apply Vector.ext; intro i hi
    let z : Fin (2 ^ L) := ⟨i, hi⟩
    have ev := (rv.1 z).1
    simpa [rs, dr, runRivals, calcRival_spec, z, ← ne, ← mbe, ← che] using ev
  have neq : riskNum rt = dN := by
    funext z
    change value rs.1[InnerScan.addr z] = dr.1[InnerScan.addr z]; rw [← rve]; simp
  have bke : cb.1 = dc.1 := bk.1.trans (by rw [neq]; simp [dc, markedBook_spec])
  have kec (i : Fin (2 * 2 ^ w)) : kept.1[i] = decide (i ∈ dk.1) := by
    simpa [kept, c, neq, bke, dk, keepMeter_spec] using ke.1 i
  refine ⟨tables_same che mbe rve bke ?_, kec, ?_⟩
  · change (univ.filter fun i : Fin (2 * 2 ^ w) => kept.1[i]) = dk.1
    ext i; simp only [mem_filter, mem_univ, true_and];
    exact (Bool.eq_iff_iff.mp (kec i)).trans (by simp)
  · have R := rv.2
    have ub :
      rs.2 ≤
        N ^ 2 * ((k + 1) * (9 * L + 1)) +
          (2 ^ L) *
            (N * (macPrice H + N ^ 2 * (4 * N + (k + 1) * (23 * L + 3) + 1)) + 2 * H + 1) :=
      by apply R.trans; dsimp only [N] at cl ⊢; gcongr
    exact
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left t.2 (2 * H * N)) bmS.2) ca.2)
            ub)
          bk.2)
        ke.2

end C200.Coding.InnerBits
