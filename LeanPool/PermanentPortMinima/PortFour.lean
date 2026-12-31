/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortSupport
public import LeanPool.PermanentPortMinima.PortLaplace

/-!
# Integer four-by-four junctions at any ordered pair of ports

Use the same substitution on the rows and columns. The general invariance
of permanentOn under changes of list order is imported from PortLaplace.
All changes of matrix labels in this file act on Fin 4 only.
-/

@[expose] public section
namespace PortFour
open PortPermanent

/-- The four labels used for rows and columns. -/
abbrev Index := Fin 4
/-- A four-by-four integer matrix. -/
abbrev Square := Matrix 4 4

/-- A reindexing from the new coordinates to the old coordinates. -/
structure Change where
  /-- The old label corresponding to each new label. -/
  f : Index → Index
  /-- The new label corresponding to each old label. -/
  g : Index → Index
  /-- Mapping a new label to its old label and back recovers the new label. -/
  gf : ∀ i, g (f i) = i
  /-- Mapping an old label to its new label and back recovers the old label. -/
  fg : ∀ i, f (g i) = i

namespace Change
variable (s : Change)

/-- The inverse change of labels, obtained by exchanging the two maps. -/
def inv : Change := ⟨s.g, s.f, s.fg, s.gf⟩

theorem inject (i j : Index) (eq : s.f i = s.f j) : i = j :=
  (s.gf i).symm.trans ((congrArg s.g eq).trans (s.gf j))

/-- The matrix obtained by applying the same change of labels to both axes. -/
def pull (A : Square) : Square := fun i j => A (s.f i) (s.f j)

theorem undo (A : Square) : s.pull (s.inv.pull A) = A := by
  funext i j
  change A (s.g (s.f i)) (s.g (s.f j)) = A i j
  rw [s.gf, s.gf]

theorem redo (A : Square) : s.inv.pull (s.pull A) = A := by
  funext i j
  change A (s.f (s.g i)) (s.f (s.g j)) = A i j
  rw [s.fg, s.fg]

theorem mapped_mem (xs : List Index) (i : Index) :
    s.f i ∈ xs.map s.f ↔ i ∈ xs := by
  constructor
  · intro h
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
    exact s.inject j i eq ▸ hj
  · exact fun h => List.mem_map.mpr ⟨i, h, rfl⟩

theorem mapped_nodup (xs : List Index) (h : xs.Nodup) : (xs.map s.f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hit => fresh ((s.mapped_mem xs i).mp hit), ih rest⟩

theorem retained (ds : List Index) :
    ((remaining ds).map s.f).Perm (remaining (ds.map s.f)) := by
  apply (List.perm_ext_iff_of_nodup (s.mapped_nodup _ (remaining_nodup ds))
    (remaining_nodup (ds.map s.f))).mpr
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, s.f i = j := ⟨s.g j, s.fg j⟩
  rw [s.mapped_mem, mem_remaining, mem_remaining, s.mapped_mem]

theorem labels : ((List.finRange 4).map s.f).Perm (List.finRange 4) := by
  simpa only [List.map_nil, remaining_nil] using s.retained []

theorem erase (cs : List Index) (j : Index) (hj : j ∈ cs) :
    ((cs.erase j).map s.f).Perm ((cs.map s.f).erase (s.f j)) := by
  have hit := (s.mapped_mem cs j).mpr hj
  have first : (cs.map s.f).Perm (s.f j :: (cs.erase j).map s.f) :=
    (List.perm_cons_erase hj).map s.f
  exact (first.symm.trans (List.perm_cons_erase hit)).cons_inv

theorem on_lists (A : Square) (rs cs : List Index) :
    permanentOn (s.pull A) rs cs = permanentOn A (rs.map s.f) (cs.map s.f) := by
  induction rs generalizing cs with
  | nil => cases cs <;> rfl
  | cons i rs ih =>
    rw [expand, List.map_cons, expand, List.map_map]
    apply Laplace.sum_congr
    intro j hj
    change A (s.f i) (s.f j) * permanentOn (s.pull A) rs (cs.erase j) =
      A (s.f i) (s.f j) * permanentOn A (rs.map s.f) ((cs.map s.f).erase (s.f j))
    exact congrArg (fun z : Int => A (s.f i) (s.f j) * z)
      ((ih (cs.erase j)).trans (permanentOn_perm_cols A _ (s.erase cs j hj)))

/-- Both deleted lists are transported in the same direction as the
index substitution. Repeated entries in the requests are harmless. -/
theorem minor_eq (A : Square) (dr dc : List Index) :
    minor (s.pull A) dr dc = minor A (dr.map s.f) (dc.map s.f) :=
  (s.on_lists A (remaining dr) (remaining dc)).trans
    (permanentOn_perm A (s.retained dr) (s.retained dc))

theorem whole_eq (A : Square) : permanent (s.pull A) = permanent A := by
  simpa only [List.map_nil, minor_nil] using s.minor_eq A [] []

theorem single_eq (A : Square) (i j : Index) :
    single (s.pull A) i j = single A (s.f i) (s.f j) :=
  s.minor_eq A [i] [j]

theorem interior_eq (A : Square) (a b : Index) :
    minor (s.pull A) [a,b] [a,b] = minor A [s.f a,s.f b] [s.f a,s.f b] :=
  s.minor_eq A [a,b] [a,b]

/-- All six permanent equalities are carried over, including both
diagonal minor conditions. -/
theorem port_iff (A : Square) (a b : Index) (c : Int) :
    Port (s.pull A) a b c ↔ Port A (s.f a) (s.f b) c := by
  constructor
  · intro p
    exact ⟨fun eq => p.distinct (s.inject a b eq),
      (s.whole_eq A).symm.trans p.whole,
      (s.single_eq A a a).symm.trans p.first,
      (s.single_eq A b b).symm.trans p.second,
      (s.interior_eq A a b).symm.trans p.interior,
      (s.single_eq A a b).symm.trans p.forward,
      (s.single_eq A b a).symm.trans p.backward, p.nonzero⟩
  · intro p
    exact ⟨fun eq => p.distinct (congrArg s.f eq),
      (s.whole_eq A).trans p.whole,
      (s.single_eq A a a).trans p.first,
      (s.single_eq A b b).trans p.second,
      (s.interior_eq A a b).trans p.interior,
      (s.single_eq A a b).trans p.forward,
      (s.single_eq A b a).trans p.backward, p.nonzero⟩

/-- Row lists match after a column permutation within every row. -/
theorem rows_perm (A : Square) (rs : List Index) :
    (rs.flatMap fun i => (List.finRange 4).map (s.pull A i)).Perm
      ((rs.map s.f).flatMap fun i => (List.finRange 4).map (A i)) := by
  induction rs with
  | nil => exact List.Perm.refl _
  | cons i rs ih =>
    simp only [List.map_cons, List.flatMap_cons]
    have row := s.labels.map (A (s.f i))
    rw [List.map_map] at row
    exact row.append ih

theorem entries_perm (A : Square) : (entries (s.pull A)).Perm (entries A) :=
  (s.rows_perm A (List.finRange 4)).trans
    (List.Perm.flatMap_right (fun i => (List.finRange 4).map (A i)) s.labels)

theorem count_eq (A : Square) (P : Int → Prop) [DecidablePred P] :
    countWhere (s.pull A) P = countWhere A P :=
  ((s.entries_perm A).filter (fun z => decide (P z))).length_eq

theorem size_eq (A : Square) : nonzeroCount (s.pull A) = nonzeroCount A :=
  s.count_eq A (fun z => z ≠ 0)

theorem large_eq (A : Square) : largeCount (s.pull A) = largeCount A :=
  s.count_eq A (fun z => 1 < z.natAbs)

end Change

/-- A transposition, also defined for two equal indices. -/
def exchange (i j x : Index) : Index :=
  if x = i then j else if x = j then i else x

theorem exchange_first (i j : Index) : exchange i j i = j := by
  simp [exchange]

theorem exchange_last (i j : Index) : exchange i j j = i := by
  by_cases eq : j = i <;> simp [exchange, eq]

theorem exchange_fixed {i j x : Index} (hi : x ≠ i) (hj : x ≠ j) :
    exchange i j x = x := by
  simp [exchange, hi, hj]

theorem exchange_twice (i j x : Index) : exchange i j (exchange i j x) = x := by
  by_cases hi : x = i
  · subst x
    rw [exchange_first, exchange_last]
  · by_cases hj : x = j
    · subst x
      rw [exchange_last, exchange_first]
    · rw [exchange_fixed hi hj, exchange_fixed hi hj]

/-- First plan the swap of the new first port with a. To avoid moving
a twice, the other transposition uses the preimage of b under this swap. -/
def place (a b : Index) : Change where
  f := fun x => exchange left a (exchange right (exchange left a b) x)
  g := fun x => exchange right (exchange left a b) (exchange left a x)
  gf := fun x => by simp only [exchange_twice]
  fg := fun x => by simp only [exchange_twice]

variable {a b : Index} {A : Square} {c : Int}

theorem place_first (ne : a ≠ b) : (place a b).f left = a := by
  have off : left ≠ exchange left a b := by
    intro eq
    have h := congrArg (exchange left a) eq
    rw [exchange_first, exchange_twice] at h
    exact ne h
  change exchange left a (exchange right (exchange left a b) left) = a
  rw [exchange_fixed (by decide : left ≠ right) off, exchange_first]

theorem place_last (a b : Index) : (place a b).f right = b := by
  change exchange left a (exchange right (exchange left a b) right) = b
  rw [exchange_first, exchange_twice]

/-- Bring an arbitrary competitor to the original labels. -/
theorem normalize (ne : a ≠ b) (A : Square) (c : Int) :
    Port ((place a b).pull A) left right c ↔ Port A a b c := by
  rw [Change.port_iff, place_first ne, place_last]

/-- Move the original witness out to the prescribed labels. -/
theorem transport (ne : a ≠ b) (A : Square) (c : Int) :
    Port ((place a b).inv.pull A) a b c ↔ Port A left right c := by
  have h := normalize ne ((place a b).inv.pull A) c
  rw [Change.undo] at h
  exact h.symm

/-- Number of direct entries on the two prescribed ports, loops included. -/
def direct (M : Square) (a b : Index) : Nat :=
  PortSupport.mark (M a a) + PortSupport.mark (M a b) +
    PortSupport.mark (M b a) + PortSupport.mark (M b b)

theorem support_plus (p : Port A a b c) : 10 + direct A a b ≤ nonzeroCount A := by
  have h := PortSupport.support_plus ((normalize p.distinct A c).mpr p)
  have h₀ : (place a b).f 0 = a := place_first p.distinct
  have h₃ : (place a b).f 3 = b := place_last a b
  rw [Change.size_eq] at h
  simpa only [PortSupport.directSize, Change.pull, direct, h₀, h₃] using h

theorem support_lower (p : Port A a b c) : 10 ≤ nonzeroCount A := by
  have h := support_plus p
  omega

/-- Count the entries from i to the two interior labels and back. -/
def incident (M : Square) (a b i : Index) : Nat :=
  PortSupport.mark (M i ((place a b).f 1)) + PortSupport.mark (M i ((place a b).f 2)) +
    PortSupport.mark (M ((place a b).f 1) i) + PortSupport.mark (M ((place a b).f 2) i)

theorem support_exact (p : Port A a b c) :
    nonzeroCount A = 10 ↔
      direct A a b = 0 ∧ incident A a b a = 3 ∧ incident A a b b = 3 := by
  have h := PortSupport.support_eq ((normalize p.distinct A c).mpr p)
  have h₀ : (place a b).f 0 = a := place_first p.distinct
  have h₃ : (place a b).f 3 = b := place_last a b
  rw [Change.size_eq] at h
  simpa only [PortSupport.directSize, PortSupport.incident, Change.pull, direct,
    incident, h₀, h₃] using h

theorem no_direct (p : Port A a b c) (size : nonzeroCount A = 10) :
    A a a = 0 ∧ A a b = 0 ∧ A b a = 0 ∧ A b b = 0 := by
  have h := support_plus p
  unfold direct at h
  rw [← PortSupport.mark_zero (A a a), ← PortSupport.mark_zero (A a b),
      ← PortSupport.mark_zero (A b a), ← PortSupport.mark_zero (A b b)]
  omega

theorem even_value (p : Port A a b c) : (2 : Int) ∣ c :=
  PortSupport.transfer_even ((normalize p.distinct A c).mpr p)

theorem small_value (p : Port A a b c) (few : largeCount A ≤ 1) :
    c = -2 ∨ c = 2 := by
  apply PortSupport.small_transfer ((normalize p.distinct A c).mpr p)
  rw [Change.large_eq]
  exact few

/-- Only used as an attained minimum at a feasible common value. -/
def minimumLarge (c : Int) : Nat := if c = -2 ∨ c = 2 then 0 else 2

theorem large_lower (p : Port A a b c) : minimumLarge c ≤ largeCount A := by
  unfold minimumLarge
  split
  · exact Nat.zero_le _
  · rename_i other
    by_cases few : largeCount A ≤ 1
    · exact False.elim (other (small_value p few))
    · omega

theorem minimum_double (k : Int) (ne : k ≠ 0) :
    minimumLarge (2*k) = if 1 < k.natAbs then 2 else 0 := by
  by_cases high : 1 < k.natAbs
  · have other : ¬ (2*k = -2 ∨ 2*k = 2) := by
      intro eq
      have cases_k : k = -1 ∨ k = 1 := by omega
      rcases cases_k with h | h
      · rw [h] at high
        exact (by decide : ¬ (1 < (-1 : Int).natAbs)) high
      · rw [h] at high
        exact (by decide : ¬ (1 < (1 : Int).natAbs)) high
    rw [minimumLarge, ite_eq_right other, ite_eq_left high]
  · have small := PortFamily.small_of_flag (x := k) (by simp [PortFamily.big, high])
    unfold PortFamily.Small at small
    have eq : 2*k = -2 ∨ 2*k = 2 := by omega
    rw [minimumLarge, ite_eq_left eq, ite_eq_right high]

/-- The order-four family relabeled to place its ports at a and b when they differ. -/
def witness (a b : Index) (k : Int) : Square :=
  (place a b).inv.pull (PortFamily.family k)

theorem witness_port (ne : a ≠ b) (k : Int) (hk : k ≠ 0) :
    Port (witness a b k) a b (2 * k) :=
  (transport ne (PortFamily.family k) (2*k)).mpr (PortFamily.family_port k hk)

theorem witness_size (a b : Index) (k : Int) (hk : k ≠ 0) :
    nonzeroCount (witness a b k) = 10 := by
  rw [witness, Change.size_eq, PortFamily.nonzero_count k hk]

theorem witness_large (a b : Index) (k : Int) :
    largeCount (witness a b k) = if 1 < k.natAbs then 2 else 0 := by
  rw [witness, Change.large_eq, PortFamily.large_count]

/-- The same witness minimizes both counts. The competing matrix is
unrestricted apart from the original port conditions. -/
theorem joint_minimum (a b : Index) (ne : a ≠ b) (k : Int) (hk : k ≠ 0) :
    ∃ M : Square, Port M a b (2*k) ∧ nonzeroCount M = 10 ∧
      largeCount M = (if 1 < k.natAbs then 2 else 0) ∧
      ∀ B : Square, Port B a b (2*k) →
        nonzeroCount M ≤ nonzeroCount B ∧ largeCount M ≤ largeCount B := by
  refine ⟨witness a b k, witness_port ne k hk, witness_size a b k hk,
    witness_large a b k, ?_⟩
  intro B q
  rw [witness_size a b k hk, witness_large a b k, ← minimum_double k hk]
  exact ⟨support_lower q, large_lower q⟩

theorem witness_iff (ne : a ≠ b) (k c : Int) :
    Port (witness a b k) a b c ↔ k ≠ 0 ∧ c = 2 * k :=
  (transport ne (PortFamily.family k) c).trans (PortFamily.family_iff k c)

theorem possible (a b : Index) (c : Int) :
    (∃ M : Square, Port M a b c) ↔ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c := by
  constructor
  · rintro ⟨M,p⟩
    exact ⟨p.distinct, p.nonzero, even_value p⟩
  · rintro ⟨ne,nz,k,rfl⟩
    exact ⟨witness a b k, witness_port ne k (by omega)⟩

/-- Classification at arbitrary ordered labels and a prescribed common
transfer. The last conjunct gives a single simultaneous minimizer. -/
theorem classification (a b : Index) (c : Int) :
    ((∃ M : Square, Port M a b c) ↔ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) ∧
    (∀ M : Square, Port M a b c →
       10 ≤ nonzeroCount M ∧ minimumLarge c ≤ largeCount M) ∧
    ((a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) →
      ∃ M : Square, Port M a b c ∧ nonzeroCount M = 10 ∧
        largeCount M = minimumLarge c ∧
        ∀ B : Square, Port B a b c →
          nonzeroCount M ≤ nonzeroCount B ∧ largeCount M ≤ largeCount B) := by
  refine ⟨possible a b c, fun _ p => ⟨support_lower p, large_lower p⟩, ?_⟩
  rintro ⟨ne,nz,k,rfl⟩
  have hk : k ≠ 0 := by omega
  obtain ⟨M,p,size,mag,opt⟩ := joint_minimum a b ne k hk
  exact ⟨M,p,size,mag.trans (minimum_double k hk).symm,opt⟩

/-- Exactly the two transfers of magnitude two have a ten-entry
realization with the signed unit alphabet at distinct ports. -/
theorem signed_unit_iff (a b : Index) (c : Int) :
    (∃ M : Square, Port M a b c ∧ nonzeroCount M = 10 ∧
      ∀ i j, (M i j).natAbs ≤ 1) ↔ a ≠ b ∧ (c = -2 ∨ c = 2) := by
  constructor
  · rintro ⟨M,p,_,bound⟩
    have z := (largeCount_zero M).mpr bound
    exact ⟨p.distinct, small_value p (by omega)⟩
  · rintro ⟨ne,unit⟩
    have nz : c ≠ 0 := by omega
    have even : (2 : Int) ∣ c := by
      rcases unit with eq | eq
      · exact ⟨-1, by omega⟩
      · exact ⟨1, by omega⟩
    obtain ⟨M,p,size,mag,_⟩ := (classification a b c).2.2 ⟨ne,nz,even⟩
    rw [minimumLarge, ite_eq_left unit] at mag
    exact ⟨M,p,size,(largeCount_zero M).mp mag⟩

end PortFour
end
