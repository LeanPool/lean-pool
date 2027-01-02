/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Projective

/-! # Enumerate -/

@[expose] public section

namespace Sun273568.Projective
open Geo Mark OddGrid Sun273568.Field

/-- The spec data for the enumerate construction. -/
def spec (F : Family) : List (ℕ × Bool) :=
  (F.b.p,true) :: F.b.other.map (fun a => (a.1, a.2.2.1 == 2))

lemma spec_primes (F : Family) : (spec F).map Prod.fst = primes F := by
  simp [spec,primes,Function.comp_def]

/-- The options data for the enumerate construction. -/
def options (p : ℕ) (s : Bool) : List Vec :=
  (probes p).filter (fun z => (List.range p).any (fun j =>
    (!s || j != 0) && sqTest p z j))

theorem eligible {q : ℕ} {s : Bool} {z : Vec}
    (hp : cut q z ∈ probes q) (hs : Grid.Square z q s) :
    cut q z ∈ options q s := by
  obtain ⟨j,hj,hne,h⟩ := hs
  apply List.mem_filter.mpr
  refine ⟨hp,List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,?_⟩⟩
  rw [Bool.and_eq_true]
  constructor
  · cases s with
    | false => rfl
    | true => simp [hne rfl]
  · have hh := ((cut_dot q z z).add (Int.ModEq.refl ((j : ℤ) ^ 2))).trans h
    exact beq_iff_eq.mpr (Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.mp hh))

/-- The merge coord data for the enumerate construction. -/
def mergeCoord (p Q a b : ℤ) : ℤ :=
  (a * (Q * Int.gcdB p Q) + b * (p * Int.gcdA p Q)) % (p * Q)

lemma mergeCoord_ok {p Q : ℤ} (hc : Int.gcd p Q = 1) (x : ℤ) :
    mergeCoord p Q (x % p) (x % Q) = x % (p * Q) := by
  have he := Int.gcd_eq_gcd_ab p Q
  rw [hc,Int.natCast_one] at he
  unfold mergeCoord
  apply Int.modEq_iff_dvd.mpr
  refine ⟨x / p * Int.gcdB p Q + x / Q * Int.gcdA p Q,?_⟩
  linear_combination x * he - Q * Int.gcdB p Q * (Int.emod_add_mul_ediv x p)
    - p * Int.gcdA p Q * (Int.emod_add_mul_ediv x Q)

/-- The merge data for the enumerate construction. -/
def merge (p Q : ℤ) (a b : Vec) : Vec :=
  (mergeCoord p Q a.1 b.1, mergeCoord p Q a.2.1 b.2.1, mergeCoord p Q a.2.2 b.2.2)

lemma merge_ok {p Q : ℤ} (hc : Int.gcd p Q = 1) (z : Vec) :
    merge p Q (cut p z) (cut Q z) = cut (p * Q) z :=
  Prod.ext (mergeCoord_ok hc _) (Prod.ext (mergeCoord_ok hc _) (mergeCoord_ok hc _))

/-- The vectors data for the enumerate construction. -/
def vectors : List (ℕ × Bool) → List Vec
  | [] => [(0,0,0)]
  | (p,s)::l =>
    let tail := vectors l
    let Q := product (l.map Prod.fst)
    (options p s).flatMap fun a => tail.map (merge p Q a)

lemma enumerated {l : List (ℕ × Bool)} (hv : valid (l.map Prod.fst) = true)
    (z : Vec) (h : ∀ a ∈ l, cut a.1 z ∈ options a.1 a.2) :
    cut (product (l.map Prod.fst)) z ∈ vectors l := by
  induction l with
  | nil => simp [product,vectors,cut]
  | cons a l ih =>
    rcases a with ⟨p,s⟩
    simp only [List.map_cons,valid,Bool.and_eq_true,beq_iff_eq] at hv
    rw [vectors,List.map_cons,product]
    refine List.mem_flatMap.mpr ⟨cut p z,h (p,s) List.mem_cons_self,?_⟩
    exact List.mem_map.mpr ⟨_,ih hv.2 (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      merge_ok hv.1.2 z⟩

theorem member {F : Family} {z : Vec} (hf : F ∈ allFamilies)
    (hz : Admitted F (modulus F) z) (hn : Normal F z) : z ∈ vectors (spec F) := by
  obtain ⟨hm,hv⟩ := family_facts F hf
  rw [← spec_primes] at hm hv
  have h : ∀ a ∈ spec F, cut a.1 z ∈ options a.1 a.2 := by
    intro a ha
    apply eligible (hn a.1 (by rw [← spec_primes];exact List.mem_map.mpr ⟨a,ha,rfl⟩))
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hz.2.1
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hz.2.2 b hb
  have hs := enumerated hv z h
  rwa [hm,hz.1] at hs

lemma length_vectors (l : List (ℕ × Bool)) :
    (vectors l).length = (l.map (fun a => (options a.1 a.2).length)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨p,s⟩
    rw [vectors,List.map_cons,List.prod_cons,← ih]
    generalize options p s = L
    induction L with
    | nil => simp
    | cons a L i =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      rw [i,Nat.succ_mul,Nat.add_comm]

/-- The vector membership test replaces all admissibility hypotheses. -/
def FiniteTables : Prop :=
  ∀ F ∈ allFamilies, ∀ z ∈ vectors (spec F), ∀ a : Label,
    Candidate F z a → Incident F z a → Twins.Retained F a ∨ Rejected F (modulus F) a.x z

theorem finite_covers (h : FiniteTables) : OddTables :=
  covers fun F hf z hz hn => h F hf z (member hf hz hn)

end Sun273568.Projective
