/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileTaggedWick
public import LeanPool.C173.C173Call41K4Coverage
public import LeanPool.C173.C173Call40Tuple
public import LeanPool.C173.C173Call44ActionWords
public import LeanPool.C173.C173Call29ConditionalWickCore
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Perm.Subperm

/-! # Capacity of literal tagged K4 rows seen by four disjoint probes -/
@[expose] public section
noncomputable section
namespace C173.Call47

open Call35

/-- A row's mean occurrences, keeping each literal transformed tag. -/
def nativeProfileRowMeans {L : Type} (r : Row L) : List L :=
  r.filterMap fun a ↦ match a with
    | .mean i => some i
    | .pair _ _ _ => none

/-- Total number of covariance factors of any color in a literal row. -/
def nativeProfileRowPairs {L : Type} (r : Row L) : Nat :=
  r.countP fun a ↦ match a with
    | .mean _ => false
    | .pair _ _ _ => true

/-- Only adjacency-colored pairs survive the four-probe K4 capacity bound. -/
def nativeProfileIsAdjPair {L : Type} (a : Atom L) : Bool :=
  match a with
  | .pair .adjacency _ _ => true
  | _ => false

private theorem profile_pair_count {L : Type} (r : Row L) :
    (usedLabels r).length = (nativeProfileRowMeans r).length+2*nativeProfileRowPairs r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases a <;>
      simp only [usedLabels,nativeProfileRowMeans,nativeProfileRowPairs,List.countP_cons,
        List.filterMap_cons,List.length_cons,Bool.false_eq_true,reduceIte] at ih ⊢ <;> omega

private theorem profile_adj_pair_count (r : Row (Fin 4 × Bool)) :
    (Call41.literalAdjEdges (r.map nativeProfileCenterAtom)).length =
      r.countP nativeProfileIsAdjPair := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | mean i =>
      simpa [nativeProfileCenterAtom,Call41.literalAdjEdges,nativeProfileIsAdjPair] using ih
    | pair k i j =>
      cases k with
      | identity | free =>
        simpa [nativeProfileCenterAtom,Call41.literalAdjEdges,nativeProfileIsAdjPair] using ih
      | adjacency =>
        by_cases h : i.1 < j.1 <;>
          simp only [List.map_cons,nativeProfileCenterAtom, Call41.literalAdjEdges,
            List.filterMap_cons,
            h,List.length_cons,List.countP_cons,nativeProfileIsAdjPair,reduceIte] <;>
          exact congrArg (· + 1) ih

private theorem profile_adj_pair_le_pair {L : Type} (r : Row L) :
    r.countP nativeProfileIsAdjPair ≤ nativeProfileRowPairs r := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    cases a with
    | mean i => simpa [nativeProfileIsAdjPair,nativeProfileRowPairs] using ih
    | pair k i j =>
      cases k <;> simp only [nativeProfileIsAdjPair,nativeProfileRowPairs,List.countP_cons,
        Bool.false_eq_true,reduceIte] at ih ⊢ <;> omega

private theorem profile_adj_pair_count_eq_imp {L : Type} (r : Row L)
    (h : r.countP nativeProfileIsAdjPair = nativeProfileRowPairs r) :
    ∀ k i j, Atom.pair k i j ∈ r → k = .adjacency := by
  induction r with
  | nil => simp
  | cons a r ih =>
    cases a with
    | mean i =>
      have ht : r.countP nativeProfileIsAdjPair = nativeProfileRowPairs r := by
        simpa [nativeProfileIsAdjPair,nativeProfileRowPairs] using h
      intro k j l hj
      rcases List.mem_cons.mp hj with hj | hj
      · cases hj
      · exact ih ht k j l hj
    | pair k i j =>
      cases k with
      | identity | free =>
        have ht := profile_adj_pair_le_pair r
        simp only [nativeProfileIsAdjPair,nativeProfileRowPairs,List.countP_cons,
          Bool.false_eq_true,reduceIte] at h ht
        omega
      | adjacency =>
        have ht : r.countP nativeProfileIsAdjPair = nativeProfileRowPairs r := by
          simp only [nativeProfileIsAdjPair,nativeProfileRowPairs,List.countP_cons,reduceIte] at h ⊢
          omega
        intro k p q hp
        rcases List.mem_cons.mp hp with hp | hp
        · cases hp; rfl
        · exact ih ht k p q hp

private theorem profile_contains_each_edge (r : Row (Fin 4)) (h : Call41.literalK4 r) :
    Call41.initialEdges ⊆ Call41.literalAdjEdges r := by
  intro e he
  have hm : ∀ i j : Fin 4, (i,j) ∈ Call41.initialEdges ↔ i < j := by decide
  have hij := (hm e.1 e.2).1 he
  apply List.mem_filterMap.2
  rcases h.2.2 e.1 e.2 hij with hE | hE
  · exact ⟨_,hE,by simp [hij]⟩
  · have hji : ¬ e.2 < e.1 := not_lt_of_gt hij
    exact ⟨_,hE,by simp [hji]⟩

/-- Once a literal selected row has enough mean occurrences to be seen
by the four probes, its complete graph uses exactly six single
adjacency edges and exactly four means. The original tagged row remains
intact. The 16-leg bound is the capacity of the four actual force/trace/
endpoint vertices, not an enumeration assumption. -/
theorem nativeProfile_tagged_K4_probe_capacity (r : Row (Fin 4 × Bool))
    (xs : List (Fin 4 × Bool)) (hr : r ∈ coloredRows xs.length xs)
    (hK : Call41.literalK4 (r.map nativeProfileCenterAtom))
    (h16 : xs.length ≤ 16) (hm : 4 ≤ (nativeProfileRowMeans r).length) :
    (nativeProfileRowMeans r).length = 4 ∧ nativeProfileRowPairs r = 6 ∧
      (Call41.literalAdjEdges (r.map nativeProfileCenterAtom)).Perm Call41.initialEdges ∧
        ∀ k i j, Atom.pair k i j ∈ r → k = .adjacency := by
  have hInc := profile_contains_each_edge (r.map nativeProfileCenterAtom) hK
  have hND : Call41.initialEdges.Nodup := by decide
  have hA : 6 ≤ (Call41.literalAdjEdges (r.map nativeProfileCenterAtom)).length :=
    List.Nodup.length_le_of_subset hND hInc
  have hUsed : (usedLabels r).length = xs.length := (coloredRows_preserve_occurrences hr).length_eq
  have hLen := profile_pair_count r
  have hCount := profile_adj_pair_count r
  have hLe := profile_adj_pair_le_pair r
  have hM : (nativeProfileRowMeans r).length = 4 := by omega
  have hP : nativeProfileRowPairs r = 6 := by omega
  have hE : (Call41.literalAdjEdges (r.map nativeProfileCenterAtom)).length =
      Call41.initialEdges.length := by change _ = 6; omega
  have hPerm : Call41.initialEdges.Perm (Call41.literalAdjEdges (r.map nativeProfileCenterAtom)) :=
    (List.subperm_of_subset hND hInc).perm_of_length_le (hE.le)
  exact ⟨hM,hP,hPerm.symm,profile_adj_pair_count_eq_imp r (by omega)⟩

/-- Scalar covariance product retained after removing only the mean
letters of the selected original polynomial row. -/
def nativeProfileRowPairWeight {L : Type} (w : Color → L → L → ℝ) : Row L → ℝ
  | [] => 1
  | .mean _ :: r => nativeProfileRowPairWeight w r
  | .pair k a b :: r => w k a b * nativeProfileRowPairWeight w r

/-- Exact factorization, so the measured four-probe annihilation may
inspect mean time slots without making any assumption on the covariances. -/
theorem nativeProfile_tagged_mean_pair_factor {L : Type} (μ : L → ℝ) (w : Color → L → L → ℝ)
    (r : Row L) :
    rowValue μ w r = C173.Call29.occurrenceProduct μ (nativeProfileRowMeans r) *
      nativeProfileRowPairWeight w r := by
  induction r with
  | nil =>
    simp [rowValue, nativeProfileRowMeans, nativeProfileRowPairWeight,
      C173.Call29.occurrenceProduct]
  | cons a r ih =>
    cases a <;>
      simp only [rowValue,nativeProfileRowMeans,List.filterMap_cons,C173.Call29.occurrenceProduct,
        nativeProfileRowPairWeight,ih] <;> ring

private theorem profile_linear_vertex_length (k : Call40.VertexKind) (hk : k ∈ Call44.linearKinds) :
    k.legTypes.length ≤ 4 := by
  cases k <;> simp [Call44.linearKinds,Call40.VertexKind.legTypes] at hk ⊢

/-- Four choices from the original linear action carry at most sixteen
original leg occurrences (trace has only two). -/
theorem nativeProfile_four_linear_tuple_capacity (kind : Fin 4 → Call40.VertexKind)
    (hk : ∀ i, kind i ∈ Call44.linearKinds) :
    (Call40.tupleLegs kind).length ≤ 16 := by
  have h0 := profile_linear_vertex_length (kind 0) (hk 0)
  have h1 := profile_linear_vertex_length (kind 1) (hk 1)
  have h2 := profile_linear_vertex_length (kind 2) (hk 2)
  have h3 := profile_linear_vertex_length (kind 3) (hk 3)
  have hF : List.finRange 4 = [0,1,2,3] := by decide
  unfold Call40.tupleLegs
  rw [hF]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_map,List.length_nil]
  omega

end C173.Call47
