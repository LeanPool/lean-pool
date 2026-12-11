/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call41NativeStaticSelection
public import LeanPool.C173.C173StaticEq30NativeInitialPower
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The exact smaller-center site cancellation, with distinct temporal rows -/
@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace C173.RookPath
open Call35 (Atom Color Row rowValue feasibleAtom feasibleCount nativeSites sumRows)
open Call38 (PairGraph Site)
open StaticEq30 (adjacency natSite native_site_mem)

private def dropFlag {n : ℕ} : Atom (Fin n × Bool) → Atom (Fin n)
  | .mean p => .mean p.1
  | .pair k p q => .pair k p.1 q.1

private theorem native_count_equal {n : ℕ} (hn : n ≤ 3) (r : Row (Fin n)) :
    feasibleCount (adjacency .rook) (nativeSites n) r =
      feasibleCount (adjacency .shrikhande) (nativeSites n) r := by
  let h4 : n ≤ 4 := by omega
  let pat := Call41.literalClass r h4
  let scl : ℝ := Call41.literalScale r h4
  have hp : Call32.picksK4 pat = false := Call41.lower_order_no_literalK4 r (by omega)
  have hPat := Call32.native_pattern_contrast pat
  rw [hp] at hPat
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hPat
  have hR := Call41.literal_classReadback (R := ℝ) Call05.rookAdj Call05.spectral_inputs.1 r h4
  have hS := Call41.literal_classReadback (R := ℝ) Call05.shrikhandeAdj
    Call05.spectral_inputs.2 r h4
  unfold Call35.classReadback at hR hS
  have he := hR.trans ((congrArg (fun a : ℕ ↦ OfNat.ofNat (α := ℝ) a * scl) hPat).trans hS.symm)
  simpa only [Nat.mod_zero, adjacency] using (Lean.Grind.IsCharP.ofNat_ext_iff (α := ℝ) 0).1 he

private def vals {n : ℕ} (x : Fin n → Site) : Fin n → ℕ := fun i ↦ (x i).val

private theorem vals_mem {n : ℕ} (x : Fin n → Site) : vals x ∈ nativeSites n := by
  rw [Call41.nativeSites_eq_boxes, Call41.mem_boxes]
  exact fun i ↦ List.mem_range.2 (x i).isLt

private theorem site_vals_ae {n : ℕ} {f : Fin n → ℕ} (hf : f ∈ nativeSites n) :
    vals (natSite ∘ f) = f :=
  funext fun i ↦ Nat.mod_eq_of_lt (native_site_mem hf i)

private theorem feasibility_vals {n : ℕ} (G : PairGraph) (x : Fin n → Site) (z : Atom (Fin n)) :
    feasibleAtom (Call38.adj G) x z = feasibleAtom (adjacency G) (vals x) z := by
  cases z with
  | mean i => rfl
  | pair k i j =>
    cases k with
    | identity =>
      unfold feasibleAtom
      have h : x i = x j ↔ vals x i = vals x j := ⟨fun h ↦ congrArg Fin.val h, Fin.ext⟩
      by_cases he : x i = x j
      · simp only [he, h.mp he, decide_true]
      · have he' : vals x i ≠ vals x j := fun h' ↦ he (h.mpr h')
        simp only [he, he', decide_false]
    | adjacency => cases G <;> rfl
    | free => rfl

private theorem feasibility_all_vals {n : ℕ} (G : PairGraph) (x : Fin n → Site) (r : Row (Fin n)) :
    r.all (feasibleAtom (Call38.adj G) x) = r.all (feasibleAtom (adjacency G) (vals x)) := by
  rw [show feasibleAtom (Call38.adj G) x = feasibleAtom (adjacency G) (vals x) from
    funext (feasibility_vals G x)]

private theorem native_card_filter {n : ℕ} (G : PairGraph) (r : Row (Fin n)) :
    ((univ : Finset (Fin n → Site)).filter (fun x ↦ r.all (feasibleAtom (Call38.adj G) x))).card =
      feasibleCount (adjacency G) (nativeSites n) r := by
  classical
  let pred (x : Fin n → ℕ) := r.all (feasibleAtom (adjacency G) x)
  let ns := (nativeSites n).filter pred
  have hn : (nativeSites n).Nodup := by
    rw [Call41.nativeSites_eq_boxes]
    exact Call41.boxes_nodup _ (fun _ ↦ List.nodup_range)
  have hnd : ns.Nodup := hn.filter _
  have hlen : ns.toFinset.card = ns.length := by
    rw [List.card_toFinset, List.dedup_eq_self.2 hnd]
  change _ = ns.length
  rw [← hlen]
  apply Finset.card_bij (fun x _ ↦ vals x)
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨vals_mem x, ?_⟩
    change r.all (feasibleAtom (adjacency G) (vals x)) = true
    rw [← feasibility_all_vals G x r]
    exact hx.2
  · intro x _ y _ hxy
    exact funext fun i ↦ Fin.ext (congrFun hxy i)
  · intro f hf
    rw [List.mem_toFinset, List.mem_filter] at hf
    let x : Fin n → Site := natSite ∘ f
    have he : vals x = f := site_vals_ae hf.1
    have hx : x ∈ (univ : Finset (Fin n → Site)).filter
        (fun x ↦ r.all (feasibleAtom (Call38.adj G) x)) := by
      rw [Finset.mem_filter, feasibility_all_vals, he]
      exact ⟨mem_univ _, hf.2⟩
    exact ⟨x, hx, he⟩

/-- For any means and arbitrary date/flag-dependent I, A, J scalar arrays,
keep the graph relations on their original spatial centers. -/
def flaggedSelected {n : ℕ} (G : PairGraph) (x : Fin n → Site)
    (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ) :
    Color → (Fin n × Bool) → (Fin n × Bool) → ℝ
  | .identity, p, q => if x p.1 = x q.1 then w .identity p q else 0
  | .adjacency, p, q => if Call38.adj G (x p.1) (x q.1) then w .adjacency p q else 0
  | .free, p, q => w .free p q

private theorem flagged_row_factor {n : ℕ} (G : PairGraph) (x : Fin n → Site)
    (m : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (r : Row (Fin n × Bool)) :
    rowValue m (flaggedSelected G x w) r =
      if (r.map dropFlag).all (feasibleAtom (Call38.adj G) x) then rowValue m w r else 0 := by
  induction r with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | mean p =>
      cases h : (zs.map dropFlag).all (feasibleAtom (Call38.adj G) x) <;>
        simp [dropFlag, feasibleAtom, rowValue, ih, h]
    | pair k p q =>
      cases k with
      | identity =>
        by_cases hp : x p.1 = x q.1 <;>
          cases h : (zs.map dropFlag).all (feasibleAtom (Call38.adj G) x) <;>
          simp [dropFlag, feasibleAtom, rowValue, flaggedSelected, ih, hp, h]
      | adjacency =>
        cases hp : Call38.adj G (x p.1) (x q.1) <;>
          cases h : (zs.map dropFlag).all (feasibleAtom (Call38.adj G) x) <;>
          simp [dropFlag, feasibleAtom, rowValue, flaggedSelected, ih, hp, h]
      | free =>
        cases h : (zs.map dropFlag).all (feasibleAtom (Call38.adj G) x) <;>
          simp [dropFlag, feasibleAtom, rowValue, flaggedSelected, ih, h]

private theorem site_row_sum {n : ℕ} (G : PairGraph)
    (m : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (r : Row (Fin n × Bool)) :
    (∑ x : Fin n → Site, rowValue m (flaggedSelected G x w) r) =
      (feasibleCount (adjacency G) (nativeSites n) (r.map dropFlag) : ℝ) * rowValue m w r := by
  classical
  rw [← native_card_filter G (r.map dropFlag)]
  simp_rw [flagged_row_factor]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_rows_comm' {X Z : Type} [Fintype X] (F : X → Z → ℝ) (xs : List Z) :
    (∑ x, sumRows (F x) xs) = sumRows (fun a ↦ ∑ x, F x a) xs := by
  induction xs with
  | nil => simp [sumRows]
  | cons a xs ih =>
    change (∑ x, (F x a + sumRows (F x) xs)) = (∑ x, F x a) + sumRows (fun z ↦ ∑ x, F x z) xs
    rw [sum_add_distrib, ih]

/-- All actual ordered Wick sums on up to three original spatial centers
cancel for any repeated flagged labels, means, and unrestricted mixed-time
I/A/J coefficients. Exact feasible counts come from the checked four-mask
certificate with unused centers isolated. -/
theorem three_center_wick_cancel {n fuel : ℕ} (hn : n ≤ 3)
    (m : Fin n × Bool → ℝ) (w : Color → (Fin n × Bool) → (Fin n × Bool) → ℝ)
    (xs : List (Fin n × Bool)) :
    (∑ x : Fin n → Site, Call17.wickFuel m
      (fun p q ↦ flaggedSelected .rook x w .identity p q +
        flaggedSelected .rook x w .adjacency p q + flaggedSelected .rook x w .free p q) fuel xs) =
    ∑ x : Fin n → Site, Call17.wickFuel m
      (fun p q ↦ flaggedSelected .shrikhande x w .identity p q +
        flaggedSelected .shrikhande x w .adjacency p q + flaggedSelected .shrikhande x w
          .free p q) fuel xs := by
  simp_rw [← Call35.coloredRows_value]
  rw [sum_rows_comm', sum_rows_comm']
  unfold sumRows
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [site_row_sum, site_row_sum, native_count_equal hn]

end C173.RookPath
