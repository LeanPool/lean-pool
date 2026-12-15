/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import LeanPool.TopologyByExample.Theorems.CompactLimits
public import LeanPool.TopologyByExample.Operators.CountablePower
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Bases

/-!
# Sequential inverse limits

The carrier consists of compatible points in a countable product. No
surjectivity assumption is needed for nonemptiness or connectedness of limits
of nonempty compact Hausdorff continua.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, C(X (n + 1), X n))

/-- The compatible sequences of an inverse sequence. -/
def carrier : Set (∀ n, X n) := {x | ∀ n, f n (x (n + 1)) = x n}

/-- The inverse limit, with the subspace topology from the product. -/
abbrev Limit := {x : ∀ n, X n // x ∈ carrier f}

/-- The continuous coordinate projection. -/
def projection (n : ℕ) : C(Limit f, X n) where
  toFun x := x.val n
  continuous_toFun := (continuous_apply n).comp continuous_subtype_val

/-- Successive projections obey the bonding equation. -/
@[simp] theorem bonding_projection (n : ℕ) (x : Limit f) :
    f n (projection f (n + 1) x) = projection f n x := x.property n

/-- A finite intersection of coordinate cylinders in the inverse limit. -/
def cylinder (s : Finset ℕ) (U : ∀ n, Set (X n)) : Set (Limit f) :=
  ⋂ n ∈ s, projection f n ⁻¹' U n

/-- Membership in a finite cylinder is coordinatewise. -/
@[simp] theorem mem_cylinder (s : Finset ℕ) (U : ∀ n, Set (X n)) (x : Limit f) :
    x ∈ cylinder f s U ↔ ∀ n ∈ s, projection f n x ∈ U n := by
  simp [cylinder]

/-- Open coordinate sets give an open finite cylinder. -/
theorem isOpen_cylinder (s : Finset ℕ) (U : ∀ n, Set (X n))
    (hU : ∀ n ∈ s, IsOpen (U n)) : IsOpen (cylinder f s U) :=
  isOpen_biInter_finset fun n hn ↦ (hU n hn).preimage (projection f n).continuous

/-- Finite open coordinate cylinders form a basis for the inverse-limit topology. -/
theorem isTopologicalBasis_cylinders :
    IsTopologicalBasis {S : Set (Limit f) | ∃ (s : Finset ℕ) (U : ∀ n, Set (X n)),
      (∀ n ∈ s, IsOpen (U n)) ∧ S = cylinder f s U} := by
  have h := (Topology.IsInducing.subtypeVal (t := carrier f)).isTopologicalBasis
    (isTopologicalBasis_pi fun n : ℕ ↦ isTopologicalBasis_opens (α := X n))
  convert h using 1
  ext S
  constructor
  · rintro ⟨s, U, hU, rfl⟩
    refine ⟨(s : Set ℕ).pi U, ⟨U, s, hU, rfl⟩, ?_⟩
    ext x
    simp [cylinder, projection, Set.mem_pi]
  · rintro ⟨T, ⟨U, s, hU, rfl⟩, rfl⟩
    refine ⟨s, U, hU, ?_⟩
    ext x
    simp [cylinder, projection, Set.mem_pi]

/-- A compatible family of continuous maps determines a continuous map into the limit. -/
def lift {Y : Type*} [TopologicalSpace Y] (g : ∀ n, C(Y, X n))
    (hg : ∀ n y, f n (g (n + 1) y) = g n y) : C(Y, Limit f) where
  toFun y := ⟨fun n ↦ g n y, fun n ↦ hg n y⟩
  continuous_toFun := (continuous_pi fun n ↦ (g n).continuous).subtype_mk _

/-- The lift has the prescribed coordinates. -/
@[simp] theorem projection_lift {Y : Type*} [TopologicalSpace Y] (g : ∀ n, C(Y, X n))
    (hg : ∀ n y, f n (g (n + 1) y) = g n y) (n : ℕ) (y : Y) :
    projection f n (lift f g hg y) = g n y := rfl

/-- Maps into the inverse limit are determined by their coordinate maps. -/
theorem ext_maps {Y : Type*} {g h : Y → Limit f}
    (he : ∀ n y, projection f n (g y) = projection f n (h y)) : g = h := by
  funext y
  apply Subtype.ext
  funext n
  exact he n y

/-- A finite prefix of the compatibility equations. -/
def compatibleThrough (n : ℕ) : Set (∀ i, X i) := {x | ∀ i < n, f i (x (i + 1)) = x i}

/-- Later finite compatibility conditions include all earlier ones. -/
theorem antitone_prefix : Antitone (compatibleThrough f) := by
  intro m n hmn x hx i hi
  exact hx i (hi.trans_le hmn)

/-- Full compatibility is the intersection of all finite prefix conditions. -/
theorem carrier_eq_iInter_prefix : carrier f = ⋂ n, compatibleThrough f n := by
  ext x
  constructor
  · intro hx
    exact mem_iInter.mpr fun _ i _ ↦ hx i
  · intro hx i
    exact mem_iInter.mp hx (i + 1) i (Nat.lt_succ_self i)

/-- Replace the first `n` coordinates by the backwards images of coordinate `n`. -/
def fill : ℕ → (∀ i, X i) → (∀ i, X i)
  | 0, x => x
  | n + 1, x => fill n (Function.update x n (f n (x (n + 1))))

/-- Filling a prefix leaves its last coordinate and all later coordinates unchanged. -/
theorem fill_eq_above (n : ℕ) (x : ∀ i, X i) (i : ℕ) (hi : n ≤ i) :
    fill f n x i = x i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [fill, ih _ (by omega)]
    exact Function.update_of_ne (by omega) _ _

/-- Backwards filling satisfies all equations in the specified prefix. -/
theorem fill_mem_prefix (n : ℕ) (x : ∀ i, X i) : fill f n x ∈ compatibleThrough f n := by
  induction n generalizing x with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    by_cases hin : i < n
    · exact ih _ i hin
    · have hieq : i = n := by omega
      subst i
      simp only [fill, fill_eq_above f n _ (n + 1) (by omega),
        fill_eq_above f n _ n le_rfl, Function.update_self,
        Function.update_of_ne (show n + 1 ≠ n by omega)]

/-- Already compatible prefixes are fixed by backwards filling. -/
theorem fill_eq_self (n : ℕ) (x : ∀ i, X i) (hx : x ∈ compatibleThrough f n) : fill f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill, hx n (Nat.lt_succ_self n), Function.update_eq_self]
    exact ih ((antitone_prefix f (Nat.le_succ n)) hx)

/-- The finite compatibility set is the range of a continuous backwards-filling map. -/
theorem range_fill (n : ℕ) : range (fill f n) = compatibleThrough f n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact fill_mem_prefix f n y
  · intro hx
    exact ⟨x, fill_eq_self f n x hx⟩

/-- Backwards filling is continuous on the full product. -/
theorem continuous_fill (n : ℕ) : Continuous (fill f n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    exact ih.comp (continuous_id.update n ((f n).continuous.comp (continuous_apply (n + 1))))

/-- The compatibility equations are closed when the coordinate spaces are Hausdorff. -/
theorem isClosed_prefix [∀ n, T2Space (X n)] (n : ℕ) : IsClosed (compatibleThrough f n) := by
  simp only [compatibleThrough, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((f i).continuous.comp (continuous_apply (i + 1))) (continuous_apply i)

/-- The inverse-limit carrier is closed in the product of Hausdorff spaces. -/
theorem isClosed_carrier [∀ n, T2Space (X n)] : IsClosed (carrier f) := by
  rw [carrier_eq_iInter_prefix]
  exact isClosed_iInter (isClosed_prefix f)

/-- Compact Hausdorff coordinate spaces give a compact inverse-limit carrier. -/
theorem isCompact_carrier [∀ n, T2Space (X n)] [∀ n, CompactSpace (X n)] :
    IsCompact (carrier f) := (isClosed_carrier f).isCompact

instance [∀ n, T2Space (X n)] [∀ n, CompactSpace (X n)] : CompactSpace (Limit f) :=
  isCompact_iff_compactSpace.mp (isCompact_carrier f)

/-- Every finite compatibility condition has a solution if all factors are nonempty. -/
theorem nonempty_prefix [∀ n, Nonempty (X n)] (n : ℕ) : (compatibleThrough f n).Nonempty := by
  rw [← range_fill]
  exact range_nonempty _

/-- Nonempty compact Hausdorff factors have nonempty inverse limit, without onto bonding maps. -/
theorem nonempty_carrier [∀ n, T2Space (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] : (carrier f).Nonempty := by
  rw [carrier_eq_iInter_prefix]
  exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (compatibleThrough f)
    (antitone_prefix f).directed_ge (nonempty_prefix f)
    (fun n ↦ (isClosed_prefix f n).isCompact) (isClosed_prefix f)

instance [∀ n, T2Space (X n)] [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)] :
    Nonempty (Limit f) := (nonempty_carrier f).to_subtype

/-- Finite compatibility conditions preserve connectedness of the full product. -/
theorem isConnected_prefix [∀ n, ConnectedSpace (X n)] (n : ℕ) :
    IsConnected (compatibleThrough f n) := by
  rw [← range_fill, ← image_univ]
  exact isConnected_univ.image _ (continuous_fill f n).continuousOn

/-- The inverse limit of compact Hausdorff connected spaces is connected. -/
theorem isConnected_carrier [∀ n, T2Space (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, ConnectedSpace (X n)] : IsConnected (carrier f) := by
  rw [carrier_eq_iInter_prefix]
  exact CompactLimits.isConnected_iInter (compatibleThrough f) (antitone_prefix f)
    (fun n ↦ (isClosed_prefix f n).isCompact) (isClosed_prefix f) (isConnected_prefix f)

instance [∀ n, T2Space (X n)] [∀ n, CompactSpace (X n)] [∀ n, ConnectedSpace (X n)] :
    ConnectedSpace (Limit f) := isConnected_iff_connectedSpace.mp (isConnected_carrier f)

instance [∀ n, MetrizableSpace (X n)] : MetrizableSpace (Limit f) :=
  MetrizableSpace.subtype (carrier f)

instance [∀ n, SecondCountableTopology (X n)] : SecondCountableTopology (Limit f) := inferInstance

/-- Surjective bonding maps give surjective coordinate projections. -/
theorem surjective_projection [∀ n, Nonempty (X n)]
    (hsurj : ∀ n, Function.Surjective (f n)) (m : ℕ) :
    Function.Surjective (projection f m) := by
  classical
  intro y
  let g : ∀ n, X n → X (n + 1) := fun n x ↦ (hsurj n x).choose
  have hg (n : ℕ) (x : X n) : f n (g n x) = x := (hsurj n x).choose_spec
  let u : ∀ n, X n := fun n ↦ if h : m ≤ n then
    Nat.leRecOn h (fun {k} ↦ g k) y else Classical.choice inferInstance
  have hu (n : ℕ) (hn : m ≤ n) : f n (u (n + 1)) = u n := by
    simp only [u, dite_eq_left hn, dite_eq_left (show m ≤ n + 1 by omega), Nat.leRecOn_succ hn, hg]
  have hfill : fill f m u ∈ carrier f := by
    intro n
    by_cases hn : n < m
    · exact fill_mem_prefix f m u n hn
    · have hmn : m ≤ n := by omega
      rw [fill_eq_above f m u (n + 1) (by omega), fill_eq_above f m u n hmn]
      exact hu n hmn
  refine ⟨⟨fill f m u, hfill⟩, ?_⟩
  change fill f m u m = y
  simp [fill_eq_above f m u m le_rfl, u, Nat.leRecOn_self]

end TopologyByExample.SequentialInverseLimit
