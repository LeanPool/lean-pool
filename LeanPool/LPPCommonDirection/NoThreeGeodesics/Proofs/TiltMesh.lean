/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.TiltListEndpoints
public import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Destutter
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Fine meshes of ordered tilts

Continuity on a compact direction interval gives finite tilt meshes with arbitrarily small
steps. Collapsing equal tilts and restoring the endpoints gives the strict subdivisions used in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open Set

namespace LPP.NoThreeGeodesics

/-- Scalar coordinate along a southeast ordered tilt chain, `eq:chain-eta`. -/
def tiltArclength (h : ℝ × ℝ) : ℝ := h.1 - h.2

/-- Strictly ordered tilts have strictly increasing arclength, `eq:chain-eta`. -/
theorem tiltArclength_lt_of_strictlyBefore {h h' : ℝ × ℝ}
    (hh : TiltStrictlyBefore h h') : tiltArclength h < tiltArclength h' := by
  rcases lt_or_eq_of_le hh.1 with hfirst | hfirst
  · unfold tiltArclength
    linarith only [hfirst, hh.2.1]
  · have hsecond : h'.2 < h.2 := by
      rcases lt_or_eq_of_le hh.2.1 with hlt | heq
      · exact hlt
      · exact False.elim (hh.2.2 (Prod.ext hfirst heq.symm))
    unfold tiltArclength
    linarith only [hfirst, hsecond]

private noncomputable def directionAtCoordinate (x : Set.Ioo (0 : ℝ) 1) : Direction :=
  LPP.Busemann.directionCoordinateHomeomorph.symm x

private theorem directionAtCoordinate_first (x : Set.Ioo (0 : ℝ) 1) :
    ((directionAtCoordinate x).val.1 : ℝ) = x.val :=
  by
    change (LPP.Busemann.directionCoordinateHomeomorph
      (LPP.Busemann.directionCoordinateHomeomorph.symm x)).val = x.val
    exact congrArg Subtype.val
      (LPP.Busemann.directionCoordinateHomeomorph.apply_symm_apply x)

private noncomputable def bracketDirection (x₁ x₂ : ℝ) (hx₁ : 0 < x₁)
    (hx₂ : x₂ < 1) (x : Set.Icc x₁ x₂) : Direction :=
  directionAtCoordinate ⟨x.val, ⟨lt_of_lt_of_le hx₁ x.property.1, lt_of_le_of_lt x.property.2 hx₂⟩⟩

private theorem bracketDirection_continuous (x₁ x₂ : ℝ) (hx₁ : 0 < x₁)
    (hx₂ : x₂ < 1) :
    Continuous (bracketDirection x₁ x₂ hx₁ hx₂) := by
  change Continuous (fun x : Set.Icc x₁ x₂ =>
    LPP.Busemann.directionCoordinateHomeomorph.symm
      ⟨x.val, ⟨lt_of_lt_of_le hx₁ x.property.1, lt_of_le_of_lt x.property.2 hx₂⟩⟩)
  exact LPP.Busemann.directionCoordinateHomeomorph.symm.continuous.comp (by
    apply continuous_induced_rng.2
    exact continuous_subtypeVal)

private theorem bracketDirection_first (x₁ x₂ : ℝ) (hx₁ : 0 < x₁)
    (hx₂ : x₂ < 1) (x : Set.Icc x₁ x₂) :
    ((bracketDirection x₁ x₂ hx₁ hx₂ x).val.1 : ℝ) = x.val := by
  exact directionAtCoordinate_first _

private noncomputable def compactTiltBracketMap {f : Direction → ℝ × ℝ}
    (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : x₂ < 1) :
    Set.Icc x₁ x₂ → ℝ × Direction := fun x =>
      (tiltArclength (f (bracketDirection x₁ x₂ hx₁ hx₂ x)),
        bracketDirection x₁ x₂ hx₁ hx₂ x)

private theorem compactTiltBracketMap_continuous {f : Direction → ℝ × ℝ}
    (hf : Continuous f) (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : x₂ < 1) :
    Continuous (compactTiltBracketMap (f := f) x₁ x₂ hx₁ hx₂) := by
  let G := bracketDirection x₁ x₂ hx₁ hx₂
  have hG := bracketDirection_continuous x₁ x₂ hx₁ hx₂
  have hF : Continuous (fun x => tiltArclength (f (G x))) := by
    dsimp [tiltArclength]
    exact (continuous_fst.sub continuous_snd).comp (hf.comp hG)
  change Continuous (fun x => (tiltArclength (f (G x)), G x))
  exact continuous_prodMk.mpr ⟨hF, hG⟩

private theorem exists_dense_direction_near_coordinate
    (D : Set Direction) (hD : Dense D) (x : Set.Ioo (0 : ℝ) 1)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η ∈ D, |(η.val.1 : ℝ) - x.val| < ρ := by
  have hcoord : Continuous (fun η : Direction => (η.val.1 : ℝ)) := by fun_prop
  let U : Set Direction := (fun η => (η.val.1 : ℝ)) ⁻¹' Set.Ioo (x.val - ρ) (x.val + ρ)
  have hUopen : IsOpen U := isOpen_Ioo.preimage hcoord
  have hUnonempty : U.Nonempty := by
    refine ⟨directionAtCoordinate x, ?_⟩
    change x.val - ρ < (directionAtCoordinate x).val.1 ∧
      (directionAtCoordinate x).val.1 < x.val + ρ
    rw [directionAtCoordinate_first]
    constructor <;> linarith
  obtain ⟨η, hηD, hηU⟩ := hD.exists_mem_open hUopen hUnonempty
  change x.val - ρ < (η.val.1 : ℝ) ∧ (η.val.1 : ℝ) < x.val + ρ at hηU
  exact ⟨η, hηD, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private theorem direction_bracket_bounds {f : Direction → ℝ × ℝ}
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (ζ₁ ζ₂ : Direction)
    (hgap : tiltArclength (f ζ₁) < tiltArclength (f ζ₂)) :
    0 < (ζ₁.val.1 : ℝ) ∧ (ζ₂.val.1 : ℝ) < 1 ∧
      (ζ₁.val.1 : ℝ) < (ζ₂.val.1 : ℝ) := by
  have hx₁ : 0 < (ζ₁.val.1 : ℝ) := by exact_mod_cast ζ₁.property.1
  have hx₂ : (ζ₂.val.1 : ℝ) < 1 := by
    have hy : 0 < (ζ₂.val.2 : ℝ) := by exact_mod_cast ζ₂.property.2.1
    linarith only [ζ₂.property.2.2, hy]
  have hx₁₂ : (ζ₁.val.1 : ℝ) < (ζ₂.val.1 : ℝ) := by
    by_contra hnot
    have hrev := hmono ζ₂ ζ₁ (le_of_not_gt hnot)
    have harc : tiltArclength (f ζ₂) ≤ tiltArclength (f ζ₁) := by
      unfold tiltArclength
      linarith only [hrev.1, hrev.2]
    exact (not_le_of_gt hgap) harc
  exact ⟨hx₁, hx₂, hx₁₂⟩

private theorem exists_mesh_with_small_gap (L δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ (0 : ℝ) < N ∧ (3 / 2 : ℝ) * (L / (N : ℝ)) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * L / (2 * δ))
  let N := max 2 n
  have hN2 : 2 ≤ N := le_max_left 2 n
  have hNreal : 0 < (N : ℝ) := by positivity
  have hnreal : 3 * L / (2 * δ) < (n : ℝ) := by exact_mod_cast hn
  have hNlarge : 3 * L / (2 * δ) < (N : ℝ) := by
    have hnle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 2 n)
    exact lt_of_lt_of_le hnreal hnle
  have hmeshGap : (3 / 2 : ℝ) * (L / (N : ℝ)) < δ := by
    rw [show (3 / 2 : ℝ) * (L / (N : ℝ)) = (3 * L) / (2 * (N : ℝ)) by field_simp]
    have hscaled := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hNlarge
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (N : ℝ))).2
    nlinarith only [hscaled]
  exact ⟨N, hN2, hNreal, hmeshGap⟩

/--
A compact-bracket mesh in a dense set retains its endpoints and has fine adjacent arclength
steps, allowing equal adjacent tilts, `eq:chain-eta`.
-/
theorem exists_dense_tilt_mesh {f : Direction → ℝ × ℝ} (hf : Continuous f) (hmono : ∀ ξ ζ :
    Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) → (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2) (D : Set
    Direction) (hD : Dense D) (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D) (hζ :
    TiltStrictlyBefore (f ζ₁) (f ζ₂)) (ε : ℝ) (hε : 0 < ε) : ∃ tail : List Direction, tail ≠ [] ∧
    tail.getLast? = some ζ₂ ∧ (ζ₁ :: tail).IsChain (fun ξ ζ =>
        (tiltArclength (f ξ) < tiltArclength (f ζ) ∧ tiltArclength (f ζ) - tiltArclength (f ξ) ≤
          ε) ∨ tiltArclength (f ξ) = tiltArclength (f ζ)) ∧
      ∀ ξ ∈ tail, ξ ∈ D := by
  classical
  let a : Direction → ℝ := fun ξ => tiltArclength (f ξ)
  have hΔ : a ζ₁ < a ζ₂ := tiltArclength_lt_of_strictlyBefore hζ
  have hbracket := direction_bracket_bounds hmono ζ₁ ζ₂ (by simpa [a] using hΔ)
  have hx₁ := hbracket.1
  have hx₂ := hbracket.2.1
  have hx₁₂ := hbracket.2.2
  let x₁ := (ζ₁.val.1 : ℝ)
  let x₂ := (ζ₂.val.1 : ℝ)
  let L := x₂ - x₁
  have hL : 0 < L := by dsimp [L, x₁, x₂]; linarith
  let B := compactTiltBracketMap (f := f) x₁ x₂ (by dsimp [x₁]; exact hx₁)
    (by dsimp [x₂]; exact hx₂)
  let G : Set.Icc x₁ x₂ → Direction := fun x => (B x).2
  let F : Set.Icc x₁ x₂ → ℝ := fun x => (B x).1
  have hB : Continuous B := compactTiltBracketMap_continuous (f := f) hf x₁ x₂
    (by dsimp [x₁]; exact hx₁) (by dsimp [x₂]; exact hx₂)
  have hF : Continuous F := continuous_fst.comp hB
  -- `eq:chain-eta`: uniform continuity on the compact bracket controls mesh jumps.
  obtain ⟨δ, hδ, hFnear⟩ := (Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hF)) ε hε
  obtain ⟨N, hN2, hNreal, hmeshGap⟩ := exists_mesh_with_small_gap L δ hδ
  let q := L / (N : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  let ρ := q / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let target : ℕ → ℝ := fun j => x₁ + ((j : ℝ) / (N : ℝ)) * L
  have htarget0 : target 0 = x₁ := by simp [target]
  have htargetN : target N = x₂ := by
    dsimp [target, x₁, x₂, L]
    field_simp
    ring
  have htargetSucc (j : ℕ) : target (j + 1) = target j + q := by
    dsimp only [target, q]
    push_cast
    ring
  have hNq : (N : ℝ) * q = L := by dsimp [q]; field_simp
  have hx₂repr : x₂ = x₁ + (N : ℝ) * q := by
    calc
      x₂ = x₁ + L := by dsimp [x₁, x₂, L]; ring
      _ = x₁ + (N : ℝ) * q := by rw [hNq]
  have htargetQ (j : ℕ) : target j = x₁ + (j : ℝ) * q := by
    dsimp [target, q]
    ring
  -- `eq:chain-eta`: select dense directions close to the interior mesh points.
  have hselect (j : ℕ) (hj₀ : 0 < j) (hjN : j < N) : ∃ η ∈ D, |(η.val.1 : ℝ) - target j| < ρ := by
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hj₀
    have hjNreal : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    have htargetBounds : x₁ < target j ∧ target j < x₂ := by
      rw [htargetQ, hx₂repr]
      constructor
      · exact lt_add_of_pos_right _ (mul_pos hjreal hq)
      · have hjNpos : 0 < (N : ℝ) - (j : ℝ) := sub_pos.mpr hjNreal
        have hgap := mul_pos hjNpos hq
        nlinarith only [hgap]
    let x : Set.Ioo (0 : ℝ) 1 := ⟨target j, ⟨lt_trans (by dsimp [x₁]; exact hx₁) htargetBounds.1,
        lt_trans htargetBounds.2 (by dsimp [x₂]; exact hx₂)⟩⟩
    obtain ⟨η, hηD, hηclose⟩ := exists_dense_direction_near_coordinate D hD x ρ hρ
    exact ⟨η, hηD, hηclose⟩
  choose picked hpicked using hselect
  let η : ℕ → Direction := fun j =>
    if hj₀ : j = 0 then ζ₁ else if hjN : j < N then picked j (by omega) hjN else ζ₂
  have hηzero : η 0 = ζ₁ := by simp [η]
  have hNzero : N ≠ 0 := by omega
  have hηlast : η N = ζ₂ := by simp [η, hNzero]
  have hηinternal (j : ℕ) (hj₀ : 0 < j) (hjN : j < N) :
      η j = picked j hj₀ hjN := by simp [η, Nat.ne_of_gt hj₀, hjN]
  have hηmem (j : ℕ) (hj : j ≤ N) : η j ∈ D := by
    by_cases hj₀ : j = 0
    · rw [hj₀, hηzero]
      exact hζ₁
    · by_cases hjN : j < N
      · rw [hηinternal j (by omega) hjN]
        exact (hpicked j (by omega) hjN).1
      · have hjEq : j = N := by omega
        rw [hjEq, hηlast]
        exact hζ₂
  have happrox (j : ℕ) (hj : j ≤ N) : |(η j).val.1 - target j| < ρ := by
    by_cases hj₀ : j = 0
    · rw [hj₀, hηzero, htarget0]
      simpa [x₁] using hρ
    · by_cases hjN : j < N
      · rw [hηinternal j (by omega) hjN]
        exact (hpicked j (by omega) hjN).2
      · have hjEq : j = N := by omega
        rw [hjEq, hηlast, htargetN]
        simpa [x₂] using hρ
  have hcoordinateStep (j : ℕ) (hj : j < N) : ((η j).val.1 : ℝ) < ((η (j + 1)).val.1 : ℝ) ∧
        ((η (j + 1)).val.1 : ℝ) - ((η j).val.1 : ℝ) < (3 / 2 : ℝ) * q := by
    have hprev := abs_lt.mp (happrox j (by omega))
    have hnext := abs_lt.mp (happrox (j + 1) (by omega))
    rw [htargetSucc] at hnext
    dsimp only [ρ] at hprev hnext
    constructor <;> linarith [hq]
  let coord : ℕ → ℝ := fun j => ((η j).val.1 : ℝ)
  have hcoordStrict : StrictMonoOn coord (Set.Iic N) := strictMonoOn_Iic_of_lt_succ fun j hj => by
      change coord j < coord (j + 1)
      simpa only [coord] using (hcoordinateStep j hj).1
  have hcoordBounds (j : ℕ) (hj : j ≤ N) : x₁ ≤ coord j ∧ coord j ≤ x₂ := by
    constructor
    · by_cases hj₀ : j = 0
      · simp [coord, hj₀, hηzero, x₁]
      · have h := hcoordStrict (by simp : (0 : ℕ) ∈ Set.Iic N)
          (show j ∈ Set.Iic N from hj) (by omega)
        simpa [coord, x₁, hηzero] using h.le
    · by_cases hjN : j = N
      · simp [coord, hjN, hηlast, x₂]
      · have h := hcoordStrict (show j ∈ Set.Iic N from hj) (by simp : N ∈ Set.Iic N) (by omega)
        simpa [coord, x₂, hηlast] using h.le
  let point (j : ℕ) (hj : j ≤ N) : Set.Icc x₁ x₂ := ⟨coord j, hcoordBounds j hj⟩
  have hpointEq (j : ℕ) (hj : j ≤ N) : G (point j hj) = η j := by
    apply LPP.Busemann.interiorDirection_eq_of_first_coordinate
    dsimp only [G, B, compactTiltBracketMap, point]
    rw [bracketDirection_first]
  have hmeshStep (j : ℕ) (hj : j < N) : ((η j).val.1 : ℝ) ≤ ((η (j + 1)).val.1 : ℝ) ∧
        ((a (η j) < a (η (j + 1)) ∧ a (η (j + 1)) - a (η j) ≤ ε) ∨ a (η j) = a (η (j + 1))) := by
    have hcoordlt := (hcoordinateStep j hj).1
    have hmon := hmono (η j) (η (j + 1)) hcoordlt.le
    have harc : a (η j) ≤ a (η (j + 1)) := by
      dsimp [a, tiltArclength]
      linarith only [hmon.1, hmon.2]
    have hdist : dist (point j (by omega)) (point (j + 1) (by omega)) < δ := by
      change |coord j - coord (j + 1)| < δ
      rw [abs_of_neg (sub_neg.mpr (by simpa [coord] using hcoordlt))]
      have hsize : coord (j + 1) - coord j < (3 / 2 : ℝ) * q := by
        simpa only [coord] using (hcoordinateStep j hj).2
      have hmeshGapQ : (3 / 2 : ℝ) * q < δ := by simpa [q] using hmeshGap
      calc
        -(coord j - coord (j + 1)) = coord (j + 1) - coord j := by ring
        _ < (3 / 2 : ℝ) * q := hsize
        _ < δ := hmeshGapQ
    have hFdist := hFnear hdist
    have htiltGap : |a (η j) - a (η (j + 1))| < ε := by
      change dist (F (point j (by omega))) (F (point (j + 1) (by omega))) < ε at hFdist
      change |tiltArclength (f (G (point j (by omega)))) -
        tiltArclength (f (G (point (j + 1) (by omega))))| < ε at hFdist
      rw [hpointEq j (by omega), hpointEq (j + 1) (by omega)] at hFdist
      simpa only [Real.dist_eq] using hFdist
    refine ⟨hcoordlt.le, ?_⟩
    rcases lt_or_eq_of_le harc with hlt | heq
    · left
      refine ⟨hlt, ?_⟩
      have habs : |a (η j) - a (η (j + 1))| = a (η (j + 1)) - a (η j) := by
        rw [abs_of_nonpos (sub_nonpos.mpr harc)]
        ring
      rw [habs] at htiltGap
      exact le_of_lt htiltGap
    · exact Or.inr heq
  let Rscalar : ℝ → ℝ → Prop := fun x y => x < y ∧ y - x ≤ ε
  let Rdir : Direction → Direction → Prop := fun ξ ζ => Rscalar (a ξ) (a ζ)
  let M := N - 1
  have hMadd : M + 1 = N := by dsimp [M]; omega
  let tail : List Direction := List.ofFn fun i : Fin (M + 1) => η (i.val + 1)
  have htailNE : tail ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [tail, List.length_ofFn] at hlen
    dsimp [M] at hlen
    omega
  have htailChain : List.IsChain (fun ξ ζ => Rdir ξ ζ ∨ a ξ = a ζ) tail := by
    rw [List.isChain_ofFn]
    intro i hi
    simpa [tail, Rdir, Rscalar, Nat.add_assoc] using (hmeshStep (i + 1) (by omega)).2
  have htailD : ∀ ξ ∈ tail, ξ ∈ D := by
    change ∀ ξ ∈ List.ofFn (fun i : Fin (M + 1) => η (i.val + 1)), ξ ∈ D
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact hηmem (i.val + 1) (by omega)
  have htailLast : tail.getLast? = some ζ₂ := by
    rw [List.getLast?_eq_getLast_of_ne_nil htailNE]
    have hget : tail.getLast htailNE = η N := by
      dsimp only [tail]
      rw [List.getLast_ofFn_succ]
      change η (M + 1) = η N
      exact congrArg η hMadd
    simp [hηlast, hget]
  let mesh : List Direction := ζ₁ :: tail
  have hmeshChain : List.IsChain (fun ξ ζ => Rdir ξ ζ ∨ a ξ = a ζ) mesh := by
    apply List.isChain_cons.mpr
    refine ⟨?_, htailChain⟩
    intro ξ hξ
    have hξeq : η 1 = ξ := by simpa [tail] using hξ
    subst ξ
    exact (hmeshStep 0 (by omega)).2
  have hmeshChain' : (ζ₁ :: tail).IsChain (fun ξ ζ =>
      (tiltArclength (f ξ) < tiltArclength (f ζ) ∧
        tiltArclength (f ζ) - tiltArclength (f ξ) ≤ ε) ∨
        tiltArclength (f ξ) = tiltArclength (f ζ)) := by
    simpa only [mesh, Rdir, Rscalar, a] using hmeshChain
  exact ⟨tail, htailNE, htailLast, hmeshChain', htailD⟩
private theorem exists_dense_intermediate_tilt
    {f : Direction → ℝ × ℝ} (hf : Continuous f)
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (D : Set Direction) (hD : Dense D) (ζ₁ ζ₂ : Direction)
    (hgap : tiltArclength (f ζ₁) < tiltArclength (f ζ₂)) :
    ∃ ξ ∈ D, tiltArclength (f ζ₁) < tiltArclength (f ξ) ∧
      tiltArclength (f ξ) < tiltArclength (f ζ₂) := by
  classical
  let a : Direction → ℝ := fun ξ => tiltArclength (f ξ)
  have hbracket := direction_bracket_bounds hmono ζ₁ ζ₂ hgap
  have hx₁ := hbracket.1
  have hx₂ := hbracket.2.1
  have hx₁₂ := hbracket.2.2
  let x₁ := (ζ₁.val.1 : ℝ)
  let x₂ := (ζ₂.val.1 : ℝ)
  let B := compactTiltBracketMap (f := f) x₁ x₂ (by dsimp [x₁]; exact hx₁)
    (by dsimp [x₂]; exact hx₂)
  let G : Set.Icc x₁ x₂ → Direction := fun x => (B x).2
  let F : Set.Icc x₁ x₂ → ℝ := fun x => (B x).1
  have hB : Continuous B := compactTiltBracketMap_continuous (f := f) hf x₁ x₂
    (by dsimp [x₁]; exact hx₁) (by dsimp [x₂]; exact hx₂)
  have hF : Continuous F := continuous_fst.comp hB
  let xstart : Set.Icc x₁ x₂ := ⟨x₁, le_rfl, le_of_lt hx₁₂⟩
  let xend : Set.Icc x₁ x₂ := ⟨x₂, le_of_lt hx₁₂, le_rfl⟩
  have hGstart : G xstart = ζ₁ := by
    apply LPP.Busemann.interiorDirection_eq_of_first_coordinate
    dsimp only [G, B, compactTiltBracketMap]
    rw [bracketDirection_first]
  have hGend : G xend = ζ₂ := by
    apply LPP.Busemann.interiorDirection_eq_of_first_coordinate
    dsimp only [G, B, compactTiltBracketMap]
    rw [bracketDirection_first]
  have hFstart : F xstart = a ζ₁ := by
    change tiltArclength (f (G xstart)) = a ζ₁
    rw [hGstart]
  have hFend : F xend = a ζ₂ := by
    change tiltArclength (f (G xend)) = a ζ₂
    rw [hGend]
  -- `eq:chain-eta`: continuity across the compact bracket supplies an intermediate tilt.
  let u := (a ζ₁ + a ζ₂) / 2
  have huLeft : a ζ₁ < u := by dsimp [u]; linarith
  have huRight : u < a ζ₂ := by dsimp [u]; linarith
  let Q := Set.Icc.convexComb xstart xend
  let H : Set.Icc (0 : ℝ) 1 → ℝ := fun t => F (Q t)
  have hH : Continuous H := hF.comp (Set.Icc.continuous_convexComb xstart xend)
  have hHstart : H 0 = a ζ₁ := by
    simpa [H, Q, Set.Icc.convexComb_zero] using hFstart
  have hHend : H 1 = a ζ₂ := by
    simpa [H, Q, Set.Icc.convexComb_one] using hFend
  have hIVT := intermediate_value_Icc (show (0 : Set.Icc (0 : ℝ) 1) ≤ 1 by norm_num)
    hH.continuousOn
  have hu : u ∈ Set.Icc (H 0) (H 1) := by
    rw [hHstart, hHend]
    exact ⟨le_of_lt huLeft, le_of_lt huRight⟩
  obtain ⟨tmid, _, hHmid⟩ := hIVT hu
  have hFmid : F (Q tmid) = u := hHmid
  have hScont : Continuous (fun ξ : Direction => a ξ) := by
    dsimp only [a, tiltArclength]
    exact (continuous_fst.sub continuous_snd).comp hf
  let U := (fun ξ : Direction => a ξ) ⁻¹' Set.Ioo (a ζ₁) (a ζ₂)
  have hUopen : IsOpen U := isOpen_Ioo.preimage hScont
  have hUnonempty : U.Nonempty := by
    refine ⟨G (Q tmid), ?_⟩
    change a ζ₁ < F (Q tmid) ∧ F (Q tmid) < a ζ₂
    rw [hFmid]
    exact ⟨huLeft, huRight⟩
  obtain ⟨ξ, hξD, hξU⟩ := hD.exists_mem_open hUopen hUnonempty
  change a ζ₁ < a ξ ∧ a ξ < a ζ₂ at hξU
  exact ⟨ξ, hξD, hξU.1, hξU.2⟩

private theorem exists_fine_tilt_list_of_mesh
    {f : Direction → ℝ × ℝ} (hf : Continuous f)
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (D : Set Direction) (hD : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (ε : ℝ) (hΔ : tiltArclength (f ζ₁) < tiltArclength (f ζ₂))
    (tail : List Direction) (htailNE : tail ≠ [])
    (htailLast : tail.getLast? = some ζ₂)
    (hmeshChain : (ζ₁ :: tail).IsChain (fun ξ ζ =>
      (tiltArclength (f ξ) < tiltArclength (f ζ) ∧
        tiltArclength (f ζ) - tiltArclength (f ξ) ≤ ε) ∨
        tiltArclength (f ξ) = tiltArclength (f ζ)))
    (htailD : ∀ ξ ∈ tail, ξ ∈ D) :
    ∃ out : List Direction, 3 ≤ out.length ∧ out.head? = some ζ₁ ∧
      out.getLast? = some ζ₂ ∧
      out.IsChain (fun ξ ζ => tiltArclength (f ξ) < tiltArclength (f ζ) ∧
        tiltArclength (f ζ) - tiltArclength (f ξ) ≤ ε) ∧
      ∀ ξ ∈ out, ξ ∈ D := by
  classical
  let a : Direction → ℝ := fun ξ => tiltArclength (f ξ)
  let Rscalar : ℝ → ℝ → Prop := fun x y => x < y ∧ y - x ≤ ε
  let Rdir : Direction → Direction → Prop := fun ξ ζ => Rscalar (a ξ) (a ζ)
  have hmeshChain' : (ζ₁ :: tail).IsChain (fun ξ ζ => Rdir ξ ζ ∨ a ξ = a ζ) := by
    simpa only [Rdir, Rscalar, a] using hmeshChain
  -- `eq:chain-eta`: collapse equal tilt values while preserving the endpoint value.
  let ys : List Direction := tail.destutter' Rdir ζ₁
  have hysChain : ys.IsChain Rdir := List.isChain_destutter' Rdir tail ζ₁
  have hysHead : ys.head? = some ζ₁ := destutter_head? Rdir ζ₁ tail
  have hysLastValue : (ys.getLast?).map a = some (a ζ₂) := by
    have h := destutter_last_value a Rscalar ζ₁ tail hmeshChain'
    have hmeshLast : (ζ₁ :: tail).getLast? = some ζ₂ := by
      cases htailEq : tail with
      | nil => exact (htailNE htailEq).elim
      | cons ξ rest => simpa [htailEq] using htailLast
    simpa only [ys, hmeshLast, Option.map_some] using h
  have hysNE : ys ≠ [] := by
    change List.destutter' Rdir ζ₁ tail ≠ []
    exact List.destutter'_ne_nil tail Rdir
  have hysLast : a (ys.getLast hysNE) = a ζ₂ := by
    have h := hysLastValue
    rw [List.getLast?_eq_getLast_of_ne_nil hysNE] at h
    exact Option.some.inj (by simpa using h)
  have hysD : ∀ ξ ∈ ys, ξ ∈ D := by
    intro ξ hξ
    have hsub := (tail.destutter'_sublist Rdir ζ₁).subset hξ
    simp only [List.mem_cons] at hsub
    rcases hsub with rfl | hξtail
    · exact hζ₁
    · exact htailD ξ hξtail
  have hysTwoOrMore : 2 ≤ ys.length := by
    by_contra h
    have hlen : ys.length = 1 := by
      have hpos : 0 < ys.length := List.length_pos_of_ne_nil hysNE
      omega
    obtain ⟨ξ, hysEq⟩ := List.length_eq_one_iff.mp hlen
    have hξ : ξ = ζ₁ := by
      rw [hysEq] at hysHead
      exact Option.some.inj (by simpa using hysHead)
    have hlast : a ξ = a ζ₂ := by
      rw [hysEq] at hysLastValue
      simpa using hysLastValue
    rw [hξ] at hlast
    exact (ne_of_lt hΔ) hlast
  -- `eq:chain-eta`: if only the endpoints remain, density supplies an intermediate tilt.
  by_cases htwo : ys.length = 2
  · obtain ⟨ξ, ξ', hysEq⟩ := List.length_eq_two.mp htwo
    have hξ : ξ = ζ₁ := by simpa [hysEq] using hysHead
    have hξ' : a ξ' = a ζ₂ := by simpa [hysEq] using hysLast
    have hspan : a ζ₂ - a ζ₁ ≤ ε := by
      have hpair : Rdir ξ ξ' := by simpa [hysEq] using hysChain
      simpa [Rdir, Rscalar, hξ, hξ'] using hpair.2
    obtain ⟨ξmid, hξmidD, hξmidLeft, hξmidRight⟩ :=
      exists_dense_intermediate_tilt hf hmono D hD ζ₁ ζ₂ (by simpa [a] using hΔ)
    have hfirst : Rdir ζ₁ ξmid := by
      change a ζ₁ < a ξmid ∧ a ξmid - a ζ₁ ≤ ε
      refine ⟨hξmidLeft, ?_⟩
      linarith only [hξmidLeft, hξmidRight, hspan]
    have hsecond : Rdir ξmid ζ₂ := by
      change a ξmid < a ζ₂ ∧ a ζ₂ - a ξmid ≤ ε
      refine ⟨hξmidRight, ?_⟩
      linarith only [hξmidLeft, hξmidRight, hspan]
    let out : List Direction := [ζ₁, ξmid, ζ₂]
    have houtChain : out.IsChain Rdir := by
      simpa [out] using
        (List.isChain_cons_cons.mpr ⟨hfirst, List.isChain_pair.mpr hsecond⟩)
    have houtD : ∀ ξ ∈ out, ξ ∈ D := by
      intro ξ hξ
      simp only [out, List.mem_cons, List.not_mem_nil, or_false] at hξ
      rcases hξ with rfl | rfl | rfl
      · exact hζ₁
      · exact hξmidD
      · exact hζ₂
    exact ⟨out, by simp [out], by simp [out], by simp [out], houtChain, houtD⟩
  · -- `eq:chain-eta`: replace the last collapsed mesh point by the prescribed endpoint.
    have hysThree : 3 ≤ ys.length := by omega
    have hdropNE : ys.dropLast ≠ [] := by
      intro hnil
      have hlen : ys.dropLast.length = 0 := by simp [hnil]
      rw [List.length_dropLast] at hlen
      omega
    have hdecomp : ys.dropLast ++ [ys.getLast hysNE] = ys :=
      List.dropLast_append_getLast hysNE
    have hchainDecomp : (ys.dropLast ++ [ys.getLast hysNE]).IsChain Rdir := by
      rw [hdecomp]
      exact hysChain
    have hdropChain := hchainDecomp.left_of_append
    have hboundary := hchainDecomp.rel_getLast_head_of_append hdropNE (by simp)
    have hboundary' : Rdir (ys.dropLast.getLast hdropNE) ζ₂ := by
      simpa [Rdir, hysLast] using hboundary
    let out : List Direction := ys.dropLast ++ [ζ₂]
    have houtChain : out.IsChain Rdir := by
      apply hdropChain.append (List.isChain_singleton ζ₂)
      intro ξ hξ ζ hζ'
      simp only [List.getLast?_eq_getLast_of_ne_nil hdropNE, List.head?_singleton] at hξ hζ'
      cases hξ
      cases hζ'
      exact hboundary'
    have houtHead : out.head? = some ζ₁ := by
      have hheadDrop : ys.dropLast.head? = some ζ₁ := by
        rw [← hdecomp] at hysHead
        rw [List.head?_append_of_ne_nil ys.dropLast hdropNE] at hysHead
        exact hysHead
      simp [out, hheadDrop]
    have houtD : ∀ ξ ∈ out, ξ ∈ D := by
      intro ξ hξ
      change ξ ∈ ys.dropLast ++ [ζ₂] at hξ
      rw [List.mem_append] at hξ
      rcases hξ with hξ | hξ
      · have hξys : ξ ∈ ys := by
          rw [← hdecomp]
          simp only [List.mem_append]
          exact Or.inl hξ
        exact hysD ξ hξys
      · have heq : ξ = ζ₂ := by simpa using hξ
        simpa [heq] using hζ₂
    have houtLength : 3 ≤ out.length := by
      simp [out, List.length_dropLast]
      omega
    exact ⟨out, houtLength, houtHead, by simp [out], houtChain, houtD⟩

/--
A dense set contains a finite, strictly ordered tilt chain with any prescribed positive maximum
step, `eq:chain-eta`.
-/
theorem exists_fine_tilt_list
    {f : Direction → ℝ × ℝ} (hf : Continuous f)
    (hmono : ∀ ξ ζ : Direction, (ξ.val.1 : ℝ) ≤ (ζ.val.1 : ℝ) →
      (f ξ).1 ≤ (f ζ).1 ∧ (f ζ).2 ≤ (f ξ).2)
    (D : Set Direction) (hD : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (hζ : TiltStrictlyBefore (f ζ₁) (f ζ₂)) (ε : ℝ) (hε : 0 < ε) :
    ∃ out : List Direction, 3 ≤ out.length ∧ out.head? = some ζ₁ ∧
      out.getLast? = some ζ₂ ∧
      out.IsChain (fun ξ ζ => tiltArclength (f ξ) < tiltArclength (f ζ) ∧
        tiltArclength (f ζ) - tiltArclength (f ξ) ≤ ε) ∧
      ∀ ξ ∈ out, ξ ∈ D := by
  obtain ⟨tail, htailNE, htailLast, hmeshChain, htailD⟩ :=
    exists_dense_tilt_mesh hf hmono D hD ζ₁ ζ₂ hζ₁ hζ₂ hζ ε hε
  exact exists_fine_tilt_list_of_mesh hf hmono D hD ζ₁ ζ₂ hζ₁ hζ₂
    ε (tiltArclength_lt_of_strictlyBefore hζ) tail htailNE htailLast
    hmeshChain htailD

end LPP.NoThreeGeodesics
