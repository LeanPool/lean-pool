/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.TrihedralTriples
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.GroupTheory.Perm.Closure

/-!
# The order of the automorphism group

The automorphism group of the intersection graph of the twenty-seven lines is the Weyl group
`W(E₆)`, of order `51840`. Here only the order is proved, directly on the graph.

## Main results

* `card_automorphisms`: the automorphism group of `meetGraph` has order `51840`;
* `card_stabilizer_six`, `card_stabilizer_skewTriple`, `card_stabilizer_trihedralPair`: the
  stabilisers of a six, of a skew triple and of a trihedral pair have orders `720`, `72` and `432`.

## Implementation notes

The automorphisms act simply transitively on the `72 · 6!` ordered sixes: transitively, because
they are transitive on the sixes (`exists_iso_six`) and every permutation of `a₀, …, a₅` is induced
by a permutation of the six indices of the model (a product of transpositions, each checked by the
kernel); freely, because the lines are separated by their incidences with `a₀, …, a₅`.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

open Function

/-! ## Permutations of the indices -/

/-- The smaller index of the line `cᵢⱼ = 12 + v`. -/
def pairFst (v : Fin 15) : Fin 6 := ⟨(pairs.getD v.val (0, 0)).1 % 6, Nat.mod_lt _ (by decide)⟩

/-- The larger index of the line `cᵢⱼ = 12 + v`. -/
def pairSnd (v : Fin 15) : Fin 6 := ⟨(pairs.getD v.val (0, 0)).2 % 6, Nat.mod_lt _ (by decide)⟩

/-- The number of the pair `{i, j}` in `pairs`. -/
def pairIndex (i j : Fin 6) : Fin 15 :=
  ((List.finRange 15).find? fun v =>
    (pairFst v == i && pairSnd v == j) || (pairFst v == j && pairSnd v == i)).getD 0

/-- The action of a permutation of the six indices on the pairs. -/
def pairAct (π : Equiv.Perm (Fin 6)) (v : Fin 15) : Fin 15 :=
  pairIndex (π (pairFst v)) (π (pairSnd v))

/-! ## The order of the group -/

/-- The permutations of the six indices acting on the lines `aᵢ, bᵢ, cᵢⱼ`. -/
def permLine (π : Equiv.Perm (Fin 6)) (x : Fin 27) : Fin 27 :=
  if h : x.val < 6 then ⟨(π ⟨x.val, h⟩).val, by omega⟩
  else if h' : x.val < 12 then ⟨6 + (π ⟨x.val - 6, by omega⟩).val, by omega⟩
  else ⟨12 + (pairAct π ⟨x.val - 12, by omega⟩).val, by omega⟩

/-- The line `aᵢ`. -/
def aLine (i : Fin 6) : Fin 27 := ⟨i.val, by omega⟩

theorem permLine_swap : ∀ i j : Fin 6, (∀ u v, meetB (permLine (Equiv.swap i j) u)
    (permLine (Equiv.swap i j) v) = meetB u v) ∧ (∀ x, permLine (Equiv.swap i j)
      (permLine (Equiv.swap i j) x) = x) ∧ ∀ k, permLine (Equiv.swap i j) (aLine k) =
        aLine (Equiv.swap i j k) := by
  decide +kernel

/-- Every permutation of `a₀, …, a₅` is induced by an automorphism. -/
theorem exists_iso_perm (π : Equiv.Perm (Fin 6)) :
    ∃ g : meetGraph ≃g meetGraph, ∀ i, g (aLine i) = aLine (π i) := by
  have hm : π ∈ Subgroup.closure {σ : Equiv.Perm (Fin 6) | σ.IsSwap} := by
    rw [Equiv.Perm.closure_isSwap]
    exact Subgroup.mem_top π
  induction hm using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, -, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := permLine_swap i j
    exact ⟨isoOf _ (Involutive.injective h2) h1, h3⟩
  | one => exact ⟨1, fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨g * k, fun i => ?_⟩
    change g (k (aLine i)) = _
    rw [hk, hg]
    rfl
  | inv x _ hx =>
    obtain ⟨g, hg⟩ := hx
    refine ⟨g⁻¹, fun i => ?_⟩
    change g.symm (aLine i) = _
    rw [g.symm_apply_eq, hg]
    exact congrArg aLine (x.apply_symm_apply i).symm

/-- The ordered sixes: six pairwise skew lines, in a given order. -/
abbrev OrderedSix : Type := {f : Fin 6 → Fin 27 // Injective f ∧ ∀ i j, ¬ meetGraph.Adj (f i) (f j)}

theorem orderedSix_image_mem (f : OrderedSix) : Finset.univ.image f.val ∈ sixes := by
  rw [mem_sixes, Finset.card_image_of_injective _ f.property.1, Finset.card_univ,
    Fintype.card_fin]
  refine ⟨rfl, ?_⟩
  simp only [Finset.forall_mem_image]
  exact fun x _ y _ => f.property.2 x y

/-- There are `72 · 720` ordered sixes. -/
theorem card_orderedSix : Nat.card OrderedSix = 72 * 720 := by
  have : Fintype OrderedSix := Fintype.ofFinite _
  let im : OrderedSix → {B // B ∈ sixes} := fun f =>
    ⟨Finset.univ.image f.val, orderedSix_image_mem f⟩
  have fib : ∀ B : {B // B ∈ sixes}, Nat.card {f // im f = B} = 720 := by
    rintro ⟨B, hB⟩
    have mB : ∀ f : {f // im f = ⟨B, hB⟩}, Finset.univ.image f.val.val = B := fun f =>
      Subtype.ext_iff.1 f.property
    let E : {f // im f = ⟨B, hB⟩} ≃ (Fin 6 ≃ {x // x ∈ B}) :=
      { toFun := fun f => Equiv.ofBijective (fun i => ⟨f.val.val i, by
            have h := Finset.mem_image_of_mem f.val.val (Finset.mem_univ i)
            rwa [mB f] at h⟩)
          ⟨fun i j h => f.val.property.1 (Subtype.ext_iff.1 h), fun ⟨x, hx⟩ => by
            rw [← mB f] at hx
            obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
            exact ⟨i, Subtype.ext hi⟩⟩
        invFun := fun e => ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h),
            fun i j => (mem_sixes.1 hB).2 _ (e i).property _ (e j).property⟩, Subtype.ext (by
            change Finset.univ.image (fun i => (e i).val) = B
            ext x
            rw [Finset.mem_image]
            refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by
              rw [e.apply_symm_apply]⟩⟩
            rintro ⟨i, -, rfl⟩
            exact (e i).property)⟩
        left_inv := fun f => rfl
        right_inv := fun e => Equiv.ext fun i => rfl }
    have hc : Fintype.card {x // x ∈ B} = 6 := by
      rw [Fintype.card_coe, (mem_sixes.1 hB).1]
    rw [Nat.card_congr E, Nat.card_eq_fintype_card,
      Fintype.card_equiv (Fintype.equivOfCardEq (by rw [hc, Fintype.card_fin])), Fintype.card_fin]
    rfl
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv im), Nat.card_sigma,
    Finset.sum_congr rfl fun B _ => fib B, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, card_sixes, smul_eq_mul]

theorem aLine_injective : Injective aLine := fun _ _ h => Fin.ext (Fin.mk.inj_iff.1 h)

theorem aLine_skew : ∀ i j, meetB (aLine i) (aLine j) = false := by
  decide +kernel

theorem aLine_image : Finset.univ.image aLine = baseSix := by
  decide +kernel

theorem aLine_separates : ∀ y z : Fin 27,
    (∀ i, meetB y (aLine i) = meetB z (aLine i) ∧ (y = aLine i ↔ z = aLine i)) → y = z := by
  decide +kernel

/-- The automorphisms are simply transitive on the ordered sixes. -/
theorem orderedSix_bijective : Bijective fun g : meetGraph ≃g meetGraph =>
    (⟨fun i => g (aLine i), g.injective.comp aLine_injective,
      fun i j h => Bool.eq_false_iff.1 (aLine_skew i j) ((adj_iff _ _).1 (g.map_adj_iff.1 h))⟩ :
        OrderedSix) := by
  constructor
  · intro g k h
    have hi : ∀ i, g (aLine i) = k (aLine i) := fun i => congrFun (Subtype.ext_iff.1 h) i
    have fix : ∀ i, k.symm (g (aLine i)) = aLine i := fun i => by rw [hi, k.symm_apply_apply]
    refine RelIso.ext fun y => ?_
    rw [← k.symm_apply_eq]
    refine aLine_separates _ _ fun i => ⟨?_, ?_⟩
    · have := (k.symm.map_adj_iff (v := g y) (w := g (aLine i))).trans g.map_adj_iff
      rw [fix, adj_iff, adj_iff] at this
      exact Bool.eq_iff_iff.2 this
    · refine ⟨fun e => ?_, fun e => by rw [e, fix]⟩
      exact g.injective (k.symm.injective (e.trans (fix i).symm))
  · intro f
    obtain ⟨h, hh⟩ := exists_iso_six (orderedSix_image_mem f)
    have hr : ∀ i, ∃ j, h (aLine j) = f.val i := fun i => by
      have := Finset.mem_image_of_mem f.val (Finset.mem_univ i)
      rw [hh, ← aLine_image, Finset.image_image] at this
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
      exact ⟨j, hj⟩
    choose p hp using hr
    have hpi : Injective p := fun i j e => f.property.1 (by rw [← hp i, ← hp j, e])
    obtain ⟨k, hk⟩ := exists_iso_perm (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpi))
    refine ⟨h * k, Subtype.ext (funext fun i => ?_)⟩
    change h (k (aLine i)) = _
    rw [hk]
    exact hp i

/-- **The automorphism group of the intersection graph has order `51840`**, the order of the
Weyl group `W(E₆)`: it is simply transitive on the `72 · 6!` ordered sixes. -/
theorem card_automorphisms : Nat.card (meetGraph ≃g meetGraph) = 51840 := by
  rw [Nat.card_congr (Equiv.ofBijective _ orderedSix_bijective), card_orderedSix]

/-- If the automorphisms are transitive on an invariant family `F` of sets of lines, the
stabiliser of a member has order `51840 / card F`. -/
theorem card_stabilizer_mul (F : Finset (Finset (Fin 27))) (X : Finset (Fin 27))
    (hF : ∀ g : meetGraph ≃g meetGraph, X.image g ∈ F)
    (ht : ∀ Y ∈ F, ∃ g : meetGraph ≃g meetGraph, Y = X.image g) :
    F.card * Nat.card {g : meetGraph ≃g meetGraph // X.image g = X} = 51840 := by
  have : Finite (meetGraph ≃g meetGraph) :=
    Nat.finite_of_card_ne_zero (by rw [card_automorphisms]; decide)
  let im : (meetGraph ≃g meetGraph) → {Y // Y ∈ F} := fun g => ⟨X.image g, hF g⟩
  have fib : ∀ Y : {Y // Y ∈ F}, Nat.card {g // im g = Y} =
      Nat.card {g : meetGraph ≃g meetGraph // X.image g = X} := by
    rintro ⟨Y, hY⟩
    obtain ⟨k, rfl⟩ := ht Y hY
    refine Nat.card_congr ⟨fun g => ⟨g.val.trans k.symm, ?_⟩, fun g => ⟨g.val.trans k, ?_⟩,
      fun g => ?_, fun g => ?_⟩
    · have : X.image g.val = X.image k := Subtype.ext_iff.1 g.property
      rw [← image_image', this, image_symm]
    · refine Subtype.ext ?_
      change X.image (g.val.trans k) = _
      rw [← image_image', g.property]
    · exact Subtype.ext (RelIso.ext fun x => k.apply_symm_apply _)
    · exact Subtype.ext (RelIso.ext fun x => k.symm_apply_apply _)
  have h := card_automorphisms
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv im), Nat.card_sigma,
    Finset.sum_congr rfl fun Y _ => fib Y, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul] at h
  exact h

/-- **The stabiliser of a skew triple has order `72`.** -/
theorem card_stabilizer_skewTriple {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    Nat.card {g : meetGraph ≃g meetGraph // τ.image g = τ} = 72 := by
  have h := card_stabilizer_mul skewTriples τ (fun g => image_mem_skewTriples g hτ) fun σ hσ => by
    obtain ⟨g, rfl⟩ := exists_iso_skewTriple hτ
    obtain ⟨k, rfl⟩ := exists_iso_skewTriple hσ
    exact ⟨g.symm.trans k, by rw [← image_image', image_symm]⟩
  rw [card_skewTriples] at h
  omega

/-- **The stabiliser of a trihedral pair has order `432`.** -/
theorem card_stabilizer_trihedralPair {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) :
    Nat.card {g : meetGraph ≃g meetGraph // X.image g = X} = 432 := by
  have h := card_stabilizer_mul trihedralPairs X
    (fun g => mem_trihedralPairs.2 (image_isTrihedralPair g (mem_trihedralPairs.1 hX)))
    fun Y hY => by
      obtain ⟨g, rfl⟩ := exists_iso_trihedralPair hX
      obtain ⟨k, rfl⟩ := exists_iso_trihedralPair hY
      exact ⟨g.symm.trans k, by rw [← image_image', image_symm]⟩
  rw [card_trihedralPairs] at h
  omega

/-- **The stabiliser of a six has order `720`.** -/
theorem card_stabilizer_six {B : Finset (Fin 27)} (hB : B ∈ sixes) :
    Nat.card {g : meetGraph ≃g meetGraph // B.image g = B} = 720 := by
  have h := card_stabilizer_mul sixes B (fun g => image_mem_sixes g hB) fun C hC => by
    obtain ⟨g, rfl⟩ := exists_iso_six hB
    obtain ⟨k, rfl⟩ := exists_iso_six hC
    exact ⟨g.symm.trans k, by rw [← image_image', image_symm]⟩
  rw [card_sixes] at h
  omega

end LeanPool.TwentySevenLines
