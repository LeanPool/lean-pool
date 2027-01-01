/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World

/-!
# Helpers for `concatRule_locality`

Source: Part V, Definition 3.2 and Section 3.3. A function of the finitely many (countably valued)
patch walks of the window
patches is measurable with respect to any sigma-algebra for which each patch walk is: the target of
the patch walks is
a countable type, so every set of it is a countable union of singletons. The patch walks of the
window patches read
only the edges `E₀ + k z` (`k` a window patch), and these lie in the tube set `E` by the radius-`10`
ball condition at
the nominal levels of the window.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleLocalityAux

/-- Lattice translation is additive in the plane. -/
theorem toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Integer multiples of a lattice vector in the plane. -/
theorem toPlane_zsmul (k : ℤ) (z : ℤ × ℤ) : toPlane (k • z) = (k : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Walks between two lattice points form a countable type. -/
theorem countable_walk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-- A function of the patch walks of finitely many patches is measurable as soon as each patch walk
is: the set of
configurations with a prescribed patch walk is measurable for every walk. -/
theorem measurable_of_patches {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (K : Finset ℤ) (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z) (F : α → Config) (rec : Config → β)
    (hrec : ∀ ω ω' : Config,
      (∀ k ∈ K, γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z))) → rec ω = rec
      ω')
    (hset : ∀ k ∈ K, ∀ w : grid.Walk 0 z,
      MeasurableSet[mα] {q | γ (F q ∘ Bridge.edgeShift (k • z)) = w}) :
    Measurable[mα, mβ] (fun q => rec (F q)) := by
  have : Countable (grid.Walk 0 z) := countable_walk 0 z
  have : Nonempty Config := ⟨fun _ => 0⟩
  let Ψ : Config → (K → grid.Walk 0 z) := fun ω k => γ (ω ∘ Bridge.edgeShift ((k : ℤ) • z))
  have hΨ : @Measurable α (K → grid.Walk 0 z) mα ⊤ (fun q => Ψ (F q)) := by
    let _ : MeasurableSpace (K → grid.Walk 0 z) := ⊤
    refine measurable_to_countable' ?_
    intro w
    have h : (fun q => Ψ (F q)) ⁻¹' {w} = ⋂ k : K, {q | γ (F q ∘ Bridge.edgeShift ((k : ℤ) • z)) = w
      k} := by
      ext q
      simp [Ψ, funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun k => hset k.val k.property (w k)
  have hΦ : @Measurable (K → grid.Walk 0 z) β ⊤ mβ (fun w => rec (Function.invFun Ψ w)) :=
    measurable_from_top
  have hcomp := @Measurable.comp α (K → grid.Walk 0 z) β mα ⊤ mβ (fun w => rec (Function.invFun Ψ
  w))
    (fun q => Ψ (F q)) hΦ hΨ
  have hfun : (fun q => rec (F q)) = (fun w => rec (Function.invFun Ψ w)) ∘ (fun q => Ψ (F q)) := by
    funext q
    have hq : Ψ (Function.invFun Ψ (Ψ (F q))) = Ψ (F q) := Function.invFun_eq ⟨F q, rfl⟩
    exact hrec _ _ (fun k hk => (congrFun hq ⟨k, hk⟩).symm)
  rw [hfun]
  exact hcomp

/-- The edge `e + k z` of an edge `e` read by the patch lies in the tube set when `k` is a window
patch.
-/
theorem shift_edge_mem (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (a b : ℝ) (hab : a ≤
b)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d) (E₀ : Set Edge)
    (hball : ∀ e ∈ E₀, ∀ v ∈ e.val, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖ ≤ 10)
    (k : ℤ) (hk1 : (k : ℝ) / m ≤ b) (hk2 : a ≤ ((k : ℝ) + 1) / m) (e : Edge) (he : e ∈ E₀) :
    Bridge.edgeShift (k • z) e ∈ {e : Edge | ∃ x y : ℤ × ℤ, e.val = s(x, y) ∧
        ∃ t : unitInterval, (1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈
          {x : Plane | ∃ t ∈ Icc a b, ‖frame (x - t • d)‖ ≤ 10}} := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ × ℤ, e.val = s(x, y) := by
    induction h : e.val using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩
  refine ⟨x + k • z, y + k • z, ?_, 0, ?_⟩
  · rw [Bridge.coe_edgeShift, hxy]
    rfl
  · set t0 : ℝ := max a ((k : ℝ) / m) with ht0
    have ht0a : a ≤ t0 := le_max_left _ _
    have ht0k : (k : ℝ) / m ≤ t0 := le_max_right _ _
    have ht0b : t0 ≤ b := max_le hab hk1
    have ht01 : t0 ≤ ((k : ℝ) + 1) / m :=
      max_le hk2 (by gcongr; linarith)
    have hθ0 : 0 ≤ (m : ℝ) * t0 - k := by
      have := (div_le_iff₀ hmpos).1 ht0k
      linarith
    have hθ1 : (m : ℝ) * t0 - k ≤ 1 := by
      have := (le_div_iff₀ hmpos).1 ht01
      linarith
    refine ⟨t0, ⟨ht0a, ht0b⟩, ?_⟩
    have hball' := hball e he x (by rw [hxy]; exact Sym2.mem_mk_left _ _) ((m : ℝ) * t0 - k)
      ⟨hθ0, hθ1⟩
    have hd : d = ((m : ℝ) / n) • toPlane z := by
      have h1 : (n : ℝ) • d = (m : ℝ) • toPlane z := hzd.symm
      calc d = ((n : ℝ)⁻¹ * n) • d := by rw [inv_mul_cancel₀ hnpos.ne', one_smul]
        _ = (n : ℝ)⁻¹ • ((n : ℝ) • d) := by rw [mul_smul]
        _ = ((m : ℝ) / n) • toPlane z := by rw [h1, smul_smul, div_eq_inv_mul]
    have hX : (1 / (n : ℝ)) • ((1 - ((0 : unitInterval) : ℝ)) • toPlane (x + k • z) +
          ((0 : unitInterval) : ℝ) • toPlane (y + k • z)) - t0 • d =
        (1 / (n : ℝ)) • (toPlane x - ((m : ℝ) * t0 - k) • toPlane z) := by
      rw [hd, toPlane_add, toPlane_zsmul]
      simp only [Set.Icc.coe_zero]
      module
    rw [hX]
    exact hball'

/-- The sets of configurations with a prescribed patch walk are measurable for the sigma-algebra
generated by the
inputs in `E`, as soon as the edges `E₀ + k z` lie in `E`. -/
theorem measurableSet_patch {α : Type*} {mα : MeasurableSpace α} (F : α → Config) (E E₀ : Set Edge)
    (hR : Measurable[mα] (fun q : α => fun e : E => F q e.val))
    (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z)
    (hγ : ∀ w : grid.Walk 0 z, MeasurableSet[MeasurableSpace.comap
      (fun ω : Config => fun e : E₀ => ω e.val) inferInstance] {ω | γ ω = w})
    (k : ℤ) (hshift : ∀ e ∈ E₀, Bridge.edgeShift (k • z) e ∈ E) (w : grid.Walk 0 z) :
    MeasurableSet[mα] {q | γ (F q ∘ Bridge.edgeShift (k • z)) = w} := by
  have hR₀ : Measurable[mα] (fun q : α => fun e : E₀ => F q (Bridge.edgeShift (k • z) e.val)) :=
    Measurable.of_eval fun e => (measurable_pi_apply (⟨_, hshift e.val e.property⟩ : E)).comp hR
  obtain ⟨B, hB, hBeq⟩ := (MeasurableSpace.measurableSet_comap).1 (hγ w)
  have h : {q | γ (F q ∘ Bridge.edgeShift (k • z)) = w} =
      (fun q : α => fun e : E₀ => F q (Bridge.edgeShift (k • z) e.val)) ⁻¹' B := by
    ext q
    change (F q ∘ Bridge.edgeShift (k • z)) ∈ {ω | γ ω = w} ↔ _
    rw [← hBeq]
    rfl
  rw [h]
  exact hR₀ hB

/-- The window patches are the integers `k` in `[⌈a m⌉ - 1, ⌊b m⌋]`. -/
theorem mem_window_iff (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (k : ℤ) :
    k ∈ Finset.Icc (⌈a * m⌉ - 1) ⌊b * m⌋ ↔ (k : ℝ) / m ≤ b ∧ a ≤ ((k : ℝ) + 1) / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Finset.mem_Icc, div_le_iff₀ hmpos, le_div_iff₀ hmpos, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have h3 : (⌈a * m⌉ : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : ⌈a * m⌉ ≤ k + 1)
    linarith [Int.le_ceil (a * m)]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    have h3 : ⌈a * m⌉ ≤ k + 1 := Int.ceil_le.2 (by push_cast; linarith)
    omega

/-- The record of a window is measurable for the sigma-algebra generated by the inputs of the tube,
once the record
depends only on the window patches. -/
theorem locality_core (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (U : PrivateField)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ)
    (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d)
    (γ : Config → grid.Walk 0 z)
    (E₀ : Set Edge)
    (hγ : ∀ w : grid.Walk 0 z, MeasurableSet[MeasurableSpace.comap
      (fun ω : Config => fun e : E₀ => ω e.val) inferInstance] {ω | γ ω = w})
    (hball : ∀ e ∈ E₀, ∀ v ∈ e.val, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖ ≤ 10)
    (rule : Config → ParametrizedWalk) (a b : ℝ) (hab : a ≤ b)
    (hrec : ∀ ω ω' : Config, (∀ k : ℤ, (k : ℝ) / m ≤ b → a ≤ ((k : ℝ) + 1) / m →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z))) →
      roadRecord (rule ω) a b hab = roadRecord (rule ω') a b hab) :
    letI := U.sampleMeasurable
    let tube : Set Plane := {x | ∃ t ∈ Icc a b, ‖frame (x - t • d)‖ ≤ 10}
    let E : Set Edge := {e | ∃ x y : ℤ × ℤ, e.val = s(x, y) ∧
      ∃ t : unitInterval,
        (1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈ tube}
    let J : Set U.Index := {i | (1 / (n : ℝ)) • U.location i ∈ tube}
    Measurable[MeasurableSpace.comap
      (fun q : Config × (U.Index → U.Sample) =>
        ((fun e : E => q.1 e.val), fun i : J => q.2 i.val)) inferInstance, borel _]
      (fun q : Config × (U.Index → U.Sample) => roadRecord (rule q.1) a b hab) := by
  intro tube E J
  refine measurable_of_patches (Finset.Icc (⌈a * m⌉ - 1) ⌊b * m⌋) z γ Prod.fst
    (fun ω => roadRecord (rule ω) a b hab) ?_ ?_
  · intro ω ω' h
    exact hrec ω ω' fun k hk1 hk2 => h k ((mem_window_iff m hm a b k).2 ⟨hk1, hk2⟩)
  · intro k hk w
    obtain ⟨hk1, hk2⟩ := (mem_window_iff m hm a b k).1 hk
    refine measurableSet_patch Prod.fst E E₀ ?_ z γ hγ k ?_ w
    · exact measurable_fst.comp (comap_measurable _)
    · intro e he
      exact shift_edge_mem n frame d a b hab m hm z hzd E₀ hball k hk1 hk2 e he

end AhlbergHoffman.Strict.Improvement.ConcatRuleLocalityAux
