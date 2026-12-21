/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B164.ExitEdge
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZVFlatRenewal

/-! A single marked jump in a genuine native ordered race. The upper
right block records a distinguished occurrence, so repeated occurrences
are counted with their multiplicity, not merely detected. -/

@[expose] public section
namespace U12B167
open A62U12.Ideal A62U12.Flow A62U12.Path Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.Operator ENNReal
noncomputable section




variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Block-diagonal lift applying the same matrix on each of two copies of the state space. -/
def layer (A : Mat Y) : Mat (Y⊕Y) := fromBlocks A 0 0 A
/-- Two-layer operator with common diagonal blocks and a single-direction marking block. -/
def marked (A B : Mat Y) : Mat (Y⊕Y) := fromBlocks A B 0 A

/-- Ring homomorphism duplicating a matrix on the diagonal of the two-layer space. -/
def layerHom : Mat Y →+* Mat (Y⊕Y) where
  toFun := layer
  map_one' := fromBlocks_one
  map_zero' := fromBlocks_zero
  map_add' A B := by unfold layer; rw [fromBlocks_add,zero_add]
  map_mul' A B := by unfold layer; rw [fromBlocks_multiply];simp

theorem prop_layer (A : Mat Y) (t : ℝ) : propM (layer A) t=layer (propM A t) := by
  have hc : Continuous (layerHom (Y:=Y)) := by
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · change Continuous (fun M : Mat Y=>M i j)
      exact (continuous_apply j).comp (continuous_apply i)
    · exact continuous_const
    · exact continuous_const
    · change Continuous (fun M : Mat Y=>M i j)
      exact (continuous_apply j).comp (continuous_apply i)
  have map_smul_layer (r : ℝ) (M : Mat Y) : layerHom (r • M) = r • layerHom M := by
    change layer (r • M) = r • layer M
    simp only [layer, fromBlocks_smul, smul_zero]
  have terms (n : ℕ) :
      layerHom (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) =
        ((n.factorial : ℝ)⁻¹) • (t • layer A) ^ n := by
    rw [map_smul_layer, map_pow, map_smul_layer]; rfl
  have hs := (propM_hasSum A t).map layerHom hc
  have hs' := hs.congr_fun (fun n => (terms n).symm)
  exact (propM_hasSum (layer A) t).unique hs'

omit [DecidableEq Y] in
theorem marked_comp (A B F G : Mat Y) :
    marked A B*marked F G=marked (A*F) (A*G+B*F) := by
  classical
  unfold marked
  rw [fromBlocks_multiply]
  simp

/-- Continuous linear functional reading one entry of the matrix. -/
def atEntry (i j : Y) : Mat Y →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

omit [DecidableEq Y] in
theorem intervalEntry (f : ℝ → Mat Y) (a b : ℝ) (i j : Y)
    (h : @IntervalIntegrable (Mat Y) _ NormedAddGroup.toENormedAddMonoid f volume a b) :
    (∫ t in a..b,f t) i j=∫ t in a..b,f t i j := by
  classical
  change atEntry i j (∫ t in a..b, f t) = ∫ t in a..b, atEntry i j (f t)
  exact ((atEntry i j).intervalIntegral_comp_comm h).symm

theorem marked_right (A B : Mat Y) (t : ℝ) (i j : Y) :
    propM (marked A B) t (Sum.inr i) (Sum.inr j)=propM A t i j := by
  let J : Mat (Y⊕Y) := fromBlocks 0 B 0 0
  have eq : layer A+J=marked A B := by
    unfold layer J marked
    rw [fromBlocks_add]
    simp
  have du : propM (marked A B) t=propM (layer A) t+
       ∫ s in 0..t,propM (layer A) s*J*propM (marked A B) (t-s) := by
    simpa only [propM,eq] using duhamel (layer A) J t
  have cont : Continuous (fun s:ℝ=>propM (layer A) s*J*propM (marked A B) (t-s)) :=
    ((continuous_prop (layer A)).mul continuous_const).mul
      ((continuous_prop (marked A B)).comp (continuous_const.sub continuous_id))
  have readEntry := intervalEntry
    (fun s => propM (layer A) s * J * propM (marked A B) (t - s)) 0 t
    (Sum.inr i) (Sum.inr j) (cont.intervalIntegrable 0 t)
  rw [du, Matrix.add_apply, prop_layer, readEntry]
  change propM A t i j+(∫ s in 0..t,(propM (layer A) s*J*propM (marked A B) (t-s))
    (Sum.inr i) (Sum.inr j))=_
  have zz (s : ℝ) : (fromBlocks (0:Mat Y) (propM A s*B) 0 0*
      propM (marked A B) (t-s)) (Sum.inr i) (Sum.inr j)=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    cases a <;> simp
  have eq0 : (∫ s in 0..t,(propM (layer A) s*J*propM (marked A B) (t-s))
      (Sum.inr i) (Sum.inr j))=0 := by
    calc
      _ = ∫ _s in 0..t,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only
        rw [prop_layer]
        simpa [layer,J,fromBlocks_multiply] using zz s
      _ = 0 := by simp
  rw [eq0,add_zero]

/-- The marked propagator is the exact time integral over the marked
jump, with the true killed propagator on both sides. -/
theorem marked_duhamel (A B : Mat Y) (t : ℝ) (i j : Y) :
    propM (marked A B) t (Sum.inl i) (Sum.inr j)=
      ∫ s in 0..t,(propM A s*B*propM A (t-s)) i j := by
  let J : Mat (Y⊕Y) := fromBlocks 0 B 0 0
  have eq : layer A+J=marked A B := by
    unfold layer J marked
    rw [fromBlocks_add]
    simp
  have du : propM (marked A B) t=propM (layer A) t+
       ∫ s in 0..t,propM (layer A) s*J*propM (marked A B) (t-s) := by
    simpa only [propM,eq] using duhamel (layer A) J t
  rw [du,Matrix.add_apply,prop_layer]
  change 0+(∫ s in 0..t,propM (layer A) s*J*propM (marked A B) (t-s)) (Sum.inl i) (Sum.inr j)=_
  rw [zero_add]
  have cont : Continuous (fun s:ℝ=>propM (layer A) s*J*propM (marked A B) (t-s)) :=
    ((continuous_prop (layer A)).mul continuous_const).mul
      ((continuous_prop (marked A B)).comp (continuous_const.sub continuous_id))
  have readEntry := intervalEntry
    (fun s => propM (layer A) s * J * propM (marked A B) (t - s)) 0 t
    (Sum.inl i) (Sum.inr j) (cont.intervalIntegrable 0 t)
  rw [readEntry]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [prop_layer]
  simp only [layer,J,fromBlocks_multiply,mul_zero,zero_mul,add_zero]
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,
    zero_add,marked_right]

end
end U12B167
