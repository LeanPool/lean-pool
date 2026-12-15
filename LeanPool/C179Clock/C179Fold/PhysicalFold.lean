/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.FoldObstruction

/-! One conull set for all candidate guests, traces, integer j and anonymous
assignments. The theorem concerns *wrong integer folds*, not general clocks. -/

@[expose] public section

namespace A62U5.Verify
open MeasureTheory
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- Exact physical-chart kernel of DRE8: countable normalized host with
unit-circle separation, every finite trace chain with distinct assigned physical
lengths; seven marks with no sign assumption, five with one determinant sign.
The guest trace is allowed to depend on the observed ports. -/
theorem ae_no_integer_trace_chain {Γ : Type*} [Countable Γ]
    (A : Γ → GL (Fin 2) ℝ)
    (normalized : ∀ g, |(A g).det.val| = 1)
    (uniformDeck : ∀ g h, g ≠ h → ∀ z : ℂ, Complex.normSq z=1 →
       (complexify (A h).val-z • complexify (A g).val).det ≠ 0) :
    ∀ᵐ x : Fin 4 → ℝ, ∀ (u v : ℍ), x=portTuple u v →
    ∀ (labels : ℕ → Γ) (j L : ℕ) (b : ℕ → ℝ) (τ : ℝ), 2≤j →
    (L=4 ∨ (L=2 ∧ ∀ i, i<L+3 → (A (labels i)).val.det=(A (labels 1)).val.det)) →
    Function.Injective (fun i : Fin (L+3) => b i.val) →
    (∀ k : Fin L, Real.cosh (b (k.val+3))-Real.cosh (b k.val) =
      τ*(Real.cosh (b (k.val+2))-Real.cosh (b (k.val+1)))) →
    ¬ ∀ i, i<L+3 → b i=(j:ℝ)*dist u (A (labels i) • v) := by
  filter_upwards [ae_sliding_identity (fun g => (A g).val)] with x hx
  intro u v hxs labels j L b τ hj mode hdist htrace match'
  subst x
  have hL : 0<L := by rcases mode with he|⟨he,_⟩ <;> omega
  let G (i : ℕ) := (A (labels i)).val
  have hnorm (i : ℕ) : |(G i).det|=1 := normalized (labels i)
  have hd i k (hi : i<L+3) (hk : k<L+3) (hne : i≠k) : labels i ≠ labels k := by
    intro he
    have hb : b i=b k := by rw [match' i hi,match' k hk,he]
    exact hne (congrArg Fin.val (hdist (a₁ := ⟨i,hi⟩) (a₂ := ⟨k,hk⟩) hb))
  apply boundary_obstruction G (K := 2*j) (by omega) mode (fun i _ => hnorm i)
    (fun i k hi hk hne => uniformDeck _ _ (hd i k hi hk hne))
  intro k
  apply lift_boundary G j (by omega) k.val
  apply hx labels j L hL τ _ k
  intro q
  have evalAt (i : ℕ) (hi : i<L+3) :
      MvPolynomial.eval (portTuple u v) (hostPoly (G i) j) =
      (2*u.im*v.im)^j * Real.cosh (b i) := by
    rw [match' i hi]; exact eval_host _ (normalized _) _ _ _
  change _ = τ * _
  rw [evalAt (q.val+3) (by omega),evalAt q.val (by omega),evalAt (q.val+2) (by omega),evalAt
    (q.val+1) (by omega)]
  linear_combination (2*u.im*v.im)^j * htrace q

/-- Geometric specialization for an actual oriented-axis Poincaré translation
z↦rz (or its inverse), with both guest ports completely arbitrary. Kernel checks
the recurrence; only distinctness of the requested run must be supplied. -/
theorem ae_no_integer_windings {Γ : Type*} [Countable Γ]
    (A : Γ → GL (Fin 2) ℝ) (normalized : ∀ g, |(A g).det.val| = 1)
    (uniformDeck : ∀ g h, g ≠ h → ∀ z : ℂ, Complex.normSq z=1 →
       (complexify (A h).val-z • complexify (A g).val).det ≠ 0) :
    ∀ᵐ x : Fin 4 → ℝ, ∀ (u v : ℍ), x=portTuple u v →
    ∀ (labels : ℕ → Γ) (j L : ℕ) (r : ℝ) (hr : 0<r) (a b : ℍ), 2≤j →
    (L=4 ∨ (L=2 ∧ ∀ i, i<L+3 → (A (labels i)).val.det=(A (labels 1)).val.det)) →
    Function.Injective (fun i : Fin (L+3) => wind r hr a b i.val) →
    ¬ ∀ i, i<L+3 → wind r hr a b i=(j:ℝ)*dist u (A (labels i) • v) := by
  filter_upwards [ae_no_integer_trace_chain A normalized uniformDeck] with x hx
  intro u v he labels j L r hr a b hj mode inj
  exact hx u v he labels j L _ (1+r+r⁻¹) hj mode inj (fun k => wind_fourpoint hr a b k)

end


end A62U5.Verify
