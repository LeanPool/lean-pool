/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.PortCoordinates
public import LeanPool.C179Clock.C179Fold.GenericPorts
public import LeanPool.C179Clock.C179Fold.SlidingLevels
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial continuation from an actual good physical port tuple to the full
four-spinor boundary identity. The specialization takes place AFTER the trace
has been removed; no ratio is taken at an indeterminacy. -/

@[expose] public section

namespace A62U5.Verify
open MvPolynomial MeasureTheory
open scoped UpperHalfPlane MatrixGroups
noncomputable section

/-- The polynomial ring in the four real port coordinates. -/
abbrev Chart := MvPolynomial (Fin 4) ℝ
/-- The common cosh denominator in the four port coordinates. -/
def chartD : Chart := 2*X 1*X 3
/-- The cosh numerator for a given matrix acting on the receiver port. -/
def chartN (G : Mat2 ℝ) : Chart :=
  topQ (C (G 0 0)) (C (G 0 1)) (C (G 1 0)) (C (G 1 1)) (X 0) (X 1) (X 2) (X 3)
/-- The denominator-cleared multiple-angle cosh polynomial for a host label. -/
def hostPoly (G : Mat2 ℝ) (j : ℕ) : Chart := clearedT (chartN G) chartD j

/-- Pack the real and imaginary coordinates of the two ports in order. -/
def portTuple (u v : ℍ) : Fin 4 → ℝ := ![u.re,u.im,v.re,v.im]

theorem eval_host (g : GL (Fin 2) ℝ) (hn : |g.det.val| = 1) (u v : ℍ) (j : ℕ) :
    eval (portTuple u v) (hostPoly g.val j) =
      (2*u.im*v.im)^j*Real.cosh (j * dist u (g • v)) := by
  rw [hostPoly,map_clearedT]
  simp only [chartN,chartD,topQ,map_add,map_sub,map_mul,map_pow,eval_C,eval_X,map_ofNat]
  apply clearedT_cosh
  have hr := actual_port_ratio g hn u v
  change topQ _ _ _ _ _ _ _ _ = (2*u.im*v.im)*Real.cosh _
  rw [hr]; field_simp [u.im_ne_zero,v.im_ne_zero]; rfl

/-- Countability applies only to the fixed host labels. All assignments and
guest traces are chosen AFTER the same good tuple is fixed. -/
theorem ae_sliding_identity {Γ : Type*} [Countable Γ] (G : Γ → Mat2 ℝ) :
    ∀ᵐ x : Fin 4 → ℝ, ∀ (g : ℕ → Γ) (j L : ℕ) (_hL : 0<L) (τ : ℝ),
       (∀ k : Fin L, (eval x (hostPoly (G (g (k.val+3))) j) - eval x (hostPoly (G (g k.val)) j)) =
          τ * (eval x (hostPoly (G (g (k.val+2))) j) - eval x (hostPoly (G (g (k.val+1))) j))) →
       ∀ k : Fin L,
        (hostPoly (G (g 3)) j-hostPoly (G (g 0)) j) *
          (hostPoly (G (g (k.val+2))) j-hostPoly (G (g (k.val+1))) j) =
        (hostPoly (G (g (k.val+3))) j-hostPoly (G (g k.val)) j) *
          (hostPoly (G (g 2)) j-hostPoly (G (g 1)) j) := by
  let N (s : ℕ × (Fin 4 → Γ)) := hostPoly (G (s.2 3)) s.1-hostPoly (G (s.2 0)) s.1
  let D (s : ℕ × (Fin 4 → Γ)) := hostPoly (G (s.2 2)) s.1-hostPoly (G (s.2 1)) s.1
  filter_upwards [ae_adaptive_trace N D] with x hx
  intro g j L hL τ h k
  let q (i : ℕ) : ℕ × (Fin 4 → Γ) := (j,![g i,g (i+1),g (i+2),g (i+3)])
  have hk (i : Fin L) : eval x (N (q i))= τ*eval x (D (q i)) := by
    simpa [q,N,D] using h i
  exact hx (q 0) (q k) τ (hk ⟨0,hL⟩) (hk k)

/-- Affine-chart evaluation of the rank-one form. -/
def bare (g : Mat2 ℝ) (x y : ℂ) : ℂ :=
  g 0 0*y+g 0 1-x*(g 1 0*y+g 1 1)

theorem chart_boundary (G : Mat2 ℝ) (n : ℕ) (x y : ℂ) :
    eval₂Hom Complex.ofRealHom ![x,0,y,0] (hostPoly G (n+1)) =
       2^n*(bare G x y)^(2*(n+1)) := by
  rw [hostPoly,map_clearedT]
  simp [chartD,chartN,topQ,bare,clearedT_zero_den,pow_mul]

/-- The product of the first source coordinate and the second receiver coordinate. -/
def shell (w : (Fin 2 ⊕ Fin 2) → ℂ) : ℂ := w (.inl 0)*w (.inr 1)

theorem spinor_rescale (G : Mat2 ℝ) (w : (Fin 2 ⊕ Fin 2) → ℂ)
    (hu : w (.inl 0) ≠ 0) (hv : w (.inr 1) ≠ 0) :
    eval w (bilinear (complexify G)) =
      shell w * bare G (-w (.inl 1)/w (.inl 0)) (w (.inr 0)/w (.inr 1)) := by
  simp only [bilinear_explicit, map_add,map_mul,eval_X,eval_C,complexify_apply,shell,bare]
  field_simp [hu,hv]; ring

private theorem scaleProd (s a b c d : ℂ) : (s*a-s*b)*(s*c-s*d)=s^2*((a-b)*(c-d)) := by ring

/-- From a polynomial equality in four physical coordinates, prove the full
quartet cross-product identity over C[x0,x1,y0,y1]. k is any overlap. -/
theorem lift_boundary (G : ℕ → Mat2 ℝ) (j : ℕ) (hj : 0 < j) (k : ℕ)
    (h : (hostPoly (G 3) j - hostPoly (G 0) j) * (hostPoly (G (k + 2)) j - hostPoly (G (k + 1)) j) =
         (hostPoly (G (k + 3)) j - hostPoly (G k) j) * (hostPoly (G 2) j - hostPoly (G 1) j)) :
    let L := fun i => bilinear (complexify (G i))^(2*j)
    (L 3-L 0)*(L (k+2)-L (k+1)) = (L (k+3)-L k)*(L 2-L 1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  dsimp only
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ) (fun _ => (Set.finite_singleton
    _).infinite_compl)
  intro w hw
  have h0 (i) : w i ≠ 0 := hw i (Set.mem_univ i)
  let x := -w (.inl 1)/w (.inl 0)
  let y := w (.inr 0)/w (.inr 1)
  have hh := congrArg (eval₂Hom Complex.ofRealHom ![x,0,y,0]) h
  simp only [map_mul,map_sub,chart_boundary] at hh
  have hh' : (bare (G 3) x y^(2*(n+1))-bare (G 0) x y^(2*(n+1)))*
      (bare (G (k+2)) x y^(2*(n+1))-bare (G (k+1)) x y^(2*(n+1))) =
      (bare (G (k+3)) x y^(2*(n+1))-bare (G k) x y^(2*(n+1)))*
      (bare (G 2) x y^(2*(n+1))-bare (G 1) x y^(2*(n+1))) := by
    simp only [scaleProd] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero n (two_ne_zero : (2:ℂ) ≠ 0))) hh
  simp only [map_mul,map_sub,map_pow,spinor_rescale _ w (h0 _) (h0 _),mul_pow,scaleProd]
  exact congrArg ((shell w ^ (2*(n+1)))^2 * ·) hh'
end


end A62U5.Verify
