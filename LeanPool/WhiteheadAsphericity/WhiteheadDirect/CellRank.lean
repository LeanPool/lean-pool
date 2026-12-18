/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.AlgebraImports

/-!
The integral period homomorphism of the two-cell attaching maps need not
be presented by a matrix. Rationalize it on the standard basis, and use
the one-dimensional kernel of the constant vertex functions.
-/
@[expose] public section

open Finset
noncomputable section
namespace WhiteheadDirect.CellRank
theorem clear_denominators {E : Type*} [Finite E] (x : E → ℚ) :
    ∃ (d : ℚ) (w : E → ℤ), d ≠ 0 ∧ (fun e => (w e : ℚ)) = d • x := by
  let := Fintype.ofFinite E
  let D := ∏ e, (x e).den
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun e _ => (x e).den_ne_zero)
  have hd : ∀ e, (x e).den ∣ D := fun e => dvd_prod_of_mem _ (mem_univ e)
  choose k hk using hd
  refine ⟨D,fun e => (k e : ℤ) * (x e).num, Nat.cast_ne_zero.mpr hD, ?_⟩
  funext e
  rw [Pi.smul_apply,smul_eq_mul,hk e,Nat.cast_mul,mul_comm (↑(x e).den : ℚ),mul_assoc,
    Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]


variable {E V J : Type*} [Fintype E] [Fintype V] [Fintype J]

variable [DecidableEq E]

/-- Extend an integer matrix map to the rational vector spaces. -/
def extend (p : (E → ℤ) →+ (J → ℤ)) : (E → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun x j := ∑ e, x e * (p (Pi.single e 1) j : ℚ)
  map_add' x y := by funext j; simp [add_mul,sum_add_distrib]
  map_smul' c w := by funext j; simp [mul_sum,mul_assoc]

omit [Fintype J] in
theorem extend_integral (p : (E → ℤ) →+ (J → ℤ)) (w : E → ℤ) (j : J) :
    extend p (fun e => (w e : ℚ)) j = (p w j : ℚ) := by
  have he : ∑ e, w e • (Pi.single e (1 : ℤ) : E → ℤ) = w := by
    simp_rw [← Pi.single_smul, zsmul_eq_mul, mul_one]
    exact Finset.univ_sum_single w
  have hi := congrArg (fun x => p x j) he
  simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply] at hi
  simp only [zsmul_eq_mul] at hi
  rw [← hi]
  simp [extend]

/-- The edge coboundary given by differences of values at the two endpoint vertices. -/
def delta (l r : E → V) : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x e := x (r e) - x (l e)
  map_add' x y := by funext e; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext e; simp [mul_sub]

/-- Every integer edge weight in the kernel is a coboundary of an integer vertex weight. -/
def ExactAtEdges (l r : E → V) (p : (E → ℤ) →+ (J → ℤ)) : Prop :=
  ∀ w, p w = 0 → ∃ f : V → ℤ, ∀ e, w e = f (r e) - f (l e)

omit [Fintype J] [Fintype V] in
theorem ker_le {l r : E → V} {p : (E → ℤ) →+ (J → ℤ)} (h : ExactAtEdges l r p) :
    (extend p).ker ≤ (delta l r).range := by
  intro x hx
  obtain ⟨d,w,hd,hw⟩ := clear_denominators x
  have hc : p w = 0 := by
    funext j
    apply Int.cast_injective (α := ℚ)
    rw [Pi.zero_apply,Int.cast_zero,← extend_integral,hw,map_smul,LinearMap.mem_ker.mp hx,smul_zero]
    rfl
  obtain ⟨f,hf⟩ := h w hc
  have he : delta l r (fun v => (f v : ℚ)) = d • x := by
    rw [← hw]
    funext e
    rw [hf,Int.cast_sub]
    rfl
  exact ⟨d⁻¹ • (fun v => (f v : ℚ)),by rw [map_smul,he,inv_smul_smul₀ hd]⟩

omit [DecidableEq E] [Fintype E] [Fintype V] [Fintype J] in
theorem bound [Finite E] [Finite V] [Finite J] [Nonempty V] {l r : E → V} {p : (E → ℤ) →+ (J → ℤ)}
    (h : ExactAtEdges l r p) :
    Nat.card E < Nat.card V + Nat.card J := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V
  let := Fintype.ofFinite J
  obtain ⟨v⟩ := ‹Nonempty V›
  have ht : (delta l r).ker ≠ ⊥ := by
    intro he
    have hc : (fun _ : V => (1 : ℚ)) ∈ (delta l r).ker := by
      apply LinearMap.mem_ker.mpr
      funext e
      exact sub_self _
    rw [he,Submodule.mem_bot] at hc
    exact one_ne_zero (congrFun hc v)
  have hp : 0 < Module.finrank ℚ (delta l r).ker :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ht)
  have hg := (delta l r).finrank_range_add_finrank_ker
  have he := (extend p).finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono (ker_le h)
  have hf := (extend p).range.finrank_le
  rw [Module.finrank_pi] at hg he hf
  simp only [Nat.card_eq_fintype_card]
  omega

omit [DecidableEq E] [Fintype E] [Fintype V] [Fintype J] in
/-- Keep all faces but count only a nonempty subgraph. Extend a weight
by zero on omitted edges and restrict its vertex potential back. -/
theorem bound_on {E' V' : Type*} [Finite E] [Finite V] [Finite J] [Nonempty V] {l' r' : E' → V'}
    {p : (E' → ℤ) →+ (J → ℤ)} (h : ExactAtEdges l' r' p)
    (e : E → E') (inj : Function.Injective e) (v : V → V') (l r : E → V)
    (hl : ∀ i, v (l i) = l' (e i)) (hr : ∀ i, v (r i) = r' (e i)) :
    Nat.card E < Nat.card V + Nat.card J := by
  classical
  let g (w : E → ℤ) (j : E') := if hj : ∃ i, e i = j then w hj.choose else 0
  let ext : (E → ℤ) →+ (E' → ℤ) := {
    toFun := g
    map_zero' := by funext j; simp [g]
    map_add' x y := by funext j; simp only [g,Pi.add_apply]; split <;> simp }
  have he (w : E → ℤ) (i : E) : ext w (e i) = w i := by
    have mem : ∃ a, e a = e i := ⟨i,rfl⟩
    change (if hj : ∃ a, e a = e i then w hj.choose else 0) = w i
    rw [dite_eq_left mem,inj mem.choose_spec]
  apply bound (l := l) (r := r) (p := p.comp ext)
  intro w hw
  obtain ⟨f,hf⟩ := h (ext w) hw
  refine ⟨fun i => f (v i),fun i => ?_⟩
  change w i = f (v (r i)) - f (v (l i))
  rw [hr,hl,← hf,he]

end WhiteheadDirect.CellRank
