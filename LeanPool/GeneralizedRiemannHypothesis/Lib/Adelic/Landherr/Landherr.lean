/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Landherr.SumOfTwoSquares

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Landherr's Hasse principle for hermitian forms, and weak approximation for unitary
groups. The form here covers only adelically unimodular spaces of equal signature over a CM field
containing the roots of unity of order 5040. It is proved from Hasse's norm theorem instead of
Hasse-Minkowski, and approximation uses a Cayley transform with a norm-one scalar. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5. -/

@[expose] public section

namespace GRH

open NumberField Matrix Complex Set Function MatMul
variable {E n s} [Field.{0} E] [CMType E] [Fintype n] [StablyUnram E] (V W : Space E n s)
attribute [local simp] map_smul' smul_smul sum_single_eq_diagonal Pi.isUnit_iff Matrix.map_sub
  Subtype.ext_iff funext_iff QuadraticAlgebra.norm_def

omit [StablyUnram E] in
/-- For every adele σ (as a 1×1 matrix) there is an adele a with the
same norm as b = 1 + σa: āa = bBarb. -/
lemma exists_norm_eq_norm_one_add_mul (σ : Matrix Unit Unit (𝔸 E)) : ∃ a b, 1 + σ * a = b ∧ aᴴ * a =
  bᴴ * b := by
  let x := (σ () ()).2
  obtain ⟨⟨t, half⟩, e, _, ⟨p, _, hp⟩, _, q, _, hq⟩ := (@isUnit_natCast_finAdele E _
    _ 2 nofun).exists_left_inv, by simpa using isValuationPair_Ohat (1 + x) (x * (1 - x))
  let f c d := scalar Unit (update (1 - id)⁻¹ 1 c ∘ (σ () ()).1, t * ((2 - x) * p - q) * d)
  use f (-2⁻¹) (x * e + star e - 1), f 2⁻¹ (x * star e + 1 - e)
  have identity : 1 + (σ () ()).2 * (t * ((2 - x) * p - q) * (x * e + star e - 1)) =
      t * ((2 - x) * p - q) * (x * star e + 1 - e) := by
    change 1 + x * _ = _
    linear_combination -half + t * (2 - x) * hp - t * hq
  have units {q : Unit → Prop} : (∀ i, q i) ↔ q () := ⟨(· ()), fun h _ ↦ h⟩
  simp [f, update, ← ext_iff, Prod.ext_iff, units]; grind [star_mul]

omit [StablyUnram E] in
private lemma exists_form_positive_and_unit {K : Matrix n n E} (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) {S : Set (FinPlace E)} (finite : S.Finite) :
    ∃ u : Matrix n Unit E,
      (∀ w : InfinitePlace E, 0 < (Φ w ((uᴴ * (K * u)) () ())).re) ∧
      ∀ w ∈ S.conjClosure, w.valuation E ((uᴴ * (K * u)) () ()) = 1 := by
  let U : Set (𝔸 E) := (univ.pi fun _ : InfinitePlace E ↦ {c : ℂ | 0 < c.re}) ×ˢ
    ⋂ w ∈ S.conjClosure, evalAt w ⁻¹' {x : LocField w | Valued.v.restrict x = 1}
  have openU : IsOpen U :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_re_gt 0).prod
      (finite.cj.isOpen_biInter fun w _ ↦
        (Valued.isOpen_sphere _ one_ne_zero).preimage (continuous_evalAt w))
  obtain ⟨⟨u, y⟩, member⟩ :=
    (denseRange_rat_matrix_add finite.cj.infinite_compl.nonempty 1).exists_mem_open
      (openU.preimage (f := fun x : Matrix n Unit (𝔸 E) ↦ (xᴴ * K.map toAdele * x) () ())
        (by fun_prop)) ⟨z, by
          change (zᴴ * K.map toAdele * z) () () ∈ U
          rw [hz]
          simp [U, Valuation.restrict_eq_one_iff]⟩
  refine ⟨u, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [U, ← Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using
      member.1 w (mem_univ w)
  · have conjugate : star w ∈ S.conjClosure := by
      simpa [conjClosure, or_comm] using hw
    have off : ¬(w ∉ S ∧ star w ∉ S) := fun h ↦ hw.elim h.1 h.2
    have offConjugate : ¬(star w ∉ S ∧ w ∉ S) := fun h ↦ off h.symm
    simpa [U, Valuation.restrict_eq_one_iff, off, offConjugate, idem_apply,
      ← Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using
      mem_iInter₂.1 member.2 w hw

/-- Hasse principle for representing 1: over a stably unramified CM field E (`StablyUnram`), if a
hermitian matrix J over E has an adelic vector z with zᴴJz = 1, it has a vector v over E
with vᴴJv = 1. -/
lemma exists_form_eq_one (K : Matrix n n E) (j : Kᴴ = K) (z : Matrix n Unit (𝔸 E))
    (k : zᴴ * K.map toAdele * z = 1) : ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by
  let N (u : Matrix n _ E) :=
    Subtype.mk ((uᴴ * (K * u)) () ()) (mem_maximalRealSubfield_iff_star_eq.2 (star_form j ..))
  obtain ⟨u, positive, -⟩ := exists_form_positive_and_unit z k finite_empty
  have nonzero : (N u).val ≠ 0 := fun h ↦ by
    simpa [show (uᴴ * (K * u)) () () = 0 from h] using positive Classical.ofNonempty
  let S : Set (FinPlace E) := {w | w.valuation E (N u : E) ≠ 1}
  have finite : S.Finite := by
    simpa [S] using finite_idele_val_ne_one (principalIdele (.mk0 _ nonzero))
  obtain ⟨v, -, unit⟩ := exists_form_positive_and_unit z k finite
  let B := (N (u + v) - N u - N v) / (1 + 1)
  have total : IsTotallyPositive (N u) := fun φ ↦
    bijective_cmType_restrict.2 (ofRealHom.comp φ) |>.elim fun w e ↦
      (positive w).trans_eq congr(($e (N u)).re)
  obtain ⟨⟨i, _⟩, ⟨⟨p, r⟩, q, s⟩, h⟩ := ‹StablyUnram E›.exists_i_c₀,
    exists_sq_add_sq_quadraticAlgebra (S := S) (N u) (N v) B total
      (fun _ h ↦ not_not.mp h) unit
  use ((p + q * i - (r * i - s) * B : E) / N u) • u + (r * i - s : E) • v
  simp [mem_maximalRealSubfield_iff_star_eq.1, ← ext_iff]
  simp_all +zetaDelta [RingOfIntegers.ext_iff, QuadraticAlgebra.ext_iff]; grind

attribute [local simp ←] Int.cast_mul

/-- Let E be stably unramified (`StablyUnram`), J hermitian over E, s signs, t a set of indices, D
= ∑_{i∈t} s_i E_ii. If XᴴJX = D for a square adelic matrix X, then AᴴJA = D for a square
matrix A over E. -/
lemma exists_rat_frame_of_adelic t : ∀ ⦃J X : Matrix n n _⦄, Jᴴ = J ∧ Xᴴ * J.map toAdele * X =
  ∑ i ∈ t, .single i i (s i : 𝔸 E) → ∃ A, Aᴴ * J * A = ∑ i ∈ t, .single i i (s i) :=
  t.induction (fun _ _ _ ↦ ⟨0, by simp⟩) fun j t l I J X ⟨H, h⟩ ↦ by
  let c : E := s j
  let u := Matrix.single j () (toAdele c)
  have k := by simpa +contextual [Matrix.sum_mul, Finset.sum_eq_single j, u] using congr($h * u)
  have ⟨w, W⟩ := exists_form_eq_one (c • J) (by aesop) (X * u) (by aesop)
  let y := (wᴴ * J).map toAdele * X
  let r := y * (1 + -u * uᴴ)
  let ⟨a, _, rfl, e⟩ := exists_norm_eq_norm_one_add_mul (y * u)
  let ρ := a * r + -uᴴ
  have ⟨A, a⟩ := @I (J - c • J * w * wᴴ * J) (X * (1 + u * ρ)) ⟨by aesop, by
    linear_combination (norm := (simp +zetaDelta [H, l, (by aesop : ∀ (x : 𝔸 E) (M : type_of% r),
      Matrix.single () () x * M = x • M)]; abel))
      congr($h + ($k * ρ)ᴴ + (1 + u * ρ)ᴴ * $k * ρ + toAdele c • (rᴴ * $e * r))⟩
  let b := -c • wᴴ * J * A + .single () j 1
  use A + w * b
  linear_combination (norm := simp [b, c, *]) a + c • congr(bᴴ * $W * b)
  abel

/-- Landherr's theorem: over stably unramified E (`StablyUnram`), two spaces V, W with the same
signs have isometric hermitian matrices: aᴴ J_V a = J_W for some a in GL_n(E).

Known result: Landherr's Hasse principle for hermitian forms; weak approximation for unitary
groups. -/
lemma Space.landherr : ∃ a : GL n E, a.valᴴ * V.J * a = W.J := by
  choose a H using fun V : Space E n s ↦ exists_rat_frame_of_adelic (s := s) .univ ⟨V.isHermitian_J,
    (gram_mul_of_gram_eq V.gram_point (gram_inv_of_gram_eq (signedSpace ..).gram_point)).trans (by
    simp)⟩
  have u V := isUnit_of_mul_isUnit_right ((H V).substr (by simp))
  use (u V).unit / (u W).unit, gram_mul_of_gram_eq (H V) (gram_inv_of_gram_eq (H W))

/-- Landherr's theorem for spaces with a point: over stably unramified E (`StablyUnram`), any two
spaces V, W with the same signs differ by a rational change of coordinates a and moving the
point by some g in G. -/
lemma Space.exists_eq_move : ∃ (a : GL n E) (g : G E s) (h : a.valᴴ * V.J * a = W.J), W.x =
  (a.map toAdele)⁻¹ * V.x * g.toUnitary ∧ ∀ γ, V.ratEmbed (U.conj a h γ) = g * W.ratEmbed γ * g⁻¹ :=
  (V.landherr W).imp fun a h ↦
      ⟨G.toUnitary.symm ⟨_, gram_mul_of_gram_eq (gram_inv_of_gram_eq V.gram_point)
  (gram_mul_of_gram_eq (x := a.map toAdele) (by simp [← h]) W.gram_point)⟩,
  h, by simp [ratEmbed, toRatCoords, U.map, MulEquiv.symm_apply_eq, mul_assoc]⟩

end GRH
