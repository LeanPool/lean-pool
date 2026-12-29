/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.AbelianScheme.ThetaFamily
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.SerreSaturation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: complex uniformisation of PEL abelian varieties, Appell–Humbert and finite class
number. Here the signature is (1,n-1) at one place and definite elsewhere. The torus comes from the
exponential of a compact commutative complex Lie group, and Appell–Humbert is proved only for a very
ample class obeying the parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties
(2005/2017), Theorem 8.17 and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite
fields, J. AMS 5 (1992) §8; G. Shimura, On analytic families of polarized abelian varieties and
automorphic functions, Ann. Math. 78 (1963); A. Borel, Some finiteness properties of adele groups
over number fields, Publ. IHES 16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions
thêta et théorème du cube, LNM 980 (1983). -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open CategoryTheory CartesianMonoidalCategory Complex Over LineBundle PointFn NormedAddGroup
/-- Let `W` be entire on `V × V` without zero, and let `y ↦ W (2x, 2y) / W (x, y) ^ 4` be periodic
for the lattice `L`. Then the logarithmic derivative of `W` in the second variable is linear. -/
private lemma exists_linear_logDeriv_of_periodic {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {W : V × V → ℂ} (W_ne : ∀ u : V × V, W u ≠ 0)
    (W_an : ∀ u : V × V, AnalyticAt ℂ W u)
    (h_per : ∀ x y : V, ∀ l ∈ L,
      W (x + x, y + l + (y + l)) / W (x, y + l) ^ 4 = W (x + x, y + y) / W (x, y) ^ 4) :
    ∃ T : V × V →L[ℂ] V →L[ℂ] ℂ,
      ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y := by
  let P (u : V × V) : V →L[ℂ] ℂ := (W u)⁻¹ • fderiv ℂ W u ∘L .inr ℂ V V
  have hP (x y : V) : HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • P (x, y)) y := by
    rw [smul_inv_smul₀ (W_ne _)]
    exact (W_an _).differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have P_double : ∀ u : V × V, P (u + u) = P u + P u := by
    rintro ⟨x, y⟩
    -- `R` is a theta function for `B = 0` and `χ = 1` without zero, hence constant.
    let R (z : V) : ℂ := W (x + x, z + z) / W (x, z) ^ 4
    have W_diff : Differentiable ℂ W := fun u ↦ (W_an u).differentiableAt
    have R_diff : Differentiable ℂ R := by
      simp only [R, div_eq_mul_inv]
      fun_prop (disch := simp [W_ne])
    have R_mem : R ∈ (0 : LatticeForm L).thetaSpace 1 :=
      ⟨R_diff, fun l hl z ↦ by simpa using h_per x z l hl⟩
    let h_data : IsAppellHumbert (0 : LatticeForm L) 1 := by simp [isAppellHumbert_iff]
    obtain ⟨-, -, R_eq⟩ := IsAppellHumbert.eq_exp_of_ne_zero R_mem (by simp [R, W_ne])
    have h_const (z : V) : W (x + x, z + z) = R 0 * W (x, z) ^ 4 :=
      (div_eq_iff (pow_ne_zero 4 (W_ne _))).1 (by simpa using R_eq z)
    -- Differentiate both sides of `h_const` at `y`.
    have h_left : HasFDerivAt (fun z : V ↦ W (x + x, z + z))
        ((2 * W (x + x, y + y)) • P (x + x, y + y)) y := by
      have h_add : HasFDerivAt (fun z : V ↦ z + z) (.id ℂ V + .id ℂ V : V →L[ℂ] V) y :=
        (hasFDerivAt_id y).add (hasFDerivAt_id y)
      refine ((hP (x + x) (y + y)).comp y (f := fun z : V ↦ z + z) h_add).congr_fderiv ?_
      ext v
      simp [two_mul, add_mul]
    have h_right : HasFDerivAt (fun z : V ↦ W (x + x, z + z))
        ((2 * W (x + x, y + y)) • (P (x, y) + P (x, y))) y := by
      simp only [h_const]
      refine (((hP x y).pow 4).const_mul (R 0)).congr_fderiv ?_
      ext v
      simp
      ring
    exact smul_right_injective _ (mul_ne_zero two_ne_zero (W_ne _)) (h_left.unique h_right)
  -- A map that is differentiable at `0` and commutes with doubling is linear.
  have P_lin : ∀ u : V × V, P u = fderiv ℂ P 0 u :=
    eq_fderiv_of_double P (by fun_prop (disch := simp [W_ne])) P_double
  exact ⟨fderiv ℂ P 0, fun x y ↦ by simpa only [← P_lin] using hP x y⟩

/-- Let `W` have no zero and a linear logarithmic derivative `T` in the second variable. A function
`g` without zero, differentiable at `0`, with
`g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)` has constant logarithmic derivative. -/
private lemma exists_const_logDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : V × V → ℂ} {T : V × V →L[ℂ] V →L[ℂ] ℂ} {g : V → ℂ} {l : V} (W_ne : ∀ u : V × V, W u ≠ 0)
    (hT : ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y)
    (g_ne : ∀ z : V, g z ≠ 0) (g_diff : DifferentiableAt ℂ g 0)
    (h_eq : ∀ x y : V, g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)) :
    ∃ a : V →L[ℂ] ℂ, ∀ z : V, HasFDerivAt g (g z • a) z := by
  refine ⟨(g 0)⁻¹ • fderiv ℂ g 0 - T (l, 0), fun z ↦ ?_⟩
  -- Write `z = x + x` and differentiate `y ↦ g (x + y)` at `y = x`: the logarithmic derivative is
  -- `T (x, x) - T (l + x, x) + g' 0 / g 0`.
  obtain ⟨x, rfl⟩ : ∃ x : V, z = x + x := ⟨(2⁻¹ : ℂ) • z, by simp [← two_smul ℂ, smul_smul]⟩
  refine (hasFDerivAt_comp_add_left x).1 ?_
  have g_add (y : V) : g (x + y) = g x ^ 2 * (W (x, y) * (W (l + x, y) * g (x - y))⁻¹) := by
    field_simp [W_ne, g_ne]
    linear_combination h_eq x y
  have g_sub : HasFDerivAt (fun y : V ↦ g (x - y)) (-fderiv ℂ g 0) x := by
    have g_zero : HasFDerivAt g (fderiv ℂ g 0) (x - x) := by
      simpa only [sub_self] using g_diff.hasFDerivAt
    simpa [Function.comp_def] using g_zero.comp x ((hasFDerivAt_id x).const_sub x)
  have T_add : T (l + x, x) = T (l, 0) + T (x, x) := by simp [← map_add]
  have h_inv := (hasDerivAt_inv (mul_ne_zero (W_ne _) (g_ne _))).comp_hasFDerivAt x
    ((hT (l + x) x).mul g_sub)
  simp only [g_add]
  refine (((hT x x).mul h_inv).const_mul (g x ^ 2)).congr_fderiv ?_
  ext v
  simp [T_add]
  field [W_ne, g_ne]

/-- Let `σ` have no zero, satisfy `σ (2l) = σ l ^ 4 * exp (q l l)` on `L` for a bilinear form `q`,
and have the factor of automorphy `exp (B l z) * σ l / σ 0`, with `Re B` symmetric. Then `B` and
`l ↦ σ l / σ 0 / exp (B l l / 2)` are Appell–Humbert data. -/
private lemma isAppellHumbert_of_double_eq {V : Type*} [FinComplexSpace V] {L : Submodule ℤ V}
    {σ : V → ℂ} {q : V →L[ℂ] V →L[ℂ] ℂ} {B : LatticeForm L} (σ_ne : ∀ z : V, σ z ≠ 0)
    (σ_double : ∀ l ∈ L, σ (l + l) = σ l ^ 4 * exp (q l l))
    (σ_add : ∀ l ∈ L, ∀ z : V, σ (z + l) = σ z * exp (B l z) * σ l / σ 0)
    (hB_symm : ∀ u v : V, (B u v).re = (B v u).re) :
    IsAppellHumbert B fun l : V ↦ σ l / σ 0 / exp (B l l / 2) := by
  have exp_half (z : ℂ) : exp z = exp (z / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  refine ⟨hB_symm, fun l hl ↦ ?_, fun l _ m hm ↦ ?_⟩
  · -- Compare the two formulas for `σ (2m)` at `m = 0`, `2l` and `l`, and eliminate `exp (q l l)`.
    have h_sq (m : V) (hm : m ∈ L) : σ m ^ 2 * σ 0 * exp (q m m) = exp (B m m) := by
      have h_two : σ m ^ 4 * exp (q m m) = σ m * exp (B m m) * σ m / σ 0 :=
        (σ_double m hm).symm.trans (σ_add m hm m)
      field_simp [σ_ne] at h_two
      linear_combination h_two
    have h_zero : σ 0 ^ 3 = 1 := by simpa [pow_succ] using h_sq 0 L.zero_mem
    have h_double : σ l ^ 8 * σ 0 * exp (q l l) ^ 6 = exp (B l l) ^ 4 := by
      have h_sq_double := h_sq (l + l) (L.add_mem hl hl)
      simp only [σ_double l hl, map_add, _root_.add_apply, exp_add] at h_sq_double
      linear_combination h_sq_double
    have h_four : σ l ^ 4 = exp (B l l) ^ 2 * σ 0 ^ 4 := by
      refine mul_right_cancel₀ (pow_ne_zero 4 (exp_ne_zero (B l l))) ?_
      calc σ l ^ 4 * exp (B l l) ^ 4
          = σ l ^ 4 * (σ l ^ 8 * σ 0 * exp (q l l) ^ 6) * (σ 0 ^ 3) ^ 3 := by
            rw [h_double, h_zero, one_pow, mul_one]
        _ = (σ l ^ 2 * σ 0 * exp (q l l)) ^ 6 * σ 0 ^ 4 := by ring
        _ = exp (B l l) ^ 2 * σ 0 ^ 4 * exp (B l l) ^ 4 := by
            rw [h_sq l hl]
            ring
    refine norm_eq_one_of_pow_eq_one ?_ four_ne_zero
    rw [div_pow, div_pow, h_four, exp_half (B l l)]
    field_simp [σ_ne]
  · have h_form : Real.pi * I * B.riemannForm m l = (B m l - B l m) / 2 := by
      apply Complex.ext
      · simp [hB_symm m l]
      · simp [riemannForm_def, -ofReal_div, fieldEq]
    rw [h_form, σ_add m hm l, exp_half (B m l)]
    simp only [map_add, _root_.add_apply, add_div, sub_div, exp_add, exp_sub]
    field_simp [σ_ne]

attribute [-simp] lift_left fst_left snd_left
attribute [local simp] fieldEq DFunLike.ext_iff funext_iff exp_add norm_smul pow
attribute [local simp ←] comp_left exp_natCast_mul Pic.pull_picClass

/-- Appell–Humbert theorem: if V/L ≅ A(ℂ) is a uniformisation and N a projective embedding of A
whose class is symmetric and satisfies the parallelogram law `Pic.ParallelogramLaw`, the coordinates
of N are theta functions for L of some type (B, χ) with positive Riemann form.

Known result: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class
number. -/
lemma Uniformisation.appell_humbert {A} [AddObj A] {ι V} [Finite ι] [FinComplexSpace V] (u :
  Uniformisation (O := ℂ) A V) {N} (hN :
  @IsProjEmbedding _ _ ι N A.hom) (c : N.picClass.ParallelogramLaw) : ∃ B χ θ,
  HasThetaCoords u.L (atGeneric u.expMap) N B χ θ ∧ IsPosRiemann B := by
  obtain ⟨e, L, s, hL, O⟩ := u; dsimp at O ⊢
  let X := (((N.pull (fst A A).left).mul (N.pull (snd A A).left)).pow 2).mul
    ((N.pull (fst A A + snd A A).left).mul (N.pull (fst A A - snd A A).left)).inv
  have ⟨w, (⟨o, n⟩ : X.IsFrame w)⟩ := picClass_eq_iff.1 (by simpa using! (c _ _).symm)
  choose J K using fun x : ComplexPoint A ↦ N.exists_landsIn x.left; have T {x} := hN.1.2 (K x)
  have h0 {x y} : LandsIn (lift x y).left (X.opens (fun _ ↦ (J x, J y), J (x + y), J (x - y))) := by
    simp [X, K]
  let Φ z w := N.transition (J (e w)) (J (e z)) _ (e w).left
  have {z} : Φ z z = 1 := N.transition_self _ _ _ (K _)
  have Z {z} : ∀ᶠ w in _, Φ z w ≠ 0 :=
    ((O z).1 (isRegularOn_ofSection 0) (K _)).1.mono (by simp [Φ, T _])
  have hf j {z} := ((O z).1 (hN.1.1 ..).1 (K _)).2.congr (Z.mono fun _ ↦ ((T _).2 j ·.isUnit))
  choose C h using (n _ _ _ <| @h0 · ·)
  replace h {a b} : AnalyticAt ℂ (fun (x, y) ↦ C (e x) (e y) * Φ (a - b) (x - y) *
      Φ (a + b) (x + y) / (Φ a x * Φ b y) ^ 2 / C 0 0) (a, b) := .div_const ((((O _).1.comp
    analyticAt_fst).lift hN ((O _).1.comp analyticAt_snd) (o.1 _) h0).elim (·.mono (fun z
    hz ↦ by simp +zetaDelta [o.2 _ _ _ _ hz h0, eq_inv_of_mul_eq_one_left ((N.transition_trans _ _ _
    _ _ _ (K _) _).trans (N.transition_self ..)), by simpa [X] using hz, *]) |> ·.congr))
  let d : V →L[ℂ] V := (⅟2 : ℂ) • 1
  have hh z : d z + d z = z := by simp [d]; module
  have ⟨P, hP⟩ := (h.comp₂ analyticAt_id analyticAt_id).clog (x := 0) (by simp [*])
  let G : FormalMultilinearSeries .. := fun n ↦ (2 ^ n - 4 : ℝ)⁻¹ • P n
  let q := (-P 2).curryRight.curryRight 0
  choose r _ R S H using nhds_zero_basis_norm_lt.eventually_iff.1 (Z.and (hP.eventually_hasSum.and
    (Metric.eball_mem_nhds _ (hP.radius_pos.trans_le (G.radius_le_of_le fun n ↦ by simpa [G] using
    (mul_le_of_le_one_left (norm_nonneg _) (2 ^ n - 4 : ℤ).natAbs.cast_inv_le_one))))))
  have w := (@measure V (⌊‖·‖ / r⌋₊)).wf
  have lt {z} (h : ¬‖z‖ < r) : ⌊‖d z‖ / r⌋₊ < ⌊‖z‖ / r⌋₊ := by
    grw [Nat.floor_lt, ← Nat.div_two_lt_floor] <;> simp_all [d, field]
  let c z := (q z z).exp * C (e z) (e z) / C 0 0
  have F := w.fix_eq fun z f ↦ if h : _ then (G.sum z).exp / Φ 0 z else f _ (lt h) ^ 4 * c (d z)
  set σ := w.fix _
  have hd z : σ (z + z) = σ z ^ 4 * c z := (F _).trans (dite_eq_iff'.2 ⟨fun h ↦ by
    have a : ‖z‖ < r := by bound [(SameRay.refl z).norm_add]
    simp [exp_log, q, eq_add_of_sub_eq (((G.hasSum (H h)).sub (((G.hasSum (H a)).mul_left 4).add
      (S a))).unique (hasSum_single 2 fun n k ↦ by
      have : (2 : ℂ) ^ n ≠ 4 := mod_cast (Nat.pow_right_injective le_rfl).ne k
      simp [← two_smul ℂ, (P _).map_smul_univ, G, *])), *]
    norm_num [G, Matrix.cons_fin_one, Matrix.vecCons_const], by simp [hh]⟩)
  choose h0 hP using @id (∀ {z}, σ z ≠ 0 ∧ AnalyticAt ℂ (σ * Φ z) z) @(w.fix fun z ih ↦
    if k : _ < r then ⟨by simp [*], ((G.analyticOnNhd _ (H k)).cexp.div (hf _) (by
    simpa [transition_self, K] using R k)).congr (.mono (tendsto_norm (gt_mem_nhds k))
    (by simp +contextual [F, Φ]))⟩ else (ih _ (lt k)).imp (by simp [F z, k]) fun a ↦
    (((a.pow 4).mul ((h.mul (q.analyticAt_bilinear _).cexp).comp₂ analyticAt_id analyticAt_id)).comp
    (d.analyticAt z)).congr (.mono (d.cont.tendsto z Z) (by simp +contextual [hh · ▸ hd _, *, -F])))
  replace F := (hL · |>.1)
  let W := fun (x, y) ↦ (σ x * σ y) ^ 2 * C (e x) (e y) / σ (x - y) / σ (x + y) / C 0 0
  have hW {u} : AnalyticAt ℂ W u := by
    apply ((h.mul (((hP.comp analyticAt_fst).mul (hP.comp analyticAt_snd)).pow 2)).div ((hP.comp
      (analyticAt_fst.sub analyticAt_snd)).mul (hP.comp (analyticAt_fst.add analyticAt_snd))) _
      ).congr ((h.continuousAt.eventually_ne (y := 0) _).mono _) <;> simp +contextual [*]
  have W_nonzero (u : V × V) : W u ≠ 0 := by
    rcases u with ⟨x, y⟩
    simp [W, h0]
  obtain ⟨T', derivative⟩ :=
    exists_linear_logDeriv_of_periodic (L := L) W_nonzero (fun _ ↦ hW) fun x y l hl ↦ by
      simp [W, add_add_add_comm x x, add_sub_add_comm, hd, c, F l hl, exp_sub]
      field [h0]
  have constantDerivative (l : L) :
      ∃ a : V →L[ℂ] ℂ, ∀ z, HasFDerivAt (fun w ↦ σ (l + w) / σ w)
        ((σ (l + z) / σ z) • a) z := by
    have vanishes := F l l.property
    have analytic : AnalyticAt ℂ (fun w ↦ σ (l + w) / σ w) 0 := by
      refine (((@hP (l + 0)).comp (by fun_prop)).div (@hP 0) ?_).congr (Z.mono ?_)
      · simp [Φ, transition_self, K, h0]
      · intro w hw
        have sameTransition : Φ (↑l + 0) (↑l + w) = Φ 0 w := by simp [Φ, vanishes]
        change σ (↑l + w) * Φ (↑l + 0) (↑l + w) / (σ w * Φ 0 w) = σ (↑l + w) / σ w
        rw [sameTransition, mul_div_mul_right _ _ hw]
    refine exists_const_logDeriv (l := l.val) W_nonzero derivative
      (fun z ↦ div_ne_zero h0 h0) analytic.differentiableAt fun x y ↦ ?_
    simp [W, vanishes]
    field_simp [h0]
    rw [add_sub_assoc, add_assoc, mul_comm]
  obtain ⟨B, hB, hs⟩ := exists_factor_of_automorphy (L := L) @h0 constantDerivative
  let χ l := σ l / σ 0 / (B l l / 2).exp
  let θ x := σ x • fun j ↦ N.transition (J (e x)) j (.of ℂ) (e x).left
  have doubles (l : V) (hl : l ∈ L) : σ (l + l) = σ l ^ 4 * (q l l).exp := by
    simpa [c, F l hl] using hd l
  have coords : HasThetaCoords L (atGeneric e) N B χ θ := by
    refine ⟨hN.1, isAppellHumbert_of_double_eq @h0 doubles hB hs, fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · intro z
      exact ((hP.mul (hf i)).congr (Z.mono (by simp +contextual [θ, field]))).differentiableAt
    · intro l hl z
      simp [θ, χ, hB l hl, F l hl, exp_add, field]
    · intro z
      exact T.smul h0.isUnit
  refine ⟨B, χ, θ, coords, ⟨fun v ↦ not_le.1 ∘ mt fun hnonpositive ↦ ?_⟩⟩
  have lineZero : ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := V) v = 0 := by
    refine linear_ext ⟨e, L, s, hL, O, ‹_›⟩ fun t ↦ OverMorphism.ext ?_
    have alongLine : θ (t • v) = (t * t * B v v / 2).exp • θ 0 :=
      funext fun i ↦ coords.isAppellHumbert.apply_smul_of_nonpos (hf :=
          coords.mem_thetaSpace i) v hnonpositive t
    exact hN.eq_of_isHomogCoords (by
        simp) (alongLine ▸ coords.hasFieldCoords _) ((coords.hasFieldCoords 0).smul (by simp))
  exact ContinuousLinearMap.toSpanSingletonCLE.map_eq_zero_iff.1 lineZero

end GRH
