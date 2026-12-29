/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.GoodReduction.GaussUnfolding

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Theta identity by Schur, kernel of c keeps peaks, descent and contraction of defects. -/

@[expose] public section

namespace GRH

namespace IsHermitianAction

open MeasureTheory Complex NNReal Function Finset LinearMap Ideal Filter FiniteDimensional
variable {V R} [FinComplexSpace V] [CommRing R] [StarRing R] {L :
  Submodule ℤ V} {B F f} {β c d : R} (h :
  IsHermitianAction L B F β) {v} [NeZero c] [NeZero d] {A : LatticeForm L}

/-- For a in R and x torsion modulo L, the vector ax (the action F a applied to x), again
torsion modulo L because F a preserves L. -/
abbrev torsionAction (a : R) (x : torsionPoints L) : torsionPoints L :=
  ⟨F a x, x.property.imp (by grind [IsHermitianAction])⟩

include h

lemma normShift_comm x y : h.normShift x (h.normShift y f) = B.riemannPhase x y • h.normShift y
  (h.normShift x f) := by simp [normalizedShift, h.isAppellHumbert.thetaShift_comm x]; module

lemma multiplier_sq l (k : l ∈ L) : h.multiplier l ^ 2 = 1 :=
  h.isAppellHumbert.exp_riemannForm_pow_eq_one (nsmul_mem (h.map_mem _ l k) 1) (nsmul_mem k 1)

lemma isAmpleType : IsAmpleType B h.multiplier :=
  ⟨h.isAppellHumbert, isPosRiemann_of_re_pos h.pos, 2, nofun, h.multiplier_sq⟩

attribute [local simp] funLeft canonicalMultiplier out_mem_iff_eq_zero thetaShift_apply mul_smul
  add_mem

lemma sizeAt_add x w : B.sizeAt v f (x + w) = v (h.normShift x (h.normShift w f) 0) := by
  simp [↓← h.isAppellHumbert.sizeAt_thetaShift, normalizedShift, LatticeForm.sizeAt,
    h.isAppellHumbert.valuation_exp_riemannForm (h.torsionAction ..)]

lemma sizeAt_eq_normShift x : B.sizeAt v f x =
  v (h.normShift x f 0) := by simpa [normalizedShift] using h.sizeAt_add x 0

variable [IsDomain R] [IsFullRankLattice L] [Module.Finite ℤ R]

lemma mem_torsionPoints (a : h.divLattice c) : ↑a ∈ torsionPoints L :=
  ⟨_, Nat.card_pos.ne', L.toAddSubgroup.nsmul_relIndex_mem a.property⟩

lemma torsionAction_surjective c [NeZero c] :
  Surjective (h.torsionAction c) | ⟨y, n, _⟩ => ⟨⟨(F c).inverse y, (h.mem_torsionPoints (c :=
  c) ⟨n • (F c).inverse y, by simp_all [divLattice]⟩).imp' (· * n) (by aesop)⟩, by aesop⟩

variable {w : torsionPoints L} (hd : star c = d) (h1 : ∀ a ∈ B.dualLattice, F c a - a ∈ L ∧
  F d a - a ∈ L)

omit [NeZero d] [IsFullRankLattice L] in
include hd in lemma normShift_map_eq_map_star w f : h.normShift (F d w) (f ∘ F c ∘ (F d).inverse) =
    h.normShift (F c w) f ∘ F c ∘ (F d).inverse := by
        ext; simp [normalizedShift, riemannForm, h.adjoint,
  action_comm, ← hd]

include hd h1

/-- Let c, d = cBar be non-zero and the identity on L^∨/L. Every theta function t with canonical
multiplier χ has ∑_{z ∈ (V/L)[d]} χ(cz)⁻¹(U_{cz}t)(cx) = μ·t(dx), U the twisted translation,
μ = #(V/L)[d] times the mean of `IsAppellHumbert.poincareSeries`(dx, cx). -/
lemma exists_sum_normShift_eq_smul : ∃ μ, ∑ _ : h.MulKernel d, quotMean L.toAddSubgroup (fun x ↦
  h.isAppellHumbert.poincareSeries (F d x) (F c x)) = μ ∧ ∀ t ∈ B.thetaSpace h.multiplier,
  (∑ z : h.MulKernel d, h.normShift (F d z.out)) (t ∘ F c ∘ (F d).inverse) = μ • t := by
  let Q := (∑ z : h.MulKernel d, h.normShift (F d z.out)) ∘ₗ funLeft ℂ ℂ (F c ∘ (F d).inverse)
  obtain ⟨rfl, _, _, μ, H⟩ := hd, h.isAppellHumbert.poincareSeries_spec h.pos,
    quotMean_comp L.toAddSubgroup (F d) (h.isContPeriodic_poincareSeries 1 0) (h.map_mem d)
    (action_isInvertible d).surjective, h.isAppellHumbert.schur_lemma (hp :=
        h.isAmpleType.isPosRiemann) (Q :=
    Q.restrict fun t ⟨_, _⟩ ↦ mem_thetaSpace_iff_normalizedShift.2
    ⟨(by
      simp only [normShift, normalizedShift, canonicalMultiplier, funLeft, coe_comp,
        LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        Finset.sum_apply, Pi.smul_apply, Q]
      fun_prop), (action_isInvertible d).surjective.forall.2 (by
    simpa [Q] using h.normShift_sum_eq_char_smul d (by grind [mem_thetaSpace_iff_normalizedShift,
      map_mem, normShift_map_eq_map_star]) 1 ⟨·, ·⟩ rfl)⟩) fun ⟨a, ha⟩ ↦ by
    have o y (e : y - a ∈ L) (f : B.thetaSpace h.multiplier) := by
      simpa [h.isAppellHumbert.normalizedShift_normalizedShift h.riemannForm_beta,
        h.riemannPhase_eq_one, h.map_mem, *, -map_sub] using
        congr(h.normShift a $((mem_thetaSpace_iff_normalizedShift.1 f.property).2 _ e))
    exact ext fun f ↦ Subtype.ext (smul_right_injective _ (by simp) (map_smul Q .. ▸ (by simp [Q,
      normShift_comm, h.normShift_map_eq_map_star hd a, h.riemannPhase_eq_one, h.map_mem, *] :
      Q (h.normShift a f) = _).trans (o _ (h1 a ha).2 _))).symm
  have K t ht x := by simpa [Q] using congr(($H ⟨t, ht⟩).val (F (star c) x))
  exact ⟨_, ((integral_finsetSum _ fun z _ ↦ (h.isContPeriodic_poincareSeries c
    z.out).integrable_out).trans (sum_congr rfl fun _ _ ↦ quotMean_translate (by
    simpa using h.isContPeriodic_poincareSeries c 0) _)).symm.trans (by simp_all [normalizedShift,
    poincareSeries_add, mul_assoc, quotMean]), fun t ht ↦ congr(($H ⟨t, ht⟩))⟩

omit hd h1 in
private lemma sum_normShift_eq_zero (hd : star c = d) (hd_dual : ∀ a ∈ B.dualLattice, F d a - a ∈ L)
    (hc : IsCoprime c d) {t : V → ℂ} (ht : t ∈ B.thetaSpace h.multiplier) {z : h.MulKernel d}
    (hz : z ≠ 0) (x : V) :
    ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) x = 0 := by
  -- If the sum is not zero, then `c z` lies in the dual lattice, hence in `L`; as `d z ∈ L` and
  -- `c`, `d` are coprime, `z` lies in `L`, that is `z = 0`.
  subst hd
  by_contra hne
  have killed : F (star c) (F c z.out) ∈ L := by simp [action_comm _ c, h.map_mem]
  have t_periodic : ∀ l ∈ L, h.normShift l t = t := (mem_thetaSpace_iff_normalizedShift.mp ht).2
  have fixed (l : V) (hl : l ∈ L) :
      h.normShift (F c l) (h.normShift (F c z.out) t) = h.normShift (F c z.out) t := by
    rw [h.normShift_comm, h.riemannPhase_eq_one (h.riemannForm_integral l hl) killed, one_smul,
      t_periodic _ (h.map_mem _ _ hl)]
  -- Translation by `l ∈ L` fixes the sum (`normShift_sum_eq_char_smul`) and multiplies it by the
  -- commutator of `l` and `c z`. As the sum is not zero, the commutator is `1`: `c z` lies in the
  -- dual lattice.
  have dual_mem : F c z.out ∈ B.dualLattice := by
    intro l hl
    have sum_fixed : h.normShift l (∑ k : h.MulKernel c,
        h.normShift (F c k.out) (h.normShift (F c z.out) t)) =
          ∑ k : h.MulKernel c, h.normShift (F c k.out) (h.normShift (F c z.out) t) := by
      simpa using h.normShift_sum_eq_char_smul c fixed 1
        ⟨(F c).inverse l, by simpa [divLattice]⟩ rfl
    -- every term of the sum is the phase `B.riemannPhase (c k) (c z)` times
    -- `u = normShift (c z) t`, so the sum is a multiple of `u`, and translation by `l` multiplies
    -- `u` by `B.riemannPhase l (c z)`
    have sum_fixed' : ∀ y : V,
        B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t y = h.normShift (F c z.out) t y ∨
          ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) = 0 := by
      simpa [← sum_mul, funext_iff, h.normShift_comm _ (F c z.out),
        mem_thetaSpace_iff_normalizedShift.mp ht, hl] using sum_fixed
    obtain ⟨h_sum_ne, h_val_ne⟩ :
        ∑ i : h.MulKernel c, B.riemannPhase (F c i.out) (F c z.out) ≠ 0 ∧
          h.normShift (F c z.out) t x ≠ 0 := by
      simpa [← sum_mul, mem_thetaSpace_iff_normalizedShift.mp ht, h.normShift_comm _ (F c z.out)]
        using hne
    have phase_mul : B.riemannPhase l (F c z.out) * h.normShift (F c z.out) t x =
        h.normShift (F c z.out) t x := (sum_fixed' x).resolve_right h_sum_ne
    have phase_eq_one : B.riemannPhase l (F c z.out) = 1 := (mul_eq_right₀ h_val_ne).mp phase_mul
    simpa [riemannForm_swap l, exp_neg, ← fourierChar_eq_one, Circle.ext_iff] using phase_eq_one
  have h_dual_star : F (star c) (F c z.out) - F c z.out ∈ L := hd_dual _ dual_mem
  have cz_mem : F c z.out ∈ L := (L.sub_mem_iff_right killed).mp h_dual_star
  -- `z = a (c z) + b (star c z)` lies in `L`
  obtain ⟨a, b, hab⟩ : ∃ a b : R, a * c + b * star c = 1 := hc
  have comb : F (a * c + b * star c) z.out ∈ L := by
    simpa using add_mem (h.map_mem a _ cz_mem) (h.map_mem b _ (z.out.property))
  have z_mem : (z.out : V) ∈ L := by simpa [hab] using comb
  exact hz ((out_mem_iff_eq_zero h (star c) z).mp z_mem)

omit h hd h1 in
private lemma pow_eight_eq_of_companion {μ δ m m' : ℂ}
    (M : δ * starRingEnd ℂ δ * m = μ)
    (R : m' ^ 4 * δ ^ 4 = m ^ 4 * (starRingEnd ℂ δ) ^ 4)
    (E : m' * μ = 1) : μ ^ 8 = δ ^ 8 := by
  calc
    _ = μ ^ 4 * (m ^ 4 * (starRingEnd ℂ δ) ^ 4) * δ ^ 4 := by rw [← M]; ring
    _ = (m' * μ) ^ 4 * δ ^ 8 := by rw [← R]; ring
    _ = _ := by rw [E, one_pow, one_mul]

/-- For B, L as in `IsHermitianAction`, let c, cBar be non-zero, distinct and coprime, acting as
the identity on L^∨/L. Let p be prime, v(p) < 1, v(det cBar) = 1, B − A Riemann-positive.
If cw, pⁿw ∈ L, every φ in
`LatticeForm.sizes` for A has φ(y)² ≤ sup_x φ(x)φ(x + w). -/
lemma hasShiftBound_one_of_ker [NeZero (c - d)] {p n : ℕ} (pp : p.Prime) (hv : v p < 1) (N :
  v (F d).toLinearMap.det = 1) (o : IsPosRiemann (B + -A)) (b : F c w ∈ L) : IsCoprime c d →
  p ^ n • w.val ∈ L →
  A.HasShiftBound v w 1 := fun ⟨_, γ, s⟩ T ↦ .of_isPosRiemann_sub h.isAmpleType o fun f hf _ ↦ by
  obtain ⟨rfl, ⟨μ, M, H⟩, ⟨_, rfl, G⟩, ⟨t, ht, x, X⟩, R, D, P, a, hφ⟩ := hd,
    h.exists_sum_normShift_eq_smul hd h1, h.exists_sum_normShift_eq_smul (hd ▸ star_star c)
    (by aesop), by simpa [funext_iff] using h.isAppellHumbert.exists_theta_ne_zero (hp :=
    h.isAmpleType.isPosRiemann), (h.isSelfAdjoint_quotMean_pow c (by rw [hd])).star_eq,
        h.card_mulKernel d,
    pow_ne_zero n pp.ne_zero, fun {z : h.MulKernel d} ↦ action_comm
    c _ z.out.val ▸ h.map_mem c _ z.out.property, LatticeForm.IsSize.of_mem_thetaSpace (v :=
        v) h.isAmpleType hf
  have r {ζ : ℂ} (k : ζ ^ p ^ n = 1) := by simpa [k, Algebra.algebraMap_ofSubring] using
    (Valuation.integer.integers v).le_of_dvd ⟨_, sub_eq_of_eq_add' (add_pow_prime_pow_eq' pp 1
    (⟨ζ, (valuation_eq_one_of_pow_eq_one P k).le⟩ - 1 : v.integer) n)⟩
  have E := by simpa [↓smul_smul, ← H _ ht,
    h.normShift_map_eq_map_star] using congr($(G _ (Submodule.smul_mem _ μ ht)) x)
  erw [sum_comm, Fintype.sum_eq_single 0 fun z hz ↦ sum_normShift_eq_zero h rfl
    (fun a ha ↦ (h1 a ha).2) ⟨_, γ, s⟩ ht hz x, funext fun x ↦
    (tsum_congr fun l ↦ ?_).trans
    (tsum_comp_neg (star (h.isAppellHumbert.poincareTerm (F (star c) x) (F c x))))] at E
  · simp only [normShift, out_mem_iff_eq_zero, h.map_mem, mem_thetaSpace_iff_normalizedShift.1 ht,
      map_divLattice_mem, sum_const, card_univ, nsmul_eq_mul, quotMean, multiplier, Pi.star_apply,
      RCLike.star_def, mul_eq_mul_right_iff, fieldEq, IsAppellHumbert.poincareSeries, star_pow,
      star_mul', ← integral_conj, conj_tsum, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Nat.card_eq_fintype_card] at E R D M
    rw [D] at M
    have μ_pow : μ ^ 8 = (F (star c)).det ^ 8 := by
      refine pow_eight_eq_of_companion M R ?_
      have card_ne : (Fintype.card (h.MulKernel c) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card (h.MulKernel c) ≠ 0)
      apply mul_left_cancel₀ card_ne
      simpa only [← mul_assoc, mul_one] using (E.resolve_right X).symm
    have μ_unit : v μ = 1 := by
      apply (powOrderIso _ (by decide : 8 ≠ 0)).injective
      change (v μ) ^ 8 = (1 : ℝ≥0) ^ 8
      simpa only [map_pow, N] using congrArg v μ_pow
    have root (z : h.MulKernel (star c)) :
        B.riemannPhase (F γ (F c w)) (F c z.out) ^ (p ^ n) = 1 := by
      simpa [action_comm c, ← exp_nsmul, mul_left_comm, RealComplexForm.riemannPhase] using
        h.riemannPhase_eq_one (h.riemannForm_integral _ (h.map_mem γ _ T)) (a (z := z))
    grw [size_le_iSup hφ, one_mul, ← le_sqrt_iff_sq_le, le_of_not_gt fun o ↦ (max_lt o
      (mul_lt_of_lt_one_left o.pos ((powOrderIso _ P).symm_apply_lt.2 ((one_pow _).trans_gt hv)))
      ).not_ge (ciSup_le ((h.torsionAction_surjective (star c)).forall.2 fun q ↦ ?_))]
    have k := sub_eq_iff_comm.1 congr((h.normShift (F (star c) q) *
      h.normShift (F (star c) (F γ w)) - h.normShift (F (star c) q)) $(H f hf) 0).symm ▸
        v.map_sub ..
    simp [h.normShift_map_eq_map_star, h.normShift_comm (F γ _),
      mem_thetaSpace_iff_normalizedShift.1 hf, ← sub_one_mul, action_comm c, h.map_mem, b,
      μ_unit] at k
    grw [le_max_iff, le_sqrt_iff_sq_le,
      ← size_le_iSup (mul_shift_mem_sizes hφ hφ w) (h.torsionAction (star c) q), sq,
      factorsThrough_mkQ_of_mem_sizes hφ (a := _ + w) (b :=
      h.torsionAction (star c) q + h.torsionAction _ (h.torsionAction γ w)) (SModEq.sub_mem.2 (by
      simpa [b, action_comm γ, h.map_mem] using congr(F $(eq_sub_of_add_eq s) w ∈ L))),
          h.sizeAt_add,
      h.sizeAt_eq_normShift]
    exact k.imp (mul_le_mul_right · _) (.trans' (v.map_sum_le fun z _ ↦ map_mul v .. ▸ mul_le_mul'
      ((OrderIso.le_symm_apply _).2 (r (by
        simpa [RealComplexForm.riemannPhase, mul_comm, mul_left_comm, mul_assoc] using root z)))
      (h.sizeAt_add (h.torsionAction ..) ⟨_,
      h.mem_torsionPoints ⟨_, a⟩⟩ ▸ size_le_iSup hφ _)))
  · simp [IsAppellHumbert.poincareTerm, ↓h.multiplier_eq_exp, ← exp_sub, ← exp_conj]
    grind [h.exp_eq_of_mem_lattice l.property (h.map_mem β _ l.property), action_comm, adjoint,
        conj_symm]

omit hd h1

/-- Descent along c ≠ 0: assume `LatticeForm.HasShiftBound` with constant 1 in all degrees at all y
with cy ∈ L, and c^*B − A Riemann-positive. Then constant D for B at cw gives constant
D·v(#(c⁻¹L/L))⁻² for A at w. -/
lemma hasShiftBound_descent (G : ∀ (A : LatticeForm L) y, F c y.val ∈ L →
    A.HasShiftBound v y 1) (p :
  IsPosRiemann (pullForm (F c) B + -A)) {D} : B.HasShiftBound v (h.torsionAction c w) D →
  A.HasShiftBound v w (D * (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2) := by
  intro bound
  -- As `c^* B - A` is positive, it is enough to bound the size `φ` of a theta function `t` of
  -- degree `c^* B`. Split `t ∘ c⁻¹` into eigensums `s ξ` for the characters `ξ` of the kernel of
  -- `c`. These are theta functions of degree `B`, so `bound` bounds each of them, and `G`
  -- compares their sizes with `φ`.
  have h_pull : IsHermitianAction L (pullForm (F c) B) F β := by
    refine ⟨h.map_mem, ?_, ?_, ?_, ?_, h.star_eq_one_sub⟩
    · intro x y
      exact h.conj_symm (F c x) (F c y)
    · intro x hx
      exact h.pos (F c x) (fun zero ↦ hx ((action_injective c) (zero.trans (map_zero _).symm)))
    · intro a x y
      simp only [pullForm_apply_apply]
      rw [action_comm c a, h.adjoint a, action_comm (star a) c]
    · intro l hl m hm
      exact h.riemannForm_integral _ (h.map_mem c _ hl) _ (h.map_mem c _ hm)
  refine .of_isPosRiemann_sub h_pull.isAmpleType p fun t ht x ↦ ?_
  have t_diff : Differentiable ℂ t := (mem_thetaSpace_iff_normalizedShift.mp ht).left
  set φ : torsionPoints L → ℝ≥0 := LatticeForm.sizeAt v (pullForm (F c) B) t with φ_def
  have hφ : φ ∈ LatticeForm.sizes v (pullForm (F c) B) :=
    .of_mem_thetaSpace h_pull.isAmpleType ht
  have h_transl (a : V) (t : V → ℂ) :
      h.normShift (F c a) (t ∘ (F c).inverse) = h_pull.normShift a t ∘ (F c).inverse := by
    ext
    simp [normalizedShift, riemannForm, action_comm, canonicalMultiplier, thetaShift_apply]
  have h_fixed : ∀ l ∈ L, h.normShift (F c l) (t ∘ (F c).inverse) = t ∘ (F c).inverse := by
    grind [mem_thetaSpace_iff_normalizedShift.mp ht]
  -- The eigensum `s ξ` for a character `ξ` of the kernel of `c` has degree `B` and the multiplier
  -- `χ l = h.multiplier l * ξ (c⁻¹ l)`, of finite order.
  let s (ξ : AddChar (h.MulKernel c) ℂ) : V → ℂ :=
    ∑ k : h.MulKernel c, ξ (-k) • h.normShift (F c k.out) (t ∘ (F c).inverse)
  have hs_mem (ξ : AddChar (h.MulKernel c) ℂ) : B.sizeAt v (s ξ) ∈ B.sizes v := by
    let χ (l : V) : ℂ :=
      h.multiplier l * if hl : l ∈ L then ξ ⟦⟨(F c).inverse l, by simpa [divLattice]⟩⟧ else 1
    have h_ah : IsAppellHumbert B χ := by
      refine ⟨h.isAppellHumbert.re_symm, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
      · simp [χ, hl, -canonicalMultiplier, h.isAppellHumbert.norm_eq_one l hl]
      · simp only [multiplier, mul_dite, mul_one, hl, hm, add_mem, ↓reduceDIte,
          h.isAppellHumbert.semicharacter, mul_assoc, map_add, mul_eq_mul_left_iff, fieldEq,
          ← ξ.map_add_eq_mul, χ]
        exact Or.inl (Or.inl (Or.inl rfl))
    have h_order : ∀ l ∈ L, χ l ^ (2 * Nat.card (h.MulKernel c)) = 1 := by
      simp +contextual [χ, mul_pow, pow_mul, h.multiplier_sq, -canonicalMultiplier,
        ← ξ.map_nsmul_eq_pow]
    have h_ample : IsAmpleType B χ :=
      ⟨h_ah, h.isAmpleType.isPosRiemann, 2 * Nat.card (h.MulKernel c), by simp, h_order⟩
    refine .of_mem_thetaSpace h_ample ⟨?_, fun l hl z ↦ ?_⟩
    · simp only [normShift, normalizedShift, canonicalMultiplier, LinearMap.smul_apply, s]
      fun_prop
    -- translation by `l ∈ L` multiplies `s ξ` by `ξ (c⁻¹ l)`
    let y : h.divLattice c := ⟨(F c).inverse l, by simpa [divLattice]⟩
    have h_eigen_z : h.normShift (F c y) (s ξ) z = ξ y * s ξ z :=
      congrFun (h.normShift_sum_eq_char_smul c h_fixed ξ y rfl) z
    simpa [y, χ, normalizedShift, ← neg_add_rev, exp_neg, field, mul_right_comm _ (ξ _), hl,
      canonicalMultiplier, thetaShift_apply] using h_eigen_z
  -- The size of `s ξ` at `c y` is at most a maximum of the `φ (y + k)`, `k` in the kernel of `c`;
  -- these translations do not raise the norm of `φ · φ (· + w)`.
  set T : torsionPoints L → torsionPoints L := h.torsionAction c
  have hs_le (ξ : AddChar (h.MulKernel c) ℂ) (y : torsionPoints L) :
      B.sizeAt v (s ξ) (T y) * B.sizeAt v (s ξ) (T y + T w) ≤ ⨆ z, φ z * φ (z + w) := by
    simp only [h.sizeAt_eq_normShift, ← map_mul, s, map_sum, univ.sum_apply, sum_mul_sum]
    refine v.map_sum_le fun i _ ↦ v.map_sum_le fun j _ ↦ ?_
    let a : torsionPoints L := ⟨i.out, h.mem_torsionPoints i.out⟩
    let b : torsionPoints L := ⟨j.out, h.mem_torsionPoints j.out⟩
    have h_one : LatticeForm.HasShiftBound v (pullForm (F c) B + pullForm (F c) B)
        (y + w + b - (y + a) - w) 1 :=
      G _ _ (by simp [a, b, sub_sub, add_right_comm, sub_mem])
    refine (mul_le_iSup_of_hasShiftBound hφ hφ h_one).trans_eq' ?_
    simp [a, b, ← map_add, T, φ_def, h_transl, h_pull.sizeAt_add,
      valuation_eq_one_of_pow_eq_one (orderOf_pos ξ).ne', ← pow_apply]
  have h_card_pos : 0 < v (Nat.card (h.MulKernel c)) := by simp [v.pos_iff]
  -- Take square roots and move the order of the kernel to the left.
  suffices h_main : φ x * v (Nat.card (h.MulKernel c)) ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) by
    rwa [← le_sqrt_iff_sq_le, mul_right_comm, sqrt_mul, sqrt_sq, le_mul_inv_iff₀ h_card_pos]
  -- The eigensums add up to the order of the kernel times `t ∘ c⁻¹`.
  calc φ x * v (Nat.card (h.MulKernel c))
    _ = v (∑ ξ, h.normShift (T x) (s ξ) 0) := by
      simp [s, T, φ_def, sum_comm, ← sum_mul, h_transl, mem_thetaSpace_iff_normalizedShift.mp ht,
        AddChar.sum_apply_eq_ite, field, h_pull.sizeAt_eq_normShift, out_mem_iff_eq_zero]
    _ ≤ NNReal.sqrt (D * ⨆ z, φ z * φ (z + w)) := by
      refine v.map_sum_le fun ξ _ ↦ ?_
      -- Each term is bounded by the hypothesis at `c w`; `c` is onto the torsion points.
      grw [← h.sizeAt_eq_normShift, le_sqrt_iff_sq_le, bound _ (hs_mem ξ),
        ← (h.torsionAction_surjective c).iSup_comp, ciSup_le' (hs_le ξ)]

variable (G : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c, ∃ _ : NeZero c, (∀ x, F c (d x) = x) ∧
  ∀ (A : LatticeForm L) y, F c y.val ∈ L → A.HasShiftBound v y 1)
include G

/-- Suppose there are non-zero c with c⁻¹ arbitrarily small on V such that
`LatticeForm.HasShiftBound` holds with C = 1 in every degree for all y with cy ∈ L. Then each
torsion point w satisfies `LatticeForm.HasShiftBound` in degree B for all large C. -/
lemma eventually_hasShiftBound : ∀ᶠ C in atTop, B.HasShiftBound v w C :=
  h.isAmpleType.rec fun A _ _ ↦ by
  have := of_finrank_pos (A.nsmul 2).finrank_sq_eq_relIndex.2.2
  let e x := proj 0 ∘ₗ ((2 • B).thetaShift x).domRestrict ((2 • B).thetaSpace (h.multiplier ^ 2))
  have ⟨g, D⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_of_iInf_ker_le_ker (K := e
    0) (L := fun y : {y // (B + B).HasShiftBound v (y + y - w) 1} ↦ e y) fun f hf ↦ by
    simp [e] at hf ⊢; simpa using congr($(eq_zero_of_small_mesh (f.property.1.continuous.comp (f :=
      midpoint ℝ ↑w)
      (by fun_prop [midpoint])) (G.mono fun _ ⟨c, _, e, K⟩ ↦
      ⟨_, e, fun z k ↦ hf _ ((add_mem w.property
      (h.mem_torsionPoints ⟨z, k⟩)).imp' (· * 2) (by simp [two_smul])) (K _ _ (by simpa))⟩)) (-w)))
  filter_upwards [mem_atTop (g.support.sup (v ∘ g))] with K o _ (.of_mem_thetaSpace (f := f) H k@⟨_,
    T⟩) x
  have E y : v (e y.val ⟨fun y ↦ (-B x x).exp * f (x - y) * f (x + y), by fun_prop, fun l hl z ↦ by
      simp [← add_assoc, ← sub_sub, sub_add_cancel _ l ▸ T l hl (x - z - l), exp_add, exp_sub,
      two_mul, field, ↓multiplier_sq, *]⟩) = B.sizeAt v f (x - y) * B.sizeAt v f (x + y) := by
    simp [LatticeForm.sizeAt, e, ← map_mul, mul_mul_mul_comm _ (f _), ← exp_add, ← mul_assoc]
    ring_nf
  simpa [sq] using (E 0).ge.trans (D ▸ congr(v $(LinearMap.sum_apply ..)).trans_le (v.map_sum_le fun
    y h ↦ map_mul v .. ▸ mul_le_mul' ((le_sup h).trans o) (E _ ▸ mul_le_iSup_of_hasShiftBound ⟨H,
    k⟩ ⟨H, k⟩ (by aesop))))

/-- Contraction: under `IsHermitianAction`, if there are nonzero c in R with arbitrarily small
inverse on V such that all y with cy in L satisfy `LatticeForm.HasShiftBound` with C = 1 in every
degree, then sup norms of sizes are multiplicative. -/
lemma hasMultiplicativeNorm_of_frequently : HasMultiplicativeNorm v L := by
  have tendsto : Tendsto (fun d : V →L[ℂ] V ↦ pullForm d (B + B)) (nhds 0) (nhds 0) :=
    (by
      simp only [continuous_clm_apply, RealComplexForm.pullForm_apply_apply]
      fun_prop : Continuous (pullForm · (B + B))).tendsto'
      0 0 (by aesop)
  obtain ⟨d, ⟨c, prime, inverse, kernel⟩, pos⟩ :=
    (G.and_eventually (tendsto.eventually h.isAmpleType.eventually_add_neg)).exists
  let uniformBound := (v (Nat.card (h.MulKernel c)))⁻¹ ^ 2
  have uniform (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w uniformBound := by
    obtain ⟨n, hn, hw⟩ := w.property
    obtain ⟨m, hm, comparison⟩ := (h.isAmpleType.eventually_isPosRiemann_smul_sub A).exists
    have action := h.nsmul hm
    suffices bound : (m • B).HasShiftBound v w uniformBound from
      .of_isPosRiemann_sub action.isAmpleType comparison fun f hf ↦
        bound _ (.of_mem_thetaSpace action.isAmpleType hf)
    let W := L.comap (n • (torsionPoints L).subtype)
    refine LatticeForm.HasShiftBound.of_doubling (const W (m • B)) Subtype.val ?_
      (fun D hD y ↦ ?_) ⟨w, hw⟩
    · let constants (y : torsionPoints L) : Set ℝ≥0 := {C | (m • B).HasShiftBound v y C}
      have factors : constants.FactorsThrough (L.mkQ ·) := by
        intro y y' equal
        have shift (f : torsionPoints L → ℝ≥0) (hf : f ∈ (m • B).sizes v)
            (z : torsionPoints L) : f (z + y) = f (z + y') :=
          factorsThrough_mkQ_of_mem_sizes hf (by simpa using equal)
        exact Set.ext fun _ ↦ forall₂_congr fun f hf ↦ by simp only [shift f hf]
      have finite_constants := finite_range_nsmul_torsion hn factors
      have large : ⋂ y : W, constants y ∈ atTop :=
        (sInter_mem finite_constants).2 (Set.forall_mem_range.2 fun _ ↦
          action.eventually_hasShiftBound G)
      obtain ⟨D, bound⟩ := Set.nonempty_iInter.mp (nonempty_of_mem large)
      exact ⟨⟨D, bound⟩⟩
    · have positive : IsPosRiemann (pullForm (F c) (m • B) + -(m • B + m • B)) := by
        refine ⟨fun z ↦ ?_⟩
        simpa [riemannForm, action_injective c (inverse _), map_eq_zero_iff, action_injective]
          using (pos.nsmul hm).riemannForm_pos (F c z)
      have mem : action.torsionAction c y ∈ W := by simpa [W] using h.map_mem c _ y.property
      exact action.hasShiftBound_descent kernel positive
        (hD ⟨action.torsionAction c y, mem⟩)
  have one (w : torsionPoints L) (A : LatticeForm L) : A.HasShiftBound v w 1 :=
    .of_doubling (_root_.id : LatticeForm L → LatticeForm L) (Function.const _ w)
      ⟨uniformBound, uniform w⟩
      (fun D hD A ↦ by
        change (A + A).HasShiftBound v w (D * 1)
        rw [mul_one]
        exact hD (A + A)) A
  intro A A' f g hf hg
  refine (ciSup_mul_le_ciSup_mul_ciSup (bddAbove_of_mem_sizes hf)
    (bddAbove_of_mem_sizes hg)).antisymm (iSup_mul_iSup_le fun x y ↦ ?_)
  simpa using mul_le_iSup_of_hasShiftBound hf hg (one (y - x - 0) (A + A'))

omit G

/-- On a polarised torus with adjoint action of an order, suppose β + βBar = 1, nL^∨ ⊆ L,
p ∤ n and v(p) < 1. Sup norms of sizes multiply if non-units c ∣ p^k coprime to cBar with
v(det cBar) = 1 have arbitrarily small inverses on the covering vector space.

Known result: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration). -/
lemma _root_.GRH.hasMultiplicativeNorm_of_expanding [CharZero R] {n p : ℕ} (hn : ¬p ∣ n) (tor :
  ∀ a ∈ B.dualLattice, n • a ∈ L) (pp : p.Prime) (hv : v p < 1) (hc : ∃ᶠ d : V →L[ℂ] V in nhds 0,
  ∃ c k, (∀ x, F c (d x) = x) ∧ ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
  v (F (star c)).det = 1) : HasMultiplicativeNorm v L := h.hasMultiplicativeNorm_of_frequently
  (hc.mono fun _ ⟨c, k, e, nonunit, co, cp@⟨r, divisible⟩, determinant⟩ ↦
    have : NeZero c := ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr pp.ne_zero)) cp⟩
  ⟨c, ‹_›, e, fun A y hy ↦ by
  have ⟨i, hi, i0, P⟩ := ((Nat.frequently_modEq pp.ne_zero n).and_eventually
    (h.isAmpleType.eventually_isPosRiemann_smul_sub A)).exists
  have nonzero : (n : R) * (i : R) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (fun h ↦ hn (h ▸ dvd_zero _)))
      (Nat.cast_ne_zero.mpr i0)
  have finite : Finite (R ⧸ span {(n * i : R)}) :=
    (span {(n * i : R)}).finiteQuotientOfFreeOfNeBot (mt span_singleton_eq_bot.mp nonzero)
  have prime_to : ¬p ∣ n * i := pp.not_dvd_mul hn (mt (hi.dvd_iff dvd_rfl).1 hn)
  have coprime_pow : IsCoprime ((p : R) ^ k) ((n * i : ℕ) : R) :=
    (pp.coprime_iff_not_dvd.2 prime_to).cast.pow_left
  have coprime : IsCoprime c (n * i) := by
    exact_mod_cast coprime_pow.mono cp dvd_rfl
  have unit : IsUnit (Ideal.Quotient.mk (span {(n * i : R)}) c) :=
    (coprime.map _).isUnit_of_dvd (by simp)
  obtain ⟨m, hm, e⟩ := unit.isOfFinOrder.exists_pow_eq_one
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  let power := c ^ (j + 1)
  have coprimePower : IsCoprime power (star power) := by
    simpa only [power, star_pow] using co.pow (m := j + 1)
  have distinct : power ≠ star power := by
    intro equal
    exact nonunit (by simpa [power] using coprimePower.isUnit_of_dvd equal.dvd)
  let _ : NeZero power := ⟨pow_ne_zero _ (NeZero.ne c)⟩
  let _ : NeZero (star power) := ⟨fun zero ↦ NeZero.ne power (star_eq_zero.mp zero)⟩
  let _ : NeZero (power - star power) := ⟨sub_ne_zero.mpr distinct⟩
  obtain ⟨t, ht⟩ : (n * i : R) ∣ power - 1 := mk_span_eq_iff_dvd_sub.mp e
  have latticeMultiple (a : V) (ha : a ∈ (i • B).dualLattice) : n • i • a ∈ L :=
    tor _ (mem_dualLattice_nsmul.mp ha)
  have dual (a : V) (ha : a ∈ (i • B).dualLattice) :
      F power a - a ∈ L ∧ F (star power) a - a ∈ L := by
    constructor <;> simpa [eq_add_of_sub_eq ht] using h.map_mem _ _ (latticeMultiple a ha)
  have killed : (p ^ k) • (y : V) ∈ L := by
    have mem : F (((p ^ k : ℕ) : R)) y ∈ L := by
      rw [Nat.cast_pow, divisible]
      simpa [action_comm] using h.map_mem _ _ hy
    simpa only [map_natCast, ContinuousLinearMap.natCast_apply] using mem
  have hdet : v (F (star power)).toLinearMap.det = 1 := by simp [power, determinant]
  have hpower : F power y ∈ L := by
    rw [show power = c ^ j * c by simp [power, pow_succ]]
    simpa using h.map_mem (c ^ j) _ hy
  exact (h.nsmul i0).hasShiftBound_one_of_ker rfl dual pp hv hdet P hpower coprimePower killed⟩)

end IsHermitianAction

end GRH
