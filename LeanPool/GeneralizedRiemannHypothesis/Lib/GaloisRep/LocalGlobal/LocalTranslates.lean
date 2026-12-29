/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.LocalGL.Iwahori.SortedExponents
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.CuspForms.FormRepresentation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Local-global compatibility at tame level, away from and at l (known result; see
Lib.GaloisRep.LocalGlobal.LabelCompatibility).

Part of: Congruence subgroups and level structures of adelic groups (known result; see
Lib.Adelic.Unitary.CongruenceLevel).

Part of: Cusp forms: rapid decay, finite dimension, Poincaré series; algebraic modular forms (known
result; see Lib.Adelic.CuspForms.Petersson).

This file: Forms spherical off S; simultaneous diagonalisation of Hecke operators; levels off finite
sets. Local component of a form: smooth, admissible, translates keep the Hecke eigensystem. -/

@[expose] public section

namespace GRH

variable {E n : Type} [Field E] [CMType E] [Fintype n] {V : Space E n 1} {κ : Weight E}
  {w : FinPlace E} (hw : _ ≠ w)

lemma exists_inf_trivialOn_le {H} (hH : H.IsOpen) : ∃ S : Finset _,
  (∀ w, maxCompactAt n w ≤ H → w ∉ S ∧ star w ∉ S)
  ∧ Kf E n ⊓ Gf.trivialOn n S ≤ H := (exists_minimal_of_wellFoundedLT _ ((isCompact_Kf.diff
  hH).elim_finite_subcover _ (isOpen_ne_fun continuous_one <| Gf.continuous_atPlace ·) fun g h ↦ by
    simpa using mt Gf.ext (H.one_mem.ne_of_notMem h.2))).imp fun S ⟨_, m⟩ ↦ by
  simp_all only [Pi.one_apply, ne_eq, Set.subset_def, Set.mem_sdiff, SetLike.mem_coe,
    Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, and_imp]
  use fun w _ ↦ (?_ ∘ @m (S \ {w, star w}) (Gf.exists_supportedOn_mul_trivialOn
    {w} · |>.rec ?_)) ?_ <;> grind [Gf.mem_trivialOn, Gf.mem_supportedOn,
    Gf.atPlace_star_eq_one_iff, star_star, Subgroup.mem_inf, mul_mem, le_iff_mem_imp_mem]

/-- A form f has Hecke polynomial P at a split place w if and only if K_w fixes f and there are
scalars t_j with T_{w,j} f = t_j f for all j and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff {f w} hw {P} : HasHeckePolyAt f.val w hw P ↔
  f ∈ sphericalAt (V.formTranslation κ) w ∧ ∃ t, P
  = heckePoly w.q (Fintype.card n) t ∧ ∀ j, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  simp only [HasHeckePolyAt, mem_levelSpace, MonoidHom.one_apply, one_smul, Subtype.forall,
    Subgroup.mem_inf, Gf.mem_supportedOn, Set.mem_singleton_iff, and_imp, Subtype.ext_iff,
    Space.formTranslation_apply_apply_coe, SetLike.val_smul, and_congr_right_iff]
  congr!; exact .symm (map_heckeSplit _ _ (V.forms κ).subtype)

/-- For a split place w, the open subgroup of the g in G_f that lie in H once their components
at w and wBar are replaced by 1. -/
noncomputable def offPartComap (H : OpenSubgroup (Gf E n)) := H.comap
    (.mk' (fun g ↦ g * (atSplit hw (g.atPlace w))⁻¹) (by simp [(Gf.commute_supportedOn_trivialOn
  (atSplit_mem_supportedOn _ _) _).inv_left.eq, mul_assoc])) (by
    simp only [MonoidHom.mk'_apply]
    fun_prop)

/-- A finite-dimensional space M of forms fixed by the integral points trivial at S, and stable
under all T_{w,j} at split w with w, wBar ∉ S, is spanned by its elements that are Hecke
eigenvectors off S (`IsSphericalOff`). -/
lemma le_span_isSphericalOff {S : Finset _} M (h : M ≤ levelSpace (V.formTranslation κ) (Kf .. ⊓
  Gf.trivialOn n S)) [Module.Finite ℂ M] (T : ∀ w hw, w ∉ S → star w ∉ S → ∀ j, ∀ f ∈ M, heckeSplit
  (V.formTranslation κ) (w := w) hw j f ∈ M) : M ≤ .span ℂ {f ∈ M | ∃ P,
  IsSphericalOff S f.val P} :=
  ((V.exists_isUnitary_formTranslation κ).choose_spec.le_span_hecke_eigenvectors (by grind
  [star_star]) (fun w (o : w.IsSplit ∧ _) ↦ h.trans (And.elim levelSpace_le_sphericalAt o.2)) (by
  tauto)).trans (Submodule.span_le.2 fun _ ⟨m, c, _⟩ ↦ by_cases (by aesop) (Submodule.subset_span
  ⟨m, _, ·, by simpa [Subtype.ext_iff] using h m, fun w _ a b ↦ (hasHeckePolyAt_iff _).2
  ⟨levelSpace_le_sphericalAt a b (h m), dite _ (c ⟨⟨w, ·⟩, ·⟩) default, rfl, by aesop⟩⟩))

variable {E n : _} [Field E] [CMType E] [Fintype n]
  (V : Space E n 1) (κ : Weight E) {w : FinPlace E} (hw : _ ≠ w)

/-- For a split place w, the homomorphism GL_N(E_w) → G_f, N the cardinality of n, given by a
chosen numbering of n followed by `atSplit`. -/
noncomputable abbrev embedAtSplit {E : _} {n : _} [Field E] [NumberField E]
    [NumberField.IsCMField E] [Fintype n] {w : FinPlace E} (hw : _ ≠ w) :=
  (atSplit hw).comp (reindexGL (Fintype.equivFin n)).symm.toMonoidHom

/-- The representation of GL_N(E_w), N the cardinality of n, on forms of weight κ on V at a
split place w, through a chosen numbering of n. -/
noncomputable abbrev localFormRep := Rep.of ((V.formTranslation κ).comp (embedAtSplit hw))

open Set Fintype Submodule Module End Gf

attribute [local simp] atPlace_atSplit_of_ne mem_intGL

variable {V} {κ} {hw} {x : ↑(localFormRep V κ hw)}

instance : IsSmoothRep (localFormRep V κ hw).ρ := ⟨fun x ↦ .mono ((((continuous_atSplit hw).comp
  (.units_map _ (by
      simp only [RingEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        RingEquiv.coe_coe_toMulEquiv_symm, Matrix.symm_reindexRingEquiv,
        Matrix.coe_reindexRingEquiv]
      fun_prop))).isOpen_preimage _ x.property.1).mem_nhds (by simp)) fun _ ↦ Subtype.ext ∘ funext⟩

instance : Module.Finite ℂ ((cyclicSpan (localFormRep V κ hw).ρ x).submoduleOf (levelSpace
  (localFormRep V κ hw).ρ proIwahori)) := .of_fg (fg_of_fg_map _ (by simp) ((Finite.iff_fg.1
  (V.finite_formTranslation_levelSpace κ (offPartComap hw ⟨_,
  x.property.1⟩ ⊓ .comap _ (continuous_atPlace
  w) (.comap (reindexGL (equivFin n)).toMonoidHom (.units_map _ (by
      simp only [RingEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        RingEquiv.coe_toMulEquiv, Matrix.coe_reindexRingEquiv]
      fun_prop)) ⟨_,
  isOpen_proIwahori⟩)).isOpen')).of_le (image_subset_iff.2 fun z h ⟨_, a, b⟩ ↦ (LinearMap.eqOn_span
  (eqOn_range.2 (by ext : 3; exact .trans (by simp [(commute_supportedOn_trivialOn
  (atSplit_mem_supportedOn _ _) _).right_comm, ← mul_assoc]) (a _))) h).trans (z.property ⟨_, b⟩))))

lemma isUnitary_localFormRep : IsUnitary (localFormRep V κ hw).ρ (V.exists_isUnitary_formTranslation
  κ).choose := (V.exists_isUnitary_formTranslation κ).choose_spec.imp id (by tauto)

/-- If a form x on V is an eigenform for the system P of Hecke polynomials, then so is every
non-zero y in the span of the translates of x under the local group GL_n(E_w) at a split
place w. -/
lemma IsEigenform.of_mem_cyclicSpan {y P} (h : IsEigenform x.val P) (hy :
  y ∈ cyclicSpan (localFormRep V κ hw).ρ x) (_ : y ≠ 0) : IsEigenform
  y.val P := by
  refine ⟨by simpa, h.2.mp (.mono ((toFinite {w}).star.insert w).compl_mem_cofinite
    fun v hv atPlace prime ↦ ?_)⟩
  obtain ⟨split, specification⟩ := atPlace prime
  refine ⟨split, ?_⟩
  rw [hasHeckePolyAt_iff] at specification ⊢
  rw [mem_span] at hy
  refine ⟨hy _ ?_, ?_⟩
  · simp only [MonoidHom.coe_comp, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Function.comp_apply, range_subset_iff, SetLike.mem_coe, mem_levelSpace, MonoidHom.one_apply,
      one_smul, Subtype.forall, Subgroup.mem_inf, and_imp]
    intro g a haK haSupport
    let b : Gf E n := atSplit hw ((reindexGL (Fintype.equivFin n)).symm g)
    let ρ := V.formTranslation κ
    have bTrivial : b ∈ Gf.trivialOn n {v} := by
      rw [← Gf.supportedOn_compl]
      apply Gf.supportedOn_mono (S := {w}) _ (atSplit_mem_supportedOn _ _)
      have excluded : v ≠ w ∧ star v ≠ w := by simpa using hv
      have other : v ≠ star w := fun equal ↦ excluded.2 (by simpa using congrArg star equal)
      simpa [Set.conjClosure] using And.intro (Ne.symm excluded.1) (Ne.symm other)
    have commute : Commute a b := Gf.commute_supportedOn_trivialOn haSupport bTrivial
    have fixed : ρ a x = x := by
      simpa only [MonoidHom.one_apply, one_smul] using
        mem_levelSpace.mp specification.1 ⟨a, haK, haSupport⟩
    calc
      ρ a (ρ b x) = ρ (a * b) x := by rw [map_mul]; rfl
      _ = ρ (b * a) x := congrArg (fun u ↦ ρ u x) commute.eq
      _ = ρ b (ρ a x) := by rw [map_mul]; rfl
      _ = ρ b x := congrArg (ρ b) fixed
  · obtain ⟨t, polynomial, eigenvector⟩ := specification.2
    exact ⟨t, polynomial, fun j ↦ by
      simpa using hy (eigenspace ..)
        (by simp_all [← heckeSplit_comm_of_trivialOn])⟩

/-- At a split place w, a form x has Hecke polynomial P if and only if, in the local
representation of GL_n(E_w) on forms, GL_n(O_w) fixes x, the j-th Hecke operator scales x by
t_j, and P = Σ (−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff_localFormRep {P} : HasHeckePolyAt x.val w hw P ↔
  x ∈ levelSpace (localFormRep V κ hw).ρ (Kw ..) ∧
  ∃ t, P = heckePoly w.q (card n) t ∧ ∀ j, heckeGL (localFormRep V κ hw).ρ j x = t j • x := by
  rw [hasHeckePolyAt_iff, mem_sphericalAt_iff, and_congr_left', and_congr_right]
  · congr! 5
    apply heckeFun_comp (reindexGL (equivFin n)).toMonoidHom _ ‹_›
    all_goals clear * -; simp_all [reindex_equiv (reindexGL (equivFin _)), indicator,
      basicDoubleCoset, Function.Surjective, reindex_equiv (equivFin n).symm,
      ↓isBiInvariant_basicDoubleCoset]
  all_goals clear * -; simp_all [reindex_equiv (reindexGL (equivFin _)),
    reindex_equiv (equivFin n).symm]

end GRH
