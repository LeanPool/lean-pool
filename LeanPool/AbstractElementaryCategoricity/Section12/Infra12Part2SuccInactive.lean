/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2InactiveBij

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: If the top label is inactive, the top vertex is the vertex at the largest active label u, a
  proper face, and the prescribed map at u gives the lift.
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a
  proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its
  largest active lower label, which is contained in u. Thus the map at u already gives all the
  comparisons in question. We may assume the top label is active."; 4768 "The zero-axis and
  inactive-top cases were addressed above."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): inactive-top case of `infra_12_2_step_succ`. "The
  top vertex is X_u" is Corollary 10.10's identification of an inactive vertex with the vertex at
  its largest active lower label (aec.tex 5196 "It also shows that an inactive vertex equals $
  X_{a\_L(t)}$"), so the levels are those above Corollary 10.10's threshold.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): assembled from `infra_12_2_inactive_bij`: every
  vertex X_t is identified with X_{a(t)}, a(t) its largest active lower label, which is a proper
  face because the top label is inactive; the lift at t is the prescribed map at a(t) carried along
  these identifications. The levels are the sufficiently closed levels at or above Corollary
  10.10's threshold (each X_{a(t)} contains the piece H_{a(t)} of size μ).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A bijective embedding as an isomorphism. -/
private noncomputable def equivOfBij12 {L : Language} {M N : Type u} [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'

theorem infra_12_2_succ_inactive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) (n : ℕ)
    {L : Set (Finset (Fin (n + 1)))} (hL : Admissible (n + 1) L) (htop : Finset.univ ∉ L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ExactBoundaryLiftingAt D (n + 1) L μ := by
  obtain ⟨lam, hlam, hbij⟩ := infra_12_2_inactive_bij K D hD hD0 hls0
  have hcl := (lamClosedLevel_eligible K).tail lam
  refine ⟨eligibleTail {μ | LamClosedLevel K μ} lam, ⟨Set.subset_univ _, hcl.2⟩, ?_⟩
  intro μ hμ X Y PX PY hX hY h hh
  have hcard : ∀ (Z : GeometricSystem K (n + 1) L), Z.UniformAt μ → ∀ a (haL : a ∈ L),
      lam ≤ Model.card (Z.vertex a) := by
    intro Z hZ a haL
    refine hμ.2.trans ?_
    rw [← hZ.2 a haL, ← Z.piece_card a haL]
    exact Cardinal.mk_set_le _
  choose a ha using hL.exists_largest
  have hne : ∀ t, a t ≠ Finset.univ := fun t h' => htop (h' ▸ (ha t).1)
  have bX : ∀ t, Function.Bijective (X.le (ha t).2.1) :=
    fun t => hbij X PX (ha t) (hcard X hX _ (ha t).1)
  have bY : ∀ t, Function.Bijective (Y.le (ha t).2.1) :=
    fun t => hbij Y PY (ha t) (hcard Y hY _ (ha t).1)
  let φX : ∀ t, (X.vertex (a t)).carrier ≃[K.τ] (X.vertex t).carrier :=
    fun t => equivOfBij12 (X.le (ha t).2.1) (bX t)
  let φY : ∀ t, (Y.vertex (a t)).carrier ≃[K.τ] (Y.vertex t).carrier :=
    fun t => equivOfBij12 (Y.le (ha t).2.1) (bY t)
  have Xtr : ∀ {r s t : Finset (Fin (n + 1))} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      X.le h2 (X.le h1 z) = X.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (X.le_trans h1 h2)).symm
  have Ytr : ∀ {r s t : Finset (Fin (n + 1))} (h1 : r ⊆ s) (h2 : s ⊆ t) (h3 : r ⊆ t) z,
      Y.le h2 (Y.le h1 z) = Y.le h3 z :=
    fun h1 h2 h3 z => (congrArg (fun e => e z) (Y.le_trans h1 h2)).symm
  have hcP : ∀ r s (hr : r ≠ Finset.univ) (hs : s ≠ Finset.univ) (hrs : r ⊆ s) z,
      h.onFace s hs (X.le hrs z) = Y.le hrs (h.onFace r hr z) :=
    fun r s hr hs hrs z => congrArg (fun e => e z) (h.comm r s hr hs hrs)
  have hE : ∀ t (w : (X.vertex (a t)).carrier),
      ((φY t).comp ((h.onFace (a t) (hne t)).comp (φX t).symm)) (X.le (ha t).2.1 w) =
        Y.le (ha t).2.1 (h.onFace (a t) (hne t) w) := by
    intro t w
    change φY t (h.onFace (a t) (hne t) ((φX t).symm (φX t w))) = _
    rw [Language.Equiv.symm_apply_apply]
    rfl
  refine ⟨fun t => (φY t).comp ((h.onFace (a t) (hne t)).comp (φX t).symm), ?_, ?_, ?_, ?_⟩
  · intro t
    exact strong_of_equiv K _ (X.inK t)
  · intro t m
    beta_reduce
    have hc : PX.copy t m = X.le (ha t).2.1 (PX.copy (a t) m) :=
      (congrArg (fun e => e m) (PX.copy_comm (ha t).2.1)).symm
    rw [hc, hE, hh (a t) (hne t) m]
    exact congrArg (fun e => e m) (PY.copy_comm (ha t).2.1)
  · intro s hs x
    beta_reduce
    obtain ⟨w, rfl⟩ := (bX s).2 x
    rw [hE, hcP (a s) s (hne s) hs (ha s).2.1 w]
  · intro s t hst x
    beta_reduce
    obtain ⟨w, rfl⟩ := (bX s).2 x
    have hst' : a s ⊆ a t := (ha t).2.2 (a s) (ha s).1 ((ha s).2.1.trans hst)
    rw [Xtr (ha s).2.1 hst ((ha s).2.1.trans hst) w,
      ← Xtr hst' (ha t).2.1 ((ha s).2.1.trans hst) w, hE t (X.le hst' w), hE s w,
      hcP (a s) (a t) (hne s) (hne t) hst' w,
      Ytr hst' (ha t).2.1 ((ha s).2.1.trans hst), Ytr (ha s).2.1 hst ((ha s).2.1.trans hst)]

end
end AEC
