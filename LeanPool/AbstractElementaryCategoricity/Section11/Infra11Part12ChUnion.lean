/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Chosen
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12BdLimit
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12ChSupport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12CuIndep
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12CuReflect
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12CuSpan

/-!
- result: Claim 11.12, final assertion, in `G_L`: the union and its pieces
- source: source/openai-tex/build/sections/11-geometric-systems.tex:824-836
- step: "In the union let C_s consist of the requested coordinates of label s. These sets are
  independent, together with the pieces of X, because they are subsets of the target partition.
  They span every union vertex over its old pieces: an element occurs at a stage, is spanned there
  by the gained pieces and the old pieces, and the finite target supports of those gained pieces
  were requested at the next stage. Conversely the closed P-set of each union vertex contains all
  the indicated coordinates below its label. Thus the span identities hold in both directions. The
  C_s are precisely complementary pieces of the union, have total size at most κ, and are subsets
  of the prescribed C_{s^Y}."
- The union of the ω-chain of stages (`BoundedLimitStep`, "take unions"), re-pieced by the old
  pieces and the requested coordinates, is an object of `G_L` (aec.tex 4332).
- assembly: `C_s` = the elements of the union vertex mapped into the requested coordinates of label
  `s`; the new partition `g(H_X) ∪ C` is independent (`infra_11_12_cu_indep`, "because they are
  subsets of the target partition"); every gained piece of the union is spanned by it
  (`infra_11_12_cu_reflect`, the supports of `GLSubext.SupportedBy` were requested at the next
  stage); the span identities follow (`infra_11_12_cu_span`); the re-pieced union is uniform at `µ`
  (`|C_s| ≤ κ < µ`) and realized in `G_L` (`infra_11_12_cu_realize`).
- Interpretation, not a repair: the standing hypotheses `ls K ≤ λ₀` and `λ₀ ≤ µ` (aec.tex 4316
  "All model sizes exceed the threshold of Corollary 10.10") are hypotheses of this step, since the
  span calculation uses the vertex pregeometries of Theorem 10.5.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

section helpers

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- An element of a witnessing partition of a pointed system is a point of its vertex (the union
of the partition is independent in the top vertex; points descend along the strong pointed
inclusion, Corollary 10.10). -/
theorem GeometricSystem.IsPointed.witnessing_inPoint (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {X : GeometricSystem K n L} (PX : X.IsPointed D)
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R)
    {s : Finset (Fin n)} (hs : s ∈ L) {z : (X.vertex s).carrier} (hz : z ∈ R s hs) :
    InPointSet D (X.vertex s) (PX.copy s) z := by
  have h1 : pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ)
      {X.le (Finset.subset_univ s) z} :=
    (PX.indep_eq _ _).mp (hR.2.1 _ (Set.finite_singleton _) (by rintro y rfl; exact ⟨s, hs, z,
      hz, rfl⟩))
  have h2 := (pointIndep_singleton_iff D hD _ _ (X.inK _) _).mp h1
  obtain ⟨x, hx, hxP⟩ := infra_10_10_inPoint_down hD hls0
    (A := ⟨X.vertex s, PX.copy s, PX.copy_strong s, PX.copy_delta s⟩)
    (B := ⟨X.vertex Finset.univ, PX.copy Finset.univ, PX.copy_strong _, PX.copy_delta _⟩)
    (X.le (Finset.subset_univ s)) (X.le_strong _) (PX.copy_comm _) h2 ⟨z, rfl⟩
  have : x = z := (X.le (Finset.subset_univ s)).injective hx
  subst this
  exact hxP

/-- A pointed system re-pieced by a witnessing partition is pointed with the same copies. -/
def infra1112RepiecePointed {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (P : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hP : X.IsWitnessingPartition P) :
    (X.repiece P).IsPointed D where
  copy := PX.copy
  copy_strong := PX.copy_strong
  copy_delta := PX.copy_delta
  root_diagram := PX.root_diagram
  copy_comm := PX.copy_comm
  inP_eq t := by
    change PointClosureOf (X.indep t) _ = _
    rw [← hP.2.2 t, PX.inP_eq]
    rfl
  indep_eq := PX.indep_eq
  piece_disjoint := hP.1
  piece_indep F hF hsub := (PX.indep_eq _ F).mp (hP.2.1 F hF hsub)

/-- A pointed system uniform at `µ`, between `X` and `Y` by arrows of `G_L` composing to `f`, is a
subextension in `G_L` (aec.tex 4332 "The resulting scheme is denoted G_L"; 4338 arrows). -/
theorem infra_11_12_cu_realize [CategoricalUnbounded K] {S : SystemShape.{u}}
    {W : WorkingScheme K S} (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} (hW : μ ∈ W.eligible)
    {X Y : W.Object μ hW} (sf : SystemArrow K S (W.asSystem hW X) (W.asSystem hW Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y))
    (G' : GeometricSystem K n L) (PG' : G'.IsPointed D) (huni : G'.UniformAt μ)
    (g0 : GeometricArrow K (Gd.G X) G') (hg0 : g0.IsPointed (Gd.P X) PG')
    (h0 : PointedSystemMap PG' (Gd.P Y))
    (hhg : ∀ t, (h0.onVertex t).comp (g0.onVertex t) = f.onVertex t)
    (extra0 : ∀ s, s ∈ L → Set (G'.vertex s).carrier) (hpe : IsPieceExtension g0 extra0) :
    ∃ (U : W.Object μ hW) (sg : SystemArrow K S (W.asSystem hW X) (W.asSystem hW U))
      (_hsg : W.permitted (X := X) (Y := U) sg)
      (sh : SystemArrow K S (W.asSystem hW U) (W.asSystem hW Y))
      (_hsh : W.permitted (X := U) (Y := Y) sh)
      (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
      (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
      GLSubextension K S W Gd sf sg sh f g h extra ∧
        (∀ t y, (∃ x, h0.onVertex t x = y) → ∃ x, h.onVertex t x = y) ∧
        complementTotal extra = complementTotal extra0 ∧
        ∀ s hs, h.onVertex s '' extra s hs = h0.onVertex s '' extra0 s hs := by
  -- `G'` is isomorphic to the face of an object (aec.tex 4428 "every object at an input level is
  -- isomorphic to its presentation"); transport `g0`, `h0` and `extra0` along that isomorphism
  obtain ⟨U, φ, hφp, hφb, hφo⟩ := Gd.realize μ hW G' PG' huni
  obtain ⟨ψ, ψb, ψo, hψφ, -⟩ := φ.exists_inverse hφb hφo
  obtain ⟨g, hg⟩ := GeometricArrow.exists_comp K (Gd.G X) G' (Gd.G U) g0 φ
  have hgp : g.IsPointed (Gd.P X) (Gd.P U) := by
    intro t
    rw [hg, Language.Embedding.comp_assoc, hg0 t, hφp t]
  obtain ⟨h, hh⟩ := PointedSystemMap.exists_iso_comp ψ
    (GeometricArrow.isPointed_of_leftInverse hφp hψφ) ψb ψo h0
  have hhψ : ∀ t x, h.onVertex t (φ.onVertex t x) = h0.onVertex t x := by
    intro t x
    rw [hh, Language.Embedding.comp_apply, hψφ]
  have hhgU : ∀ t, (h.onVertex t).comp (g.onVertex t) = f.onVertex t := by
    intro t
    ext x
    rw [Language.Embedding.comp_apply, hg, Language.Embedding.comp_apply, hhψ, ← hhg t,
      Language.Embedding.comp_apply]
  let extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier := fun s hs =>
    φ.onVertex s '' extra0 s hs
  have hgimg : ∀ s (hs : s ∈ L), g.onVertex s '' (Gd.G X).piece s hs =
      φ.onVertex s '' (g0.onVertex s '' (Gd.G X).piece s hs) := by
    intro s hs
    rw [Set.image_image, hg]
    rfl
  have hpeU : IsPieceExtension g extra := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [hgimg]
      exact (Set.disjoint_image_iff (φ.onVertex s).injective).mpr (hpe s hs).1
    · rw [hgimg, ← Set.image_union, (hpe s hs).2, hφo]
  obtain ⟨sg, hsgA⟩ := Gd.arrow_exists μ μ hW hW X U (g.toPointedSystemMap hgp)
  obtain ⟨sh, hshA⟩ := Gd.arrow_exists μ μ hW hW U Y h
  have hsg := (Gd.permitted_iff μ μ hW hW X U sg).2 ⟨_, hsgA⟩
  have hsh := (Gd.permitted_iff μ μ hW hW U Y sh).2 ⟨_, hshA⟩
  have hcomp : SystemArrow.comp sg sh = sf := by
    apply SystemArrow.ext
    intro w
    ext x
    apply ((Gd.F Y).carrier w).injective
    obtain ⟨e1, h1⟩ := hsgA w
    obtain ⟨e2, h2⟩ := hshA w
    obtain ⟨e3, h3⟩ := hfa w
    change (Gd.F Y).carrier w (sh.onVertex w (sg.onVertex w x)) =
      (Gd.F Y).carrier w (sf.onVertex w x)
    rw [h2, h1, h3, PointedSystemMap.onVertex_castCarrier, castCarrier_trans]
    congr 1
    exact DFunLike.congr_fun (hhgU _) _
  refine ⟨U, sg, hsg, sh, hsh, g, h, extra, ⟨hcomp, hsgA, hshA, hgp, hhgU, hpeU⟩,
    ?_, ?_, fun s hs => ?_⟩
  · rintro t _ ⟨x, rfl⟩
    exact ⟨φ.onVertex t x, hhψ t x⟩
  · unfold complementTotal
    congr 1
    exact Cardinal.mk_congr (Equiv.sigmaCongrRight fun s =>
      (Equiv.Set.image _ (extra0 s.val s.property) (φ.onVertex s.val).injective).symm)
  · rw [Set.image_image]
    exact Set.image_congr fun x _ => hhψ s x

end helpers

/-- The union of the rounds, with the requested coordinates as complementary pieces. -/
theorem infra_11_12_ch_union (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hlim : BoundedLimitStep K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (hlam0 : D.lam0 ≤ μ) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y))
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (hQ : (Gd.G Y).IsWitnessingPartition Q)
    (hfQ : ∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (a : ℕ → GLSubext Gd sf f) (R : ℕ → ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    (hchain : ∀ m, (a m).Le (a (m + 1)))
    (hRC : ∀ m s hs, R m s hs ⊆ targetComplement Gd f Q s hs) (hRκ : ∀ m s hs, #(R m s hs) ≤ κ)
    (hsupp : ∀ m, (a m).SupportedBy Gd (R m))
    (hreq : ∀ m s hs y, y ∈ R m s hs → ∃ x, (a (m + 1)).h.onVertex s x = y) :
    ∃ (U : W.Object μ (Tail.mem hT hμ))
      (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
      (_hsg : W.permitted (X := X) (Y := U) sg)
      (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
      (_hsh : W.permitted (X := U) (Y := Y) sh)
      (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
      (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
      GLSubextension K S W Gd sf sg sh f g h extra ∧
        (∀ t x, ∃ x', h.onVertex t x' = (a 0).h.onVertex t x) ∧
        complementTotal extra ≤ κ ∧
        ∀ s hs, h.onVertex s '' extra s hs ⊆ Q s hs \ f.onVertex s '' (Gd.G X).piece s hs := by
  classical
  have hW : μ ∈ W.eligible := Tail.mem hT hμ
  -- the ω-chain of rounds and its union (aec.tex 4542 "In the union")
  have hle : ∀ m d, (a m).Le (a (m + d)) := by
    intro m d
    induction d with
    | zero => exact GLSubext.Le.refl _
    | succ d ih => exact ih.trans (hchain (m + d))
  have hchain' : ∀ i j : ULift.{u} ℕ, i ≤ j → (a i.down).Le (a j.down) := by
    intro i j hij
    have hij' : i.down ≤ j.down := hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij'
    rw [hd]
    exact hle _ _
  have hJ : #(ULift.{u} ℕ) ≤ μ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hκ.trans hκμ.le
  obtain ⟨b, hab, hbx⟩ := hlim μ hμ X Y sf hsf f hfa (ULift.{u} ℕ) hJ (fun i => a i.down) hchain'
  have hbhg : ∀ t x, b.h.onVertex t (b.g.onVertex t x) = f.onVertex t x := fun t x =>
    DFunLike.congr_fun (b.sub.2.2.2.2.1 t) x
  have hbreq : ∀ m r (hr : r ∈ L) w, w ∈ R m r hr → ∃ x, b.h.onVertex r x = w := by
    intro m r hr w hw
    obtain ⟨x, hx⟩ := hreq m r hr w hw
    obtain ⟨k, hk, -⟩ := hab ⟨m + 1⟩
    exact ⟨k.onVertex r x, (DFunLike.congr_fun (hk r) x).trans hx⟩
  -- the requested coordinates in the union, and the new partition g(H_X) ∪ C
  let C : ∀ s, s ∈ L → Set ((Gd.G b.U).vertex s).carrier := fun s hs =>
    {x | b.h.onVertex s x ∈ ⋃ m, R m s hs}
  let P' : ∀ s, s ∈ L → Set ((Gd.G b.U).vertex s).carrier := fun s hs =>
    b.g.onVertex s '' (Gd.G X).piece s hs ∪ C s hs
  have hP'Q : ∀ s hs, b.h.onVertex s '' P' s hs ⊆ Q s hs := by
    rintro s hs _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hbhg]
      exact hfQ s hs ⟨z, hz, rfl⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      exact (hRC m s hs hm).1
  have hCκ : ∀ s hs, #(C s hs) ≤ κ := by
    intro s hs
    have h1 : #(↥(⋃ m, R m s hs)) ≤ κ := by
      have := (Cardinal.mk_iUnion_le_sum_mk_lift (f := fun m => R m s hs)).trans
        (Cardinal.sum_le_sum _ (fun _ : ℕ => κ) (fun m => hRκ m s hs))
      rw [Cardinal.lift_uzero, Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.lift_uzero, Cardinal.aleph0_mul_eq hκ] at this
      exact this
    refine le_trans (Cardinal.mk_le_of_injective
      (f := fun x : C s hs => (⟨b.h.onVertex s x.val, x.property⟩ : ↥(⋃ m, R m s hs)))
      (fun x y hxy => Subtype.ext ((b.h.onVertex s).injective (congrArg Subtype.val hxy)))) h1
  have hUL : (Gd.G b.U).LargeVertices D := (Gd.uniform μ hW b.U).largeVertices hlam0
  have hYL : (Gd.G Y).LargeVertices D := (Gd.uniform μ hW Y).largeVertices hlam0
  -- independence (aec.tex 4542 "because they are subsets of the target partition")
  have hw := infra_11_12_cu_indep hD hls0 b.h hUL Q hQ P' hP'Q
  -- the new pieces are points
  have hP'pt : ∀ s hs, P' s hs ⊆ (Gd.G b.U).inP s := by
    intro s hs x hx
    rw [(Gd.P b.U).inP_eq s]
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact (Gd.P b.U).piece_inPoint hD hls0 hs (b.g.extends_piece s hs ⟨z, hz, rfl⟩)
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      have hy := (Gd.P Y).witnessing_inPoint hD hls0 hQ hs (hRC m s hs hm).1
      obtain ⟨x', hx', hP⟩ := infra_10_10_inPoint_down hD hls0
        (A := ⟨_, (Gd.P b.U).copy s, (Gd.P b.U).copy_strong s, (Gd.P b.U).copy_delta s⟩)
        (B := ⟨_, (Gd.P Y).copy s, (Gd.P Y).copy_strong s, (Gd.P Y).copy_delta s⟩)
        (b.h.onVertex s) (b.h.onVertex_strong s) (b.h.pointed s) hy ⟨x, rfl⟩
      rwa [(b.h.onVertex s).injective hx'] at hP
  have hlowpt : ∀ t, {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P' s hs ∧
      (Gd.G b.U).le hst z = y} ⊆ (Gd.G b.U).inP t := by
    rintro t _ ⟨s, hs, hst, z, hz, rfl⟩
    have := hP'pt s hs hz
    rw [(Gd.P b.U).inP_eq] at this ⊢
    exact infra_10_10_inPoint_up
      (A := ⟨_, (Gd.P b.U).copy s, (Gd.P b.U).copy_strong s, (Gd.P b.U).copy_delta s⟩)
      (B := ⟨_, (Gd.P b.U).copy t, (Gd.P b.U).copy_strong t, (Gd.P b.U).copy_delta t⟩)
      ((Gd.G b.U).le hst) ((Gd.G b.U).le_strong hst) ((Gd.P b.U).copy_comm hst) this
  -- every piece of the union is spanned by the new pieces (aec.tex 4542 "an element occurs at a
  -- stage, is spanned there by the gained pieces and the old pieces, and the finite target
  -- supports of those gained pieces were requested at the next stage")
  have hcl : ∀ s (hs : s ∈ L) z, z ∈ (Gd.G b.U).piece s hs → z ∈ PointClosureOf
      ((Gd.G b.U).indep s)
      {y | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P' r hr ∧ (Gd.G b.U).le hrs w = y} := by
    intro s hs z hz
    rw [← (b.sub.2.2.2.2.2 s hs).2] at hz
    rcases hz with hz | hz
    · rw [(Gd.P b.U).pcl_eq hD hls0 hUL s (hlowpt s)]
      refine Matroid.subset_closure _ _ (by rw [(Gd.P b.U).mat_E]; exact hlowpt s) ?_
      exact ⟨s, hs, Finset.Subset.refl s, z, Or.inl hz,
        (DFunLike.congr_fun ((Gd.G b.U).le_refl s) z).trans rfl⟩
    · obtain ⟨j, k, hk, x, hx, rfl⟩ := hbx s hs z hz
      apply infra_11_12_cu_reflect hD hls0 b.h hUL hYL s (hlowpt s)
      have h1 := hsupp j.down s hs x hx
      have e : b.h.onVertex s (k.onVertex s x) = (a j.down).h.onVertex s x :=
        DFunLike.congr_fun (hk s) x
      rw [e]
      refine ⟨h1.1, InClosure.mono ?_ h1.2⟩
      rintro _ ⟨r, hr, hrs, w, hw | hw, rfl⟩
      · obtain ⟨x0, hx0, rfl⟩ := hw
        refine ⟨(Gd.G b.U).le hrs (b.g.onVertex r x0),
          ⟨r, hr, hrs, _, Or.inl ⟨x0, hx0, rfl⟩, rfl⟩, ?_⟩
        have := DFunLike.congr_fun (b.h.comm hrs) (b.g.onVertex r x0)
        simp only [Language.Embedding.comp_apply] at this
        rw [this, hbhg]
      · obtain ⟨x1, hx1⟩ := hbreq j.down r hr w hw
        refine ⟨(Gd.G b.U).le hrs x1, ⟨r, hr, hrs, x1,
          Or.inr (Set.mem_iUnion.2 ⟨j.down, by rw [hx1]; exact hw⟩), rfl⟩, ?_⟩
        have := DFunLike.congr_fun (b.h.comm hrs) x1
        simp only [Language.Embedding.comp_apply] at this
        rw [this, hx1]
  -- the span identities (aec.tex 4542 "Thus the span identities hold in both directions")
  have hwit : (Gd.G b.U).IsWitnessingPartition P' :=
    ⟨hw.1, hw.2, infra_11_12_cu_span hD hls0 (Gd.P b.U) hUL P' hP'pt hcl⟩
  let PP' := infra1112RepiecePointed (Gd.P b.U) P' hwit
  have huni : ((Gd.G b.U).repiece P').UniformAt μ := by
    refine ⟨(Gd.uniform μ hW b.U).1, fun s hs => ?_⟩
    change #(P' s hs) = μ
    have hH : #((Gd.G X).piece s hs) = μ :=
      ((Gd.G X).piece_card s hs).trans ((Gd.uniform μ hW X).2 s hs)
    have hgH : #(b.g.onVertex s '' (Gd.G X).piece s hs) = μ := by
      rw [Cardinal.mk_image_eq (b.g.onVertex s).injective, hH]
    apply le_antisymm
    · calc #(P' s hs) ≤ #(b.g.onVertex s '' (Gd.G X).piece s hs) + #(C s hs) :=
            Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add hgH.le ((hCκ s hs).trans hκμ.le)
        _ = μ := Cardinal.add_eq_self (hκ.trans hκμ.le)
    · exact hgH.symm.le.trans (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
  -- the arrows of the re-pieced union
  let g0 : GeometricArrow K (Gd.G X) ((Gd.G b.U).repiece P') :=
    { onVertex := b.g.onVertex
      onVertex_strong := b.g.onVertex_strong
      comm := b.g.comm
      extends_piece := fun s hs => Set.subset_union_left
      indep_image := b.g.indep_image }
  have hg0 : g0.IsPointed (Gd.P X) PP' := b.sub.2.2.2.1
  let h0 : PointedSystemMap PP' (Gd.P Y) :=
    { onVertex := b.h.onVertex
      onVertex_strong := b.h.onVertex_strong
      comm := b.h.comm
      pointed := b.h.pointed
      extends_witness := ⟨P', Q, ⟨hw.1, hw.2, fun t => rfl⟩, hQ, hP'Q⟩ }
  have hpe : IsPieceExtension g0 C := by
    intro s hs
    refine ⟨Set.disjoint_left.2 ?_, rfl⟩
    rintro _ ⟨z, hz, rfl⟩ hC
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hC
    exact (hRC m s hs hm).2 ⟨z, hz, (hbhg s z).symm⟩
  obtain ⟨Ub, sg, hsg, sh, hsh, g, h, extra, hsub, himg, htot, hext⟩ :=
    infra_11_12_cu_realize Gd hW sf f hfa _ PP' huni g0 hg0 h0 b.sub.2.2.2.2.1 C hpe
  refine ⟨Ub, sg, hsg, sh, hsh, g, h, extra, hsub, fun t x => ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨k, hk, -⟩ := hab ⟨0⟩
    exact himg t _ ⟨k.onVertex t x, DFunLike.congr_fun (hk t) x⟩
  · rw [htot]
    exact complementTotal_le_of_forall C hκ hCκ
  · rw [hext s hs]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    exact hRC m s hs hm

end
end AEC
