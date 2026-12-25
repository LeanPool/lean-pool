/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.ChainEngine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the engine of the ρ⁺ recursion — from a seed stage, a successor operator and unions at
  limits, the continuous matrix of stages whose every successor step is an instance of the operator
- excerpt: aec.tex 2948-2956 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a
  single fixed b in all the upper objects. ... For i < ρ^+, we also keep increasing continuous sets
  R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model MatrixEngine
  / MatrixRecursion (stage data `Infra78Stage`, stage arrows `infra78StageArr`, limit
  specification `infra78LimSpec`). The stage data `General.Stage78` is one column of
  `General.Matrix78`; `General.StageArr78` is one step of its chain; `General.IsUnion78` is the
  continuity of a union stage over a chain of stages. Planned proof: transfinite recursion on
  `(ρ⁺).ord.ToType` (`WellFounded.fix`) carrying the coherent chain of stages below each stage, as
  in `infra78PairMatrix`. Proved (Dec 8) by the generic engine `infra_78_coherent_chain_engine`
  (ChainEngine.lean) with step data `General.Mor78` (interpretation, see below); limits are the
  chosen unions, successors the chosen operator instances.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **A stage of the Prop 7.8 matrix** (one column of `General.Matrix78`): a pair `X_i ≤ Y_i` at
level `κ`, the arrow `X → X_i`, the mark `b` in `Y_i`, the bookkeeping sets and invariant (5). -/
structure General.Stage78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  /-- The first object of a stage in the generalized approximation matrix. -/
  Xo : W.Object κ hκ
  /-- The second object of a stage in the generalized approximation matrix. -/
  Yo : W.Object κ hκ
  /-- The comparison arrow from the first object to the second. -/
  j : SystemArrow K S (W.asSystem hκ Xo) (W.asSystem hκ Yo)
  j_arrow : W.permitted (X := Xo) (Y := Yo) j
  /-- The arrow from the original base into the first object. -/
  ι : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ Xo)
  ι_arrow : W.permitted (X := X) (Y := Xo) ι
  /-- The occurrence tuple marked in the second object. -/
  b : p.idx → Occurrence K S (W.asSystem hκ Yo)
  /-- The designated occurrences on the source side of the stage. -/
  R : Set (Occurrence K S (W.asSystem hκ Xo))
  /-- The designated occurrences on the target side of the stage. -/
  Sb : Set (Occurrence K S (W.asSystem hκ Yo))
  R_card : #R ≤ ρ
  S_card : #Sb ≤ ρ
  R_sub_S : j.mapOcc '' R ⊆ Sb
  anchors : ∀ a k, ι.mapOcc (seq.family a k) ∈ R
  b_mem : ∀ a, b a ∈ Sb
  mark_type : SameGaloisType p ((asTuple j j_arrow b).restrict ι ι_arrow)
    (Equiv.refl _) (Equiv.refl _)
  inv5 : General.IsTiedFreeMixed ι p (asTuple j j_arrow b) (Equiv.refl _)

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **A step between stages**: compatible arrows of the pairs, fixing `X → X_i` and `b`, carrying
the bookkeeping sets forward. -/
structure General.StageArr78 (s t : General.Stage78 W hμ hκ X p seq ρ) where
  /-- The stage transition on the source objects. -/
  fX : SystemArrow K S (W.asSystem hκ s.Xo) (W.asSystem hκ t.Xo)
  /-- The stage transition on the target objects. -/
  fY : SystemArrow K S (W.asSystem hκ s.Yo) (W.asSystem hκ t.Yo)
  hfX : W.permitted (X := s.Xo) (Y := t.Xo) fX
  hfY : W.permitted (X := s.Yo) (Y := t.Yo) fY
  sq : SystemArrow.comp fX t.j = SystemArrow.comp s.j fY
  ι_comp : SystemArrow.comp s.ι fX = t.ι
  b_comp : ∀ a, t.b a = fY.mapOcc (s.b a)
  R_mono : fX.mapOcc '' s.R ⊆ t.R
  S_mono : fY.mapOcc '' s.Sb ⊆ t.Sb

/-- A coherent chain of stages indexed by a preorder. -/
structure General.StageChain78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) (I : Type u) [Preorder I] where
  /-- The stage data at each index of the chain. -/
  st : I → General.Stage78 W hμ hκ X p seq ρ
  /-- The transition between stages at comparable indices. -/
  arr : ∀ a b, a ≤ b → General.StageArr78 (st a) (st b)
  compX : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
    SystemArrow.comp (arr a b h1).fX (arr b c h2).fX = (arr a c (h1.trans h2)).fX
  compY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
    SystemArrow.comp (arr a b h1).fY (arr b c h2).fY = (arr a c (h1.trans h2)).fY

/-- `u` with the arrows `g` is a **union** of the chain `C` ("At limits use the working scheme's
unions"): the arrows are compatible and every element of the pair and of the bookkeeping sets comes
from some stage of the chain. -/
def General.IsUnion78 {I : Type u} [Preorder I]
    (C : General.StageChain78 W hμ hκ X p seq ρ I) (u : General.Stage78 W hμ hκ X p seq ρ)
    (g : ∀ a, General.StageArr78 (C.st a) u) : Prop :=
  (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (g b).fX = (g a).fX) ∧
  (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (g b).fY = (g a).fY) ∧
  (∀ x : Occurrence K S (W.asSystem hκ u.Xo), ∃ a y, (g a).fX.mapOcc y = x) ∧
  (∀ x : Occurrence K S (W.asSystem hκ u.Yo), ∃ a y, (g a).fY.mapOcc y = x) ∧
  (∀ x ∈ u.R, ∃ a, ∃ y ∈ (C.st a).R, (g a).fX.mapOcc y = x) ∧
  (∀ x ∈ u.Sb, ∃ a, ∃ y ∈ (C.st a).Sb, (g a).fY.mapOcc y = x)

namespace General.Matrix78

/-- The stage `i` of a matrix. -/
def stage (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) :
    General.Stage78 W hμ hκ X p seq ρ where
  Xo := M.Xs i
  Yo := M.Ys i
  j := M.j i
  j_arrow := M.j_arrow i
  ι := M.ι i
  ι_arrow := M.ι_arrow i
  b := M.b i
  R := M.R i
  Sb := M.Sb i
  R_card := M.R_card i
  S_card := M.S_card i
  R_sub_S := M.R_sub_S i
  anchors := M.anchors i
  b_mem := M.b_mem i
  mark_type := M.mark_type i
  inv5 := M.inv5 i

/-- The step `i ≤ k` of a matrix. -/
def arr (M : General.Matrix78 W hμ hκ X p seq ρ) (i k : (Order.succ ρ).ord.ToType) (h : i ≤ k) :
    General.StageArr78 (M.stage i) (M.stage k) where
  fX := M.stX i k h
  fY := M.stY i k h
  hfX := M.stX_arrow i k h
  hfY := M.stY_arrow i k h
  sq := M.j_sq i k h
  ι_comp := M.ι_comp i k h
  b_comp := M.b_comp i k h
  R_mono := M.R_mono i k h
  S_mono := M.S_mono i k h

end General.Matrix78

/-! ### Stage arrows: identity, composition, and non-dependent step data for the generic engine

Interpretation (not a repair): the generic coherent-chain
engine `infra_78_coherent_chain_engine` (ChainEngine.lean) wants non-dependent step data; the
steps are packed as `General.Mor78` (a formal identity, a step `s → t` with its endpoints, or
junk for mismatched composites), and the matrix arrows are read back by `General.Mor78.eval`. -/

/-- The identity step. -/
def General.StageArr78.refl (s : General.Stage78 W hμ hκ X p seq ρ) : General.StageArr78 s s where
  fX := SystemArrow.refl _
  fY := SystemArrow.refl _
  hfX := W.structural_iso _ _ _ (W.isStructIso_refl _)
  hfY := W.structural_iso _ _ _ (W.isStructIso_refl _)
  sq := SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl
  ι_comp := SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl
  b_comp := fun _ => rfl
  R_mono := by rintro _ ⟨x, hx, rfl⟩; exact hx
  S_mono := by rintro _ ⟨x, hx, rfl⟩; exact hx

/-- Composite of steps. -/
def General.StageArr78.comp {s t w : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) (g : General.StageArr78 t w) : General.StageArr78 s w where
  fX := SystemArrow.comp f.fX g.fX
  fY := SystemArrow.comp f.fY g.fY
  hfX := W.comp _ _ f.hfX g.hfX
  hfY := W.comp _ _ f.hfY g.hfY
  sq := by
    rw [SystemArrow.comp_assoc, g.sq, ← SystemArrow.comp_assoc f.fX, f.sq, SystemArrow.comp_assoc]
  ι_comp := by rw [← SystemArrow.comp_assoc, f.ι_comp, g.ι_comp]
  b_comp := fun a => by rw [g.b_comp, f.b_comp]; rfl
  R_mono := by rintro _ ⟨x, hx, rfl⟩; exact g.R_mono ⟨_, f.R_mono ⟨x, hx, rfl⟩, rfl⟩
  S_mono := by rintro _ ⟨x, hx, rfl⟩; exact g.S_mono ⟨_, f.S_mono ⟨x, hx, rfl⟩, rfl⟩

theorem General.StageArr78.ext' {s t : General.Stage78 W hμ hκ X p seq ρ}
    {f g : General.StageArr78 s t} (hX : f.fX = g.fX) (hY : f.fY = g.fY) : f = g := by
  cases f; cases g; cases hX; cases hY; rfl

theorem General.StageArr78.refl_comp {s t : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) : (General.StageArr78.refl s).comp f = f :=
  General.StageArr78.ext' (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)
    (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)

theorem General.StageArr78.comp_refl {s t : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) : f.comp (General.StageArr78.refl t) = f :=
  General.StageArr78.ext' (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)
    (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)

theorem General.StageArr78.comp_assoc {s t w z : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) (g : General.StageArr78 t w) (h : General.StageArr78 w z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  General.StageArr78.ext' (SystemArrow.comp_assoc _ _ _) (SystemArrow.comp_assoc _ _ _)

/-- Non-dependent step data: a formal identity, a step with its endpoints, or junk. -/
inductive General.Mor78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  | idm
  | arr (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t)
  | junk

namespace General.Mor78

/-- `x` is a step from `s` to `t`. -/
def Arr (s t : General.Stage78 W hμ hκ X p seq ρ) : General.Mor78 W hμ hκ X p seq ρ → Prop
  | .idm => s = t
  | .arr s' t' _ => s' = s ∧ t' = t
  | .junk => False

open Classical in
/-- Composite of step data (junk when the endpoints do not match). -/
noncomputable def comp : General.Mor78 W hμ hκ X p seq ρ → General.Mor78 W hμ hκ X p seq ρ →
    General.Mor78 W hμ hκ X p seq ρ
  | .idm, g => g
  | .arr s t f, .idm => .arr s t f
  | .arr s t f, .arr s' t' g =>
      if h : t = s' then .arr s t' (f.comp (by subst h; exact g)) else .junk
  | .arr _ _ _, .junk => .junk
  | .junk, _ => .junk

theorem comp_arr_arr {s t w : General.Stage78 W hμ hκ X p seq ρ} (f : General.StageArr78 s t)
    (g : General.StageArr78 t w) : comp (.arr s t f) (.arr t w g) = .arr s w (f.comp g) := by
  simp only [comp]; rfl

/-- Read a step back. -/
def eval : ∀ (x : General.Mor78 W hμ hκ X p seq ρ) {s t : General.Stage78 W hμ hκ X p seq ρ},
    x.Arr s t → General.StageArr78 s t
  | .idm, s, _, h => by subst h; exact General.StageArr78.refl s
  | .arr _ _ f, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact f
  | .junk, _, _, h => h.elim

theorem comp_idm (f : General.Mor78 W hμ hκ X p seq ρ) : comp f .idm = f := by
  cases f <;> rfl

theorem comp_assoc' (f g h : General.Mor78 W hμ hκ X p seq ρ) :
    comp (comp f g) h = comp f (comp g h) := by
  cases f with
  | idm => rfl
  | junk => cases g <;> cases h <;> rfl
  | arr s1 t1 f =>
    cases g with
    | idm => cases h <;> rfl
    | junk => cases h <;> rfl
    | arr s2 t2 g =>
      cases h with
      | idm =>
        simp only [comp]
        split_ifs <;> rfl
      | junk =>
        simp only [comp]
        split_ifs <;> rfl
      | arr s3 t3 h =>
        by_cases h1 : t1 = s2
        · subst h1
          by_cases h2 : t2 = s3
          · subst h2
            rw [comp_arr_arr, comp_arr_arr, comp_arr_arr, comp_arr_arr,
              General.StageArr78.comp_assoc]
          · simp [comp, h2]
        · by_cases h2 : t2 = s3
          · subst h2
            simp [comp, h1]
          · simp [comp, h1, h2]

theorem arr_comp {s t : General.Stage78 W hμ hκ X p seq ρ} :
    ∀ {x y : General.Mor78 W hμ hκ X p seq ρ} {w}, x.Arr s t → y.Arr t w → (comp x y).Arr s w
  | .idm, y, w, hx, hy => by subst hx; exact hy
  | .arr _ _ _, .idm, w, hx, hy => by subst hy; exact hx
  | .arr _ _ _, .arr _ _ _, w, hx, hy => by
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, rfl⟩ := hy
      rw [comp_arr_arr]; exact ⟨rfl, rfl⟩
  | .arr _ _ _, .junk, _, _, hy => hy.elim
  | .junk, _, _, hx, _ => hx.elim

theorem eval_congr {s t : General.Stage78 W hμ hκ X p seq ρ} {x y : General.Mor78 W hμ hκ X p seq ρ}
    (hxy : x = y) (hx : x.Arr s t) (hy : y.Arr s t) : eval x hx = eval y hy := by
  subst hxy; rfl

theorem eval_comp {s t : General.Stage78 W hμ hκ X p seq ρ} :
    ∀ {x y : General.Mor78 W hμ hκ X p seq ρ} {w} (hx : x.Arr s t) (hy : y.Arr t w)
      (hxy : (comp x y).Arr s w), eval (comp x y) hxy = (eval x hx).comp (eval y hy)
  | .idm, y, w, hx, hy, hxy => by
      subst hx; exact (General.StageArr78.refl_comp _).symm
  | .arr _ _ _, .idm, w, hx, hy, hxy => by
      subst hy; exact (General.StageArr78.comp_refl _).symm
  | .arr _ _ _, .arr _ _ _, w, hx, hy, hxy => by
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, rfl⟩ := hy
      exact (eval_congr (comp_arr_arr _ _) hxy ⟨rfl, rfl⟩).trans rfl
  | .arr _ _ _, .junk, _, _, hy, _ => hy.elim
  | .junk, _, _, hx, _, _ => hx.elim

/-- Post-composing step data with a step. -/
theorem comp_arr {s t u : General.Stage78 W hμ hκ X p seq ρ} (g : General.StageArr78 t u) :
    ∀ {x : General.Mor78 W hμ hκ X p seq ρ} (hx : x.Arr s t),
      comp x (.arr t u g) = .arr s u ((eval x hx).comp g)
  | .idm, hx => by
      subst hx
      exact congrArg (General.Mor78.arr s u) (General.StageArr78.refl_comp g).symm
  | .arr _ _ _, hx => by obtain ⟨rfl, rfl⟩ := hx; rw [comp_arr_arr]; rfl
  | .junk, hx => hx.elim

end General.Mor78

/-- Every stage index has an immediate successor (`ρ⁺` is a limit ordinal). -/
theorem General.infra_78s_eb_covBy (hρ : ℵ₀ ≤ ρ) (i : (Order.succ ρ).ord.ToType) : ∃ k, i ⋖ k := by
  apply exists_covBy_of_wellFoundedLT
  intro hmax
  have hlim := Cardinal.isSuccLimit_ord (hρ.trans (Order.le_succ ρ))
  have h1 : Order.succ (Ordinal.ToType.toOrd i).val < (Order.succ ρ).ord :=
    hlim.succ_lt (Ordinal.ToType.toOrd i).property
  let b : (Order.succ ρ).ord.ToType := Ordinal.ToType.mk ⟨_, h1⟩
  have hib : Ordinal.ToType.mk (Ordinal.ToType.toOrd i) < b :=
    Ordinal.ToType.mk.lt_iff_lt.2 (Order.lt_succ (Ordinal.ToType.toOrd i).val)
  rw [Ordinal.ToType.mk.apply_symm_apply] at hib
  exact (not_le.2 hib) (hmax hib.le)

/-- The chain of stages read off restricted step data satisfying the chain laws. -/
noncomputable def General.chainOf78 {k : (Order.succ ρ).ord.ToType}
    (cf : Set.Iio k → General.Stage78 W hμ hκ X p seq ρ)
    (mf : Set.Iio k → Set.Iio k → General.Mor78 W hμ hκ X p seq ρ)
    (hA : ∀ i j, i ≤ j → (mf i j).Arr (cf i) (cf j))
    (hC : ∀ i j l, i ≤ j → j ≤ l → mf i l = General.Mor78.comp (mf i j) (mf j l)) :
    General.StageChain78 W hμ hκ X p seq ρ {a // a < k} where
  st a := cf ⟨a.val, a.property⟩
  arr a b h := (mf ⟨a.val, a.property⟩ ⟨b.val, b.property⟩).eval (hA _ _ h)
  compX a b c h1 h2 := (congrArg General.StageArr78.fX
    ((General.Mor78.eval_congr (hC ⟨a.val, a.property⟩ ⟨b.val, b.property⟩
      ⟨c.val, c.property⟩ h1 h2) _
      (General.Mor78.arr_comp (hA _ _ h1) (hA _ _ h2))).trans
      (General.Mor78.eval_comp (hA _ _ h1) (hA _ _ h2) _))).symm
  compY a b c h1 h2 := (congrArg General.StageArr78.fY
    ((General.Mor78.eval_congr (hC ⟨a.val, a.property⟩ ⟨b.val, b.property⟩
      ⟨c.val, c.property⟩ h1 h2) _
      (General.Mor78.arr_comp (hA _ _ h1) (hA _ _ h2))).trans
      (General.Mor78.eval_comp (hA _ _ h1) (hA _ _ h2) _))).symm

/-- The successor operator of the engine: a chosen instance of `Succ`. -/
noncomputable def General.sop78
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    (hsucc : ∀ s, ∃ t, ∃ f : General.StageArr78 s t, Succ s t f) (_ : (Order.succ ρ).ord.ToType)
    (s : General.Stage78 W hμ hκ X p seq ρ) :
    General.Stage78 W hμ hκ X p seq ρ × General.Mor78 W hμ hκ X p seq ρ :=
  (Classical.choose (hsucc s),
    .arr s _ (Classical.choose (Classical.choose_spec (hsucc s))))

open Classical in
/-- The limit operator of the engine: a chosen union ("At limits use the working scheme's unions").
-/
noncomputable def General.lop78 (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g)
    (k : (Order.succ ρ).ord.ToType) (cf : Set.Iio k → General.Stage78 W hμ hκ X p seq ρ)
    (mf : Set.Iio k → Set.Iio k → General.Mor78 W hμ hκ X p seq ρ) :
    General.Stage78 W hμ hκ X p seq ρ × (Set.Iio k → General.Mor78 W hμ hκ X p seq ρ) :=
  if h : Order.IsSuccLimit k ∧ (∀ i j, i ≤ j → (mf i j).Arr (cf i) (cf j)) ∧
      (∀ i j l, i ≤ j → j ≤ l → mf i l = General.Mor78.comp (mf i j) (mf j l)) then
    (Classical.choose (hlim k h.1 (General.chainOf78 cf mf h.2.1 h.2.2)),
      fun j => .arr (cf j) _
        (Classical.choose (Classical.choose_spec (hlim k h.1 (General.chainOf78 cf mf h.2.1 h.2.2)))
          ⟨j.val, j.property⟩))
  else (s0, fun _ => .junk)

theorem General.lop78_spec (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g)
    {k : (Order.succ ρ).ord.ToType} (hk : Order.IsSuccLimit k)
    (cf : Set.Iio k → General.Stage78 W hμ hκ X p seq ρ)
    (mf : Set.Iio k → Set.Iio k → General.Mor78 W hμ hκ X p seq ρ)
    (hA : ∀ i j, i ≤ j → (mf i j).Arr (cf i) (cf j))
    (hC : ∀ i j l, i ≤ j → j ≤ l → mf i l = General.Mor78.comp (mf i j) (mf j l)) :
    ∃ u, ∃ g : ∀ a, General.StageArr78 ((General.chainOf78 cf mf hA hC).st a) u,
      General.IsUnion78 (General.chainOf78 cf mf hA hC) u g ∧
      General.lop78 s0 hlim k cf mf = (u, fun j => .arr (cf j) u (g ⟨j.val, j.property⟩)) := by
  unfold General.lop78
  split_ifs with h
  · exact ⟨_, _, Classical.choose_spec (Classical.choose_spec
      (hlim k h.1 (General.chainOf78 cf mf h.2.1 h.2.2))), rfl⟩
  · exact absurd ⟨hk, hA, hC⟩ h

theorem General.Mor78.succ_transport
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    {s t t' : General.Stage78 W hμ hκ X p seq ρ} (f : General.StageArr78 s t)
    (x : General.Mor78 W hμ hκ X p seq ρ) (hx : x.Arr s t') (ht : t' = t) (hxe : x = .arr s t f)
    (h : Succ s t f) : Succ s t' (x.eval hx) := by
  subst ht; subst hxe; exact h

theorem General.Mor78.union_transport {k : (Order.succ ρ).ord.ToType}
    (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k})
      (u : General.Stage78 W hμ hκ X p seq ρ)
    (g : ∀ a, General.StageArr78 (C.st a) u) (hU : General.IsUnion78 C u g)
    (t : General.Stage78 W hμ hκ X p seq ρ) (x : {a // a < k} → General.Mor78 W hμ hκ X p seq ρ)
    (hx : ∀ a, (x a).Arr (C.st a) t) (ht : t = u) (hxa : ∀ a, x a = .arr (C.st a) u (g a)) :
    General.IsUnion78 C t (fun a => (x a).eval (hx a)) := by
  subst ht
  have : (fun a => (x a).eval (hx a)) = g :=
    funext fun a => General.Mor78.eval_congr (hxa a) (hx a) ⟨rfl, rfl⟩
  rw [this]; exact hU

/-- **The engine.** A seed stage, a successor operator and unions at limit stages give a matrix
  whose
every successor step is an instance of the operator. -/
theorem infra_78s_eb_engine (hρ : ℵ₀ ≤ ρ) (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    (hsucc : ∀ s, ∃ t, ∃ f : General.StageArr78 s t, Succ s t f)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g) :
    ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
      (∀ (i k : (Order.succ ρ).ord.ToType) (hk : i ⋖ k),
        Succ (M.stage i) (M.stage k) (M.arr i k hk.le)) ∧
      ∀ i : (Order.succ ρ).ord.ToType, ∃ k, i ⋖ k := by
  classical
  have hE := infra_78_coherent_chain_engine s0 General.Mor78.idm General.Mor78.comp
    (General.sop78 Succ hsucc) (General.lop78 s0 hlim)
    (fun s t x => General.Mor78.Arr s t x) (fun s => rfl)
    (fun hf hg => General.Mor78.arr_comp hf hg)
    General.Mor78.comp_idm General.Mor78.comp_assoc' (fun β s => ⟨rfl, rfl⟩)
    (by
      intro k hmin hs cf mf hA hI hC
      have hk : Order.IsSuccLimit k := ⟨hmin, fun b hb => hs ⟨b, hb⟩⟩
      obtain ⟨u, g, hU, hl⟩ := General.lop78_spec s0 hlim hk cf mf hA hC
      rw [hl]
      refine ⟨fun j => ⟨rfl, rfl⟩, fun i j hij => ?_⟩
      change General.Mor78.comp (mf i j) (.arr (cf j) u (g ⟨j.val, j.property⟩)) =
        .arr (cf i) u (g ⟨i.val, i.property⟩)
      refine (General.Mor78.comp_arr (t := cf j) (g ⟨j.val, j.property⟩) (hA i j hij)).trans ?_
      congr 1
      exact General.StageArr78.ext' (hU.1 ⟨i.val, i.property⟩ ⟨j.val, j.property⟩ hij)
        (hU.2.1 ⟨i.val, i.property⟩ ⟨j.val,
        j.property⟩ hij))
  obtain ⟨law1, law2, law3⟩ := hE
  set c := infra78EngineObj s0 General.Mor78.idm General.Mor78.comp
    (General.sop78 Succ hsucc) (General.lop78 s0 hlim) with hc
  set m := infra78EngineMap s0 General.Mor78.idm General.Mor78.comp
    (General.sop78 Succ hsucc) (General.lop78 s0 hlim) with hm
  have F2 : ∀ i k (hk : i ⋖ k), Succ (c i) (c k) ((m i k).eval (law1 i k hk.le)) := by
    intro i k hk
    obtain ⟨hck, hmk⟩ := infra_78_engine_succ_eq s0 General.Mor78.idm General.Mor78.comp
      (General.sop78 Succ hsucc) (General.lop78 s0 hlim) hk
    refine General.Mor78.succ_transport Succ _ _ _ hck ?_
      (Classical.choose_spec (Classical.choose_spec (hsucc (c i))))
    refine (hmk i).trans ?_
    simp only [hk.lt, ↓reduceIte]
    change General.Mor78.comp (m i i) _ = _
    rw [law2]; rfl
  have F3 : ∀ i (hi : Order.IsSuccLimit i), General.IsUnion78
      (General.chainOf78 (k := i) (fun j => c j.val) (fun a b => m a.val b.val)
        (fun a b h => law1 a.val b.val h) (fun a b l h1 h2 => law3 a.val b.val l.val h1 h2))
      (c i) (fun a => (m a.val i).eval (law1 a.val i a.property.le)) := by
    intro i hi
    obtain ⟨hci, hmi⟩ := infra_78_engine_lim_eq s0 General.Mor78.idm General.Mor78.comp
      (General.sop78 Succ hsucc) (General.lop78 s0 hlim) hi.not_isMin
      (fun ⟨β, hβ⟩ => hi.isSuccPrelimit β hβ)
    obtain ⟨u, g, hU, hl⟩ :=
      General.lop78_spec s0 hlim hi (fun j => c j.val) (fun a b => m a.val b.val)
      (fun a b h => law1 a.val b.val h) (fun a b l h1 h2 => law3 a.val b.val l.val h1 h2)
    refine General.Mor78.union_transport _ u g hU (c i) (fun a => m a.val i)
      (fun a => law1 a.val i a.property.le) ?_ ?_
    · exact hci.trans (congrArg Prod.fst hl)
    · intro a
      refine (hmi a.val).trans ?_
      simp only [a.property, ↓reduceDIte]
      change (General.lop78 s0 hlim i (fun j => c j.val) (fun a b => m a.val b.val)).2
        ⟨a.val, a.property⟩ = _
      rw [hl]; rfl
  refine ⟨{
    Xs := fun i => (c i).Xo
    Ys := fun i => (c i).Yo
    stX := fun i k h => ((m i k).eval (law1 i k h)).fX
    stY := fun i k h => ((m i k).eval (law1 i k h)).fY
    stX_arrow := fun i k h => ((m i k).eval (law1 i k h)).hfX
    stY_arrow := fun i k h => ((m i k).eval (law1 i k h)).hfY
    stX_id := fun i => congrArg General.StageArr78.fX
      (General.Mor78.eval_congr (law2 i) (law1 i i le_rfl) (rfl : (c i) = (c i)))
    stY_id := fun i => congrArg General.StageArr78.fY
      (General.Mor78.eval_congr (law2 i) (law1 i i le_rfl) (rfl : (c i) = (c i)))
    stX_comp := fun i k l h1 h2 => (congrArg General.StageArr78.fX
      ((General.Mor78.eval_congr (law3 i k l h1 h2) _
        (General.Mor78.arr_comp (law1 i k h1) (law1 k l h2))).trans
        (General.Mor78.eval_comp (law1 i k h1) (law1 k l h2) _))).symm
    stY_comp := fun i k l h1 h2 => (congrArg General.StageArr78.fY
      ((General.Mor78.eval_congr (law3 i k l h1 h2) _
        (General.Mor78.arr_comp (law1 i k h1) (law1 k l h2))).trans
        (General.Mor78.eval_comp (law1 i k h1) (law1 k l h2) _))).symm
    j := fun i => (c i).j
    j_arrow := fun i => (c i).j_arrow
    j_sq := fun i k h => ((m i k).eval (law1 i k h)).sq
    ι := fun i => (c i).ι
    ι_arrow := fun i => (c i).ι_arrow
    ι_comp := fun i k h => ((m i k).eval (law1 i k h)).ι_comp
    b := fun i => (c i).b
    b_comp := fun i k h => ((m i k).eval (law1 i k h)).b_comp
    R := fun i => (c i).R
    Sb := fun i => (c i).Sb
    R_card := fun i => (c i).R_card
    S_card := fun i => (c i).S_card
    R_mono := fun i k h => ((m i k).eval (law1 i k h)).R_mono
    S_mono := fun i k h => ((m i k).eval (law1 i k h)).S_mono
    R_sub_S := fun i => (c i).R_sub_S
    anchors := fun i => (c i).anchors
    b_mem := fun i => (c i).b_mem
    contX := fun i hi x => by
      obtain ⟨a, y, hy⟩ := (F3 i hi).2.2.1 x
      exact ⟨a.val, a.property, y, hy⟩
    contY := fun i hi x => by
      obtain ⟨a, y, hy⟩ := (F3 i hi).2.2.2.1 x
      exact ⟨a.val, a.property, y, hy⟩
    R_cont := fun i hi x hx => by
      obtain ⟨a, y, hyR, hy⟩ := (F3 i hi).2.2.2.2.1 x hx
      exact ⟨a.val, a.property, y, hyR, hy⟩
    S_cont := fun i hi x hx => by
      obtain ⟨a, y, hyR, hy⟩ := (F3 i hi).2.2.2.2.2 x hx
      exact ⟨a.val, a.property, y, hyR, hy⟩
    mark_type := fun i => (c i).mark_type
    inv5 := fun i => (c i).inv5 }, fun i k hk => F2 i k hk, General.infra_78s_eb_covBy hρ⟩

/-! ### Successor clauses (stage form; used by `infra_78s_eb_succ` and its pieces) -/

/-- Successor bookkeeping, pairs, for one step `s → t` (stage form of `Matrix78.BkSucc1`). -/
def General.BkS178 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  ∀ (A0 : Set (Occurrence K S (W.asSystem hκ s.Xo))) (B0 : Set (Occurrence K S (W.asSystem hκ
    s.Yo))),
    A0 ⊆ s.R → B0 ⊆ s.Sb → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ t.Xo))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ t.Yo))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := t.Xo) fa ∧ W.permitted (X := V) (Y := t.Yo) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa t.j ∧
      f.fX.mapOcc '' A0 ⊆ Set.range fa.mapOcc ∧ f.fY.mapOcc '' B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ t.R ∧ Set.range fv.mapOcc ⊆ t.Sb

/-- Successor bookkeeping, copies, for one step `s → t` (stage form of `Matrix78.BkSucc2`). -/
def General.BkS278 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ → (∀ a, d a ∈ s.Sb) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ t.Xo)),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ l a, fam l a ∈ t.R) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ t.Xo)), #ι < μ →
        #{l : κI // ¬ W.DiagramEq (X := t.Yo) (Y := t.Xo)
          (typeJoint (p := asTuple t.j t.j_arrow (f.fY.mapOcc ∘ d)) Z)
          (seqJoint (fam l) Z)} ≤ #ι + ℵ₀

/-- The successor dichotomy for one step `s → t` (stage form of `Matrix78.Dich`). -/
def General.DichS78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  (∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧ (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _)) →
    ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧ (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _) ∧
      ¬ General.IsTiedFree f.fX
        ((asTuple t.j t.j_arrow (f.fY.mapOcc ∘ seqJoint s.b d)).restrict f.fX f.hfX)
        (asTuple t.j t.j_arrow (f.fY.mapOcc ∘ seqJoint s.b d)) (Equiv.refl _)

end
end AEC
