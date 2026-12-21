/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StChain
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7LocalProduct
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedLocalCharacter
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma711Limit
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedTiedLift

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:351-364
- step: local character for tp(Z/A_θ), then the product identities of Proposition 6.12.
- excerpt: Since cf(θ) \textgreater{} \textbar Z\textbar, local character applies to $
  tp(Z/A_{θ}).$ It is free from some $ A_{i}.$ For a later j \textless{} θ, its restriction to $
  A_{j+1}$ is free over $ A_{j},$ so Z and $ x_{j}$ have product over $ A_{j}.$ The type of $
  x_{j}$ over $ A_{j}$ is free from $ M_{0}.$ The base-change identity in Proposition 6.12
  therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z)
  is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
- note (restated Dec 13, fidelity): the earlier form assumed `Z ⊆ A_θ` and only used regularity
  of `θ`. The paper places `Z` in the section `N` and applies local character to `tp(Z/A_θ)`;
  this is now what is proved. Tied local character (`infra_78_tied_local`, Proposition 6.13) on
  the stages below the top of the witnessing chain of `infra_10_7_st_chain` (cofinality `θ >
  |Z|`) gives a stage `S0` from which `tp(Z/A_θ)` is free. For a block `j` beyond that stage,
  each point of `x_j` is outside its stage (Lemma 10.1 for the free mark), and
  `infra_10_7_local_product` identifies `(x_j, Z)` over `S0` with `Z` followed by a fresh
  product of copies of `p₀` over a λ₀-model containing `M₀` and `Z`. The identification is
  amalgamated with `B` over the section (`infra_78_tuple_amalgam_large_categorical`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Products of copies of `p₀` over a λ₀-model are preserved by strong maps of the host. -/
theorem IsProductOverModel.map {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) {A Q N' : Model K.τ}
    {fa : Language.Embedding K.τ D.M0.carrier A.carrier}
    {e : Language.Embedding K.τ A.carrier Q.carrier} {w : List Q.carrier}
    (hw : IsProductOverModel D fa e w) (ψ : Language.Embedding K.τ Q.carrier N'.carrier)
    (hψ : K.Strong ψ) (hQ : K.Mem Q) (hN' : K.Mem N') (hfa : K.Strong fa) (he : K.Strong e) :
    IsProductOverModel D fa (ψ.comp e) (w.map ψ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (D.realizes_strong hD (e.comp fa) ψ hQ hN' (K.strong_trans _ _ hfa he) hψ y).mpr
      (hw.1 y hy)
  · intro i
    have hi : i.val < w.length := i.2.trans_eq (List.length_map _)
    obtain ⟨M', k, b, hM', hk, hb, hMc, hkb, hprev, hout⟩ := hw.2 ⟨i.val, hi⟩
    refine ⟨M', ψ.comp k, b, hM', K.strong_trans _ _ hk hψ, hb, hMc,
      fun z => congrArg ψ (hkb z), ?_, ?_⟩
    · intro j hj
      have hjw : j.val < w.length := j.2.trans_eq (List.length_map _)
      obtain ⟨y, hy⟩ := hprev ⟨j.val, hjw⟩ (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hj))
      refine ⟨y, ?_⟩
      change ψ (k y) = (w.map ψ).get j
      rw [hy]
      simp
    · intro y hy
      apply hout y
      apply ψ.injective
      have : ψ (k y) = (w.map ψ).get i := hy
      rw [this]
      simp

private theorem belowTop_notCovBy {θ : Cardinal.{u}} [NoMaxOrder θ.ord.ToType]
    {n : ℕ} (hn : 0 < n) (i : WithTop (stIdx θ n)) : ¬ i ⋖ ⊤ := by
  intro hi
  obtain ⟨p, rfl⟩ := WithTop.ne_top_iff_exists.mp hi.lt.ne
  obtain ⟨a', ha'⟩ := exists_gt (ofLex (p : stIdx θ n)).1
  let q : stIdx θ n := (toLex (a', (⟨0, hn⟩ : Fin n)) : stIdx θ n)
  have hpq : p < q := Prod.Lex.lt_iff.mpr (Or.inl ha')
  exact hi.2 (WithTop.coe_lt_coe.mpr hpq) (WithTop.coe_lt_top q)

private theorem belowTop_cofinality {θ : Cardinal.{u}} (hθ : θ.IsRegular) {n : ℕ} (hn : 0 < n) :
    θ ≤ (Ordinal.type (fun a b : {i : WithTop (stIdx θ n) // i < ⊤} => a < b)).cof := by
  rw [Ordinal.cof_type]
  rw [Order.le_cof_iff]
  intro S hS
  have hsel : ∀ y : S, ∃ p : stIdx θ n, (p : WithTop (stIdx θ n)) = y.1.1 := fun y =>
    WithTop.ne_top_iff_exists.mp y.1.2.ne
  choose F hF using hsel
  have hcofin : IsCofinal (Set.range fun y : S => (ofLex (F y : stIdx θ n)).1) := by
    intro a
    let qa : stIdx θ n := (toLex (a, (⟨0, hn⟩ : Fin n)) : stIdx θ n)
    let ea : {i : WithTop (stIdx θ n) // i < ⊤} :=
      ⟨(qa : WithTop (stIdx θ n)), WithTop.coe_lt_top _⟩
    obtain ⟨y, hyS, hle⟩ := hS ea
    refine ⟨_, ⟨⟨y, hyS⟩, rfl⟩, ?_⟩
    have h1 : (qa : WithTop (stIdx θ n)) ≤ (F ⟨y, hyS⟩ : WithTop (stIdx θ n)) :=
      le_of_le_of_eq (show (qa : WithTop (stIdx θ n)) ≤ y.1 from hle) (hF ⟨y, hyS⟩).symm
    have h2 : qa ≤ F ⟨y, hyS⟩ := WithTop.coe_le_coe.mp h1
    rcases Prod.Lex.le_iff.mp h2 with h3 | h3
    · exact h3.le
    · exact h3.1.le
  have hθc : θ = Order.cof θ.ord.ToType := ((Ordinal.cof_toType _).trans hθ.cof_ord).symm
  exact hθc.le.trans ((Order.cof_le hcofin).trans Cardinal.mk_range_le)

private theorem amalgam_over_section {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {D : MinimalData K} (hD0 : D.LamClosed) {Ns S' B : Model K.τ}
    (f : Language.Embedding K.τ Ns.carrier S'.carrier)
    (s : Language.Embedding K.τ Ns.carrier B.carrier)
    (hNs : K.Mem Ns) (hS' : K.Mem S') (hB : K.Mem B) (hf0 : K.Strong f) (hs : K.Strong s)
    (hNsc : Model.card Ns = D.lam0) (hS'c : Model.card S' = D.lam0)
    (hcard : D.lam0 ≤ Model.card B) (hcat : Categorical K (Model.card B)) :
    ∃ (Pm : Model K.τ) (r0 : Language.Embedding K.τ S'.carrier Pm.carrier)
      (r1 : Language.Embedding K.τ B.carrier Pm.carrier),
      K.Mem Pm ∧ K.Strong r0 ∧ K.Strong r1 ∧ ∀ x, r0 (f x) = r1 (s x) := by
  let P := singleModelDataOfCategorical K
  have h0 : ℵ₀ < D.lam0 := hD0.1
  obtain ⟨Pm, r0, r1, hPm, hr0, hr1, -, hr, -⟩ :=
    infra_78_tuple_amalgam_large_categorical (E := P.E) (D := P.D) (g := P.g) hD0.closedLevel
      (le_refl ℵ₀) h0 (α := PEmpty.{u + 1}) (by simp) Ns S' B f s
      PEmpty.elim PEmpty.elim hNs hS' hB hf0 hs hNsc hS'c hcard hcat (by
        intro β' _ ρ hρ0 hρ p hjoint h₀ h₁
        have hNt : P.D.t ρ ≤ Model.card Ns := (hD0.closedLevel.t_lt hρ0 hρ).le.trans hNsc.ge
        have a1 : P.D.same hjoint hNs hS' hNt h₀ (Sum.elim PEmpty.elim p)
            (Sum.elim PEmpty.elim (fun b => f (p b))) := by
          refine P.D.of_strong hjoint hNs hS' hNt h₀ _ _ f hρ0 hf0 ?_
          rintro (i | b)
          · exact i.elim
          · rfl
        have a2 : P.D.same hjoint hNs hB hNt h₁ (Sum.elim PEmpty.elim p)
            (Sum.elim PEmpty.elim (fun b => s (p b))) := by
          refine P.D.of_strong hjoint hNs hB hNt h₁ _ _ s hρ0 hs ?_
          rintro (i | b)
          · exact i.elim
          · rfl
        exact P.D.trans hjoint hS' hNs hB h₀ hNt h₁ _ _ _
          (P.D.symm hjoint hNs hS' hNt h₀ _ _ a1) a2)
  exact ⟨Pm, r0, r1, hPm, hr0, hr1, hr⟩

/-- **A copy has product with the test (local character and Proposition 6.12).** For the
witnessing chain of `infra_10_7_st_chain`, some copy `x_j` is a product of copies of `p₀` over a
λ₀-model containing `M₀` and `Z`. -/
theorem infra_10_7_st_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (hcat : Categorical K (Model.card B.M))
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier) (n : ℕ)
    (hlen : ∀ i, (x i).length = n)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x))
    (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (xN : θ.ord.ToType → List Ns.carrier) (hNs : K.Mem Ns) (hfs : K.Strong fs)
    (hNsc : Model.card Ns = D.lam0) (d : Ns.carrier)
    (hs : K.Strong s) (hsc : ∀ m, s (fs m) = B.copy m) (hsZ : ∀ z, ∃ y, s y = Z z)
    (hxN : ∀ i, (xN i).map s = x i)
    (C : TiedListWitnessingChain
      (ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d))) :
    ∃ j, HasProductWithOverM0 D B (Language.Embedding.refl K.τ B.M.carrier) (x j) Z := by
  classical
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hθinf : ℵ₀ ≤ θ := hθ.aleph0_le
  have hne : Nonempty θ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le hθinf).ne'
  have hnomax : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθinf
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no points: the section itself is the base
    obtain ⟨j⟩ := hne
    have hxj : x j = [] := List.length_eq_zero_iff.mp ((hlen j).trans hn)
    refine ⟨j, B.M, Language.Embedding.refl K.τ B.M.carrier, Ns, fs, s, hB,
      K.strong_refl _ hB, hNs, hfs, hs, hNsc, fun m => hsc m, fun z => hsZ z, ?_⟩
    rw [hxj]
    exact ⟨fun y hy => (List.not_mem_nil hy).elim, fun i => i.elim0⟩
  -- the chain data
  let L := ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)
  let eN := SMObject.ofModelEquiv Ns hNs hNsc
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hNs
  let T : SMObject K D.lam0 := C.top
  let gT : Language.Embedding K.τ Ns.carrier T.model.carrier :=
    (C.listToTop.onVertex PUnit.unit).comp eN.toEmbedding
  have hgT : K.Strong gT := K.strong_trans _ _ heN (C.listToTop.onVertex_strong PUnit.unit)
  have hlenN : ∀ i, (xN i).length = n := fun i => by
    have := congrArg List.length (hxN i)
    rw [List.length_map] at this
    exact this.trans (hlen i)
  have hrealN : ∀ p : stIdx θ n, D.realizes Ns fs (stPt xN d p) := fun p =>
    (D.singleton Ns fs _).mp (by
      simpa using infra_10_7_st_points_product D hD B θ x n hlen hind Ns s fs hNs hs hfs hNsc hsc
        xN hxN d [p] (List.nodup_singleton p))
  let PT : stIdx θ n → T.model.carrier := fun p => gT (stPt xN d p)
  have hrealT : ∀ p, D.realizes T.model (gT.comp fs) (PT p) := fun p =>
    (D.realizes_strong hD fs gT hNs T.mem hfs hgT _).mpr (hrealN p)
  -- the copy of `M₀` through the stages
  have hinto : ∀ (t : WithTop L.δ) (m : D.M0.carrier),
      C.toTop.onVertex PUnit.unit ((C.step (le_top : t ≤ ⊤)).onVertex PUnit.unit
        ((C.into t).onVertex PUnit.unit (M0equiv K D m))) = gT (fs m) := by
    intro t m
    have h1 := DFunLike.congr_fun (C.into_step (le_top : t ≤ ⊤) PUnit.unit) (M0equiv K D m)
    have h2 := DFunLike.congr_fun (C.comm_A PUnit.unit) (M0equiv K D m)
    have h3 : L.incl.onVertex PUnit.unit (M0equiv K D m) = eN (fs m) :=
      codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
    exact (congrArg (C.toTop.onVertex PUnit.unit) h1).trans
      (h2.trans (congrArg (C.listToTop.onVertex PUnit.unit) h3))
  -- marks are the points
  have hmarkTop : ∀ p : L.δ,
      C.toTop.onVertex PUnit.unit (C.mark p ⊤ (WithTop.coe_lt_top p) PUnit.unit).2 = PT p := by
    intro p
    have h := C.mark_spec p PUnit.unit
    exact congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hμ T) => o.2) h
  have hmark : ∀ (p : L.δ) (t : WithTop L.δ) (h : (p : WithTop L.δ) < t),
      C.toTop.onVertex PUnit.unit ((C.step (le_top : t ≤ ⊤)).onVertex PUnit.unit
        (C.mark p t h PUnit.unit).2) = PT p := by
    intro p t h
    have h1 := C.mark_step p h (le_top : t ≤ ⊤) PUnit.unit
    have h2 : (C.step (le_top : t ≤ ⊤)).onVertex PUnit.unit (C.mark p t h PUnit.unit).2 =
        (C.mark p ⊤ (WithTop.coe_lt_top p) PUnit.unit).2 :=
      congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.stage ⊤)) => o.2) h1
    rw [h2]
    exact hmarkTop p
  -- each point is outside its stage (Lemma 10.1 for the free mark)
  have hfreeout : ∀ (p : L.δ) (w : (C.stage (p : WithTop L.δ)).model.carrier),
      C.toTop.onVertex PUnit.unit ((C.step (le_top : (p : WithTop L.δ) ≤ ⊤)).onVertex PUnit.unit
        w) ≠ PT p := by
    intro p w hw
    let pT : TupleOver K oneVertexShape P.scheme hμ (C.stage (p : WithTop L.δ)) :=
      asTuple (C.step (le_top : (p : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
        (C.mark p ⊤ (WithTop.coe_lt_top p))
    let pR := pT.restrict (C.into (p : WithTop L.δ)) (C.into_arrow _)
    have hfreeM : General.IsTiedFreeMixed (C.into (p : WithTop L.δ)) pR pT (Equiv.refl _) :=
      fun seq {ι} Z Z0 h1 h2 h3 h4 => C.free p seq Z Z0 h1 h2 h3 h4
    have hpidx : #pR.idx ≤ ℵ₀ := by
      change #(PUnit.{u + 1}) ≤ ℵ₀
      exact Cardinal.mk_le_aleph0
    have hpn : ∀ (i : pR.idx) (y : ((P.scheme.asSystem hμ (M0obj K D)).obj (pR.val i).1).carrier),
        pR.incl.onVertex (pR.val i).1 y ≠ (pR.val i).2 := by
      intro i y hy
      obtain ⟨m, rfl⟩ := (M0equiv K D).surjective y
      have h1 : C.toTop.onVertex PUnit.unit
          ((C.step (le_top : (p : WithTop L.δ) ≤ ⊤)).onVertex PUnit.unit
            ((C.into (p : WithTop L.δ)).onVertex PUnit.unit (M0equiv K D m))) =
          C.toTop.onVertex PUnit.unit (C.mark p ⊤ (WithTop.coe_lt_top p) PUnit.unit).2 :=
        congrArg (C.toTop.onVertex PUnit.unit) hy
      rw [hinto, hmarkTop] at h1
      exact D.realizes_not_base hD fs hNs hfs (hrealN p) m (gT.injective h1)
    obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ (lamClosed_rec0 K D hD0)
      (Order.succ_le_of_lt h0) pR rfl hpidx (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
    have hout := infra_10_1_remaining P.scheme P.isWorkingPackage (C.into (p : WithTop L.δ))
      (C.into_arrow _) le_rfl pR pT (Equiv.refl _) ⟨Equiv.refl _⟩ hpn seq hlong ht hfreeM
      PUnit.unit w
    exact hout ((C.toTop.onVertex PUnit.unit).injective (hw.trans (hmarkTop p).symm))
  -- the top stage is a limit of the stages below it
  obtain ⟨j0⟩ := hne
  let q0 : L.δ := (toLex (j0, (⟨0, hn⟩ : Fin n)) : stIdx θ n)
  have hex : ∃ i : WithTop L.δ, i < ⊤ := ⟨(q0 : WithTop L.δ), WithTop.coe_lt_top _⟩
  let CC := infra711BelowChain C ⊤ (belowTop_notCovBy hn) hex
  -- the test over the top stage
  choose zN hzN using hsZ
  let zT : TupleOver K oneVertexShape P.scheme hμ (C.stage ⊤) :=
    ⟨D.lam0, hμ, T, C.toTop, trivial, β, fun t => T.occ (gT (zN t))⟩
  let σ : Cardinal.{u} := max ℵ₀ #β
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hβl : #β < D.lam0 := hZ.trans hθ0
  have hσl : σ < D.lam0 := max_lt h0 hβl
  have hcof : #zT.idx < CC.δ.cof := hZ.trans_le (belowTop_cofinality hθ hn)
  obtain ⟨i, hi, hfreeZ⟩ := infra_78_tied_local P σ hσ hμ (lamClosed_rec K D hD0 hσ hσl)
    (Order.succ_le_of_lt hσl) CC zT rfl (le_max_right _ _) hcof
  let ei := Ordinal.enum (α := {i : WithTop L.δ // i < ⊤}) (· < ·) ⟨i, hi⟩
  let s0 : WithTop L.δ := ei.1
  have hs0 : s0 < ⊤ := ei.2
  obtain ⟨p0, hp0⟩ := WithTop.ne_top_iff_exists.mp hs0.ne
  obtain ⟨j, hj⟩ := exists_gt (ofLex (p0 : stIdx θ n)).1
  let qk : Fin n → L.δ := fun k => (toLex (j, k) : stIdx θ n)
  have hs0q : ∀ k, s0 < ((qk k : L.δ) : WithTop L.δ) := by
    intro k
    rw [← hp0]
    exact WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inl hj))
  -- the data of `infra_10_7_local_product`
  let inclT : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (C.stage s0))
      (P.scheme.asSystem hμ T) := SystemArrow.comp (C.step hs0.le) C.toTop
  let c0 : Language.Embedding K.τ D.M0.carrier (C.stage s0).model.carrier :=
    ((C.into s0).onVertex PUnit.unit).comp (M0equiv K D).toEmbedding
  have hc0 : K.Strong c0 :=
    K.strong_trans _ _ (M0equiv_strong K D) ((C.into s0).onVertex_strong PUnit.unit)
  have hinclc0 : ∀ m, inclT.onVertex PUnit.unit (c0 m) = gT (fs m) := fun m => hinto s0 m
  have hcT : (inclT.onVertex PUnit.unit).comp c0 = gT.comp fs := by
    ext m
    exact hinclc0 m
  let pt : ℕ → T.model.carrier := fun k => gT ((xN j).getD k d)
  have hreal : ∀ k, k < n → D.realizes T.model ((inclT.onVertex PUnit.unit).comp c0) (pt k) := by
    intro k hk
    rw [hcT]
    exact hrealT (qk ⟨k, hk⟩)
  have hstage : ∀ k, k < n → ∃ (Sk : SMObject K D.lam0)
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (C.stage s0))
        (P.scheme.asSystem hμ Sk))
      (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Sk) (P.scheme.asSystem hμ T)),
      (∀ y, g.onVertex PUnit.unit (f.onVertex PUnit.unit y) = inclT.onVertex PUnit.unit y) ∧
      (∀ i, i < k → ∃ w, g.onVertex PUnit.unit w = pt i) ∧
      ∀ w, g.onVertex PUnit.unit w ≠ pt k := by
    intro k hk
    refine ⟨C.stage ((qk ⟨k, hk⟩ : L.δ) : WithTop L.δ), C.step (hs0q ⟨k, hk⟩).le,
      SystemArrow.comp (C.step (le_top : ((qk ⟨k, hk⟩ : L.δ) : WithTop L.δ) ≤ ⊤)) C.toTop,
      ?_, ?_, ?_⟩
    · intro y
      exact congrArg (C.toTop.onVertex PUnit.unit)
        (DFunLike.congr_fun (C.step_comp (hs0q ⟨k, hk⟩).le le_top PUnit.unit) y)
    · intro i hik
      have hlt : ((qk ⟨i, hik.trans hk⟩ : L.δ) : WithTop L.δ) <
          ((qk ⟨k, hk⟩ : L.δ) : WithTop L.δ) :=
        WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Fin.mk_lt_mk.mpr hik⟩))
      exact ⟨_, hmark (qk ⟨i, hik.trans hk⟩) _ hlt⟩
    · intro w
      exact hfreeout (qk ⟨k, hk⟩) w
  have hUpt : ∀ k, k < n → ∃ w, C.toTop.onVertex PUnit.unit w = pt k := fun k hk =>
    ⟨_, hmarkTop (qk ⟨k, hk⟩)⟩
  obtain ⟨Q, e, w, W, φ1, φ2, hQ, hW, he, hφ1, hφ2, hQc, hwlen, hw, hS0, hZW, hptW⟩ :=
    infra_10_7_local_product K D hD hD0 hls0 (C.stage s0) T inclT c0 hc0 n pt hreal hstage β hβl
      (fun t => gT (zN t)) (C.stage ⊤) (C.step hs0.le) C.toTop (fun y => rfl) hUpt hfreeZ
  -- a λ₀-section of the amalgam, and its amalgam with `B` over the section `Ns`
  obtain ⟨S', s', g1, g2, hS', hs', hg1, hg2, hS'c, hsg1, hsg2⟩ :=
    exists_section_two K D.lam0 hls0 h0.le hW φ1 φ2 hφ1 hφ2 T.card hQc
  have hf0 : K.Strong (g1.comp gT) := K.strong_trans _ _ hgT hg1
  obtain ⟨Pm, r0, r1, hPm, hr0, hr1, hr⟩ :=
    amalgam_over_section hD0 (g1.comp gT) s hNs hS' hB hf0 hs hNsc hS'c hcard.le hcat
  have I1 : ∀ y, g1 (inclT.onVertex PUnit.unit y) = g2 (e (inclT.onVertex PUnit.unit y)) :=
    fun y => s'.injective ((hsg1 _).trans ((hS0 y).trans (hsg2 _).symm))
  have I2 : ∀ t, g1 (gT (zN t)) = g2 (e (gT (zN t))) :=
    fun t => s'.injective ((hsg1 _).trans ((hZW t).trans (hsg2 _).symm))
  have I3 : ∀ (k : ℕ) (hk : k < w.length), g1 (pt k) = g2 (w[k]) :=
    fun k hk => s'.injective ((hsg1 _).trans ((hptW k hk).trans (hsg2 _).symm))
  let ψ : Language.Embedding K.τ Q.carrier Pm.carrier := r0.comp g2
  have hψ : K.Strong ψ := K.strong_trans _ _ hg2 hr0
  have hfa : K.Strong (gT.comp fs) := K.strong_trans _ _ hfs hgT
  refine ⟨j, Pm, r1, T.model, gT.comp fs, ψ.comp e, hPm, hr1, T.mem, hfa,
    K.strong_trans _ _ he hψ, T.card, ?_, ?_, ?_⟩
  · intro m
    change r0 (g2 (e (gT (fs m)))) = r1 (B.copy m)
    have e1 : g1 (gT (fs m)) = g2 (e (gT (fs m))) :=
      (congrArg g1 (hinclc0 m)).symm.trans
        ((I1 (c0 m)).trans (congrArg (fun y => g2 (e y)) (hinclc0 m)))
    exact (congrArg r0 e1.symm).trans ((hr (fs m)).trans (congrArg r1 (hsc m)))
  · intro z
    refine ⟨gT (zN z), ?_⟩
    change r0 (g2 (e (gT (zN z)))) = r1 (Z z)
    exact (congrArg r0 (I2 z).symm).trans ((hr (zN z)).trans (congrArg r1 (hzN z)))
  · have hmap : (x j).map r1 = w.map ψ := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, hlen j, hwlen]
      · intro k h1 h2
        rw [List.length_map] at h1 h2
        have hkN : k < (xN j).length := by rw [hlenN j, ← hlen j]; exact h1
        rw [List.getElem_map, List.getElem_map]
        have hxk : (x j)[k] = s ((xN j)[k]) := by
          have := hxN j
          simp only [← this, List.getElem_map]
        have hptk : pt k = gT ((xN j)[k]) := congrArg gT ((List.getElem_eq_getD (h := hkN) _).symm)
        change r1 ((x j)[k]) = r0 (g2 (w[k]))
        exact (congrArg r1 hxk).trans ((hr _).symm.trans
          (congrArg r0 ((congrArg g1 hptk.symm).trans (I3 k h2))))
    rw [hmap]
    have hw' : IsProductOverModel D (gT.comp fs) e w := hcT ▸ hw
    exact hw'.map hD ψ hψ hQ hPm hfa he

end
end AEC
