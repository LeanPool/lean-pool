/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.MemberOrthogonality
public import LeanPool.GeneralizedRiemannHypothesis.New.Rows.Separation

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Each ratio of Hecke values repays one direction. At the chosen twists, with valuations bounded
by test forms and class group characters, the inverse of a ratio of twisted to untwisted Hecke
L-values has height at most a small error minus the cost of one direction of a lift, so the product
of about k such ratios has height at most a small error minus k·`Data.dirCost`. Norms of lifts of
Hecke characters as
L-values, their divisibility via congruences and divisibility at inert primes are known. Related
work: Prasanna, Integrality of a ratio of Petersson norms, 2006; Coates–Liang–Sujatha,
Tate–Shafarevich group for elliptic curves with CM II, 2010 (after Katz, 1977); Y.-S. Lee, Hida
family of theta lift from U(1) to definite U(2), 2024.

This file: Inverse ratio of twisted Hecke values has height repaying one direction; product
version. -/

@[expose] public section

namespace GRH

open AutChar DoubleCoset Finset Fintype IsUltrametricDist LValueData Matrix LevelPlaces
  QuotientGroup Real Submodule Data.Pair

variable {P} {D : Data P} {l : ℕ} [Fact l.Prime] {E κ n : Type} [Fintype n] {X :
  LValueData D.E n} {m}
  {q : D.Pair} {ϑ} {F : Gf D.E (Fin m) → X.auxPair.FormV} (H : q.IsFlat (Fin m)) {p q₂ q₃ : D.Pair}

open IsMulCommutative in
/-- Let K ⊂ U(1)(𝔸_f) contain the principal level at places w_i ∈ S, with trivial stabilisers, and n
the class number. Then for some z and some weight-zero χ tame on S, the class sum of
(χs)(gz), divided by n, is ι-adically at least as large as s(1). -/
lemma exists_twisted_classSum_ge [Field E] [CMType E] (w : κ → _) S (hS : ∀ i,
  w i ∈ S) (ι : ℂ →+* ℂ_[l]) (s : Gf E Unit → ℂ) {Γ K} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤
  K) [HasFiniteType Γ K] (a : ∀ g, classAut Γ K g = ⊥) : ∃ z, ∃ χ : tameChars S, ‖ι (s 1)‖ ≤ ‖ι
  (classSum Γ K (fun g ↦ χ.val.1.val (detFin 1 (g * z)) * s (g * z)) / classSum Γ K 1)‖ := by
  have c u i j : (scalarFin (E := E) Unit u).val.val i j = u := ite_eq_left rfl
  have := @ofFinite _ ‹HasFiniteType ..›.finite_classes; unfold classSum DoubleCoset.Quotient at *
  rw [show setoid Γ K = leftRel (Γ ⊔ K) by ext a; simp only [rel_iff, eq_comm, leftRel_apply,
    Γ.mem_sup, mul_left_comm a, eq_inv_mul_iff_mul_eq, mul_assoc]] at *
  choose χ k using fun ψ : AddChar (Additive _) ℂ ↦ (AutChar.exists_mem_tameChars
    (ψ.toMonoidHom.comp (map _ (Γ ⊔ K) ((scalarFin _).comp (Unitary.map ⟨.snd .., by
    simp⟩).toMonoidHom)
    (sup_le (fun _ ⟨_, h⟩ ↦ le_sup_of_le_left hΓ (mem_stdRatPoints_iff.2 fun _ _ ↦ ⟨_,
    (c ..).substr congr($(h).2)⟩)) fun _ h ↦ le_sup_of_le_right hK
      (mem_levelOf.2 ⟨mem_Kf.2 fun _ _ ↦
    (c ..).substr h.1, by
      ext
      simp only [MonoidHom.coe_comp, StarMonoidHom.coe_toMonoidHom, Function.comp_apply,
        Unitary.map_coe, Pi.one_apply, Units.val_one, one_apply_eq]
      exact congr(reduceAt _ ⟨$(c ..), _⟩).trans (h.2 _ (hS _))⟩))))).imp fun _ h g ↦
      (h (detFin 1 g)).trans (congrArg (ψ <|
    .ofMul ⟦·⟧) (by ext; simp [G.det, U.det, Gf.atPlace, c]; rfl : _ = g))
  refine ⟨(1 : _ ⧸ Γ ⊔ K).out⁻¹, (exists_norm_finsetSum_le ⊤ _).imp' χ fun _ ↦ (·.2.trans_eq' ?_)⟩
  conv => simp [a, ← map_sum, ← sum_div, sum_comm, ← sum_mul, AddChar.sum_apply_eq_ite, k]
  erw [mul_div_cancel_left₀]; simp

namespace Data

/-- Multiplicative pigeonhole: let G be a finite group, ι: ℂ → F a ring homomorphism to a normed
field, and V^|G| = ∏_χ a(χ)b(χ). Then every ψ in G is a product φχ with ‖ι V‖ ≤
‖ι(a(φ)b(χ))‖. -/
lemma exists_factorisation_le {G F} [Group G] [Fintype G] [NormedField F] (ι : ℂ →+* F) {a b :
  G → ℂ} {V} (e : V ^ card G = ∏ χ, a χ * b χ) ψ : ∃ φ χ, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ :=
  (exists_max_image _ _ univ_nonempty).elim fun χ h ↦ ⟨_, χ, div_mul_cancel ..,
  le_of_pow_le_pow_left₀ card_ne_zero (by bound) (((prod_le_prod₀ (by bound) h.2).trans_eq
  (prod_const _)).trans' (by simp [← norm_pow, ← map_pow, e, ← (Equiv.divLeft ψ).prod_comp a]))⟩

/-- For a pair q with c = ⌊m/2⌋: `Data.chosenGroupOrder` times the class sum over h of den·(∏_{w∈Q}
Nw)^{1−m}·⟨1, den·Ξ(h)⟩·F(h), with Ξ = `Data.Pair.trivialLift` and den = `Data.Pair.denomBound`. -/
noncomputable def Pair.xiSum ϑ (F : _ → X.auxPair.FormV) :=
  D.chosenGroupOrder • stdClassSum (lValueData H.2 ϑ).auxPair.levelGroup fun h ↦ (q.denomBound /
  ϑ.levelNorm ^ (m - 1) * gramForm 1 ((q.denomBound : ℂ) • trivialLift H.2 ϑ h)) • F h

lemma Pair.xiSum_mem [PadicPlace l] (hl : l.Coprime ϑ.levelNorm) {N : Submodule embValRing _} (h :
  ∀ h, F h ∈ N) : xiSum H ϑ F ∈ N := smul_classSum_mem N (D.card_classAut_dvd_chosenGroupOrder
  (H.2.1 ▸ D.nat_le_of_hasLogBound) levelOf_le_Kf) (N.smul_mem ⟨_, mul_mem
  (by simp [← NNReal.coe_le_coe, norm_natCast_le_one, hl.norm_natCast_eq_one, -Nat.cast_prod])
  (by simpa [trivialLift_apply, smul_sum] using sum_mem fun _ _ ↦ gramForm_mem_embValRing _ (by
  simp [weylGauge, weylRep, schur_eq_one, H]) (weylGauge_pointKernel_le_one (hl := hl) ..))⟩ <| h ·)

lemma Pair.smul_apply_xiSum g {A B} {L : _ →L⋆[ℂ] ℂ} (e : ∀ h i, L (F h) =
  B * (A * (lValueData H.2 ϑ).kernelForm g h i)) : ((stdClassSum (lValueData H.2 ϑ).chosenLevel 1 *
  P.vacuumScale D.s ^ m) • L) (xiSum H ϑ F) = B * intAlgPart H.2 ϑ * A := by
  have t := congr(star $(inner_trivialLift _ g (lValueData H.2 ϑ).trivialLift))
  conv at t =>
    simp [theta_eq_inner_kernelForm, mul_comm' _ g, ← twistedCentralOp_kernelForm,
      ← inner_twistedCentralOp, twistedCentralOp_trivialLift]
  conv =>
    simp [inner, LevelForm.innerAt_eq_stdClassSum, xiSum, intAlgPart, trivialLift, norm_smul,
      mul_pow,
      t, ← Complex.mul_conj', apply_eq_evalForm,
      map_classSum, ↓classSum_mul, mul_classSum, division_def, H.1, gramForm_apply, mul_sum,
      sum_mul,
      dot_mulVec_eq_sum_sum, -norm_pow]
  congr! 6
  rw [e]
  ring!

seal Finset.univ Finset.sum Finset.prod in
private lemma triple_xiSum_inner (H : q.IsFlat (Fin (2 * p.z - 20)))
    (H₂ : q₂.IsFlat (Fin 4)) (H₃ : q₃.IsFlat (Fin 4)) (ϑ : D.Twist)
    {j : ℕ} (hE : p.IsRankOne j)
    (F : Gf D.E (Fin (2 * p.z - 20)) → Gf D.E (Fin 4) → Gf D.E (Fin 4) →
      (lValueData hE.1 ϑ).auxPair.FormV)
    (coefficient : ℂ) (value : Gf D.E Unit → ℂ)
    (h : ∀ g h₂ i₂ h₃ i₃ h₁ i₁,
      innerSLFlip ℂ ((lValueData hE.1 ϑ).kernelForm g) (F h₁ h₂ h₃) =
      coefficient * (value g * (lValueData H₂.2 ϑ).kernelForm g h₂ i₂ *
        (lValueData H₃.2 Data.TameChar.one).kernelForm g h₃ i₃ *
        (lValueData H.2 Data.TameChar.one).kernelForm g h₁ i₁)) :
    ∀ g, inner ℂ
      (xiSum H₂ ϑ fun h₂ ↦ xiSum H₃ Data.TameChar.one fun h₃ ↦
        xiSum H Data.TameChar.one (F · h₂ h₃)) ((lValueData hE.1 ϑ).kernelForm g) *
      (stdClassSum (lValueData hE.1 ϑ).chosenLevel 1 ^ 3 * P.vacuumScale D.s ^ (2 * p.z - 20 + 8)) =
      coefficient * q.intAlgPart H.2 Data.TameChar.one *
        q₃.intAlgPart H₃.2 Data.TameChar.one * q₂.intAlgPart H₂.2 ϑ * value g := by
  intro g
  let X := lValueData hE.1 ϑ
  let u : D.TameChar := .one
  let A := lValueData H.2 u
  let B := lValueData H₃.2 u
  let C := lValueData H₂.2 ϑ
  let scaleA : ℂ := stdClassSum A.chosenLevel 1 * P.vacuumScale D.s ^ (2 * p.z - 20)
  let scaleB : ℂ := stdClassSum B.chosenLevel 1 * P.vacuumScale D.s ^ 4
  let scaleC : ℂ := stdClassSum C.chosenLevel 1 * P.vacuumScale D.s ^ 4
  let L : X.auxPair.FormV →L⋆[ℂ] ℂ := innerSLFlip ℂ (X.kernelForm g)
  let LA := scaleA • L
  let LB := scaleB • LA
  let LC := scaleC • LB
  have innerA h₂ i₂ h₃ i₃ :
      LA (xiSum H u (F · h₂ h₃)) =
        (coefficient * q.intAlgPart H.2 u) *
          (value g * C.kernelForm g h₂ i₂ * B.kernelForm g h₃ i₃) := by
    exact smul_apply_xiSum H g (L := L) fun h₁ i₁ ↦ h g h₂ i₂ h₃ i₃ h₁ i₁
  have innerB h₂ i₂ :
      LB (xiSum H₃ u fun h₃ ↦ xiSum H u (F · h₂ h₃)) =
        (coefficient * q.intAlgPart H.2 u * q₃.intAlgPart H₃.2 u) *
          (value g * C.kernelForm g h₂ i₂) := by
    exact smul_apply_xiSum H₃ g (L := LA) fun h₃ i₃ ↦ innerA h₂ i₂ h₃ i₃
  have innerC :
      LC (xiSum H₂ ϑ fun h₂ ↦ xiSum H₃ u fun h₃ ↦ xiSum H u (F · h₂ h₃)) =
        coefficient * q.intAlgPart H.2 u * q₃.intAlgPart H₃.2 u *
          q₂.intAlgPart H₂.2 ϑ * value g :=
    smul_apply_xiSum H₂ g (L := LB) innerB
  refine Eq.trans ?_ innerC
  simp only [LC, LB, LA, L, scaleA, scaleB, scaleC, smul_apply,
    smul_eq_mul, innerSLFlip_apply_apply]
  erw [show A.chosenLevel = X.chosenLevel from rfl, show B.chosenLevel = X.chosenLevel from rfl,
    show C.chosenLevel = X.chosenLevel from rfl]
  rw [pow_add]
  ring

private noncomputable abbrev rankOneResidueColumns (H : q.IsFlat (Fin (2 * p.z - 20)))
    {j : ℕ} (hE : p.IsRankOne j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.1 ϑ).levelModulus 1 false).ResRing) :
    let X := lValueData hE.1 ϑ
    ∀ i : X.auxPair.ChosenIndex,
      Matrix (RankOneIndex p.z) Unit (ResField (X.auxPair.placeAt (.inl i))) := by
  let u : D.TameChar := .one
  intro X i
  exact fromRows (fromRows (x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨i, rfl⟩)))
    (fromRows (inclMatrix _ chosenIndexEmb) (inclMatrix _ chosenIndexEmb)))
    (inclMatrix _ (lValueData H.2 u).auxPair.incl)

private lemma rankOneResidueColumns_injective (H : q.IsFlat (Fin (2 * p.z - 20)))
    {j : ℕ} (hE : p.IsRankOne j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.1 ϑ).levelModulus 1 false).ResRing) :
    ∀ i, ((rankOneResidueColumns H hE ϑ x₀) i).mulVec.Injective :=
  fun _ _ _ h ↦ inclMatrix_mulVecLin_injective _ _ congr($h ∘ .inr)

private noncomputable def rankOnePointForm (H : q.IsFlat (Fin (2 * p.z - 20)))
    {j : ℕ} (hE : p.IsRankOne j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.1 ϑ).levelModulus 1 false).ResRing)
    (c : WeylIndex (RankOneIndex p.z) (lValueData hE.1 ϑ).auxPair.κ → ℤ)
    (h₁ : Gf D.E (Fin (2 * p.z - 20))) (h₂ h₃ : Gf D.E (Fin 4)) :
    (lValueData hE.1 ϑ).auxPair.FormV :=
  pointForm (O := (lValueData hE.1 ϑ).auxPair)
    (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (rankOneResidueColumns_injective H hE ϑ x₀)
    (chosenIndexEmb.trans (.trans .inl (.trans .inr .inl))) (Int.cast ∘ c)

private lemma pointForm_mem_integralForms {r n : Type} [Fintype r] [Fintype n]
    (O : AuxPair D.E r n) (ι : PadicPlace l) (h : Gf D.E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    (injective : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n) (v : WeylIndex n O.κ → ℂ)
    (bound : weylGauge (ι := ι) O.κ O.detExp
      (h * (exists_reduceAt_mul_incl_eq injective e).choose.val) v ≤ 1) :
    pointForm (O := O) h injective e v ∈ LevelForm.integralForms ι := by
  intro g
  let _ : PadicPlace l := ι
  let x := h * (exists_reduceAt_mul_incl_eq injective e).choose.val
  change weylGauge (ι := ι) O.κ O.detExp g
    ((deltaForm stdEmbFin (Space.weightRep O.κ O.detExp _) O.levelChar x v).val.val g) ≤ 1
  exact (weylGauge_deltaForm_le (p := l) (x := x) (g := g) (v := v)
    (fun k ↦ isOfFinOrder_level_char k)).trans bound

private lemma weylGauge_intCast_le_one_of_fixedColumns {n m : Type} [Fintype n]
    [ι : PadicPlace l] (κ : NumberField.InfinitePlace D.E → _)
    (detExp : NumberField.InfinitePlace D.E → ℤ) (x k : Gf D.E n)
    (integral : k ∈ integralAbove n l) (e : m ↪ n) (c : WeylIndex n κ → ℤ)
    (fixed : ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R]
      {g : NumberField.InfinitePlace D.E → GL n R} {w : WeylIndex n κ → R},
      w = Int.cast ∘ c →
      (∀ i a b, (g i).val b (e a) = if b = e a then 1 else 0) → weylRep κ detExp g *ᵥ w = w)
    (columns : ∀ (τ : NumberField.InfinitePlace D.E) a b,
      (GeneralLinearGroup.map (adeleExtension (weightEmbedding ι.ιₚ τ)) (x⁻¹).val).val b (e a) =
        if b = e a then 1 else 0) :
    weylGauge κ detExp (x * k) (Int.cast ∘ c) ≤ 1 := by
  rw [weylGauge_mul _ integral, weylGauge]
  let v : WeylIndex n κ → ℂ_[l] := ι.ιₚ ∘ (Int.cast ∘ c)
  have values : v = Int.cast ∘ c := funext fun i ↦ map_intCast ι.ιₚ (c i)
  rw [fixed (R := ℂ_[l]) (w := v) values columns, values]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ norm_intCast_le_one ℂ_[l] (c i)

private lemma pointForm_intCast_mem_integralForms_of_fixedColumns
    {r n m : Type} [Fintype r] [Fintype n] (O : AuxPair D.E r n)
    (ι : PadicPlace l) (x : Gf D.E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    (injective : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
    (columnsIndex : m ↪ n) (c : WeylIndex n O.κ → ℤ)
    (fixed : ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R]
      {g : NumberField.InfinitePlace D.E → GL n R} {w : WeylIndex n O.κ → R},
      w = Int.cast ∘ c →
      (∀ i a b, (g i).val b (columnsIndex a) = if b = columnsIndex a then 1 else 0) →
      weylRep O.κ O.detExp g *ᵥ w = w)
    (columns : ∀ (τ : NumberField.InfinitePlace D.E) a b,
      (GeneralLinearGroup.map (adeleExtension (weightEmbedding ι.ιₚ τ)) (x⁻¹).val).val b
          (columnsIndex a) = if b = columnsIndex a then 1 else 0) :
    pointForm (O := O) x injective e (Int.cast ∘ c) ∈ LevelForm.integralForms ι := by
  let _ : PadicPlace l := ι
  let k := (exists_reduceAt_mul_incl_eq injective e).choose
  exact pointForm_mem_integralForms O ι x injective e (Int.cast ∘ c)
    (weylGauge_intCast_le_one_of_fixedColumns O.κ O.detExp x k.val
      (Kf_le_localLevel k.property) columnsIndex c (@fixed) columns)

seal Finset.univ Finset.sum Finset.prod in
private lemma rankOnePointForm_orthogonal (H : q.IsFlat (Fin (2 * p.z - 20)))
    {j : ℕ} (hE : p.IsRankOne j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.1 ϑ).levelModulus 1 false).ResRing) :
    let X := lValueData hE.1 ϑ
    ∀ (c : WeylIndex (RankOneIndex p.z) X.auxPair.κ → ℤ),
    (∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R]
      {g : NumberField.InfinitePlace D.E → GL (RankOneIndex p.z) R}
      {w : WeylIndex (RankOneIndex p.z) X.auxPair.κ → R},
      w = Int.cast ∘ c →
      (∀ i (a : Fin 12) b, (g i).val b ((Function.Embedding.inl.trans Function.Embedding.inl) a) =
        if b = (Function.Embedding.inl.trans Function.Embedding.inl) a then 1 else 0) →
      weylRep X.auxPair.κ X.auxPair.detExp g *ᵥ w = w) →
    ∀ {w : FinPlace D.E} (hw : star w ≠ w) (hS : w ∉ X.auxPair.places.conjClosure)
      (h₂ h₃ : Gf D.E (Fin 4)) (y : X.auxPair.FormV),
      y ∈ (X.auxPair.groupAlgAction (tupleIdem Unit fun i ↦
        (Polynomial.X : Polynomial (ResField (X.auxPair.chosenPlace i))) - 1)).range ⊓
        (X.auxPair.heckePolyOnForms hw hS (X.auxPair.testValue w)).ker ⊓ X.auxPair.θ.ker →
      inner ℂ (xiSum H Data.TameChar.one fun h₁ ↦ rankOnePointForm H hE ϑ x₀ c h₁ h₂ h₃) y = 0 := by
  intro X c hr w hw hS h₂ h₃ y hy
  let u : D.TameChar := .one
  have e : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  have hG i : ¬D.IsChosen (X.twistPlace i) :=
    (D.levelNorm_mem_and_notMem_of_mem_Q ϑ (.inl i.property)).2.1
  let F := rankOnePointForm H hE ϑ x₀ c
  change inner ℂ (xiSum H u fun h₁ ↦ F h₁ h₂ h₃) y = 0
  unfold F rankOnePointForm
  conv =>
    simp [xiSum, Pair.trivialLift, apply_eq_evalForm, LValueData.trivialLift, map_classSum,
      mul_assoc, ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]
  repeat right
  refine finsum_eq_zero_of_forall_eq_zero fun g ↦
    smul_eq_zero_of_right _ (stdClassSum_period_eq_zero X.fitsParams_auxPair (by simpa [X, ψ_eq_one,
    hG] using! (ϑ.psi_ne_one _ ·.property)) (fun i _ v ↦ hy.1.1.choose_spec ▸ ?_) hy.2
    hy.1.2 (by simp; grind [IsRankOne, le_m]) (.refl _) _ (.toSpanSingleton .. ∘ₛₗ gramForm (κ :=
    (lValueData H.2 u).auxPair.κ).flip 1) (fun _ _ _ f ↦ ?_) ?_ (one_mem _) (fun _ ↦ by
    simp [kernelForm_of_jetDeg_eq_zero, kernelVector, nablaBasis_eq_one, H.1, funext_iff,
      gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum,
    ← mul_sum, ← sum_mul, AuxPair.a, inner_smul_left]; ring!) rfl fun j hj ↦ ?_)
  · erw [← mul_apply_eq_comp, ← map_mul,
      piTensorElem_mul_eq_zero i (reflectionSum_mul_labelIdem ((isApt_rank_one _
      hE).isLabel_twistedLabel (O := X.auxPair) i ∘ by simp +contextual [twistedLabel]) v)]; simp
  on_goal 1 =>
    conv => simp [conjWeylRep, hr, f]
  iterate 2 simp [weylRep, schur_eq_one, H.1, places_levelModulus, X, u, levelPlaces,
    twist_one_spec]
  have J i := mem_stabilizer_col_iff.1 ((mem_levelOf.1 hj).2 (.inl i) ⟨⟩)
  use by simp_all [AuxPair.resDetDatum, ↓Matrix.map_mul, ↓reductionK₀_map_modulusResidue,
    inv_mul_eq_iff_eq_mul_of_invertible, Kf.reduceFamily, univ_eq_empty, -Sum.elim_inl], by
    simpa using (map_block_eq_blockGL (reduceAt w) _ 1 j).1, fun i ↦ ?_
  conv => simp
  erw [(map_block_eq_blockGL _ _ 1 j).2, fromBlocks_mul_fromRows]
  simpa +instances [rankOneResidueColumns, fromRows_ext_iff] using! J i

seal Finset.univ Finset.sum Finset.prod in
private lemma rankOneDatum (H : q.IsFlat (Fin (2 * p.z - 20))) (H₂ : q₂.IsFlat (Fin 4))
    (H₃ : q₃.IsFlat (Fin 4)) {j : ℕ} (hE : p.IsRankOne j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.1 ϑ).levelModulus 1 false).ResRing)
    (T : Matrix (RankOneIndex p.z) Unit (NumberField.RingOfIntegers D.E)) :
    let X := lValueData hE.1 ϑ
    let u : D.TameChar := .one
    let Y := lValueData H₃.2 u
    let Z := lValueData H.2 u
    let quotient : Matrix (RankOneIndex p.z) Unit (X.levelModulus 2).ResRing :=
      fun i j ↦ Ideal.Quotient.mk (X.levelModulus 2).ideal (T i j)
    ∀ (first : (X.levelModulus 2).ideal ≤ (X.levelModulus 1 false).ideal)
      (third : (X.levelModulus 2).ideal ≤ (Y.levelModulus 1).ideal)
      (last : (X.levelModulus 2).ideal ≤ (Z.levelModulus 1).ideal),
    (if ∀ i : X.ChosenIndex,
      quotient.map (levelResidueAt (.inl i)) =
        ((x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨i, rfl⟩))).fromRows
          ((inclMatrix _ chosenIndexEmb).fromRows (inclMatrix _ chosenIndexEmb))).fromRows
            (inclMatrix _ Z.auxPair.incl) then
      ∏ i : X.TwistIndex, X.ψ (X.twistPlace i)
        (levelResidueAt (.inr i)
          (quotient (.inl (.inr (.inl (chosenIndexEmb PUnit.unit)))) PUnit.unit))
      else 0) =
    if (quotient.submatrix (Sum.inl ∘ Sum.inl) id).map (Ideal.Quotient.factor first) = x₀ then
      ((lValueData H₂.2 ϑ).auxPair.resDetDatum fun i ↦
        (quotient.submatrix ((Sum.inl ∘ Sum.inr) ∘ Sum.inl) id).map (levelResidueAt i)) *
      (Y.auxPair.resDetDatum fun i ↦
        (quotient.submatrix ((Sum.inl ∘ Sum.inr) ∘ Sum.inr) id).map
          (⇑(levelResidueAt i) ∘ Ideal.Quotient.factor third)) *
      (Z.auxPair.resDetDatum fun i ↦
        (quotient.submatrix Sum.inr id).map (⇑(levelResidueAt i) ∘ Ideal.Quotient.factor last))
    else 0 := by
  intro X u Y Z quotient first third last
  have hG i : ¬D.IsChosen (X.twistPlace i) :=
    (D.levelNorm_mem_and_notMem_of_mem_Q ϑ (.inl i.property)).2.1
  have e : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  with_unfolding_all
    conv =>
      simp [(X.levelModulus 1 false).matrix_ext_modulusResidue X.isConjApart_chosenPlace.injective,
      ← ext_iff, AuxPair.resDetDatum, X, Y, Z, quotient, ψ_eq_one, hG, univ_eq_empty, forall_and,
      ← ite_and]
  congr! 1
  tauto

open ComplexConjugate in
private lemma innerSLFlip_pointForm {n : Type} [Fintype n]
    (X : LValueData D.E n) (h : Gf D.E n)
    {Y : ∀ i : X.auxPair.ChosenIndex,
      Matrix n Unit (ResField (X.auxPair.placeAt (.inl i)))}
    (hY : ∀ i, (Y i).mulVec.Injective) (e : Unit ↪ n)
    (v : WeylIndex n X.auxPair.κ → ℂ) (g : Gf D.E Unit) :
    innerSLFlip ℂ (X.kernelForm g) (pointForm (O := X.auxPair) h hY e v) =
      modKernel X.auxPair.W (stdSpace ..) X.auxPair.a X.auxPair.b (X.levelModulus 2)
        (fun T ↦ if ∀ i, T.map (levelResidueAt _) = Y i then
          ∏ i, X.auxPair.ψ _ ((T.map (levelResidueAt (.inr i))).submatrix e id).det else 0)
        (X.auxPair.harmonicPoly (star v)) (1, g) (1, h) := by
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.theta_eq_inner_kernelForm,
    theta_pointForm, Complex.conj_conj]

open _root_.Nat in
seal Finset.univ Finset.sum Finset.prod in
private lemma rankOnePointForm_pairing (H : q.IsFlat (Fin (2 * p.z - 20)))
    (H₂ : q₂.IsFlat (Fin 4)) (H₃ : q₃.IsFlat (Fin 4)) {j} (hE : p.IsRankOne j)
    (ϑ : D.Twist) {α : (NumberField.InfinitePlace D.E × Fin 12 × Unit) →₀ ℕ} {b : AutChar D.E}
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.1 ϑ).levelModulus 1 false).ResRing) :
    let X := lValueData hE.1 ϑ
    let u : D.TameChar := .one
    ∀ (c : WeylIndex (RankOneIndex p.z) X.auxPair.κ → ℤ),
      X.auxPair.harmonicPoly (star (Int.cast ∘ c)) =
        ((↑(∏ τ, (X.jetDeg τ)! : ℕ) : ℂ) / α.prod (fun _ k ↦ ↑k !)) •
          renameRowsCols (Function.Embedding.inl.trans Function.Embedding.inl :
            Fin 12 ↪ RankOneIndex p.z) id (.monomial α 1) →
      b * ((lValueData H₂.2 ϑ).auxPair.b * (lValueData H₃.2 u).auxPair.b) *
        (lValueData H.2 u).auxPair.b = X.auxPair.b →
      ∀ (g : Gf D.E Unit) (h₂ : Gf D.E (Fin 4)) (j₂ : WeylIndex (Fin 4)
          (lValueData H₂.2 ϑ).auxPair.κ) (h₃ : Gf D.E (Fin 4)) (j₃ : WeylIndex (Fin 4)
          (lValueData H₃.2 u).auxPair.κ) (h₁ : Gf D.E (Fin (2 * p.z - 20)))
          (j₁ : WeylIndex (Fin (2 * p.z - 20)) (lValueData H.2 u).auxPair.κ),
        innerSLFlip ℂ (X.kernelForm g) (rankOnePointForm H hE ϑ x₀ c h₁ h₂ h₃) =
          ((↑(∏ τ, (X.jetDeg τ)! : ℕ) : ℂ) / α.prod (fun _ k ↦ ↑k !)) *
            (modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 b
              (X.levelModulus 1 false) (Pi.single x₀ 1) (.monomial α 1) (1, g) (1, 1) *
                (lValueData H₂.2 ϑ).kernelForm g h₂ j₂ *
                (lValueData H₃.2 u).kernelForm g h₃ j₃ *
              (lValueData H.2 u).kernelForm g h₁ j₁) := by
  intro X u c hc hb g h₂ j₂ h₃ j₃ h₁ j₁
  have : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  dsimp only
  unfold rankOnePointForm
  refine (innerSLFlip_pointForm X _ _ _ _ g).trans ?_
  erw [hc, ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← hb]
  have zeroB : (lValueData H₃.2 u).jetDeg = 0 := by funext τ; simp [H₃.1 τ]
  have zeroA : (lValueData H.2 u).jetDeg = 0 := by funext τ; simp [H.1 τ]
  have zeroC : (lValueData H₂.2 ϑ).jetDeg = 0 := by funext τ; simp [H₂.1 τ]
  have lowerA : (X.levelModulus 2).ideal ≤ ((lValueData H.2 u).levelModulus 2).ideal := by
    conv => simp +instances [levelModulus, levelPlaces, u, ↓prod_of_isEmpty]
    exact Ideal.mul_le_left
  have lowerB : (X.levelModulus 2).ideal ≤ ((lValueData H₃.2 u).levelModulus 2).ideal := lowerA
  have lowerFirst : (X.levelModulus 2).ideal ≤ (X.levelModulus 1 false).ideal := by
    simp +instances [levelModulus, sq, Ideal.mul_le_left.trans]
  simp +singlePass (disch := solve_by_elim only [zeroA, zeroB, zeroC, lowerA, lowerB,
    lowerFirst, le_rfl]) only
    [↓kernelForm_of_jetDeg_eq_zero, modKernel, ← modDatum_factor (𝔪' := X.levelModulus 2),
      ← modKernel.eq_1]
  simp_rw [← modKernelI_block (.refl _)]
  conv => simp [prod_eq_zero_iff, AuxPair.a]
  congr! 2
  obtain ⟨T, rfl⟩ :=
    _root_.Ideal.Quotient.mk_surjective.comp_left.comp_left ‹_›
  apply rankOneDatum H H₂ H₃ hE ϑ x₀ T <;>
    simp +instances [levelModulus, levelPlaces, u, sq, ↓prod_of_isEmpty, Ideal.mul_le_left.trans]

seal Finset.univ Finset.sum Finset.prod in
open _root_.Nat in
/-- Let p have rank one, blocks of ranks 12, 4, 4 and 2z − 20, ϑ a twist prime to l, degrees and
characters matching. Some integral test form at l pairs with the theta kernel to explicit constants
times three norms `Data.Pair.intAlgPart` times the rank-12 kernel of monomial α. -/
lemma exists_test_form_inner_kernelForm (H : q.IsFlat (Fin (2 * p.z - 20))) (H₂ : q₂.IsFlat (Fin 4))
  (H₃ : q₃.IsFlat (Fin 4)) {j α b} [PadicPlace l] (hE : p.IsRankOne j) (ϑ : D.Twist) (hl :
  l.Coprime ϑ.levelNorm) x₀ : let X := lValueData hE.1 ϑ; let u := @.one P D; (∀ τ, ∑ i, α (τ, i,
      ()) = X.jetDeg τ) → b * ((lValueData H₂.2 ϑ).auxPair.b * (lValueData H₃.2 u).auxPair.b) *
      (lValueData H.2 u).auxPair.b = X.auxPair.b → ∃ Ξ, (∀ g, inner ℂ Ξ (X.kernelForm g) *
      (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.s ^ (2 * p.z - 20 + 8)) = (∏ τ, (X.jetDeg
      τ)! :) / α.prod (fun _ k ↦ ↑k !) * q.intAlgPart H.2 u * q₃.intAlgPart H₃.2 u * q₂.intAlgPart
      H₂.2 ϑ * modKernel (stdSpace ..) (stdSpace _ (Fin 12)) 1 b (X.levelModulus 1 false)
      (Pi.single x₀ 1) (.monomial α 1) (1, g) (1, 1)) ∧ X.auxPair.IsTestForm l Ξ := by
  intro X u hα hb
  obtain ⟨⟨c, hc, hr⟩, k, e⟩ := exists_int_vector_harmonicPoly_eq X (.trans .inl .inl) hα,
    (.prod_right nofun : l.Coprime u.levelNorm), (⟨nofun⟩ : IsEmpty (D.levelPlaces u).TwistIndex)
  let F := rankOnePointForm H hE ϑ x₀ c
  let value (g : Gf D.E Unit) : ℂ := modKernel (stdSpace D.E Unit)
    (stdSpace D.E (Fin 12)) 1 b (X.levelModulus 1 false)
    (Pi.single x₀ 1) (.monomial α 1) (1, g) (1, 1)
  let coefficient : ℂ := (∏ τ, (X.jetDeg τ)! :) / α.prod (fun _ k ↦ ↑k !)
  refine ⟨xiSum H₂ ϑ fun h₂ ↦ xiSum H₃ u fun h₃ ↦ xiSum H u (F · h₂ h₃),
    triple_xiSum_inner H H₂ H₃ ϑ hE F coefficient value ?_, ?_, ?_⟩
  · intro g h₂ j₂ h₃ j₃ h₁ j₁
    dsimp only [F, value, coefficient]
    exact rankOnePointForm_pairing H H₂ H₃ hE ϑ (α := α) (b := b) x₀ c hc hb
      g h₂ j₂ h₃ j₃ h₁ j₁
  · intro ι
    refine xiSum_mem H₂ hl fun h₂ ↦ xiSum_mem H₃ k fun h₃ ↦ xiSum_mem H k fun h₁ ↦ ?_
    refine pointForm_intCast_mem_integralForms_of_fixedColumns
      (lValueData hE.1 ϑ).auxPair ι
      (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
      (rankOneResidueColumns_injective H hE ϑ x₀)
      (chosenIndexEmb.trans (.trans .inl (.trans .inr .inl)))
      (Function.Embedding.inl.trans Function.Embedding.inl) c ?_ ?_
    · intro R _ _ _ g w equality columns
      exact hr (R := R) (g := g) (w := w) equality columns
    · intro τ a b
      rcases b with (b | b) | b <;>
        simp [← map_inv, U.sum, Matrix.fromBlocks, Matrix.one_apply, apply_ite]
  · intro w hw hS
    refine (restrictScalars_mem embValRing ..).1 (xiSum_mem H₂ hl fun h₂ ↦
      xiSum_mem H₃ k fun h₃ y hy ↦ inner_eq_zero_symm.1 ?_)
    exact rankOnePointForm_orthogonal H hE ϑ x₀ c hr hw hS h₂ h₃ y hy

seal Finset.univ Finset.sum Finset.prod in
open ComplexConjugate in
private lemma exists_test_form_height_bound (j : D.LiftIndex) (p : D.Pair)
    [Fintype ↥(tameChars D.finite_isChosen.toFinset)]
    (A : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥)
    (H : p.HasLiftRank (RankOneIndex p.z))
    (a : tameChars D.finite_isChosen.toFinset → D.Pair)
    (c₁ : ∀ χ, rankTwist (a χ).ν (Fin (2 * p.z - 20)) = χ.val.1 ∧ (a χ).ψ = χ.val.2)
    (H₁ : ∀ χ, (a χ).IsFlat (Fin (2 * p.z - 20))) {q₂ : D.Pair}
    (H₂ : q₂.IsFlat (Fin 4)) {t : ℂ} (t0 : t ≠ 0)
    (hd : ∀ (𝔪 : Modulus D.E), 𝔪.ideal = _root_.Ideal.span {D.piGBar} →
      ∀ (p' : ℕ) [Fact p'.Prime] [PadicPlace p'], ∃ α x₀,
        (∀ σ : NumberField.InfinitePlace D.E, ∑ i, α (σ, i, ()) = p.c σ - p.z) ∧
        (p' : ℝ) ^ (-D.forcedPart p') ≤ ‖ιₚ
          (P.vacuumScale D.s ^ 12 / t * (∏ σ, (p.c σ - p.z).factorial : ℕ) *
            (MvPowerSeries.coeff α)
              (((stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))).jetSeries
                (conj ↑D.piG * P.jetScale D.s)
                (modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single x₀ 1)
                  vacVector)))‖)
    (a' : tameChars D.finite_isChosen.toFinset → D.Pair)
    (c₃ : ∀ χ, rankTwist (a' χ).ν (Fin 4) = χ.val.1 ∧ (a' χ).ψ = χ.val.2)
    (H₃ : ∀ χ, (a' χ).IsFlat (Fin 4)) {V : ℂ}
    (e : V ^ Fintype.card ↥(tameChars D.finite_isChosen.toFinset) =
      ∏ χ, Pair.intAlgPart (H₃ χ).2 .one *
        (Pair.intAlgPart (H₁ χ).2 .one * (t * q₂.intAlgPart H₂.2 .one)))
    (hE : p.IsRankOne j) [PadicPlace l] (ϑ : D.Twist) (hl : l.Coprime ϑ.levelNorm) :
    ∃ Ξ, (lValueData H ϑ).auxPair.IsTestForm l Ξ ∧ ‖ιₚ V‖ * l ^ (-D.forcedPart l) ≤
      ‖ιₚ ((Nat.card (StdClasses (n := Unit) D.chosenLevel) : ℂ) ^ 2 *
        inner ℂ Ξ (Pair.trivialLift H ϑ) / q₂.ratio ϑ)‖ := by
  let N := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  let b := (lValueData H ϑ).auxPair.b / (lValueData H₂.2 ϑ).auxPair.b
  obtain ⟨α, x₀, hα, hd⟩ :=
    hd (D.𝔪 ϑ 1 false) (pow_one D.piGBar ▸ D.ideal_untwistedModulus_eq_span) _
  obtain ⟨z, ψ, hr⟩ := exists_twisted_classSum_ge (D.levelPlaces ϑ).chosenPlace _
    (D.finite_isChosen.mem_toFinset.2 ·.2.property.1) ιₚ (modKernel (stdSpace ..)
        (stdSpace ..) 1 b _
    (Pi.single x₀ 1) (.monomial α 1) ⟨1, ·⟩ 1) le_rfl le_rfl A
  obtain ⟨ψ₃, ψ₁, hψ, h⟩ := exists_factorisation_le ιₚ e ψ
  refine (exists_test_form_inner_kernelForm (H₁ ψ₁) H₂ (H₃ ψ₃) (b := b / ψ.val.1) hE ϑ hl x₀ hα
    (by simp [b, AuxPair.b, ← hψ, c₁, c₃, twist_one_spec, div_div, mul_assoc])).imp fun Ξ ⟨E, T⟩ ↦
    ⟨T, ?_⟩
  have n : stdClassSum (lValueData H ϑ).chosenLevel 1 =
    (N : ℂ) := show stdClassSum D.chosenLevel 1 = _ by simp [classSum, A, N]; rfl
  conv at hd =>
    simp [MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil,
      modDatum, n]
  conv at hr =>
    simp [MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil,
      modDatum, n]
  conv at E =>
    simp [MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil,
      modDatum, n]
  grw [hd, hr, h, ratio_eq_intAlgPart_div H₂.2, Pair.trivialLift, inner_smul_right,
    ← inner_conj_symm, inner_trivialLift _ z]
  simp [map_classSum, hα, theta_eq_inner_kernelForm, division_def, ← mul_classSum, ← classSum_mul,
    α.degree_eq_sum, sum_prod_type, eq_div_of_mul_eq (by simp [N]) (E _)]
  simp only [N, Nat.card_eq_fintype_card]
  field_simp [t0]
  ring_nf
  exact le_rfl

seal Finset.univ Finset.sum Finset.prod in
/-- For m-fold twists θ(ι) satisfying `Data.IsFitFamily`, 1 ≤ j ≤ m and a pair p of rank one for j
(`Data.Pair.IsRankOne`), the inverse L-value ratios 1/ρ_p(θ(ι)^j), ρ = `Data.Pair.ratio`, have
height (`HeightLe`) at most 6B₀ − 𝐔, 𝐔 = `Data.dirCost`.

Each ratio of Hecke values repays one direction. -/
lemma heightLe_inv_ratio {θ} (o : D.IsFitFamily θ) (j : D.LiftIndex) (p : D.Pair) (hE :
  p.IsRankOne j) : HeightLe (6 * D.B₀ - D.dirCost) fun ι ↦ (p.ratio ((θ ι).powTwist j))⁻¹ := by
  obtain ⟨f, _, A, H, _⟩ := ofFinite (tameChars D.finite_isChosen.toFinset), D.le_m,
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound), id hE
  choose _ c₁ H₁ using D.exists_isFlat (Fin (2 * p.z - 20))
  have Z := D.exists_isFlat (Fin 4)
  obtain ⟨⟨q₂, c₂, H₂⟩, t, t0, ht, hd⟩ := Z ⟨(D.χ, D.ω), D.chi_hasWeight, by simp_all⟩,
    D.depth_indicator_jet (p.c · - p.z) fun τ ↦ by
      grw [nominalWeight_le_w_sub _ j, ← @w_le_nominalWeight_add _ D j (by grind)]
      norm_cast; grind
  choose _ c₃ H₃ using Z
  obtain ⟨⟨γ, g, G⟩, V, e⟩ := o.denominator_le j, IsAlgClosed.exists_pow_nat_eq (∏ χ,
      Pair.intAlgPart (H₃ χ).2
    .one * (Pair.intAlgPart (H₁ χ).2 .one * (t * q₂.intAlgPart H₂.2 .one))) f.card_pos
  let N := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  have K (l : PrimePadicIso) [PadicPlace l.1] : let ϑ := (θ l).powTwist j; ∃ Ξ,
      AuxPair.IsTestForm _ l.1 Ξ ∧ ‖ιₚ V‖ *
      l.1 ^ (-D.forcedPart l.1) ≤ ‖ιₚ (N ^ 2 * inner ℂ Ξ (Pair.trivialLift H ϑ) / q₂.ratio ϑ)‖ := ?_
  on_goal 1 =>
    have hV (σ : ℂ ≃+* ℂ) : ‖σ V‖ ≤ exp D.B₀ := by
      choose _ _ _ h using exists_factorisation_le (σ : ℂ →+* ℂ) e 1
      conv at h => simp
      grw [h, ht]; repeat grw [norm_conj_intAlgPart_le]
      on_goal 1 => use D.le_of_hasLogBound D.lt_of_hasLogBound
      all_goals apply_assumption
    refine (((heightLe_norm_trivialLift_sq hE).mul
      ((o.height_le j q₂ 1 (by simpa [Pair.IsRamified, c₂] using D.omega_zpow_ne_one 1)).pow 2)).mul
      (y' := fun ι ↦ (q₂.ratio ((θ ι).powTwist j) / ‖Pair.trivialLift H ((θ ι).powTwist j)‖) ^ 2 /
      N ^ 3) ⟨V * star V, _, fun l ↦
      γ l + 2 • (D.forcedPart l * log l), by simpa [prod_eq_zero_iff, t0] using congr($e = 0),
      fun σ ↦
      by
        rw [map_mul]
        exact (norm_mul_le_of_le (hV σ) (hV (.trans starRingAut σ))).trans_eq
          (exp_add ..).symm, fun ι ↦ by
      choose Ξ b h using (@K ι ⟨(complexToCp ι.2).comp ·⟩)
      have := mul_le_mul (h 1) (h starRingAut.toRingHom) (by bound) (by bound)
      grw [exp_add, Real.exp_nsmul, ← show ‖ι.2 (N * _)‖ ≤
        _ from ((G ι).2 p hE).rank_one_bound _ A (b 1) (b _)]
      on_goal 1 =>
        conv at this =>
          simp [rpow_def_of_pos, ι.1.property.pos, exp_neg, ratio_ne_zero_and_real, field,
              -map_natCast, N,
            ← span_singleton_smul_eq (left_ne_zero_of_smul (trivialLift_ne_zero H .one)).isUnit
              (LValueData.trivialLift _), starProjection_singleton, inner_smul_right,
            ↓← Pair.trivialLift.eq_1]
      on_goal 1 =>
        conv =>
          simp [rpow_def_of_pos, ι.1.property.pos, exp_neg, ratio_ne_zero_and_real, field,
              -map_natCast, N,
            ← span_singleton_smul_eq (left_ne_zero_of_smul (trivialLift_ne_zero H .one)).isUnit
              (LValueData.trivialLift _), starProjection_singleton, inner_smul_right,
            ↓← Pair.trivialLift.eq_1]
      on_goal 1 => grw [this]; ring_nf; rfl, Filter.eventually_atTop.2 ⟨⌈D.x₁⌉₊, fun U hU ↦ by
      conv =>
        simp [dirCost, forcedPart, sum_mul, mul_sum, (filter ..).sum_comm, mul_assoc,
          D.primeSum_eq_sum_localAsk hU, (D.le_of_hasLogBound : D.nominalWeight _ ≤ D.a)]
      on_goal 1 =>
        grw [g, (D.le_of_hasLogBound : D.x ^ 999 ≤ D.B₀)] <;> first | linarith | simp
      ⟩⟩).mono (add_sub_cancel ..).le
      fun ι ↦ ?_
    have := @ratio_ne_zero_and_real
    have := @NeZero.ne ℕ
    conv => simp [ratio_eq_intAlgPart_div H, Pair.intAlgPart, denomBound, twist_one_spec, field, *]
    repeat grw [norm_natCast_le_one]
    simp
  intro ϑ
  exact exists_test_form_height_bound j p A H _ c₁ H₁ H₂ t0 hd _ c₃ H₃ e hE ϑ (o.coprime l)

/-- For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the numbers
(Γ(θ(ι)^j)/Γ(1))⁻¹, Γ = `Data.heckeValueProd`, have height (`HeightLe`) at most
10m·x^999 + k(6B₀ − 𝐔), 𝐔 = `Data.dirCost`.

Each ratio of Hecke values repays one direction. -/
lemma heightLe_inv_heckeValueProd_div {θ} (hf : D.IsFitFamily θ) j :
  HeightLe (10 * D.m * D.x ^ 999 + D.k * (6 * D.B₀ - D.dirCost)) fun ι ↦ (heckeValueProd j
  ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := hf.heightLe_of_eq_zpow_mul (((HeightLe.prod (s :=
  Ioc (7 * (D.m / 2)) D.heckeCount) fun z _ ↦ heightLe_inv_ratio hf j ((linePair j none).lowerPoint
  z) (by simp [IsRankOne, HasLiftRank, Pair.lowerPoint, linePair]; grind [heckeCount, le_m])).mul
  (.prod (s := univ.sigma (Ioc 0 <| Option.elim · (7 * (D.m / 2)) D.eSign)) fun x _ ↦
  hf.height_le j ((linePair j x.1).lowerPoint x.2) (x.1.getD 1)
  (by cases x.1 <;> exact omega_zpow_ne_one _ (by simp [Int.natAbs_mul]; grind)))).pow
  2) (by simp [eSign, heckeCount, Even.two_dvd, m_even, k_even]; grind) fun ι n ↦
  ⟨-∑ i, (linePair j i).z ^ 2, by
  simp [heckeValueProd,
    twist_one_spec, ↓lValueProd_eq _ _ ((θ ι).powTwist j).toTameChar, ↓_root_.zpow_neg,
    ↓zpow_natCast,
    Finset.prod_sigma, prod_pow, heckeCount, ← prod_Ioc_consecutive _ zero_le le_self_add, show ∀ s,
    Icc 1 (linePair j s).z = Ioc 0 (s.elim D.heckeCount D.eSign) by rintro ⟨⟩ <;> rfl] at n ⊢
  simp [*, field]; ring!⟩

end Data

end GRH
