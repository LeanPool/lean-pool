/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Analysis.Matrix.Order
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Topology.LocalDefs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bruhat.BigCell

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Positive kernels and a sieve losing almost nothing (see New.Filling.GlobalSieve).

This file: Link of two frames, Gram discriminant g(γ); basis of the marked unimodular lattice.
Abstract systems of positive kernels: products, semicontinuity, floor-by-floor sieve bound. Eichler
maps along a frame vector lie in the Bessel unipotent group; character value. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

noncomputable section

open Fin ComplexOrder Filling Finset Function Matrix MeasureTheory Sum

/-- The Gram matrix of X₀ ⊕ Ez in the basis x_i (i ≠ k₀), v, z, where v = x_{k₀}/πBar + z/N is
isotropic (N = ππBar), h(v, z) = −1 and h(z, z) = −N. -/
def latMiddleGram {R} [CommRing R] (𝔰 : Shape) (N : R)
    : 𝔰.Form R := let c := of fun i _ ↦ ite (i = 𝔰.k₀) (-1) 0
  (scaleAt 0 𝔰.k₀).fromBlocks c cᵀ (of fun _ _ ↦ -N)

section

attribute [local simp] diagonal latMiddleGram

variable {R} [CommRing R] (𝔰 : Shape) [StarRing R] (p : Rˣ)

/-- The matrix whose columns are the orthonormal vectors x_i of X₀ in the basis x_i (i ≠ k₀), v,
z, where v = x_{k₀}/pBar + z/(p pBar). -/
def middleBaseChange := (scaleAt (star p.val) 𝔰.k₀).fromRows (of fun () j ↦ ite (j = 𝔰.k₀) (-p⁻¹) 0)

/-- The invertible matrix whose columns are the basis e_a; x_i (i ≠ k₀), v, z; e*_a in standard
coordinates, where v = x_{k₀}/pBar + z/(p pBar). -/
def besselLatticeBasis : GL 𝔰.BesselIndex
  R := by use fromBlocks 1 0 0 (((scaleAt (star p⁻¹.val) 𝔰.k₀).fromBlocks 0 (of fun _ j ↦ ite (j =
  𝔰.k₀) ↑(p * star p)⁻¹ 0) 1).fromBlocks 0 0 1), fromBlocks 1 0 0 (((middleBaseChange 𝔰 p).fromCols
  (fromRows 0 1)).fromBlocks 0 0 1) <;> simp [middleBaseChange, entrywise, ← star_mul,
  mul_right_comm _ p⁻¹.val] <;> grind

variable {𝔰} (N : R) {T : 𝔰.Form R} (γ : T.G)

/-- For Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|², where |x|²
means x xBar. -/
def frameDisc Z := let d := leadingMinor Z 𝔰.top.castSucc; Z.det * star Z.det - N ^ 2 * (d * star d)

lemma gram_besselLatticeBasis : p * star ↑p = N → (besselLatticeBasis 𝔰 p).valᴴ *
  (𝔰.middleGram N).splitGram * besselLatticeBasis 𝔰 p = (latMiddleGram 𝔰 N).splitGram := by
  simp [besselLatticeBasis, splitGram, middleGram, entrywise]
  grind [p.mul_inv, star_mul, star_one, star_star, star_zero]

/-- For k in the unitary group, the matrix (f | kf) of the frame f and its image under k, side
by side. -/
abbrev framePair := (frameImage 1).fromCols (frameImage γ.val.val)

/-- The matrix with columns e₁, …, e_ϱ, ke₁, …, ke_ϱ. -/
abbrev isotropicFramePair := (framePair γ).submatrix id (.map castSucc castSucc)

/-- For γ in the unitary group of the whole space, the matrix of the map sending t to the pair
of middle blocks (coordinates on V_ϱ) of t and of γ⁻¹t. -/
def linkMatrix := let m (x : T.G) := x.val.val.toRows₂.toRows₁; (m 1).fromRows (m γ⁻¹)

/-- The link of γ: the module of pairs (class of y, class of γ⁻¹y) in (X^⊥/X)², for y orthogonal
to X and γX, where X is spanned by e₁, …, e_ϱ. -/
def link := ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker.map (linkMatrix γ).mulVecLin

end

/-- The real number ℓ_k(r) = r^k·min(1, r)⁶. -/
def dampedPower k (r : ℝ) := r ^ k * min 1 r ^ 6

/-- The product over l of `dampedPower` K at |p₀p₁⋯p_l|⁻¹, the inverse absolute values of the
partial products of the coordinates of p. -/
def headWeight K i (p : ℕ → ℂˣ) := ∏ l ∈ range i, dampedPower K ‖∏ a ∈ range (l + 1), (p a).val‖⁻¹

variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U]
  [Fintype τ] {u : C → U} {ι : U → C} {n J} {ψ : C → ℂ} {En Λ}
  {β : C → ℝ} {A} [CommRing A] {R} {𝔰 : Shape} {i'}

/-- A system of forms J_i(p, q), i ≤ n + 1, over a measured ring C: J_i integrates J_{i+1} over
a common entry; J_{n+1} is continuous, positive on equal entries n; |J_0| ≤ En; βΛΛ bounds
unit frequencies and unequal entries. -/
structure SieveSystem (u : C → U) (ι : U → C) (n : ℕ) (J : ℕ → _ → _ → ℂ) (ψ : C → ℂ) (En : ℝ)
    (Λ : ℕ → _ → ℝ) (β : C → ℝ) where
  psi_zero : ψ 0 = 1
  step i p q ξ : i ≤ n → let f c := ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))
    Integrable f ∧ (ξ = 0 → ∫ c, f c = J i p q) ∧ (IsUnit ξ → ‖∫ c, f c‖ ≤ β ξ * (Λ i p * Λ i q))
  posSemidef {κ : Type} [Fintype κ] (a : κ → ℕ → U) t : (∀ i, a i n = t) →
    (of fun i j ↦ J (n + 1) (a i) (a j)).PosSemidef
  continuous : Continuous (J (n + 1)).uncurry
  norm_bot_le p q : ‖J 0 p q‖ ≤ En
  off_diagonal i p q : i < n → let ξ := ι (p i) - ι (q i)
              IsUnit ξ → ‖J (i + 1) p q‖ ≤ β ξ * (Λ (i + 1) p * Λ (i + 1) q)

/-- Finitely many systems on ℂ for `unitOrOne` and `wave`, sharing ι' and the head bounds Λ',
and a system on C of the same length give a system on ℂ^τ × C: forms, characters and bounds
are multiplied, u and ι taken factorwise. -/
lemma SieveSystem.pi (K : SieveSystem u ι n J ψ En Λ β) [SFinite (@volume C _)] {ι' Λ'} {J' En' γ :
  τ → _} (H : ∀ v, SieveSystem unitOrOne ι' n (J' v) wave (En' v) Λ' (γ v)) : SieveSystem (Prod.map
  (unitOrOne ∘ ·) u) (.map (ι' ∘ ·) ι) n (fun i p q ↦ (∏ v, J' v i ((·.1 v) ∘ p) ((·.1 v) ∘ q)) * J
  i ((·.2) ∘ p) ((·.2) ∘ q)) (fun x ↦ (∏ v, wave (x.1 v)) * ψ x.2) ((∏ v, En' v) * En)
  (fun i p ↦ (∏ v, Λ' i ((·.1 v) ∘ p)) * Λ i ((·.2) ∘ p)) fun x ↦ (∏ v, γ v (x.1 v)) * β x.2 := by
  use (by simp [K.psi_zero, wave]) <;> (try simp only [Pi.isUnit_iff, Prod.isUnit_iff, comp_update,
    ← prod_mul_distrib, mul_mul_mul_comm _ _ (∏ _, _), and_imp]) <;> intros
  · choose A B C using (H · |>.step)
    choose a b c using K.step
    use .mul_prod (.fintype_prod (by tauto)) (a _ _ _ _ ‹_›), ?_, fun _ _ ↦ .trans ?_
      (norm_mul_le_of_le (by grw [← C, ← norm_prod] <;> tauto) (by tauto)) <;>
      simp +contextual [*, -integral_const_mul, ← B, ← b,
        ← integral_fintype_prod_eq_prod, ← integral_prod_mul] <;> tauto
  next t e =>
    exact univ.induction (by simp [K.posSemidef, e]) (fun v _ _ ↦ by
        simpa [mul_assoc, *] using! ((H v).posSemidef _ (t.1 v) (by simp [e])).hadamard)
  · obtain _ := (H · |>.continuous), K.continuous
    fun_prop
  all_goals solve_by_elim* (maxDepth := 40) [norm_mul_le_of_le, (norm_prod ..).trans_le,
    prod_le_prod₀, off_diagonal, norm_bot_le, norm_nonneg]

/-- For i ≤ n and a finite family a_p, F(c) = ∑_{p,q} J_{i+1}((a_p, c), (a_q, c)) is integrable,
∫F = ∑ J_i(a_p, a_q), and |∫ψ(ξc)F(c) dc| ≤ β(ξ)(∑_p Λ_i(a_p))² for units ξ. -/
lemma SieveSystem.step_sum (K : SieveSystem u ι n J ψ En Λ β) {i} (hi : i ≤ n) (a : τ → _) :
  let F c := ∑ p, ∑ q, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c))
  Integrable F ∧ ∫ c, F c = ∑ p, ∑ q, J i (a p) (a q) ∧ ∀ ξ, IsUnit ξ → ‖∫ c, ψ (ξ * c) * F c‖ ≤
    β ξ * (∑ p, Λ i (a p)) ^ 2 := by
        obtain ⟨⟨⟩⟩ := K, K.step (ξ := 0); simp_all [integrable_finsetSum,
  integral_finsetSum, sq, mul_sum, ↓sum_mul, ← sum_product', norm_sum_le_of_le]

/-- If finitely many sequences b_p(x) share their entry i ≤ n at each x, then F(x) = ∑_{p,q}
J_{i+1}(b_p(x), b_q(x)) is real and nonnegative, and lower semicontinuous wherever all b_p
are continuous. -/
lemma SieveSystem.nonneg_and_lowerSemicontinuous [TopologicalSpace C] [FirstCountableTopology C]
    (K : SieveSystem u ι n J ψ En Λ β) {i} (h : i ≤
  n) (b : C → τ → ℕ → U) {c : C → U}
  (e : ∀ x p, b x p i = c x) : let F x := ∑ p, ∑ q, J (i + 1) (b x p) (b x q); 0 ≤ F ∧ ∀ x, (∀ p,
    ContinuousAt (b · p) x) → LowerSemicontinuousAt (ENNReal.ofReal <| RCLike.re <| F ·) x := by
  induction h using Nat.decreasingInduction generalizing b c with
  | of_succ i hi ih =>
    choose N L using fun z ↦ ih _ (update_self _ _ <| b · ·)
    choose I e _ using (K.step_sum hi <| b ·)
    simp_rw [← e, ← integral_re (I _), lowerSemicontinuousAt_iff_le_liminf,
      ofReal_integral_eq_lintegral_ofReal (I _).re (.of_forall (N · _ |>.1))] at *
    use (integral_nonneg <| Function.swap N ·), fun x _ ↦ by
      grw [← lintegral_liminf_le' (I · |>.re.aemeasurable.ennreal_ofReal), L]
      fun_prop
  | self =>
    use by simpa [entrywise] using! (e · |> K.posSemidef _ _ |>.dotProduct_mulVec_nonneg 1),
      fun x _ ↦ ContinuousAt.lowerSemicontinuousAt (ENNReal.continuous_ofReal.continuousAt.comp
        (by cases K; fun_prop))

attribute [-simp] Finset.sum_sub_distrib

/-- The product over l < i of [R : D_l R]^(K/2), D_l = p_0⋯p_l, which is taken to be 0 as soon
as some D_l is not in R. -/
def finHeadWeight {A} [SemilocalField A] K i (p : ℕ → Aˣ) := ∏ l ∈ .range i,
  let D := ∏ a ∈ .range (l + 1), (p a).val; if D ∈ SemilocalField.O then √(genIndex D) ^ K else 0

lemma isUnimodular_latMiddleGram [StarRing A] 𝔰 {N : A} (h : N ∈ R ∧ star N = N) : IsUnimodular R
  (latMiddleGram 𝔰 N) := by
  let inverse : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A :=
    latMiddleGram 𝔰 0 + diagonal (Pi.single (inl 𝔰.k₀) N)
  have inverse_eq : latMiddleGram 𝔰 N * inverse = 1 := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
      simp [inverse, latMiddleGram, diagonal, Matrix.one_apply, scaleAt, Function.swap] <;>
      grind
  have hermitian : (latMiddleGram 𝔰 N)ᴴ = latMiddleGram 𝔰 N := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · by_cases same : i = j
      · subst j
        by_cases hi : i = 𝔰.k₀ <;> simp [latMiddleGram, scaleAt, diagonal, hi]
      · simp [latMiddleGram, scaleAt, diagonal, same, Ne.symm same]
    · by_cases hi : i = 𝔰.k₀ <;> simp [latMiddleGram, Function.swap, hi]
    · by_cases hj : j = 𝔰.k₀ <;> simp [latMiddleGram, Function.swap, hj]
    · simp [latMiddleGram, h.2]
  have integral (a b : 𝔰.MiddleIndex) : latMiddleGram 𝔰 N a b ∈ R ∧ inverse a b ∈ R := by
    cases a <;> cases b <;>
      simp [inverse, latMiddleGram, diagonal, scaleAt, Function.swap, h.1] <;>
      split_ifs <;> simp_all
  let u : GL 𝔰.MiddleIndex A :=
    ⟨latMiddleGram 𝔰 N, inverse, inverse_eq, mul_eq_one_comm.mp inverse_eq⟩
  exact ⟨hermitian, u, mem_intGL.2 ⟨fun a b ↦ (integral a b).1, fun a b ↦ (integral a b).2⟩, rfl⟩

lemma frameImage_one_mulVec : @frameImage A 𝔰 1 *ᵥ i' = init i' ⊕ᵥ ((0 ⊕ᵥ fun _ ↦ i' 𝔰.top) ⊕ᵥ 0) :=
  funext (by simp [init, mulVec_eq_sum, sum_univ_castSucc])

lemma frameImage_mulVec γ x : @frameImage A 𝔰 γ *ᵥ x =
  γ *ᵥ frameImage 1 *ᵥ x := by simp [← mul_inclMatrix]

lemma exists_star_vecMul_eq [StarRing A] (J : Matrix 𝔰.BesselIndex _ A) [h : IsHermUnit J] l :
    ∃ v, star v ᵥ* J = l := ⟨star (l ᵥ* ↑h.isUnit.unit⁻¹), by simp [-coe_units_inv]⟩

variable {A : Type} [CommRing A] [StarRing A] {T : Shape.Form 𝔰 A} {v} in
/-- Let x = r∑_b j_b f_b with j_b = 0 for b ≥ a, and m = h(v, ·) vanish at f_b for b < a. The
Eichler map 1 + x h(v, ·) − (v + τh(v,v)x) h(x, ·) is an element u of 𝐔 with σ(u) = r∑_b j_b
m(f_{b+1}); f is the frame, σ = `simpleRootSum`, τ = `TraceOne.τ` has trace 1. -/
lemma exists_mem_besselU_eq_eichlerMap [h : IsHermUnit T.splitGram] [TraceOne A] a j r {m} (Z :
  star v ᵥ* T.splitGram = m) (l : ∀ b ≥ a, j b = 0) (H : ∀ b < a, m (𝔰.besselFrame b) = 0) :
  ∃ u ∈ T.besselU, simpleRootSum u = r * m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init j) ∧ u.val.val =
  eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v (TraceOne.τ * star v ⬝ᵥ T.splitGram *ᵥ v) := by
  let x : 𝔰.BesselIndex → A := r • frameImage 1 *ᵥ j
  let tau : A := TraceOne.τ * star v ⬝ᵥ T.splitGram *ᵥ v
  have entries : x = (fun b ↦ r * j b.castSucc) ⊕ᵥ 0 := by
    simp [x, frameImage_one_mulVec, funext_iff, init, l _ (le_last a)]
  have formEntries : star x ᵥ* T.splitGram =
      (0 ⊕ᵥ (0 ⊕ᵥ fun b ↦ star (r * j b.castSucc)) : 𝔰.BesselIndex → A) := by
    simp [entries, funext_iff, splitGram, vecMul, dotProduct, Matrix.one_apply]
  have lower (b c : Fin 𝔰.ϱ) (hcb : c ≤ b) : j b.castSucc = 0 ∨ v (inr (inr c)) = 0 := by
    refine (le_or_gt a b.castSucc).imp (l _) fun hb ↦ ?_
    simpa [← Z, splitGram, vecMul, dotProduct, Matrix.one_apply] using H c.castSucc (by grind)
  have isotropic : star x ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    simp [entries, splitGram, mulVec, dotProduct]
  have orthogonal : star v ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    have summand (b : Fin 𝔰.ϱ) : star (v (inr (inr b))) * (r * j b.castSucc) = 0 := by
      obtain hz | hz := lower b b le_rfl <;> simp [hz]
    simp [entries, splitGram, mulVec, dotProduct, Matrix.one_apply, summand]
  have traceOne : tau + star tau = star v ⬝ᵥ T.splitGram *ᵥ v := by
    simp [tau, star_form h.conjTranspose_eq, ← add_mul]
  obtain ⟨u, hu⟩ := exists_unitary_eq_eichlerMap h.conjTranspose_eq isotropic orthogonal traceOne
  refine ⟨u, ?_, ?_, hu⟩
  · suffices below : ∀ p q : 𝔰.BesselIndex, FI.level q ≤ FI.level p →
        eichlerMap T.splitGram x v tau p q = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) p q by
      simpa [mem_besselU, hu] using below
    intro p q order
    have m_left (c : Fin 𝔰.ϱ) : m (inl c) = star (v (inr (inr c))) := by
      rw [← Z]
      simp [splitGram, vecMul, dotProduct, Matrix.one_apply]
    have leftZero : x p * m q = 0 := by
      cases p with
      | inr p => simp [entries]
      | inl b =>
        rcases q with c | c | c
        · change (c : ℕ) ≤ b at order
          rw [m_left, entries]
          obtain hz | hz := lower b c order <;> simp [hz]
        · change 𝔰.ϱ ≤ (b : ℕ) at order
          exact (b.isLt.not_ge order).elim
        · change 2 * 𝔰.ϱ - (c : ℕ) ≤ b at order
          have := b.isLt
          have := c.isLt
          omega
    have rightZero : ((v + tau • x) p) * (star x ᵥ* T.splitGram) q = 0 := by
      rcases q with c | c | c
      · rw [formEntries]
        simp
      · simp [formEntries]
      · rcases p with b | b | b
        · change 2 * 𝔰.ϱ - (c : ℕ) ≤ b at order
          have := b.isLt
          have := c.isLt
          omega
        · change 2 * 𝔰.ϱ - (c : ℕ) ≤ 𝔰.ϱ at order
          have := c.isLt
          omega
        · change 2 * 𝔰.ϱ - (c : ℕ) ≤ 2 * 𝔰.ϱ - (b : ℕ) at order
          have := b.isLt
          have := c.isLt
          have le : b ≤ c := by change (b : ℕ) ≤ c; omega
          obtain hz | hz := lower c b le <;> simp [entries, hz]
    simp only [eichlerMap, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Z,
      leftZero, rightZero, add_zero, sub_zero]
  · have entry (b : Fin 𝔰.ϱ) : u.val.val (𝔰.besselFrame b.castSucc) (𝔰.besselFrame b.succ) =
        r * m (𝔰.besselFrame b.succ) * j b.castSucc := by
      rw [hu, eichlerMap, formEntries, entries, Z]
      cases hb : b.succ using lastCases <;> simp [vecMulVec, Matrix.one_apply] <;> grind
    simp only [simpleRootSum, entry]
    simp [dotProduct, sum_univ_succ, mul_sum, init, mul_assoc]

end

end GRH
