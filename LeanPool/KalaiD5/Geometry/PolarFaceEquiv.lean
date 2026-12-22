/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaces
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Geometry.FaceStructure

/-!
# The face anti-isomorphism of the polar, rank duality and face numbers

* For a polytope `X` with core point `0` in a finite-dimensional space, `G ↦ G^◇` is an order
  isomorphism `Face X ≃o (Face X°)ᵒᵈ` whose inverse is `H ↦ H^◆` (`polarFaceEquiv`).
* Rank duality `rk G + rk G^◇ = d + 1`. For a nonempty proper face, the direction of `G^◇` is the
  annihilator of `span G` (`vectorSpan_polarFace`), and `dim span G = dim aff G + 1` because a
  functional equal to `1` on `G` keeps `G` off its kernel
  (`finrank_span_eq_finrank_vectorSpan_add_one`).
* Face numbers and intervals of `X°`, with rank complements written `j + k = d + 1`.
* The same for `(X - c)°` with a general core point `c`, by translation.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The face anti-isomorphism -/

/-- `∅^◇ = X°`. -/
theorem polarFace_empty (X : Set E) : polarFace X ∅ = polar X := by
  ext ℓ
  simp [polarFace]

/-- `X^◇ = ∅` when `0 ∈ X`, since no functional takes the value `1` at `0`. -/
theorem polarFace_self_of_zero_mem (h : (0 : E) ∈ X) : polarFace X X = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro ℓ ⟨-, hℓ⟩
  simpa using hℓ 0 h

variable [FiniteDimensional ℝ E]

/-- For a polytope `X` with core point `0`,
the polar face map `G ↦ G^◇ = {ℓ ∈ X° | ℓ = 1 on G}` is an inclusion-reversing bijection from the
faces of `X` onto the faces of `X°`, with inverse `H ↦ H^◆ = {x ∈ X | ℓ x = 1 for ℓ ∈ H}`.
For a general core point `c`, translate first; see `natCard_rank_polar_sub` and
`faceCount_polar_sub`. -/
noncomputable def polarFaceEquiv (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    Face X ≃o (Face (polar X))ᵒᵈ where
  toFun G := OrderDual.toDual ⟨polarFace X G, isFaceOf_polarFace G.isFaceOf.isExtreme.subset⟩
  invFun H := ⟨copolarFace X (OrderDual.ofDual H : Face (polar X)),
    isFaceOf_copolarFace hX.convex (OrderDual.ofDual H).isFaceOf.isExtreme.subset⟩
  left_inv G := SetLike.coe_injective (copolarFace_polarFace hX h0 G.isFaceOf)
  right_inv H := congrArg OrderDual.toDual
    (SetLike.coe_injective (polarFace_copolarFace hX h0 (OrderDual.ofDual H).isFaceOf))
  map_rel_iff' {G G'} := by
    change polarFace X G' ⊆ polarFace X G ↔ (G : Set E) ⊆ G'
    refine ⟨fun h ↦ ?_, fun h ↦ polarFace_anti X h⟩
    have h' := copolarFace_anti X h
    have e₁ : copolarFace X (polarFace X (G : Set E)) = G := copolarFace_polarFace hX h0 G.isFaceOf
    have e₂ : copolarFace X (polarFace X (G' : Set E)) = G' :=
      copolarFace_polarFace hX h0 G'.isFaceOf
    rwa [e₁, e₂] at h'

/-- The carrier of the polar face of `G` is `G^◇`. -/
@[simp]
theorem coe_polarFaceEquiv (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (G : Face X) :
    ((OrderDual.ofDual (polarFaceEquiv hX h0 G) : Face (polar X)) : Set (Module.Dual ℝ E)) =
      polarFace X G :=
  rfl

/-- The carrier of the face of `X` corresponding to a face `H` of `X°` is `H^◆`. -/
@[simp]
theorem coe_polarFaceEquiv_symm (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (H : Face (polar X)) :
    (((polarFaceEquiv hX h0).symm (OrderDual.toDual H) : Face X) : Set E) = copolarFace X H :=
  rfl

/-- The bijection between the subtype of faces of `X` satisfying `p` and the subtype of faces of
`X°` satisfying `q`, induced by `polarFaceEquiv` when `p G ↔ q G^◇`. -/
private noncomputable def polarFaceSubtypeEquiv (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) {p : Face X → Prop} {q : Face (polar X) → Prop}
    (h : ∀ G, p G ↔ q (OrderDual.ofDual (polarFaceEquiv hX h0 G))) : {G // p G} ≃ {H // q H} :=
  ((polarFaceEquiv hX h0).toEquiv.trans OrderDual.ofDual).subtypeEquiv h

omit [FiniteDimensional ℝ E]

/-! ### Rank duality -/

/-- If a functional `ℓ` equals `1` on a set `G ∋ g`, then `dim span G = dim aff G + 1`: the vector
span lies in `ker ℓ`, and `span G` is the vector span plus the line through `g ∉ ker ℓ`. -/
theorem finrank_span_eq_finrank_vectorSpan_add_one [FiniteDimensional ℝ E] {G : Set E} {g : E}
    (hg : g ∈ G) {ℓ : Module.Dual ℝ E} (hℓ : ∀ x ∈ G, ℓ x = 1) :
    finrank ℝ (Submodule.span ℝ G) = finrank ℝ (vectorSpan ℝ G) + 1 := by
  have hW : vectorSpan ℝ G ≤ LinearMap.ker ℓ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [hℓ a ha, hℓ b hb]
  have hg0 : g ≠ 0 := fun h ↦ by simpa [h] using hℓ g hg
  have hspan : Submodule.span ℝ G = vectorSpan ℝ G ⊔ ℝ ∙ g := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [Submodule.span_le]
      intro x hx
      rw [show x = (x -ᵥ g) + g by simp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hx hg))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span hg
  have hdisj : vectorSpan ℝ G ⊓ ℝ ∙ g = ⊥ := by
    rw [← disjoint_iff, Submodule.disjoint_span_singleton]
    intro hgW
    simpa [hℓ g hg] using hW hgW
  have h := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ G) (ℝ ∙ g)
  rw [hdisj, finrank_bot, finrank_span_singleton hg0, ← hspan] at h
  omega

/-- For a nonempty face `G ≠ X` of a polytope with core point `0`, the direction of `G^◇` is the
annihilator of `span G`. For `⊇`, if `μ` vanishes on `G` and `ℓ` exposes `G`, then
`ℓ + ε μ ∈ G^◇` for small `ε > 0`, a finite minimum over the vertices outside `G`. -/
theorem vectorSpan_polarFace (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    {G : Set E} (hG : IsFaceOf G X) (hne : G.Nonempty) (hGX : G ≠ X) :
    vectorSpan ℝ (polarFace X G) = (Submodule.span ℝ G).dualAnnihilator := by
  classical
  obtain ⟨ℓ, hℓ, hℓG⟩ := exists_polarFace_eq hX h0 hG hne hGX
  refine le_antisymm ?_ fun μ hμ ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    intro w hw
    have hker : Submodule.span ℝ G ≤ LinearMap.ker (a -ᵥ b) := by
      rw [Submodule.span_le]
      intro x hx
      simp [ha.2 x hx, hb.2 x hx]
    exact hker hw
  rw [Submodule.mem_dualAnnihilator] at hμ
  have hμG : ∀ x ∈ G, μ x = 0 := fun x hx ↦ hμ x (Submodule.subset_span hx)
  -- A small step `ε` along `μ` keeps `ℓ` in `G^◇`.
  set V := Set.extremePoints ℝ X
  have hV : V.Finite := hX.extremePoints_finite
  set f : E → ℝ := fun v ↦ (1 - ℓ v) / (|μ v| + 1)
  set T : Finset ℝ := insert 1 ((hV.toFinset.filter (fun v ↦ v ∉ G)).image f)
  set ε := T.min' (Finset.insert_nonempty _ _)
  have hlt : ∀ v ∈ V, v ∉ G → ℓ v < 1 := fun v hv hvG ↦
    lt_of_le_of_ne (hℓ.1 v (extremePoints_subset hv)) fun h ↦ hvG (hℓG v (extremePoints_subset
      hv) h)
  have hε : 0 < ε := by
    rcases Finset.mem_insert.1 (T.min'_mem (Finset.insert_nonempty _ _)) with h | h
    · rw [show ε = 1 from h]
      exact one_pos
    · obtain ⟨v, hv, hfv⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hv
      rw [show ε = f v from hfv.symm]
      exact div_pos (by linarith [hlt v hv.1 hv.2]) (by positivity)
  have hεv : ∀ v ∈ V, v ∉ G → ε * μ v ≤ 1 - ℓ v := by
    intro v hv hvG
    have hle : ε ≤ f v := T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨v, by simp [hv, hvG], rfl⟩))
    rw [le_div_iff₀ (by positivity)] at hle
    have : ε * μ v ≤ ε * |μ v| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    nlinarith
  have hmem : ℓ + ε • μ ∈ polarFace X G := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [PolytopeSet.polar_eq hX]
      intro v hv
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hvG : v ∈ G
      · rw [hμG v hvG, hℓ.2 v hvG]
        simp
      · linarith [hεv v hv hvG]
    · simp [hℓ.2 x hx, hμG x hx]
  have h := vsub_mem_vectorSpan ℝ hmem hℓ
  rw [vsub_eq_sub, add_sub_cancel_left] at h
  have := Submodule.smul_mem _ ε⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this

variable [FiniteDimensional ℝ E]

/-- Rank duality for core point `0`: `rk G + rk G^◇ = d + 1`.
For a general core point `c`, see `natCard_rank_polar_sub`, which composes this with the
translation. The cases `G = ∅` and `G = X`
use `∅^◇ = X°`, `X^◇ = ∅` and `aff X° = E*`; otherwise `vectorSpan_polarFace` and
`Subspace.finrank_add_finrank_dualAnnihilator_eq`. -/
theorem rank_add_rank_polarFaceEquiv (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (G : Face X) :
    G.rank + (OrderDual.ofDual (polarFaceEquiv hX h0 G)).rank = finrank ℝ E + 1 := by
  set Gd := OrderDual.ofDual (polarFaceEquiv hX h0 G)
  have hGd : (Gd : Set (Module.Dual ℝ E)) = polarFace X G := rfl
  have h0X := zero_mem_of_core h0
  rcases (G : Set E).eq_empty_or_nonempty with hemp | hne
  · have hQ : (Gd : Set (Module.Dual ℝ E)) = polar X := by rw [hGd, hemp, polarFace_empty]
    have hne' : (Gd : Set (Module.Dual ℝ E)).Nonempty := by
      rw [hQ]
      exact ⟨0, zero_mem_polar X⟩
    rw [(Face.rank_eq_zero_iff G).2 hemp, zero_add,
      Face.rank_eq_finrank_vectorSpan_add_one Gd hne', hQ,
      vectorSpan_eq_top_of_core (PolytopeSet.core_polar hX), finrank_top, Subspace.dual_finrank_eq]
  by_cases hGX : (G : Set E) = X
  · have hemp : (Gd : Set (Module.Dual ℝ E)) = ∅ := by
      rw [hGd, hGX, polarFace_self_of_zero_mem h0X]
    rw [(Face.rank_eq_zero_iff Gd).2 hemp, add_zero, Face.rank_eq_finrank_vectorSpan_add_one G hne,
      hGX, vectorSpan_eq_top_of_core h0, finrank_top]
  obtain ⟨ℓ, hℓ, -⟩ := exists_polarFace_eq hX h0 G.isFaceOf hne hGX
  obtain ⟨g, hg⟩ := hne
  have hv : vectorSpan ℝ (polarFace X (G : Set E)) =
      (Submodule.span ℝ (G : Set E)).dualAnnihilator :=
    vectorSpan_polarFace hX h0 G.isFaceOf ⟨g, hg⟩ hGX
  rw [Face.rank_eq_finrank_vectorSpan_add_one G ⟨g, hg⟩,
    Face.rank_eq_finrank_vectorSpan_add_one Gd ⟨ℓ, hℓ⟩, hGd, hv]
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (G : Set E))
  have h2 := finrank_span_eq_finrank_vectorSpan_add_one hg hℓ.2
  omega

/-! ### Face numbers of the polar -/

/-- For core point `0`, `f_i(X°) = f_{d-1-i}(X)`, in rank form:
the faces of `X°` of rank `k` are as many as the faces of `X` of rank `j`, where `j + k = d + 1`.
For a general core point `c`, see `natCard_rank_polar_sub`. -/
theorem natCard_rank_polar (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    {j k : ℕ} (hjk : j + k = finrank ℝ E + 1) :
    Nat.card {H : Face (polar X) // H.rank = k} = Nat.card {G : Face X // G.rank = j} := by
  refine (Nat.card_congr (polarFaceSubtypeEquiv hX h0 fun G ↦ ?_)).symm
  have := rank_add_rank_polarFaceEquiv hX h0 G
  omega

/-- For core point `0`, `s(X°) = s(X)`. The nonempty faces of `X°`
correspond to the faces of `X` other than `X`, and swapping `X` with `∅` matches those with the
nonempty faces of `X`. For a general core point `c`, see `faceCount_polar_sub`. -/
theorem faceCount_polar_eq (hX : PolytopeSet X) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    faceCount (polar X) = faceCount X := by
  classical
  set top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  set bot : Face X := ⟨∅, IsFaceOf.empty⟩
  have hXne : X.Nonempty := ⟨0, zero_mem_of_core h0⟩
  have hd : finrank ℝ (vectorSpan ℝ X) = finrank ℝ E := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top]
  -- nonempty faces of `X°` ↔ faces of `X` other than `X`
  have e1 : faceCount (polar X) = Nat.card {G : Face X // G ≠ top} := by
    refine (Nat.card_congr (polarFaceSubtypeEquiv hX h0 fun G ↦ ?_)).symm
    have := rank_add_rank_polarFaceEquiv hX h0 G
    rw [nonempty_iff_ne_empty, Ne, Ne, ← Face.rank_eq_zero_iff,
      ← SetLike.coe_set_eq, show ((top : Face X) : Set E) = X from rfl,
      Face.coe_eq_iff_rank_eq hX hXne, hd]
    omega
  -- faces other than `X` ↔ faces other than `∅` (swap the two)
  have e2 : Nat.card {G : Face X // G ≠ top} = Nat.card {G : Face X // G ≠ bot} :=
    Nat.card_congr ((Equiv.swap top bot).subtypeEquiv fun G ↦ by
      rw [Ne, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right])
  have e3 : Nat.card {G : Face X // G ≠ bot} = faceCount X :=
    Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by
      rw [Ne, ← SetLike.coe_set_eq, show ((bot : Face X) : Set E) = ∅ from rfl]
      exact nonempty_iff_ne_empty.symm)
  rw [e1, e2, e3]

/-- A centred centrally symmetric full-dimensional polytope and its polar have the same number
of nonempty faces. -/
theorem faceCount_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) : faceCount (polar P) = faceCount P :=
  faceCount_polar_eq hP (CentralAt.core_zero hP hfull hc)

/-! ### Intervals -/

/-- The faces of `X°` of rank `k` below `G^◇` correspond to the faces of `X` of rank `j` above `G`,
where `j + k = d + 1`. -/
theorem natCard_le_polarFaceEquiv (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (G : Face X) {j k : ℕ}
    (hjk : j + k = finrank ℝ E + 1) :
    Nat.card {H : Face (polar X) // H ≤ OrderDual.ofDual (polarFaceEquiv hX h0 G) ∧ H.rank = k} =
      Nat.card {K : Face X // G ≤ K ∧ K.rank = j} := by
  refine (Nat.card_congr (polarFaceSubtypeEquiv hX h0 fun K ↦ ?_)).symm
  have := rank_add_rank_polarFaceEquiv hX h0 K
  rw [OrderDual.ofDual_le_ofDual, (polarFaceEquiv hX h0).le_iff_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- The faces of `X°` of rank `k` above `G^◇` correspond to the faces of `X` of rank `j` below `G`,
where `j + k = d + 1`. -/
theorem natCard_polarFaceEquiv_le (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (G : Face X) {j k : ℕ}
    (hjk : j + k = finrank ℝ E + 1) :
    Nat.card {H : Face (polar X) // OrderDual.ofDual (polarFaceEquiv hX h0 G) ≤ H ∧ H.rank = k} =
      Nat.card {K : Face X // K ≤ G ∧ K.rank = j} := by
  refine (Nat.card_congr (polarFaceSubtypeEquiv hX h0 fun K ↦ ?_)).symm
  have := rank_add_rank_polarFaceEquiv hX h0 K
  rw [OrderDual.ofDual_le_ofDual, (polarFaceEquiv hX h0).le_iff_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-! ### A general core point `c`: the polar `(X - c)°` -/

omit [FiniteDimensional ℝ E] in
/-- If `c` is a core point of `X`, then `0` is a core point of the translate `X - c`. -/
theorem core_image_sub {c : E} (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ (fun y ↦ y - c) '' X := fun x ↦ by
  obtain ⟨t, ht, hx⟩ := hc x
  exact ⟨t, ht, c + t • x, hx, add_sub_cancel_left c _⟩

omit [FiniteDimensional ℝ E] in
/-- The translate `X - c` is the image of `X` under the affine equivalence `y ↦ -c + y`. -/
private theorem image_sub_eq (X : Set E) (c : E) :
    (fun y ↦ y - c) '' X = AffineEquiv.constVAdd ℝ E (-c) '' X := by
  ext y
  simp [sub_eq_neg_add]

/-- For a general core point `c`, the faces of `(X - c)°` of rank `k` are
as many as the faces of `X` of rank `j`, where `j + k = d + 1`. The bijection is the translation
`Face.mapAffineEquiv` followed by `polarFaceEquiv`. -/
theorem natCard_rank_polar_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) {j k : ℕ}
    (hjk : j + k = finrank ℝ E + 1) :
    Nat.card {H : Face (polar ((fun y ↦ y - c) '' X)) // H.rank = k} =
      Nat.card {G : Face X // G.rank = j} := by
  set e : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-c)
  have hX' : PolytopeSet (e '' X) := hX.image e.toAffineMap
  have h0' : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ e '' X := image_sub_eq X c ▸ core_image_sub hc
  rw [image_sub_eq X c]
  refine (Nat.card_congr ((((Face.mapAffineEquiv (P := X) e).trans
    (polarFaceEquiv hX' h0')).toEquiv.trans OrderDual.ofDual).subtypeEquiv fun G ↦ ?_)).symm
  have h1 := rank_add_rank_polarFaceEquiv hX' h0' (Face.mapAffineEquiv e G)
  have h2 := Face.rank_mapAffineEquiv e G
  change G.rank = j ↔ (OrderDual.ofDual (polarFaceEquiv hX' h0' (Face.mapAffineEquiv e G))).rank = k
  omega

/-- For a general core point `c`, `s((X - c)°) = s(X)`. -/
theorem faceCount_polar_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    faceCount (polar ((fun y ↦ y - c) '' X)) = faceCount X := by
  have hX' : PolytopeSet (AffineEquiv.constVAdd ℝ E (-c) '' X) :=
    hX.image (AffineEquiv.constVAdd ℝ E (-c)).toAffineMap
  rw [image_sub_eq X c, faceCount_polar_eq hX' (image_sub_eq X c ▸ core_image_sub hc),
    faceCount_image_affineEquiv]

end KalaiD5
