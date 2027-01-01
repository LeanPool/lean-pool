/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Cone
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Geometry of the finite-block construction

An alternative to the uniform Carathéodory rounding bound is to choose a
lowest counterexample in a compact set of predecessors of the original target.
A pointwise separation argument at this single counterexample suffices.
Limiting directions of small increments generate rays in the closed additive
set, as can be seen by rounding just one scalar.

The last theorem gives the geometric reduction to a local correction step.
Its assumptions on the class of pass sets are explicit.
-/

open Set Filter Metric Submodule
open scoped Topology NNReal

noncomputable section

namespace Dugue

variable {d : ℕ}

local notation "E" => Fin d → ℝ
local notation "Form" => (Fin d → ℝ) →L[ℝ] ℝ

/-- The elementary cone properties used in separation and compactness. -/
structure ConeFacts (D : Set E) : Prop where
  closed : IsClosed D
  zero : 0 ∈ D
  add : ∀ {x y}, x ∈ D → y ∈ D → x + y ∈ D
  scale : ∀ {t : ℝ} {x}, 0 ≤ t → x ∈ D → t • x ∈ D

theorem closedCone_facts (S : Set E) : ConeFacts (closedCone S) where
  closed := isClosed_closure
  zero := subset_closure (Submodule.zero_mem (Submodule.span ℝ≥0 S))
  add hx hy := map_mem_closure₂ continuous_add hx hy
    (fun _ hx _ hy => (Submodule.span ℝ≥0 S).add_mem hx hy)
  scale {t} {_} ht hx := map_mem_closure (by fun_prop) hx
    (fun _ hy => (Submodule.span ℝ≥0 S).smul_mem (⟨t, ht⟩ : ℝ≥0) hy)

theorem subset_closedCone (S : Set E) : S ⊆ closedCone S :=
  fun _ hx => subset_closure (Submodule.subset_span hx)

/-- Strong separation from a closed cone, with the separating level moved to zero. -/
theorem ConeFacts.separate {D : Set E} (hD : ConeFacts D) {p : E} (hp : p ∉ D) :
    ∃ h : Form, h p < 0 ∧ ∀ x ∈ D, 0 ≤ h x := by
  have hc : Convex ℝ D := fun _ hx _ hy _ _ ha hb _ => hD.add (hD.scale ha hx) (hD.scale hb hy)
  obtain ⟨h, u, hpu, hu⟩ := geometric_hahn_banach_point_closed hc hD.closed hp
  have hu0 : u < 0 := by simpa using hu 0 hD.zero
  refine ⟨h, hpu.trans hu0, fun x hx => ?_⟩
  by_contra! hn
  have hlt := hu _ (hD.scale (div_pos_of_neg_of_neg hu0 hn).le hx)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at hlt
  exact lt_irrefl _ hlt

/-- The lineality space as a linear subspace, without choosing coordinates. -/
def linealitySpace (S : Set E) : Submodule ℝ E where
  carrier := lineality S
  zero_mem' := ⟨(closedCone_facts S).zero, by simpa using (closedCone_facts S).zero⟩
  add_mem' {x y} hx hy := by
    have hD := closedCone_facts S
    exact ⟨hD.add hx.1 hy.1, by rw [neg_add]; exact hD.add hx.2 hy.2⟩
  smul_mem' t x hx := by
    have hD := closedCone_facts S
    rcases le_total 0 t with ht | ht
    · exact ⟨hD.scale ht hx.1, by rw [← smul_neg]; exact hD.scale ht hx.2⟩
    · have hn := neg_nonneg.mpr ht
      exact ⟨by simpa using hD.scale hn hx.2, by simpa using hD.scale hn hx.1⟩

/-- A complement to the lineality gives a pointed cone in the same ambient space. -/
theorem pointed_reduction {S : Set E} (hS : IsClosed S) (h0 : 0 ∈ S)
    (ha : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) (hL : lineality S ⊆ S) :
    ∃ (π : E →L[ℝ] E) (T D : Set E), S = π ⁻¹' T ∧
      IsClosed T ∧ 0 ∈ T ∧ (∀ {x y}, x ∈ T → y ∈ T → x + y ∈ T) ∧
      T ⊆ D ∧ ConeFacts D ∧ ∀ x ∈ D, -x ∈ D → x = 0 := by
  obtain ⟨V, hV⟩ := (linealitySpace S).exists_isCompl
  let π : E →L[ℝ] E := (V.projection _ hV.symm).toContinuousLinearMap
  have hv (x : E) : π x ∈ V := V.projection_apply_mem hV.symm x
  have hl (x : E) : x - π x ∈ linealitySpace S := by
    change x - V.projection _ hV.symm x ∈ _
    rw [← V.projection_eq_self_sub_projection hV.symm]
    exact (linealitySpace S).projection_apply_mem hV x
  have hC := closedCone_facts S
  refine ⟨π, S ∩ V, closedCone S ∩ V, ?_, hS.inter V.isClosed_of_finiteDimensional,
    ⟨h0, V.zero_mem⟩, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have h := ha hx (hL ((linealitySpace S).neg_mem (hl x)))
      exact ⟨by simpa using h, hv x⟩
    · intro hx
      have hp : π x ∈ S := hx.1
      simpa using ha (hL (hl x)) hp
  · exact fun hx hy => ⟨ha hx.1 hy.1, V.add_mem hx.2 hy.2⟩
  · exact fun _ hx => ⟨subset_closedCone S hx.1, hx.2⟩
  · exact ⟨hC.closed.inter V.isClosed_of_finiteDimensional, ⟨hC.zero, V.zero_mem⟩,
      fun hx hy => ⟨hC.add hx.1 hy.1, V.add_mem hx.2 hy.2⟩,
      fun ht hx => ⟨hC.scale ht hx.1, V.smul_mem _ hx.2⟩⟩
  · intro x hx hnx
    have hm : x ∈ linealitySpace S ⊓ V := ⟨⟨hx.1, hnx.1⟩, hx.2⟩
    rw [hV.inf_eq_bot] at hm
    exact hm

/-- On a pointed closed cone there is a linear height dominating the norm.
We cover the unit slice by finitely many strict halfspaces. -/
theorem ConeFacts.height {D : Set E} (hD : ConeFacts D)
    (hline : ∀ x ∈ D, -x ∈ D → x = 0) :
    ∃ τ : Form, ∀ x ∈ D, ‖x‖ ≤ τ x := by
  classical
  let A := sphere (0 : E) 1 ∩ D
  have hA : IsCompact A := (isCompact_sphere _ _).inter_right hD.closed
  have hex (x : A) : ∃ h : Form, 1 < h x ∧ ∀ y ∈ D, 0 ≤ h y := by
    have hn : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property.1
    have hneg : -(x : E) ∉ D := by
      intro hx
      rw [hline _ x.property.2 hx, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨h, hneg, hpos⟩ := hD.separate hneg
    rw [map_neg, neg_lt_zero] at hneg
    refine ⟨(2 / h x) • h, ?_, fun y hy => mul_nonneg (by positivity) (hpos y hy)⟩
    change 1 < 2 / h x * h x
    rw [div_mul_cancel₀ _ hneg.ne']
    norm_num
  choose h hh using hex
  obtain ⟨I, hI⟩ := hA.elim_finite_subcover (fun x : A => {y | 1 < h x y})
    (fun x => isOpen_lt continuous_const (h x).continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hh ⟨x, hx⟩).1⟩)
  let τ : Form := ∑ i ∈ I, h i
  have ht (y : E) (hy : y ∈ A) : 1 ≤ τ y := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hI hy)
    change 1 < h i y at hi'
    unfold τ
    rw [sum_apply]
    exact hi'.le.trans (Finset.single_le_sum (fun j _ => (hh j).2 y hy.2) hi)
  refine ⟨τ, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnx := norm_pos_iff.mpr hx0
  have hhx := ht (‖x‖⁻¹ • x) ⟨mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']),
    hD.scale (by positivity) hx⟩
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hnx, one_mul] at hhx
  exact hhx

theorem ConeFacts.compact_below {D : Set E} (hD : ConeFacts D)
    {τ : Form} (ht : ∀ x ∈ D, ‖x‖ ≤ τ x) (M : ℝ) :
    IsCompact (D ∩ {x | τ x ≤ M}) := by
  refine (isCompact_closedBall (0 : E) M).of_isClosed_subset
    (hD.closed.inter (isClosed_le τ.continuous continuous_const)) ?_
  exact fun x hx => mem_closedBall_zero_iff.mpr ((ht x hx.1).trans hx.2)

/-- Directions in which every nonnegative real multiple belongs to the semigroup. -/
def rays (T : Set E) : Set E := {x | ∀ t : ℝ, 0 ≤ t → t • x ∈ T}

theorem rays_facts {T : Set E} (hT : IsClosed T) (h0 : 0 ∈ T)
    (ha : ∀ {x y}, x ∈ T → y ∈ T → x + y ∈ T) :
    ConeFacts (rays T) where
  closed := by
    simp only [rays, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      hT.preimage (f := fun x : E => t • x) (by fun_prop)
  zero := fun t _ => by simpa using h0
  add hx hy := fun t ht => by rw [smul_add]; exact ha (hx t ht) (hy t ht)
  scale ht hx := fun r hr => by rw [smul_smul]; exact hx _ (mul_nonneg hr ht)

theorem rays_subset (T : Set E) : rays T ⊆ T :=
  fun _ hx => by simpa using hx 1 zero_le_one

/-- Multiples of shrinking increments approximate each point on the limiting ray.
Only the scalar multiplying a single increment needs to be rounded down. -/
theorem ray_of_small_increments {T : Set E} (hT : IsClosed T) (h0 : 0 ∈ T)
    (ha : ∀ {x y}, x ∈ T → y ∈ T → x + y ∈ T)
    {u : ℕ → E} {b : ℕ → ℝ} {v : E}
    (hu : Tendsto u atTop (𝓝 v)) (hb : Tendsto b atTop (𝓝 0))
    (hb0 : ∀ n, 0 < b n) (hm : ∀ n, b n • u n ∈ T) :
    v ∈ rays T := by
  intro t ht
  let k (n : ℕ) := ⌊t / b n⌋₊
  have hlimit : Tendsto (fun n => (k n : ℝ) * b n) atTop (𝓝 t) := by
    have hlo : Tendsto (fun n => t - b n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
    · intro n
      have hlt := (div_lt_iff₀ (hb0 n)).mp (Nat.lt_floor_add_one (t / b n))
      change t - b n ≤ (⌊t / b n⌋₊ : ℝ) * b n
      linarith
    · intro n
      exact (le_div_iff₀ (hb0 n)).mp (Nat.floor_le (div_nonneg ht (hb0 n).le))
  apply hT.mem_of_tendsto (hlimit.smul hu)
  refine Eventually.of_forall fun n => ?_
  rw [mul_smul, Nat.cast_smul_eq_nsmul]
  have hmul (m : ℕ) : m • (b n • u n) ∈ T := by
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [succ_nsmul]; exact ha ih (hm n)
  exact hmul _

/-- A functional strictly positive on the nonzero rays is nonnegative on all
sufficiently small members of the original semigroup. -/
theorem positive_near_zero {T D : Set E} (hT : IsClosed T) (h0 : 0 ∈ T)
    (ha : ∀ {x y}, x ∈ T → y ∈ T → x + y ∈ T) (hTD : T ⊆ D)
    (hD : ConeFacts D) {τ ℓ : Form} (ht : ∀ x ∈ D, ‖x‖ ≤ τ x)
    (hl : ∀ x ∈ rays T, τ x = 1 → 0 < ℓ x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ T, τ x ≤ a → 0 ≤ ℓ x := by
  by_contra! h
  have hbad (n : ℕ) : ∃ x ∈ T, τ x ≤ 1 / ((n : ℝ) + 1) ∧ ℓ x < 0 :=
    h _ (by positivity)
  choose x hxT hle hneg using hbad
  let b (n : ℕ) := τ (x n)
  have hb0 (n : ℕ) : 0 < b n := by
    have hn : x n ≠ 0 := fun hn => by simpa [hn] using hneg n
    exact (norm_pos_iff.mpr hn).trans_le (ht _ (hTD (hxT n)))
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hb0 n).le) hle
  let u (n : ℕ) := (b n)⁻¹ • x n
  have hu (n : ℕ) : τ (u n) = 1 := by
    rw [show u n = (b n)⁻¹ • x n from rfl, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hb0 n).ne'
  have huD (n : ℕ) : u n ∈ D ∩ {y | τ y ≤ 1} :=
    ⟨hD.scale (inv_pos.mpr (hb0 n)).le (hTD (hxT n)), (hu n).le⟩
  obtain ⟨v, _, φ, hφ, hv⟩ := (hD.compact_below ht 1).tendsto_subseq huD
  have hvray := ray_of_small_increments hT h0 ha hv (hb.comp hφ.tendsto_atTop)
    (fun n => hb0 (φ n)) (fun n => by
      simp only [Function.comp_apply, u, smul_inv_smul₀ (hb0 (φ n)).ne']
      exact hxT _)
  have hv1 : τ v = 1 := by
    apply isClosed_eq τ.continuous (continuous_const (y := (1 : ℝ))) |>.mem_of_tendsto hv
    exact Eventually.of_forall (fun n => hu (φ n))
  apply (hl v hvray hv1).not_ge
  apply le_of_tendsto (ℓ.continuous.continuousAt.tendsto.comp hv)
  refine Eventually.of_forall fun n => ?_
  change ℓ ((b (φ n))⁻¹ • x (φ n)) ≤ 0
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hb0 _)).le (hneg _).le

/-- A bounded linear separator of a forbidden target from the small allowed points.
Adding the height makes the separator strictly positive on the nonzero rays. -/
theorem small_separator {T D : Set E} (hT : IsClosed T) (h0 : 0 ∈ T)
    (ha : ∀ {x y}, x ∈ T → y ∈ T → x + y ∈ T) (hTD : T ⊆ D)
    (hD : ConeFacts D) {τ : Form} (ht : ∀ x ∈ D, ‖x‖ ≤ τ x)
    {p : E} (hpD : p ∈ D) (hp : p ∉ T) :
    ∃ (ℓ : Form) (a : ℝ), 0 < a ∧ ℓ p < 0 ∧ (∀ x ∈ D, |ℓ x| ≤ τ x) ∧
      ∀ x ∈ T, τ x ≤ a → 0 ≤ ℓ x := by
  obtain ⟨h, hn, hr⟩ :=
    (rays_facts hT h0 ha).separate
      (show p ∉ rays T from fun hx => hp (rays_subset T hx))
  have htp : 0 ≤ τ p := (norm_nonneg _).trans (ht _ hpD)
  let c := (τ p + 1) / (-h p)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  let f := c • h + τ
  have hf (x : E) : f x = c * h x + τ x := rfl
  have hfp : f p < 0 := by
    have he : c * -h p = τ p + 1 := div_mul_cancel₀ _ (by linarith : -h p ≠ 0)
    rw [hf]
    linarith
  have hfr (x : E) (hx : x ∈ rays T) (htx : τ x = 1) : 0 < f x := by
    rw [hf, htx]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hr _ hx)) zero_lt_one
  obtain ⟨a, ha0, hfa⟩ := positive_near_zero hT h0 ha hTD hD ht hfr
  have hfn : 0 < ‖f‖ := norm_pos_iff.mpr (fun he => by simp [he] at hfp)
  refine ⟨‖f‖⁻¹ • f, a, ha0, mul_neg_of_pos_of_neg (inv_pos.mpr hfn) hfp, ?_,
    fun x hx hxa => mul_nonneg (inv_pos.mpr hfn).le (hfa x hx hxa)⟩
  intro x hx
  change |‖f‖⁻¹ * f x| ≤ τ x
  rw [abs_mul, abs_of_pos (inv_pos.mpr hfn), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (f.le_opNorm x) (inv_pos.mpr hfn).le).trans
    (by rw [inv_mul_cancel_left₀ hfn.ne']; exact ht x hx)

/-- Closure properties needed of the sets passed by individual finite blocks. -/
structure PassFamily (Good : Set E → Prop) : Prop where
  closed : ∀ {U}, Good U → IsClosed U
  add : ∀ {U}, Good U → ∀ {x y}, x ∈ U → y ∈ U → x + y ∈ U
  univ : Good univ
  inter : ∀ {U V}, Good U → Good V → Good (U ∩ V)
  halfspace : ∀ h : Form, Good {x | 0 ≤ h x}
  preimage : ∀ (π : E →L[ℝ] E) {U}, Good U → Good (π ⁻¹' U)

/-- The local analytic task. Given one block passing the small set and the
compact set, as well as the target, all the translated targets already fail.
Produce a block that keeps both sets and rejects the target itself. -/
def LocalCorrection (Good : Set E → Prop) : Prop :=
  ∀ (P K U : Set E) (p : E) (τ ℓ : Form) (M : ℝ),
    IsCompact K → 0 < M →
    (∀ x ∈ P, 0 ≤ τ x ∧ 0 ≤ ℓ x) →
    (∀ x ∈ K, 0 < τ x ∧ τ x ≤ 2 * M ∧ |ℓ x| ≤ τ x) →
    (0 < τ p ∧ τ p < M ∧ ℓ p < 0 ∧ |ℓ p| ≤ τ p) →
    Good U → P ⊆ U → K ⊆ U → p ∈ U → (∀ x ∈ K, p - x ∉ U) →
    ∃ V, Good V ∧ P ⊆ V ∧ K ⊆ V ∧ p ∉ V

variable {Good : Set (Fin d → ℝ) → Prop}

/-- Parameters passed by every block constrained to pass A. -/
def forced (Good : Set E → Prop) (A : Set E) : Set E :=
  {x | ∀ U, Good U → A ⊆ U → x ∈ U}

theorem PassFamily.closed_forced (F : PassFamily Good) (A : Set E) :
    IsClosed (forced Good A) := by
  simp only [forced, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun hu => isClosed_iInter fun _ => F.closed hu

theorem PassFamily.forced_subset (F : PassFamily Good) {D A : Set E} (hD : ConeFacts D)
    (hA : A ⊆ D) : forced Good A ⊆ D := by
  intro x hx
  by_contra hn
  obtain ⟨h, hneg, hpos⟩ := hD.separate hn
  exact hneg.not_ge (hx _ (F.halfspace h) (fun y hy => hpos _ (hA hy)))

/-- Compactness amalgamates all individual rejections in one finite block.
The directed cover consists of the open failure sets of the blocks. -/
theorem PassFamily.reject_compact (F : PassFamily Good) {A K : Set E}
    (f : E → E) (hf : Continuous f)
    (hK : IsCompact K) (hx : ∀ x ∈ K, f x ∉ forced Good A) :
    ∃ U, Good U ∧ A ⊆ U ∧ ∀ x ∈ K, f x ∉ U := by
  let I := {U : Set E // Good U ∧ A ⊆ U}
  let : Nonempty I := ⟨⟨Set.univ, F.univ, subset_univ _⟩⟩
  let B (i : I) := {x | f x ∉ i.val}
  have op (i : I) : IsOpen (B i) :=
    (F.closed i.property.1).isOpen_compl.preimage hf
  have cov : K ⊆ ⋃ i, B i := by
    intro x hk
    by_contra hn
    apply hx x hk
    intro U hu hau
    by_contra h
    exact hn (mem_iUnion.mpr ⟨⟨U, hu, hau⟩, h⟩)
  have hd : Directed (· ⊆ ·) B := by
    intro i j
    refine ⟨⟨i.val ∩ j.val, F.inter i.property.1 j.property.1,
      subset_inter i.property.2 j.property.2⟩, ?_, ?_⟩
    · exact fun _ hx h => hx h.1
    · exact fun _ hx h => hx h.2
  obtain ⟨i, hi⟩ := hK.elim_directed_cover B op cov hd
  exact ⟨i.val, i.property.1, i.property.2, fun _ hk => hi hk⟩

/-- Once the band from M to 2M passes, every larger height passes by repeated
halving and addition. -/
theorem high_band {U D : Set E} (hD : ConeFacts D)
    (hadd : ∀ {x y}, x ∈ U → y ∈ U → x + y ∈ U)
    (τ : Form) {M : ℝ} (hm : 0 < M)
    (hband : ∀ x ∈ D, M ≤ τ x → τ x ≤ 2 * M → x ∈ U) :
    ∀ x ∈ D, M ≤ τ x → x ∈ U := by
  have aux (n : ℕ) : ∀ x ∈ D, M ≤ τ x → τ x ≤ n * M → x ∈ U := by
    induction n with
    | zero =>
      intro x hx hlo hhi
      rw [Nat.cast_zero, zero_mul] at hhi
      exact (hm.not_ge (hlo.trans hhi)).elim
    | succ n ih =>
      intro x hx hlo hhi
      by_cases h : τ x ≤ 2 * M
      · exact hband _ hx hlo h
      rw [Nat.cast_succ] at hhi
      have he : τ ((2 : ℝ)⁻¹ • x) = (2 : ℝ)⁻¹ * τ x := by rw [map_smul, smul_eq_mul]
      have hy := ih _ (hD.scale (by norm_num : 0 ≤ (2 : ℝ)⁻¹) hx)
        (by rw [he]; linarith) (by rw [he]; linarith)
      have hz := hadd hy hy
      rw [← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] at hz
      exact hz
  intro x hx hlo
  obtain ⟨n, hn⟩ := exists_nat_gt (τ x / M)
  exact aux n x hx hlo ((div_lt_iff₀ hm).mp hn).le

/-- The geometric induction on a pointed cone. Minimal height replaces the
slab index. The compact set of predecessors is cut out by g − p ∈ T, so it
contains no member of T when g is forbidden. -/
theorem separate_pointed (F : PassFamily Good) (step : LocalCorrection Good)
    {T D : Set E} (hT : IsClosed T) (h0 : 0 ∈ T)
    (ha : ∀ {x y}, x ∈ T → y ∈ T → x + y ∈ T) (hTD : T ⊆ D)
    (hD : ConeFacts D) (hline : ∀ x ∈ D, -x ∈ D → x = 0)
    {g : E} (hg : g ∉ T) :
    ∃ U, Good U ∧ T ⊆ U ∧ g ∉ U := by
  by_cases hgD : g ∈ D
  · obtain ⟨τ, ht⟩ := hD.height hline
    have ht0 (x : E) (hx : x ∈ D) : 0 ≤ τ x := (norm_nonneg _).trans (ht x hx)
    let M := τ g + 1
    have hm : 0 < M := add_pos_of_nonneg_of_pos (ht0 _ hgD) zero_lt_one
    have hgM : τ g < M := lt_add_one _
    let A := T ∪ (D ∩ {x | M ≤ τ x})
    have hAD : A ⊆ D := union_subset hTD inter_subset_left
    have hFD := F.forced_subset hD hAD
    by_contra! h
    have hgf : g ∈ forced Good A :=
      fun U hu hau => h U hu (subset_union_left.trans hau)
    let B := forced Good A ∩ {x | g - x ∈ T}
    have hBound (x : E) (hx : x ∈ B) : τ x ≤ τ g := by
      have hle := ht0 (g - x) (hTD hx.2)
      rwa [map_sub, sub_nonneg] at hle
    have hBc : IsCompact B := (hD.compact_below ht (τ g)).of_isClosed_subset
      ((F.closed_forced A).inter (hT.preimage (continuous_const.sub continuous_id)))
      (fun x hx => ⟨hFD hx.1, hBound x hx⟩)
    obtain ⟨p, hp, hmin⟩ := hBc.exists_isMinOn ⟨g, hgf, by simpa using h0⟩
      τ.continuous.continuousOn
    have hpM := (hBound p hp).trans_lt hgM
    have hpD := hFD hp.1
    have hpT : p ∉ T := fun he => hg (by simpa using ha hp.2 he)
    have hp0 := (norm_pos_iff.mpr (show p ≠ 0 from fun he => hpT (he ▸ h0))).trans_le (ht p hpD)
    obtain ⟨ℓ, a, ha0, hlp, hl, hsmall⟩ := small_separator hT h0 ha hTD hD ht hpD hpT
    let P := T ∩ {x | τ x ≤ a}
    let K := ((T ∩ {x | τ x ≤ M}) ∩ {x | a ≤ τ x}) ∪
      ((D ∩ {x | τ x ≤ 2 * M}) ∩ {x | M ≤ τ x})
    have hK : IsCompact K := by
      have hc : IsCompact (T ∩ {x | τ x ≤ M}) := (hD.compact_below ht M).of_isClosed_subset
        (hT.inter (isClosed_le τ.continuous continuous_const)) (fun _ h => ⟨hTD h.1, h.2⟩)
      exact (hc.inter_right (isClosed_le continuous_const τ.continuous)).union
        ((hD.compact_below ht _).inter_right (isClosed_le continuous_const τ.continuous))
    have hKA : K ⊆ A := by
      rintro x (hx | hx)
      · exact Or.inl hx.1.1
      · exact Or.inr ⟨hx.1.1, hx.2⟩
    have hkpos (x : E) (hx : x ∈ K) : 0 < τ x ∧ τ x ≤ 2 * M ∧ |ℓ x| ≤ τ x := by
      refine ⟨?_, ?_, hl x (hAD (hKA hx))⟩
      · exact hx.elim (fun h => ha0.trans_le h.2) (fun h => hm.trans_le h.2)
      · exact hx.elim (fun h => le_trans h.1.2 (by linarith : M ≤ 2 * M)) (fun h => h.1.2)
    have hrej (x : E) (hx : x ∈ K) : p - x ∉ forced Good A := by
      intro he
      rcases hx with hxt | hxh
      · have hm' : p - x ∈ B := ⟨he, by
          change g - (p - x) ∈ T
          rw [← sub_add]
          exact ha hp.2 hxt.1.1⟩
        have hle : τ p ≤ τ (p - x) := hmin hm'
        rw [map_sub] at hle
        exact (ha0.trans_le hxt.2).not_ge (by linarith)
      · have hle := ht0 _ (hFD he)
        rw [map_sub] at hle
        exact hpM.not_ge (le_trans hxh.2 (sub_nonneg.mp hle))
    obtain ⟨U, hu, hau, hfail⟩ := F.reject_compact (fun x => p - x)
      (continuous_const.sub continuous_id) hK hrej
    have hPA : P ⊆ A := fun _ hx => Or.inl hx.1
    obtain ⟨V, hv, hpv, hkv, hnv⟩ := step P K U p τ ℓ M hK hm
      (fun x hx => ⟨ht0 x (hTD hx.1), hsmall x hx.1 hx.2⟩) hkpos
      ⟨hp0, hpM, hlp, hl p hpD⟩ hu (hPA.trans hau) (hKA.trans hau) (hp.1 _ hu hau) hfail
    apply hnv
    apply hp.1 V hv
    have hbig := high_band hD (F.add hv) τ hm (U := V)
      (fun _ hx hlo hhi => hkv (Or.inr ⟨⟨hx, hhi⟩, hlo⟩))
    rintro x (hx | hx)
    · rcases le_total (τ x) a with hxa | hxa
      · exact hpv ⟨hx, hxa⟩
      rcases le_total (τ x) M with hxm | hxm
      · exact hkv (Or.inl ⟨⟨hx, hxm⟩, hxa⟩)
      exact hbig x (hTD hx) hxm
    · exact hbig x hx.1 hx.2
  · obtain ⟨h, hn, hpos⟩ := hD.separate hgD
    exact ⟨_, F.halfspace h, fun x hx => hpos x (hTD hx), hn.not_ge⟩

/-- Under the finite-block closure properties and the local correction step,
every forbidden signed parameter is rejected by a block passing the whole set.
This includes the case of zero-dimensional quotient. -/
theorem separate_forbidden (F : PassFamily Good) (step : LocalCorrection Good)
    {S : Set E} (hS : IsClosed S) (h0 : 0 ∈ S)
    (ha : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) (hL : lineality S ⊆ S)
    {g : E} (hg : g ∉ S) :
    ∃ U, Good U ∧ S ⊆ U ∧ g ∉ U := by
  obtain ⟨π, T, D, hπ, hT, hT0, hTa, hTD, hD, hline⟩ := pointed_reduction hS h0 ha hL
  rw [hπ] at hg ⊢
  obtain ⟨U, hu, htu, hn⟩ := separate_pointed F step hT hT0 hTa hTD hD hline
    (show π g ∉ T from hg)
  exact ⟨_, F.preimage π hu, preimage_mono htu, hn⟩

/-- Every compact forbidden set can be rejected by a single finite block. -/
theorem reject_forbidden_compact (F : PassFamily Good) (step : LocalCorrection Good)
    {S : Set E} (hS : IsClosed S) (h0 : 0 ∈ S)
    (ha : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) (hL : lineality S ⊆ S)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ Sᶜ) :
    ∃ U, Good U ∧ S ⊆ U ∧ Disjoint K U := by
  have hx (x : E) (hk : x ∈ K) : id x ∉ forced Good S := by
    obtain ⟨U, hu, hsu, hn⟩ := separate_forbidden F step hS h0 ha hL (hKS hk)
    exact fun h => hn (h U hu hsu)
  obtain ⟨U, hu, hsu, hn⟩ := F.reject_compact id continuous_id hK hx
  exact ⟨U, hu, hsu, Set.disjoint_left.mpr (fun _ hk => hn _ hk)⟩

/-- Countably many compact failures suffice, even when the complement is empty. -/
theorem compact_rejections (F : PassFamily Good) (step : LocalCorrection Good)
    {S : Set E} (hS : IsClosed S) (h0 : 0 ∈ S)
    (ha : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) (hL : lineality S ⊆ S) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧
      (∀ n, ∃ U, Good U ∧ S ⊆ U ∧ Disjoint (K n) U) ∧ Sᶜ ⊆ ⋃ n, K n := by
  have : LocallyCompactSpace (Sᶜ : Set E) := hS.isOpen_compl.locallyCompactSpace
  have hs : IsSigmaCompact (Sᶜ : Set E) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hK, hcov⟩ := hs
  refine ⟨K, hK, fun n => reject_forbidden_compact F step hS h0 ha hL (hK n) ?_, hcov.ge⟩
  exact (subset_iUnion K n).trans hcov.le

open scoped Pointwise

/-- Lineality saturation is precisely translation invariance along the lineality. -/
theorem lineality_subset_iff {S : Set E} (h0 : 0 ∈ S)
    (ha : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) :
    lineality S ⊆ S ↔ S + lineality S = S := by
  constructor
  · intro hl
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ha hx (hl hy)
    · exact fun x hx => ⟨x, hx, 0, (linealitySpace S).zero_mem, add_zero x⟩
  · intro he x hx
    have h : x ∈ S + lineality S := ⟨0, h0, x, hx, zero_add x⟩
    rwa [he] at h

theorem closedCone_subset_of_orthant {S : Set E} (hS : S ⊆ Ici 0) : closedCone S ⊆ Ici 0 := by
  refine closure_minimal ?_ isClosed_Ici
  intro x hx
  change x ∈ Submodule.span ℝ≥0 S at hx
  change 0 ≤ x
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy
  | smul t x _ hx =>
    rw [NNReal.smul_def]
    exact fun i => mul_nonneg t.coe_nonneg (hx i)

/-- Lineality saturation is automatic for subsets of the nonnegative orthant
that contain the origin. -/
theorem lineality_subset_of_orthant {S : Set E} (h0 : 0 ∈ S) (hS : S ⊆ Ici 0) :
    lineality S ⊆ S := by
  intro x hx
  have h1 : 0 ≤ x := closedCone_subset_of_orthant hS hx.1
  have h2 : 0 ≤ -x := closedCone_subset_of_orthant hS hx.2
  rwa [le_antisymm (neg_nonneg.mp h2) h1]

/-- The resulting allowable set is a countable intersection of pass sets. -/
theorem pass_intersection (F : PassFamily Good) (step : LocalCorrection Good)
    {S : Set E} (hS : IsClosed S) (h0 : 0 ∈ S)
    (ha : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) (hL : lineality S ⊆ S) :
    ∃ U : ℕ → Set E, (∀ n, Good (U n)) ∧ S = ⋂ n, U n := by
  obtain ⟨K, _, hu, hcov⟩ := compact_rejections F step hS h0 ha hL
  choose U hU hSU hsep using hu
  refine ⟨U, hU, Set.Subset.antisymm (subset_iInter hSU) ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hn)
  exact Set.disjoint_left.mp (hsep i) hi (mem_iInter.mp hx i)

end Dugue
