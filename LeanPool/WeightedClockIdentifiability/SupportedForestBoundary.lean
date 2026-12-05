/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse
public import LeanPool.WeightedClockIdentifiability.TransientCoreInvariance

/-! An actual supported directed boundary from ordinary incidence connectivity.
The rank is minimum path length to the sensor. No forest certificate is an input.
One concrete edge label is selected for each exterior vertex, so parallel labels
are handled without changing the incidence topology. -/

@[expose] public section

namespace CXS6106n.SupportedForestBoundary
open Matrix CXS61.PhysicalResponse CXS6106n.ConnectedEdgeResponse
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- A walk of the specified length from a vertex to the sensor at index zero. -/
inductive SensorPath (src dst : E → Fin (n + 1)) : ℕ → Fin (n + 1) → Prop
  | zero : SensorPath src dst 0 0
  | step {k i j} : EdgeAdjacent src dst i j → SensorPath src dst k j →
      SensorPath src dst (k+1) i

omit [Fintype E] [DecidableEq E] in
lemma finite_distance (src dst : E → Fin (n + 1)) (hc : ConnectedToSensor src dst)
    (i : Fin (n + 1)) : ∃ k, SensorPath src dst k i := by
  have hp := hc i
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero⟩
  | head hij _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,.step hij hk⟩

/-- The minimum length of a path to the sensor at index zero. -/
def distance (src dst : E → Fin (n + 1)) (hc : ConnectedToSensor src dst)
    (i : Fin (n + 1)) : ℕ := by
  classical
  exact Nat.find (finite_distance src dst hc i)

omit [Fintype E] [DecidableEq E] in
lemma distance_parent (src dst : E → Fin (n + 1)) (hc : ConnectedToSensor src dst)
    (i : Fin (n + 1)) (hi : i ≠ 0) :
    ∃ j e, distance src dst hc j < distance src dst hc i ∧
      ((src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)) := by
  classical
  have hp : SensorPath src dst (distance src dst hc i) i :=
    Nat.find_spec (finite_distance src dst hc i)
  generalize hk : distance src dst hc i = k at hp
  cases hp with
  | zero => exact (hi rfl).elim
  | @step k i j hij hj =>
    obtain ⟨e,he⟩ := hij.2
    refine ⟨j,e,?_,he⟩
    have hmin : distance src dst hc j ≤ k := Nat.find_min' _ hj
    omega

/-- This structure is built below from ordinary topology, not assumed by the
boundary existence theorem. It retains the actual selected oriented label. -/
structure Selection (src dst : E → Fin (n + 1)) (p : Fin (n + 1) → Prop) where
  /-- The rank used to order vertices by their forest depth. -/
  rank : Fin (n+1) → ℕ
  /-- The parent vertex in the chosen forest orientation. -/
  parent : {i // ¬p i} → Fin (n+1)
  /-- The chosen edge label joining an exterior vertex to its parent. -/
  edge : {i // ¬p i} → E
  decreases : ∀ x, rank (parent x) < rank x.val
  endpoints : ∀ x, (src (edge x) = x.val ∧ dst (edge x) = parent x) ∨
    (src (edge x) = parent x ∧ dst (edge x) = x.val)

variable (src dst : E → Fin (n + 1)) (p : Fin (n + 1) → Prop) [DecidablePred p]

/-- The index selection associated with the chosen forest boundary. -/
def select (hc : ConnectedToSensor src dst) (hroot : p 0) : Selection src dst p := by
  let h : ∀ x : {i // ¬p i}, ∃ j e, distance src dst hc j < distance src dst hc x.val ∧
      ((src e = x.val ∧ dst e = j) ∨ (src e = j ∧ dst e = x.val)) := by
    intro x
    exact distance_parent src dst hc x.val (fun hx => x.property (hx ▸ hroot))
  choose parent edge hd he using h
  exact ⟨distance src dst hc,parent,edge,hd,he⟩

variable (s : Selection src dst p)

omit [Fintype E] [DecidableEq E] [DecidablePred p] in
lemma parent_ne (x : {i // ¬p i}) : s.parent x ≠ x.val := by
  intro he
  have h := s.decreases x
  rw [he] at h
  exact (Nat.lt_irrefl _ h)

omit [Fintype E] [DecidableEq E] [DecidablePred p] in
lemma edge_injective : Function.Injective s.edge := by
  intro x y hxy
  have hx := s.endpoints x
  have hy := s.endpoints y
  rw [← hxy] at hy
  rcases hx with ⟨hx1,hx2⟩ | ⟨hx1,hx2⟩ <;>
    rcases hy with ⟨hy1,hy2⟩ | ⟨hy1,hy2⟩
  · exact Subtype.ext (hx1.symm.trans hy1)
  · have h1 : x.val = s.parent y := hx1.symm.trans hy1
    have h2 : y.val = s.parent x := hy2.symm.trans hx2
    have hd1 := s.decreases x
    have hd2 := s.decreases y
    rw [← h2] at hd1
    rw [← h1] at hd2
    omega
  · have h1 : x.val = s.parent y := hx2.symm.trans hy2
    have h2 : y.val = s.parent x := hy1.symm.trans hx1
    have hd1 := s.decreases x
    have hd2 := s.decreases y
    rw [← h2] at hd1
    rw [← h1] at hd2
    omega
  · exact Subtype.ext (hx2.symm.trans hy2)

/-- Each selected label receives exactly one outgoing unit transition. All
unselected exterior rates and every reverse parent transition are zero. -/
def singleForward (x : {i // ¬p i}) (e : E) : ℝ :=
  if e = s.edge x ∧ src e = x.val then 1 else 0

/-- The unit reverse rate when the chosen edge is oriented toward the exterior vertex. -/
def singleReverse (x : {i // ¬p i}) (e : E) : ℝ :=
  if e = s.edge x ∧ dst e = x.val then 1 else 0

/-- The forward rates on edges outside the selected core. -/
def exteriorForward (e : E) : ℝ := ∑ x : {i // ¬p i}, singleForward src dst p s x e

/-- The reverse rates on edges outside the selected core. -/
def exteriorReverse (e : E) : ℝ := ∑ x : {i // ¬p i}, singleReverse src dst p s x e

omit [DecidablePred p] in
lemma single_generator (x : {i // ¬p i}) (i j : Fin (n + 1)) :
    rateGenerator src dst (singleForward src dst p s x) (singleReverse src dst p s x) i j =
      ((if i = x.val then 1 else 0) - (if i = s.parent x then 1 else 0)) *
        (if j = x.val then 1 else 0) := by
  unfold rateGenerator
  rw [Matrix.mul_apply, Finset.sum_eq_single (s.edge x)]
  · rcases s.endpoints x with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;>
      simp [edgeIncidence,edgeRateTranspose,singleForward,singleReverse,hs,hd,
        (parent_ne src dst p s x)]
  · intro e _ he
    simp [edgeRateTranspose,singleForward,singleReverse,he]
  · simp

lemma exterior_generator (i j : Fin (n + 1)) :
    rateGenerator src dst (exteriorForward src dst p s) (exteriorReverse src dst p s) i j =
      ∑ x : {i // ¬p i},
        ((if i = x.val then 1 else 0) - (if i = s.parent x then 1 else 0)) *
          (if j = x.val then 1 else 0) := by
  have hrows : edgeRateTranspose src dst (exteriorForward src dst p s)
      (exteriorReverse src dst p s) =
      ∑ x : {i // ¬p i}, edgeRateTranspose src dst
        (singleForward src dst p s x) (singleReverse src dst p s x) := by
    ext e j
    simp only [edgeRateTranspose,exteriorForward,exteriorReverse,Matrix.sum_apply]
    rw [← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  have h : rateGenerator src dst (exteriorForward src dst p s)
      (exteriorReverse src dst p s) i j =
      ∑ x : {i // ¬p i}, rateGenerator src dst
        (singleForward src dst p s x) (singleReverse src dst p s x) i j := by
    unfold rateGenerator
    rw [hrows,Matrix.mul_sum,Matrix.sum_apply]
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  exact single_generator src dst p s x i j

lemma exterior_core_column (i j : Fin (n + 1)) (hj : p j) :
    rateGenerator src dst (exteriorForward src dst p s) (exteriorReverse src dst p s) i j = 0 := by
  rw [exterior_generator]
  apply Finset.sum_eq_zero
  intro x _
  have hn : j ≠ x.val := fun he => x.property (he ▸ hj)
  simp [hn]

lemma exterior_column (i : Fin (n + 1)) (j : {i // ¬p i}) :
    rateGenerator src dst (exteriorForward src dst p s) (exteriorReverse src dst p s) i j.val =
      (if i = j.val then 1 else 0) - (if i = s.parent j then 1 else 0) := by
  rw [exterior_generator, Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    have hv : j.val ≠ x.val := fun he => hx (Subtype.ext he.symm)
    simp [hv]
  · simp

/-- The actual exterior killed block, not a supplied matrix certificate. -/
def exteriorBlock : Matrix {i // ¬p i} {i // ¬p i} ℝ :=
  (rateGenerator src dst (exteriorForward src dst p s)
    (exteriorReverse src dst p s)).submatrix Subtype.val Subtype.val

lemma exteriorBlock_entry (i j : {i // ¬p i}) :
    exteriorBlock src dst p s i j =
      (if i = j then 1 else 0) - (if i.val = s.parent j then 1 else 0) := by
  rw [exteriorBlock,Matrix.submatrix_apply,exterior_column]
  simp only [Subtype.val_inj]

lemma exteriorBlock_offdiag : ∀ i j, i ≠ j → exteriorBlock src dst p s i j ≤ 0 := by
  intro i j hij
  rw [exteriorBlock_entry]
  simp only [ite_eq_right hij,zero_sub]
  split_ifs <;> norm_num

lemma exteriorBlock_column_sum (j : {i // ¬p i}) :
    (∑ i, exteriorBlock src dst p s i j) = if p (s.parent j) then 1 else 0 := by
  simp only [exteriorBlock_entry,Finset.sum_sub_distrib]
  have hfirst : (∑ i : {i // ¬p i}, if i = j then (1:ℝ) else 0) = 1 := by simp
  rw [hfirst]
  by_cases hp : p (s.parent j)
  · have hh : (∑ i : {i // ¬p i}, if i.val = s.parent j then (1:ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : i.val ≠ s.parent j := fun he => i.property (he ▸ hp)
      simp [hi]
    simp [hp,hh]
  · let y : {i // ¬p i} := ⟨s.parent j,hp⟩
    have hh : (∑ i : {i // ¬p i}, if i.val = s.parent j then (1:ℝ) else 0) = 1 := by
      have he : ∀ i : {i // ¬p i}, i.val = s.parent j ↔ i = y := by
        intro i
        change i.val = y.val ↔ i = y
        exact Subtype.val_inj
      simp only [he]
      simp
    simp [hp,hh]

lemma exteriorBlock_reachesStrict
  : CXS61.PartialGreen.ReachesStrict (exteriorBlock src dst p s) := by
  intro x
  have h : ∀ k, ∀ x : {i // ¬p i}, s.rank x.val = k →
      ∃ j, Relation.ReflTransGen (fun i j => exteriorBlock src dst p s j i < 0) x j ∧
        0 < ∑ i, exteriorBlock src dst p s i j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx
      by_cases hp : p (s.parent x)
      · refine ⟨x,.refl,?_⟩
        rw [exteriorBlock_column_sum,ite_eq_left hp]
        norm_num
      · let y : {i // ¬p i} := ⟨s.parent x,hp⟩
        obtain ⟨j,hpath,hj⟩ := ih (s.rank y.val) (by simpa [y,hx] using s.decreases x) y rfl
        refine ⟨j,hpath.head ?_,hj⟩
        have hne : y ≠ x := fun he => parent_ne src dst p s x (congrArg Subtype.val he)
        rw [exteriorBlock_entry,ite_eq_right hne]
        simp [y]
  exact h (s.rank x.val) x rfl

theorem exteriorBlock_isUnit : IsUnit (exteriorBlock src dst p s) := by
  apply CXS61.PartialGreen.isUnit_of_reachesStrict _ (exteriorBlock_offdiag src dst p s)
  · intro j
    rw [exteriorBlock_column_sum]
    split_ifs <;> norm_num
  · exact exteriorBlock_reachesStrict src dst p s


omit [DecidableEq E] in
lemma rateGenerator_add (f r f' r' : E → ℝ) :
    rateGenerator src dst (f+f') (r+r') =
      rateGenerator src dst f r + rateGenerator src dst f' r' := by
  have h : edgeRateTranspose src dst (f+f') (r+r') =
      edgeRateTranspose src dst f r + edgeRateTranspose src dst f' r' := by
    ext e i
    simp only [edgeRateTranspose,Pi.add_apply,Matrix.add_apply]
    ring
  unfold rateGenerator
  rw [h,Matrix.mul_add]

/-- The full forward rates assembled from core and exterior edges. -/
def forward (f₀ : E → ℝ) : E → ℝ := f₀ + exteriorForward src dst p s
/-- The full reverse rates assembled from core and exterior edges. -/
def reverse (r₀ : E → ℝ) : E → ℝ := r₀ + exteriorReverse src dst p s

/-- The isolated seed has no rates on any exterior-involving label. This
permits every controlled core seed and permits uncontrolled core edges to be
zero; it does not silently discard an exterior label with a nonzero seed. -/
def SeedSupported (f₀ r₀ : E → ℝ) : Prop :=
  ∀ e, ¬(p (src e) ∧ p (dst e)) → f₀ e = 0 ∧ r₀ e = 0

omit [DecidableEq E] [DecidablePred p] in
lemma seed_exterior_column (f₀ r₀ : E → ℝ) (hs : SeedSupported src dst p f₀ r₀)
    (i j : Fin (n + 1)) (hj : ¬p j) : rateGenerator src dst f₀ r₀ i j = 0 := by
  classical
  unfold rateGenerator
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : p (src e) ∧ p (dst e)
  · have hjs : j ≠ src e := fun hh => hj (hh ▸ he.1)
    have hjd : j ≠ dst e := fun hh => hj (hh ▸ he.2)
    simp [edgeRateTranspose,hjs,hjd]
  · obtain ⟨hf,hr⟩ := hs e he
    simp [edgeRateTranspose,hf,hr]

omit [DecidableEq E] [DecidablePred p] in
lemma seed_exterior_row (f₀ r₀ : E → ℝ) (hs : SeedSupported src dst p f₀ r₀)
    (i j : Fin (n + 1)) (hi : ¬p i) : rateGenerator src dst f₀ r₀ i j = 0 := by
  classical
  unfold rateGenerator
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : p (src e) ∧ p (dst e)
  · have his : i ≠ src e := fun hh => hi (hh ▸ he.1)
    have hid : i ≠ dst e := fun hh => hi (hh ▸ he.2)
    simp [edgeIncidence,his,hid]
  · obtain ⟨hf,hr⟩ := hs e he
    simp [edgeRateTranspose,hf,hr]

omit [Fintype E] in
lemma core_rates_preserved (f₀ r₀ : E → ℝ) (e : E)
    (he : p (src e) ∧ p (dst e)) :
    forward src dst p s f₀ e = f₀ e ∧ reverse src dst p s r₀ e = r₀ e := by
  have hf : exteriorForward src dst p s e = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hh : src e ≠ x.val := fun hx => x.property (hx ▸ he.1)
    simp [singleForward,hh]
  have hr : exteriorReverse src dst p s e = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hh : dst e ≠ x.val := fun hx => x.property (hx ▸ he.2)
    simp [singleReverse,hh]
  simp [forward,reverse,hf,hr]

/-- All actual exterior root injections vanish because the sensor is in the
core and no exterior transition leaves a core vertex. -/
lemma root_injection_zero (f₀ r₀ : E → ℝ) (hs : SeedSupported src dst p f₀ r₀)
    (hroot : p 0) (i : {i // ¬p i}) :
    rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀) i.val 0 = 0 := by
  rw [forward,reverse,rateGenerator_add]
  simp only [Matrix.add_apply]
  rw [seed_exterior_row src dst p f₀ r₀ hs _ _ i.property,
    exterior_core_column src dst p s _ _ hroot,add_zero]

/-- The equivalence for indexing hidden vertices in the exterior. -/
def hiddenExteriorEquiv (hroot : p 0) :
    {i : Fin n // ¬p i.succ} ≃ {i : Fin (n+1) // ¬p i} :=
  Equiv.ofBijective (fun i => ⟨i.val.succ,i.property⟩) (by
    constructor
    · intro i j he
      apply Subtype.ext
      exact Fin.succ_inj.mp (congrArg Subtype.val he)
    · intro x
      rcases Fin.eq_zero_or_eq_succ x.val with hx | ⟨i,hi⟩
      · exact (x.property (hx ▸ hroot)).elim
      · exact ⟨⟨i,hi ▸ x.property⟩,Subtype.ext hi.symm⟩)

/-- The matrix block indexed by the selected core vertices. -/
def coreBlock (f₀ r₀ : E → ℝ) : Matrix {i : Fin n // p i.succ} {i : Fin n // p i.succ} ℝ :=
  (killed (rateGenerator src dst f₀ r₀)).submatrix Subtype.val Subtype.val

/-- The block with core rows and exterior columns in the killed generator. -/
def coupling (f₀ r₀ : E → ℝ) : Matrix {i : Fin n // p i.succ} {i : Fin n // ¬p i.succ} ℝ :=
  (killed (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
    Subtype.val Subtype.val

/-- The matrix block on the hidden exterior vertices. -/
def hiddenExteriorBlock : Matrix {i : Fin n // ¬p i.succ} {i : Fin n // ¬p i.succ} ℝ :=
  (killed (rateGenerator src dst (exteriorForward src dst p s)
    (exteriorReverse src dst p s))).submatrix Subtype.val Subtype.val

lemma hiddenExteriorBlock_isUnit (hroot : p 0) : IsUnit (hiddenExteriorBlock src dst p s) := by
  have h := exteriorBlock_isUnit src dst p s
  have he : hiddenExteriorBlock src dst p s =
      (exteriorBlock src dst p s).submatrix (hiddenExteriorEquiv p hroot) (hiddenExteriorEquiv
        p hroot) := rfl
  rw [he]
  exact (Matrix.isUnit_submatrix_equiv _ _).mpr h

/-- Reindexing the ACTUAL killed generator by core and exterior gives the
upper triangular boundary required by the established invariance module. -/
theorem actual_killed_boundary (f₀ r₀ : E → ℝ)
    (hs : SeedSupported src dst p f₀ r₀) :
    (killed (rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀))).submatrix
      (Equiv.sumCompl (fun i : Fin n => p i.succ)) (Equiv.sumCompl (fun i : Fin n => p i.succ)) =
    TransientCoreInvariance.boundary (coreBlock src dst p f₀ r₀)
      (coupling src dst p s f₀ r₀) (hiddenExteriorBlock src dst p s) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀)
        i.val.succ j.val.succ =
        rateGenerator src dst f₀ r₀ i.val.succ j.val.succ
      rw [forward,reverse,rateGenerator_add]
      simp only [Matrix.add_apply]
      rw [exterior_core_column src dst p s _ _ j.property,add_zero]
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j =>
      change rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀)
        i.val.succ j.val.succ = 0
      rw [forward,reverse,rateGenerator_add]
      simp only [Matrix.add_apply]
      rw [seed_exterior_row src dst p f₀ r₀ hs _ _ i.property,
        exterior_core_column src dst p s _ _ j.property,add_zero]
    | inr j =>
      change rateGenerator src dst (forward src dst p s f₀) (reverse src dst p s r₀)
        i.val.succ j.val.succ =
        rateGenerator src dst (exteriorForward src dst p s) (exteriorReverse src dst p s)
          i.val.succ j.val.succ
      rw [forward,reverse,rateGenerator_add]
      simp only [Matrix.add_apply]
      rw [seed_exterior_column src dst p f₀ r₀ hs _ _ j.property,zero_add]

omit [Fintype E] in
lemma selected_direction (x : {i // ¬p i}) :
    exteriorForward src dst p s (s.edge x) = (if src (s.edge x) = x.val then 1 else 0) ∧
    exteriorReverse src dst p s (s.edge x) = (if dst (s.edge x) = x.val then 1 else 0) := by
  constructor
  · unfold exteriorForward
    rw [Finset.sum_eq_single x]
    · simp [singleForward]
    · intro y _ hy
      have he : s.edge x ≠ s.edge y := fun hh => hy ((edge_injective src dst p s hh).symm)
      simp [singleForward,he]
    · simp
  · unfold exteriorReverse
    rw [Finset.sum_eq_single x]
    · simp [singleReverse]
    · intro y _ hy
      have he : s.edge x ≠ s.edge y := fun hh => hy ((edge_injective src dst p s hh).symm)
      simp [singleReverse,he]
    · simp

omit [Fintype E] in
lemma unselected_zero (e : E) (he : ∀ x, s.edge x ≠ e) :
    exteriorForward src dst p s e = 0 ∧ exteriorReverse src dst p s e = 0 := by
  constructor
  · apply Finset.sum_eq_zero
    intro x _
    simp [singleForward,Ne.symm (he x)]
  · apply Finset.sum_eq_zero
    intro x _
    simp [singleReverse,Ne.symm (he x)]

omit [Fintype E] in
lemma actual_nonneg (f₀ r₀ : E → ℝ) (hf : ∀ e, 0 ≤ f₀ e) (hr : ∀ e, 0 ≤ r₀ e) :
    ∀ e, 0 ≤ forward src dst p s f₀ e ∧ 0 ≤ reverse src dst p s r₀ e := by
  intro e
  constructor
  · apply add_nonneg (hf e)
    apply Finset.sum_nonneg
    intro x _
    unfold singleForward
    split_ifs <;> norm_num
  · apply add_nonneg (hr e)
    apply Finset.sum_nonneg
    intro x _
    unfold singleReverse
    split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] [DecidablePred p] in
lemma seed_supported_barrier (f₀ r₀ b : E → ℝ) (hs : SeedSupported src dst p f₀ r₀) :
    SeedSupported src dst p (fun e => b e*f₀ e) (fun e => b e*r₀ e) := by
  intro e he
  obtain ⟨hf,hr⟩ := hs e he
  simp [hf,hr]

omit [Fintype E] in
/-- Core-only barriers leave every constructed exterior transition unchanged,
so the boundary theorem applies separately at each controlled multiplier. -/
lemma barrier_commutes (f₀ r₀ b : E → ℝ)
    (hb : ∀ e, ¬(p (src e) ∧ p (dst e)) → b e = 1) :
    (fun e => b e * forward src dst p s f₀ e) = forward src dst p s (fun e => b e*f₀ e) ∧
    (fun e => b e * reverse src dst p s r₀ e) = reverse src dst p s (fun e => b e*r₀ e) := by
  constructor
  · funext e
    by_cases he : p (src e) ∧ p (dst e)
    · rw [(core_rates_preserved src dst p s f₀ r₀ e he).1,
        (core_rates_preserved src dst p s (fun e => b e*f₀ e) (fun e => b e*r₀ e) e he).1]
    · simp [forward,hb e he]
  · funext e
    by_cases he : p (src e) ∧ p (dst e)
    · rw [(core_rates_preserved src dst p s f₀ r₀ e he).2,
        (core_rates_preserved src dst p s (fun e => b e*f₀ e) (fun e => b e*r₀ e) e he).2]
    · simp [reverse,hb e he]


end
end CXS6106n.SupportedForestBoundary
