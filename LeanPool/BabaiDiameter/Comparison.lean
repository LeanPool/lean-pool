/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.PartialInjections
public import LeanPool.BabaiDiameter.Products

/-! # A signed expectation for comparing partial observations -/

@[expose] public section

namespace BabaiDiameter

-- PolyChangeOfLaw.lean
section

-- PolyBias
section


namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

/-- The difference of expectations for the same test. -/
def bias (p : Prob V) (F : Perm V → ℝ) :=
  (Mean.law p).E F - (Mean.law (Prob.unif V)).E F

variable {X : Type} [Fintype X]

lemma through (p : Prob V) (F : Perm V → X → ℝ) :
    bias p (fun g => ∑ x, F g x) = ∑ x, bias p (fun g => F g x) := by
  simp only [bias, Mean.through, sum_sub_distrib]

lemma exchange (p : Prob V) (μ : Mean X) (F : Perm V → X → ℝ) :
    bias p (fun g => μ.E (F g)) = μ.E (fun x => bias p (fun g => F g x)) := by
  unfold bias
  rw [Mean.sub, Mean.swap, Mean.swap (Mean.law (Prob.unif V)) μ]

lemma bias_left (p : Prob V) (c : ℝ) (F : Perm V → ℝ) :
    bias p (fun g => c * F g) = c * bias p F := by
  simp only [bias, Mean.left, mul_sub]

lemma bias_right (p : Prob V) (c : ℝ) (F : Perm V → ℝ) :
    bias p (fun g => F g * c) = bias p F * c := by
  simp only [bias, Mean.right, sub_mul]

lemma bias_sq (p : Prob V) (F : Perm V → ℝ) :
    bias p F ^ 2 = bias p fun g => bias p fun g' => F g * F g' := by
  simp_rw [bias_left p, bias_right p (bias p F) F]
  rw [sq]

lemma bias_bound {F : Perm V → ℝ} (h : ∀ g, |F g| ≤ δ) : |bias p F| ≤ 2 * δ := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (p.abs_E_le F h) ((Prob.unif V).abs_E_le F h))

lemma change_bias {F G : Perm V → ℝ} (h : ∀ g, |F g - G g| ≤ δ) :
    |bias p F| ≤ |bias p G| + 2 * δ := by
  have hh := bias_bound (p:=p) h
  rw [bias, Mean.sub, Mean.sub] at hh
  have he := sub_sub_sub_comm (Mean.law p |>.E F) (Mean.law (Prob.unif V) |>.E F)
      (Mean.law p |>.E G) (Mean.law (Prob.unif V) |>.E G)
  rw [← he] at hh
  change |bias p F - bias p G| ≤ _ at hh
  linarith only [hh, abs_sub_abs_le_abs_sub (bias p F) (bias p G)]

end
end PolyDiam.Switch

end

-- PolyCollision
section

/-! # A collision formula for measuring the change of law -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The discrepancy given by `bias p fun g => if obs g = y then a g else 0`. -/
def discrepancy (p : Prob V) (obs : Perm V → Y) (a : Perm V → ℝ) (y : Y) :=
  bias p fun g => if obs g = y then a g else 0

/-- The correlation given by `(Mean.law p).E (fun h => a h g * a h g')`. -/
def correlation (p : Prob V) (a : Perm V → Perm V → ℝ) (g g' : Perm V) :=
  (Mean.law p).E (fun h => a h g * a h g')

lemma collapse (z z' : Y) (a c : ℝ) :
    (∑ y, (if z = y then a else 0) * (if z' = y then c else 0)) =
      if z' = z then a * c else 0 := by
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ,↓reduceIte, mul_ite, mul_zero]
  simp only [eq_comm (a:=z)]

theorem collision (p : Prob V) (obs : Perm V → Y) (a : Perm V → Perm V → ℝ) :
    (Mean.law p).E (fun h => ∑ y, discrepancy p obs (a h) y ^ 2) =
    bias p (fun g => bias p (fun g' =>
      if obs g' = obs g then correlation p a g g' else 0)) := by
  have hh (h) : ∑ y, discrepancy p obs (a h) y ^ 2 =
      bias p (fun g => bias p (fun g' => if obs g' = obs g then a h g * a h g' else 0)) := by
    simp only [discrepancy, bias_sq,← through, collapse]
  simp_rw [hh,← exchange]
  apply congrArg (bias p)
  funext g
  apply congrArg (bias p)
  funext g'
  split
  · rfl
  · rw [Mean.const]

lemma discrepancy_test (obs : Perm V → Y) (a F : Perm V → ℝ)
    (hb : ∀ g, |F g| ≤ 1)
    (hf : ∀ g g', obs g = obs g' → F g = F g') :
    |bias p (fun g => a g * F g)| ≤ ∑ y, |discrepancy p obs a y| := by
  have h (g : Perm V) : a g * F g =
      ∑ y, (if obs g = y then a g else 0) * F g := by simp [ite_mul]
  simp_rw [h]
  rw [through]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  by_cases he : ∃ g, obs g = y
  · obtain ⟨z, rfl⟩ := he
    have hh (g) : (if obs g = obs z then a g else 0) * F g =
        (if obs g = obs z then a g else 0) * F z := by
      split
      · rename_i he'; rw [hf _ _ he']
      · simp
    simp_rw [hh, bias_right, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb z)
  push Not at he
  simp only [discrepancy, he,↓reduceIte, zero_mul, le_refl]

theorem change_of_law (obs : Perm V → Y) (a F : Perm V → Perm V → ℝ)
    (hb : ∀ h g, |F h g| ≤ 1)
    (hf : ∀ h g g', obs g = obs g' → F h g = F h g')
    (hk : ∀ g, |bias p (fun g' => if obs g' = obs g then correlation p a g g' else 0)| ≤ ε) :
    ((Mean.law p).E fun h => bias p (fun g => a h g * F h g)) ^ 2 ≤
      (Fintype.card Y : ℝ) * (2 * ε) := by
  let D := fun h => discrepancy p obs (a h)
  have hh (h) : (bias p (fun g => a h g * F h g)) ^ 2 ≤
      (Fintype.card Y : ℝ) * ∑ y, D h y ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (discrepancy_test obs _ _ (hb h) (hf h)) 2).trans ?_
    simpa [D] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1 : ℝ)) (fun y => |D h y|)
  refine ((Mean.squares _ _).trans (Mean.mono _ hh)).trans ?_
  rw [Mean.left, collision]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bias_bound hk)) (Nat.cast_nonneg _)

end
end PolyDiam.Switch

end

-- PolyKernel
section

/-! # The pair kernel is a probability of covering a union -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

/-- The labels given by `univ.image (onTuple b g R)`. -/
def labels (R : Tuple V b) (g : Perm V) : Finset V := univ.image (onTuple b g R)
/-- The left gate given by `if U ⊆ E.image h then 1 else 0`. -/
def leftGate (E U : Finset V) (h : Perm V) : ℝ := if U ⊆ E.image h then 1 else 0
/-- The sampled given by `ManyStep.gate (E.image h) (onTuple b g R)`. -/
def sampled (E : Finset V) (R : Tuple V b) (h g : Perm V) : ℝ :=
  ManyStep.gate (E.image h) (onTuple b g R)

omit [Fintype V] in
lemma labels_size (R : Tuple V b) (g : Perm V) : (labels R g).card = b := by
  rw [labels, card_image_of_injective _ (onTuple b g R).injective, card_univ, Fintype.card_fin]

omit [Fintype V] in
lemma as_gate (E : Finset V) (R : Tuple V b) (h g : Perm V) :
    sampled E R h g = leftGate E (labels R g) h := by
  simp [sampled, ManyStep.gate, leftGate, labels, image_subset_iff]

omit [Fintype V] in
lemma pair_gate (E U T : Finset V) (h : Perm V) :
    leftGate E U h * leftGate E T h = leftGate E (U ∪ T) h := by
  simp [leftGate, union_subset_iff, ite_and]
  split <;> simp_all

omit [Fintype V] in
lemma cover_local [Finite V] (E U : Finset V) : LocalOn U (fun h => leftGate E U h⁻¹) := by
  let := Fintype.ofFinite V
  intro g h heq
  have he (p : Perm V) : U ⊆ E.image (p⁻¹ : Perm V) ↔ ∀ x ∈ U, p x ∈ E := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := mem_image.mp (h hx)
      rw [← hxy]
      simpa using hy
    intro h x hx
    exact mem_image.mpr ⟨p x, h x hx, p.symm_apply_apply _⟩
  have hh : (∀ x ∈ U, g x ∈ E) ↔ ∀ x ∈ U, h x ∈ E :=
    ⟨fun h' x hx => heq x hx ▸ h' x hx, fun h' x hx => (heq x hx).symm ▸ h' x hx⟩
  simp only [leftGate, he, hh]

lemma cover_unif (E : Finset V) (R : Tuple V b) (g : Perm V) :
    (Mean.law (Prob.unif V)).E (leftGate E (labels R g)) = rho b E := by
  have hh (h : Perm V) : leftGate E (labels R g) h =
      ManyStep.gate E (onTuple b h⁻¹ (onTuple b g R)) := by
    rw [← as_gate, sampled, Family.gate_image]
  simp_rw [show leftGate E (labels R g) = _ from funext hh]
  rw [← reverse_E (Prob.unif V) (fun h => ManyStep.gate E (onTuple b h (onTuple b g R)))]
  exact unif_gate E (onTuple b g R)

lemma cover_compare (h : Five.Close p k ε) (hn : k ≤ Fintype.card V)
    (E U : Finset V) (hu : U.card ≤ k) : |bias p (leftGate E U)| ≤ ε := by
  have hh := local_transfer (reverse_err h) hu hn _ (cover_local E U)
    (by intro g; unfold leftGate; split <;> simp)
  have ht (q : Prob V) :
      q.reverse.E (fun g => leftGate E U g⁻¹) = (Mean.law q).E (leftGate E U) := by
    change (Mean.law q.reverse).E _ = _
    rw [reverse_E]
    simp only [inv_inv]
  rw [ht] at hh
  unfold bias
  rw [← ht (Prob.unif V)]
  exact hh

lemma correlation_close (h : Five.Close p k ε) (hn : k ≤ Fintype.card V)
    (hb : 2 * b ≤ k) (E : Finset V) (R : Tuple V b) (g g' : Perm V) :
    |correlation p (sampled E R) g g' - correlation (Prob.unif V) (sampled E R) g g'| ≤ ε := by
  simp only [correlation, as_gate, pair_gate]
  exact cover_compare h hn _ _ ((card_union_le _ _).trans (by rw [labels_size, labels_size]; omega))

end
end PolyDiam.Switch

end

-- PolyPrivate
section

/-! # Interchanging the private images with fixed auxiliary labels -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

omit [DecidableEq V] in
lemma auxiliary (U : Finset V) (hb : b + U.card ≤ Fintype.card V) :
    ∃ D : Tuple V b, ∀ j, D j ∉ U := by
  classical
  have hh : Fintype.card (Fin b) ≤ Fintype.card ↥(Uᶜ : Finset V) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_compl]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨f.trans (Function.Embedding.subtype _), fun j => mem_compl.mp (f j).property⟩

omit [Fintype V] [DecidableEq V] in
lemma reroute {D : Tuple V b} (hd : ∀ j, D j ∉ U) (Y : Tuple V b) :
    ∃ a : Perm V, (∀ x ∈ U, a x = x) ∧ ∀ j, Y j ∉ U → a (D j) = Y j := by
  classical
  let I := {j // Y j ∉ U}
  let F : I → {x // x ∉ U} := fun j => ⟨D j.val, hd _⟩
  let G : I → {x // x ∉ U} := fun j => ⟨Y j.val, j.property⟩
  have hf : Function.Injective F :=
    fun _ _ e => Subtype.ext (D.injective (congrArg Subtype.val e))
  have hg : Function.Injective G :=
    fun _ _ e => Subtype.ext (Y.injective (congrArg Subtype.val e))
  obtain ⟨a, ha⟩ := Perm.exists_extending_pair F G hf hg
  refine ⟨Perm.ofSubtype a, fun x hx => Perm.ofSubtype_apply_of_not_mem a (not_not.mpr hx),?_⟩
  intro j hj
  rw [Perm.ofSubtype_apply_of_mem a (hd j)]
  exact congrArg Subtype.val (ha ⟨j, hj⟩)

/-- The filtered set `(univ.filter (fun j => D j ∉ E.image h)).image R` used by `Switch`. -/
def missing (E : Finset V) (R D : Tuple V b) (h : Perm V) :=
  (univ.filter (fun j => D j ∉ E.image h)).image R

/-- The forced given by `if ∀ x ∈ T, g x ∈ U then 1 else 0`. -/
def forced (U T : Finset V) (g : Perm V) : ℝ :=
  if ∀ x ∈ T, g x ∈ U then 1 else 0

omit [Fintype V] in
lemma reroute_mem (a h : Perm V) (E : Finset V) (x : V) :
    a x ∈ E.image (a * h : Perm V) ↔ x ∈ E.image h := by
  rw [mem_image, mem_image]
  simp only [Perm.mul_apply, a.injective.eq_iff]

lemma moved_gate (E : Finset V) (R D : Tuple V b) (h g a : Perm V)
    (ha : ∀ x ∈ U, a x = x) (ha' : ∀ j, g (R j) ∉ U → a (D j) = g (R j)) :
    leftGate E U (a * h) * sampled E R (a * h) g =
      leftGate E U h * forced U (missing E R D h) g := by
  have eq : U ⊆ E.image (a * h : Perm V) ↔ U ⊆ E.image h := by
    have he (x) (hx : x ∈ U) : x ∈ E.image (a * h : Perm V) ↔ x ∈ E.image h := by
      have h₀ := reroute_mem a h E x
      rwa [ha x hx] at h₀
    exact ⟨fun hs x hx => (he x hx).mp (hs hx), fun hs x hx => (he x hx).mpr (hs hx)⟩
  simp only [leftGate, eq]
  by_cases hx : U ⊆ E.image h
  · simp only [hx,↓reduceIte, one_mul, sampled, ManyStep.gate, forced]
    apply if_congr _ rfl rfl
    change (∀ j, g (R j) ∈ E.image (a * h : Perm V)) ↔ _
    constructor
    · intro he x hmem
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
      by_contra hu
      exact (mem_filter.mp hj).2 ((reroute_mem a h E _).mp (by rw [ha' _ hu]; exact he j))
    · intro he j
      by_cases hu : g (R j) ∈ U
      · exact eq.mpr hx hu
      rw [← ha' j hu, reroute_mem]
      exact by_contra fun hnot => hu (he _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j, hnot⟩)))
  simp only [hx,↓reduceIte, zero_mul]

end
end PolyDiam.Switch

end

-- PolyMissing
section

/-! # A positive expansion by the indices missed by the auxiliary set -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

/-- The view given by `fun x => g x`. -/
def view (B : Finset V) (g : Perm V) : ↥B → V := fun x => g x

/-- The required given by `if view B g' = view B g then forced U T g' else 0`. -/
def required (B U T : Finset V) (g g' : Perm V) : ℝ :=
  if view B g' = view B g then forced U T g' else 0

lemma shift_left (a : Perm V) (F : Perm V → ℝ) :
    (Mean.law (Prob.unif V)).E F = (Mean.law (Prob.unif V)).E (fun h => F (a * h)) :=
  by symm; exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl

lemma cover_rule (B E : Finset V) (R D : Tuple V b) (g g' : Perm V)
    (hd : ∀ j, D j ∉ labels R g) :
    (if view B g' = view B g then correlation (Prob.unif V) (sampled E R) g g' else 0) =
    (Mean.law (Prob.unif V)).E (fun h =>
      leftGate E (labels R g) h * required B (labels R g) (missing E R D h) g g') := by
  by_cases e : view B g' = view B g
  · obtain ⟨a, ha, ha'⟩ := reroute hd (onTuple b g' R)
    rw [ite_eq_left e, correlation, shift_left a]
    apply Mean.congr
    intro h
    rw [required, ite_eq_left e, as_gate E R _ g]
    exact moved_gate _ _ _ _ _ _ ha ha'
  simp only [e,↓reduceIte, required, mul_zero, Mean.const]

lemma private_rule (p : Prob V) (B E : Finset V) (R D : Tuple V b) (g : Perm V)
    (hd : ∀ j, D j ∉ labels R g)
    (ht : ∀ T, Disjoint B T → T.card ≤ b →
      |bias p (required B (labels R g) T g)| ≤ δ)
    (hf : ∀ j, R j ∉ B) :
    |bias p (fun g' => if view B g' = view B g then
      correlation (Prob.unif V) (sampled E R) g g' else 0)| ≤ rho b E * δ := by
  simp_rw [fun g' => cover_rule B E R D g g' hd]
  rw [exchange,← cover_unif E R g,← Mean.right]
  refine (Mean.abs_le _ _).trans (Mean.mono _ fun h => ?_)
  rw [bias_left, abs_mul]
  have hn : 0 ≤ leftGate E (labels R g) h := by unfold leftGate; split <;> norm_num
  rw [abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_left _ hn
  apply ht
  · apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨j, _, rfl⟩ := mem_image.mp hh
    exact hf j hx
  · exact card_image_le.trans (by simpa only [card_univ, Fintype.card_fin] using
      (card_filter_le (univ : Finset (Fin b)) (fun j => D j ∉ E.image h)))

end
end PolyDiam.Switch

end

-- PolyRestrict
section

/-! # A bound on a simultaneous match, with the visible values prescribed -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

omit [Fintype V] [DecidableEq V] in
lemma view_eq (g g' : Perm V) (B : Finset V) :
    view B g' = view B g ↔ ∀ x ∈ B, g' x = g x :=
  ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h _ x.property⟩

lemma required_eq (g g' : Perm V) (B U T : Finset V) :
    required B U T g g' = if (∀ x ∈ B, g' x = g x) ∧ (∀ x ∈ T, g' x ∈ U) then 1 else 0 := by
  simp only [required, view_eq, forced, ite_and]

lemma req_local (B U T : Finset V) (g : Perm V) : LocalOn (B ∪ T) (required B U T g) := by
  intro h h' he
  have h₁ : (∀ x ∈ B, h x = g x) ↔ (∀ x ∈ B, h' x = g x) :=
    forall_congr' fun x => forall_congr' fun hx => by rw [he x (mem_union_left _ hx)]
  have h₂ : (∀ x ∈ T, h x ∈ U) ↔ (∀ x ∈ T, h' x ∈ U) :=
    forall_congr' fun x => forall_congr' fun hx => by rw [he x (mem_union_right _ hx)]
  simp only [required_eq, h₁, h₂]

lemma req_range (B U T : Finset V) (g h : Perm V) :
    required B U T g h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [required_eq]; split <;> simp

lemma req_of_nonzero {g h : Perm V} (hx : required B U T g h ≠ 0) :
    (∀ x ∈ B, h x = g x) ∧ ∀ x ∈ T, h x ∈ U := by
  rw [required_eq] at hx
  exact by_contra fun e => hx (ite_eq_right e)

lemma req_mono {D : Finset V} (hs : D ⊆ T) (g h : Perm V) :
    required B U T g h ≤ required B U D g h := by
  by_cases he : required B U T g h = 0
  · rw [he]; exact (req_range _ _ _ _ _).1
  obtain ⟨h₁, h₂⟩ := req_of_nonzero he
  refine (req_range _ _ _ _ _).2.trans ?_
  rw [required_eq, ite_eq_left (And.intro h₁ (fun y hy => h₂ _ (hs hy)))]

lemma req_precise (hp : Five.Close p k ε) (hkn : k ≤ Fintype.card V)
    (hm : B.card + T.card ≤ k) (g : Perm V) :
    |bias p (required B U T g)| ≤ ε := by
  apply local_transfer (err_of_close hp) ((card_union_le _ _).trans hm) hkn _ (req_local _ _ _ _)
  intro h
  exact (abs_of_nonneg (req_range _ _ _ _ _).1).trans_le (req_range _ _ _ _ _).2

end
end PolyDiam.Switch

end

-- PolyVisible
section

/-! # Counting images on the visible and the prescribed positions -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

lemma event_count (B U T : Finset V) (g : Perm V)
    (e : Fin m ≃ ↥(B ∪ T : Finset V)) :
    let x := e.toEmbedding.trans (Function.Embedding.subtype _)
    let S := univ.filter fun h => required B U T g h ≠ 0
    (S.image fun h => onTuple m h x).card ≤ U.card ^ T.card := by
  intro x S
  let enc (z : Tuple V m) (a : ↥T) := z (e.symm ⟨a.val, mem_union_right _ a.property⟩)
  have he (h : Perm V) (a : ↥T) : enc (onTuple m h x) a = h a.val := by
    change h (e (e.symm ⟨a.val, mem_union_right _ a.property⟩)).val = _
    rw [Equiv.apply_symm_apply]
  have hm : (Fintype.piFinset (fun _ : ↥T => U)).card = U.card ^ T.card := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe]
  rw [← hm]
  apply card_le_card_of_injOn enc
  · intro z hz
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    refine Fintype.mem_piFinset.mpr fun a => ?_
    rw [he]
    exact (req_of_nonzero (mem_filter.mp hh).2).2 _ a.property
  intro z hz w hw eq
  obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
  obtain ⟨h', hh', rfl⟩ := mem_image.mp hw
  apply Function.Embedding.ext
  intro j
  change h (e j).val = h' (e j).val
  rcases mem_union.mp (e j).property with hB|hT
  · exact ((req_of_nonzero (mem_filter.mp hh).2).1 _ hB).trans
      ((req_of_nonzero (mem_filter.mp hh').2).1 _ hB).symm
  · exact (he _ ⟨_, hT⟩).symm.trans ((congrFun eq ⟨_, hT⟩).trans (he _ _))

theorem req_probability (hd : Disjoint B T) (U : Finset V) (g : Perm V) :
    (Mean.law (Prob.unif V)).E (required B U T g) ≤
    (U.card : ℝ) ^ T.card / (Fintype.card V).descFactorial (B.card + T.card) := by
  let m := (B ∪ T).card
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (B ∪ T))).symm
  let x : Tuple V m := e.toEmbedding.trans (Function.Embedding.subtype _)
  let S := univ.filter fun h => required B U T g h ≠ 0
  let Z := S.image fun h => onTuple m h x
  let F (z : Tuple V m) : ℝ := if z ∈ Z then 1 else 0
  have hZ : (Z.card : ℝ) ≤ (U.card : ℝ) ^ T.card := by
    exact_mod_cast event_count B U T g e
  have he (h : Perm V) : required B U T g h ≤ F (onTuple m h x) := by
    by_cases hh : required B U T g h = 0
    · rw [hh]; unfold F; split <;> norm_num
    have hm : onTuple m h x ∈ Z := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hh⟩)
    rw [show F (onTuple m h x) = 1 from ite_eq_left hm]
    exact (req_range _ _ _ _ _).2
  refine (Mean.mono _ he).trans ?_
  rw [Mean.expectation, Prob.E_unif x F,← mul_sum, label_card,← card_union_of_disjoint hd,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [F,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one] using hZ

end
end PolyDiam.Switch

end

-- PolyTruncate
section

/-! # When too many auxiliary points are missing, prescribe just the first few -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

lemma truncated (hp : Five.Close p k ε) (hkn : k ≤ Fintype.card V)
    (hm : B.card + t ≤ k) (hd : Disjoint B T) (g : Perm V)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hc : (U.card : ℝ) ^ t / (Fintype.card V).descFactorial (B.card + t) ≤ δ) :
    |bias p (required B U T g)| ≤ ε + δ := by
  rcases le_total T.card t with h|h
  · exact (req_precise hp hkn (by omega) _).trans (le_add_of_nonneg_right hδ)
  obtain ⟨D, hs, hD⟩ := exists_subset_card_eq h
  have h₁ : (Mean.law (Prob.unif V)).E (required B U D g) ≤ δ :=
    (req_probability (hd.mono_right hs) U g).trans (by rwa [hD])
  have h₂ := (abs_le.mp (req_precise (U:=U) (T:=D) (B:=B) hp hkn (by omega) g)).2
  unfold bias at h₂ ⊢
  have hv : ∀ q : Prob V, 0 ≤ (Mean.law q).E (required B U T g) :=
    fun _ => Mean.nonneg _ fun _ => (req_range _ _ _ _ _).1
  have hu : ∀ q : Prob V,
      (Mean.law q).E (required B U T g) ≤ (Mean.law q).E (required B U D g) :=
    fun _ => Mean.mono _ (req_mono hs _)
  exact abs_le.mpr ⟨by linarith only [hv p, hu (Prob.unif V), h₁, he],
    by linarith only [hv (Prob.unif V), hu p, h₁, h₂]⟩

theorem kernel_estimate (hp : Five.Close p k ε) (hkn : k ≤ Fintype.card V)
    (hb : 2 * b ≤ k) (hm : B.card + t ≤ k) (hf : ∀ j, R j ∉ B)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hc : (b : ℝ) ^ t / (Fintype.card V).descFactorial (B.card + t) ≤ δ)
    (E : Finset V) (g : Perm V) :
    |bias p (fun g' => if view B g' = view B g then
      correlation p (sampled E R) g g' else 0)| ≤ rho b E * (ε + δ) + 2 * ε := by
  obtain ⟨D, hD⟩ := auxiliary (labels R g) (b:=b) (by rw [labels_size]; omega)
  refine le_trans (change_bias (G:=fun g' => if view B g' = view B g then
    correlation (Prob.unif V) (sampled E R) g g' else 0) (δ:=ε) ?_) ?_
  · intro g'
    split
    · exact correlation_close hp hkn hb _ _ _ _
    · simpa only [sub_self, abs_zero] using he
  refine add_le_add_left (private_rule p B E R D g hD ?_ hf) _
  intro T hd _
  exact truncated hp hkn hm hd _ hδ he (by rw [labels_size]; exact hc)

end
end PolyDiam.Switch

end

-- PolySwitchSizes
section

/-! # The room for a saving after the visible positions have been fixed -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

variable {n d : ℕ}

lemma falling (x t : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (h : (t : ℝ) + w ≤ x) : w ^ t ≤ (x.descFactorial t : ℝ) := by
  have ht : t ≤ x := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hw, h])
  have hp : w ≤ ((x + 1-t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith only [h]
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial x t)
  rw [Nat.cast_pow] at hh
  exact (pow_le_pow_left₀ hw hp t).trans hh

lemma enough (hn : 0 < (n : ℝ)) (hl : 100000000 ≤ log n)
    {a c : ℝ} (ha : a + 1 / 1000 ≤ c) :
    2 * (n : ℝ) ^ a ≤ (n : ℝ) ^ c := by
  have he : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    rw [rpow_def_of_pos hn]
    exact le_trans (by linarith only [hl]) (add_one_le_exp _)
  have hm : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp hn)
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n : ℝ) ^ a)).trans ?_
  rw [← rpow_add hn, add_comm]
  exact rpow_le_rpow_of_exponent_le hm ha

omit [DecidableEq V] in
lemma cover_lower (hn : 1 ≤ (Fintype.card V : ℝ))
    (hl : 100000000 ≤ log (Fintype.card V)) (hb : 4 * b ≤ k)
    (hk : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V)) (hkn : k ≤ Fintype.card V)
    (he : (Fintype.card V : ℝ) ^ ((49 : ℝ) / 100) ≤ E.card) :
    (Fintype.card V : ℝ) ^ (-3 * (k : ℝ) / 20) ≤ rho b E := by
  let n := Fintype.card V
  have hp := zero_lt_one.trans_le hn
  have h₁ : (b : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 10) :=
    (Nat.cast_le.mpr (show b ≤ k by omega)).trans
      (hk.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have h₂ : 2 * (n : ℝ) ^ ((4 : ℝ) / 10) ≤ E.card :=
    (enough hp hl (by norm_num : (4 : ℝ) / 10 + 1 / 1000 ≤ 49 / 100)).trans he
  have hu := falling E.card b (show 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 10) by positivity)
    (by linarith only [h₁, h₂])
  have h₃ : (n.descFactorial b : ℝ) ≤ (n : ℝ) ^ b := by exact_mod_cast Nat.descFactorial_le_pow n b
  have h₄ : 0 < (n.descFactorial b : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by change b ≤ Fintype.card V; omega))
  refine le_trans ?_ (div_le_div₀ (Nat.cast_nonneg _) hu h₄ h₃)
  rw [← rpow_mul_natCast hp.le, ← rpow_natCast (n : ℝ) b,← rpow_sub hp]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [show 4 * (b : ℝ) ≤ k by exact_mod_cast hb]

/-- The drop given by `(n : ℝ) ^ (-(m : ℝ)-(k : ℝ) / 5)`. -/
def drop (n m k : ℕ) := (n : ℝ) ^ (-(m : ℝ)-(k : ℝ) / 5)

lemma count_price (hn : 1 ≤ (n : ℝ)) (hl : 100000000 ≤ log n)
    (hb : b ≤ k) (hk : (k : ℝ) ≤ PolyDiam.gate n)
    (hm : m + t ≤ k) (ht : 22 * k ≤ 100 * t) :
    (b : ℝ) ^ t / n.descFactorial (m + t) ≤ drop n m k := by
  have hp := zero_lt_one.trans_le hn
  have h₁ : (m : ℝ) + t ≤ k := by exact_mod_cast hm
  have h₂ : (k : ℝ) ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) :=
    hk.trans (rpow_le_rpow_of_exponent_le hn (by norm_num))
  have h₃ : 2 * (n : ℝ) ^ ((999 : ℝ) / 1000) ≤ n := by
    simpa only [rpow_one] using enough hp hl (by norm_num : (999 : ℝ) / 1000 + 1 / 1000 ≤ 1)
  have hu := falling n (m + t) (show 0 ≤ (n : ℝ) ^ ((999 : ℝ) / 1000) by positivity)
    (by rw [Nat.cast_add]; linarith only [h₁, h₂, h₃])
  have hv := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) b)
    ((Nat.cast_le.mpr hb).trans hk) t
  unfold PolyDiam.gate at hv
  refine (div_le_div₀ (by positivity) hv (by positivity) hu).trans ?_
  rw [← rpow_mul_natCast hp.le,← rpow_mul_natCast hp.le,← rpow_sub hp, Nat.cast_add]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [h₁, show 22 * (k : ℝ) ≤ 100 * t by exact_mod_cast ht, Nat.cast_nonneg (α:=ℝ) t]

end
end PolyDiam.Switch

end

-- PolySwitchPrice
section

/-! # Final second moment for the two experiments -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

variable {n : ℕ}

lemma combine_errors (hn : 1 ≤ (n : ℝ)) (hl : 100000000 ≤ log n)
    (hk : 1 ≤ k) (hm : m ≤ k)
    {r : ℝ} (hr : (n : ℝ) ^ (-3 * (k : ℝ) / 20) ≤ r) :
    (n : ℝ) ^ m * (2 * (r * ((n : ℝ) ^ (-100 * (k : ℝ)) + drop n m k) + 2 * (n : ℝ) ^ (-100 *
        (k : ℝ)))) ≤
      (r * (n : ℝ) ^ (-(k : ℝ) / 50)) ^ 2 := by
  have hp := zero_lt_one.trans_le hn
  have hrp : 0 ≤ r := (rpow_pos_of_pos hp _).le.trans hr
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (n : ℝ) ^ (-100 * (k : ℝ)) ≤ drop n m k := by
    apply rpow_le_rpow_of_exponent_le hn
    linarith only [hm', hk']
  have h₂ : (n : ℝ) ^ (-100 * (k : ℝ)) ≤ r * drop n m k := by
    unfold drop
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hm', hk'])
  have h₃ : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    rw [rpow_def_of_pos hp]
    exact le_trans (by linarith only [hl]) (add_one_le_exp _)
  have h₄ : 8 * (n : ℝ) ^ m * drop n m k ≤ r * ((n : ℝ) ^ (-(k : ℝ) / 50)) ^ 2 := by
    unfold drop
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (n : ℝ) ^ m)) (by positivity))
      (le_trans ?_ (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))
    rw [← rpow_natCast (n : ℝ) m,← rpow_add hp,← rpow_add hp,← rpow_mul_natCast hp.le,
      ← rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    push_cast
    linarith only [hk']
  calc
    _ ≤ (n : ℝ) ^ m * (8 * r * drop n m k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hrp]
    _ = r * (8 * (n : ℝ) ^ m * drop n m k) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₄ hrp).trans_eq (by ring)

end
end PolyDiam.Switch

end

-- PolyCompare
section

/-! # Comparing the actual and reference experiments, A24–25 -/
namespace PolyDiam.Switch
open Real Finset Equiv Law LowDegree ManyStep WordBall Four.Dist Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k b m t : ℕ}
  {p : Prob V} {B E U T : Finset V} {R : Tuple V b} {δ ε : ℝ}

theorem compare_test (hp : Precise p k) (hL : 100000000 ≤ log (Fintype.card V))
    (hk : 100000000 ≤ k) (hk' : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (he : (Fintype.card V : ℝ) ^ ((49 : ℝ) / 100) ≤ E.card) :
    Deferred.TestBound p E (k / 4) (k - k / 4 + 4 * (k / 100000)) ((Fintype.card V : ℝ) ^
        (-(k : ℝ) / 50)) := by
  intro R B hm hf F hF hobs
  let n := Fintype.card V
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (Five.n_of_log _ hL))
  have hkn : k ≤ n := by
    exact Nat.cast_le (α:=ℝ) |>.mp (hk'.trans (rpow_le_self_of_one_le hn (by norm_num)))
  let t := 23 * k / 100
  have ht : 22 * k ≤ 100 * t := by unfold t; omega
  have ht' : B.card + t ≤ k := by unfold t; omega
  have hr := cover_lower hn hL (by omega : 4 * (k / 4) ≤ k) hk' hkn he
  have hc := count_price hn hL (by omega : k / 4 ≤ k) hk' ht' ht
  have hb := change_of_law (view B) (sampled E R) F hF
    (fun h g g' heq => hobs _ _ _ (fun x hx => congrFun heq ⟨x, hx⟩))
    (kernel_estimate (hp k le_rfl) hkn (by omega) ht' hf
      (by unfold drop; positivity) (by positivity) hc E)
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hb
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (rho_nn _) (by positivity))).mp
  rw [sq_abs]
  simp only [bias, Mean.sub] at hb
  exact hb.trans (combine_errors hn hL (by omega : 1 ≤ k) (by omega) hr)

theorem verified : Deferred.Comparison 0 := by
  intro X _ _ p k E n _ hL hk hk' hp he
  have h : (100000000 : ℝ) ≤ k := by
    have hh : log n ≤ log n ^ 4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ log n by linarith only [hL])
        (by decide : 1 ≤ 4)
    exact hL.trans (hh.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)))
  intro R B hm hf F hF hobs
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (Five.n_of_log _ hL))
  exact (compare_test hp hL (by exact_mod_cast h) hk' he R B hm hf F hF hobs).trans
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn (by linarith only [h])) (rho_nn _))

end
end PolyDiam.Switch

end

/-!
## The normalised experiment in (B) on page A24

The main proof uses unnormalised averages. Here we also compare the
two conditional expectations themselves, including positivity of both
conditioning masses.
-/

namespace PolyDiam.Deferred
open Real Finset Equiv Law LowDegree PrefixMixing MatrixTransfer ManyStep WordBall Switch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {i s b k W : ℕ} {p : Prob V} {E : Finset V}
variable {A : Finset (Perm V)} {P : Tuple V i} {R : Tuple V b}
  {B : Finset V} {ε : ℝ}

/-- Probability of the conditioning event with g fixed. -/
def mass (p : Prob V) (E : Finset V) (R : Tuple V b) (g : Perm V) :=
  (Mean.law p).E fun h => sampled E R h g

/-- Draw g first, then condition h on coverage. -/
def actual (p : Prob V) (E : Finset V) (R : Tuple V b) (F : Perm V → Perm V → ℝ) :=
  (Mean.law p).E fun g =>
    (Mean.law p).E (fun h => sampled E R h g * F h g) / mass p E R g

/-- Draw h first, then condition uniform g on coverage. -/
def reference (p : Prob V) (E : Finset V) (R : Tuple V b) (F : Perm V → Perm V → ℝ) :=
  (Mean.law p).E fun h =>
    (Mean.law (Prob.unif V)).E (fun g => sampled E R h g * F h g) /
    (Mean.law (Prob.unif V)).E (fun g => sampled E R h g)

variable [Nonempty ↥A]

end
end PolyDiam.Deferred

end

-- PolyGraph.lean
section

/-! # The graph statement of the polynomial diameter conjecture -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

open scoped Pointwise

/-- The existence condition on conjecture used in the poly diam argument. -/
def Conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) ∧
    (∀ S : Set (Perm (Fin n)), Subgroup.closure S = ⊤ →
      (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C)

lemma absorb {C : ℝ} (hn : 3 ≤ n) (hc : 0 ≤ C) :
    3 * ⌊(n : ℝ) ^ C⌋₊ + 1 ≤ ⌊(n : ℝ) ^ (C + 2)⌋₊ := by
  have h₃ : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have h₁ : 1 ≤ (n : ℝ) ^ C := one_le_rpow (by linarith) hc
  have h₉ : 9 ≤ (n : ℝ) ^ 2 := by nlinarith
  apply Nat.le_floor
  rw [Real.rpow_add hp, Real.rpow_two]
  push_cast
  linarith only [h₁, Nat.floor_le (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left h₉ (zero_le_one.trans h₁)]

theorem graph (ha : AltBound) : Conjecture := by
  classical
  obtain ⟨C, hC, H⟩ := ha
  refine ⟨C + 2, by positivity,?_⟩
  intro n hn
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  constructor
  · intro S hS
    let T := S.toFinset.image (alternatingGroup (Fin n)).subtype
    have hT : Subgroup.closure (T : Set (Perm (Fin n))) = alternatingGroup (Fin n) := by
      unfold T
      rw [Finset.coe_image,← MonoidHom.map_closure, Set.coe_toFinset, hS,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have he : cayleyGraph T = SimpleGraph.mulCayley S := by
      unfold cayleyGraph
      congr 1
      ext g
      change g.val ∈ T ↔ g ∈ S
      unfold T
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, he⟩
        exact (show a = g from Subtype.ext he) ▸ Set.mem_toFinset.mp ha
      · exact fun h => ⟨g, Set.mem_toFinset.mpr h, rfl⟩
    have hh := H (by simpa using hn) T hT
    rw [Fintype.card_fin] at hh
    obtain ⟨hc, hd⟩ := cayleyGraph_connected_diam_le hT hh
    rw [← he]
    exact ⟨hc, (Nat.cast_le.mpr hd).trans ((Nat.floor_le (by positivity)).trans
      (rpow_le_rpow_of_exponent_le h₁ (by linarith)))⟩
  · intro S hS
    let T := S.toFinset
    have hg : Subgroup.closure (T : Set (Perm (Fin n))) = ⊤ := by
      rwa [show (T : Set (Perm (Fin n))) = S from Set.coe_toFinset S]
    have ht := H (by simpa using hn) _ (HexSym.generate hg)
    rw [Fintype.card_fin] at ht
    have hc := WordBall.cayleyGraph_connected_diam_le (HexSym.generate hg) ht
    have hd := HexSym.diameter_reduction hg
    have hb : (mulCayley (T : Set (Perm (Fin n)))).diam ≤ ⌊(n : ℝ) ^ (C + 2)⌋₊ :=
      hd.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 3 hc.2) 1).trans (absorb hn hC.le))
    rw [show (T : Set (Perm (Fin n))) = S from Set.coe_toFinset S] at hb
    have hsym := Diameter.symmetric T
    have hc' := GroupGrowth.cayley_connected hsym ((Diameter.closure_symmetric T).trans hg)
    rw [Finset.coe_union, Finset.coe_inv, mulCayley_union, mulCayley_inv, sup_idem,
      show (T : Set (Perm (Fin n))) = S from Set.coe_toFinset S] at hc'
    exact ⟨hc', (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))⟩

theorem initial_balls : InitialBalls := PolyWalk.bounded_order

theorem of_steps {n₀ n₁ b M : ℕ} {D ρ : ℝ}
    (hp : 0 < ρ) (hm : 1 ≤ M) (hs : SparseStep b M n₀ ρ)
    (hf : ManyFinish D n₁) : Conjecture :=
  graph (alternating initial_balls (last_range hp hm hs hf))

end
end PolyDiam

end

-- PolyReduction.lean
section

/-! # Three local estimates imply Theorem 1 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Deferred
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

theorem sparse_step {n₀ n₁ b : ℕ} {ρ : ℝ} (hρ : ρ ≤ (1 : ℝ) / 1000)
    (hl : ListStep b n₀ ρ) (hc : Comparison n₁) :
    ∃ d : ℕ, SparseStep b (2 * Deferred.copies) d ρ := by
  refine ⟨max n₀ (max n₁ ⌈exp (100000 / tau)⌉₊),?_⟩
  intro X _ _ S U W k hn h
  obtain ⟨hn₀, h'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁, h''⟩ := max_le_iff.mp h'
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.frame.nine_le)
  have hL : 100000 ≤ tau * log (Fintype.card X) := by
    rw [mul_comm,← div_le_iff₀ (by norm_num [tau] : 0 < tau)]
    exact (le_log_iff_exp_le hp).mpr (Nat.ceil_le.mp h'')
  obtain ⟨A, E, ha, ha', he, hy⟩ := hl S U W k hn₀ h
  obtain ⟨p, hw, hp⟩ := h.precision
  have hu : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨_, one_mem S W⟩)
  have : Nonempty ↥A := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe]
    exact (Nat.cast_pos (α:=ℝ)).mp ((rpow_pos_of_pos hu _).trans_le ha'))
  exact longer h hρ hL ha ha' hy he hp hw
    (hc p k E hn₁ h.frame.large h.lower h.upper hp he)

theorem reduction {m d c : ℕ} (h₁ : ManySlow m) (h₂ : Short.ProductStep d)
    (h₃ : Comparison c) : Conjecture := by
  obtain ⟨_, hm⟩ := many_finish h₁
  have hρ : Short.rho ≤ (1 : ℝ) / 1000 := by
    unfold Short.rho
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (1000 : ℝ) = 10 ^ (3 : ℕ) := by norm_num
      _ ≤ 10 ^ (746 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
  obtain ⟨_, hs⟩ := sparse_step hρ (Short.step_of_product h₂) h₃
  exact of_steps Short.rho_pos (by unfold Deferred.copies; decide) hs hm

end
end PolyDiam

end

end BabaiDiameter
