/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ6ProductCounters

/-! Prefix restriction commutes with the explicit product generator, including
at both wrap seams. Branch starts may be supplied as ordinary marginals of
any full start; no endpoint/counter independence assumption is used. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Palm A62U12.Physical
variable (s : ℕ → ℕ)
/-- Embed a prefix coordinate index into the index set of a larger product. -/
def pick {j k : ℕ} (h : j ≤ k) (i : Fin (j + 1)) : Fin (k+1) := ⟨i.val,by omega⟩
/-- Project a ring vector to its first `j+1` coordinates. -/
def restrictV {j k : ℕ} (h : j ≤ k) (p : Vec s k) : Vec s j := fun i => p (pick h i)

theorem pick_inj {j k : ℕ} (h : j ≤ k) : Function.Injective (pick h) :=
  fun _ _ eq => Fin.ext (congrArg (fun t : Fin (k+1) => t.val) eq)

theorem restrict_step {j k : ℕ} (h : j ≤ k) (p : Vec s k) (i : Fin (j + 1)) (r : Bool) :
    restrictV s h (stepAt s (pick h i) p r) = stepAt s i (restrictV s h p) r := by
  funext t
  by_cases e : t=i
  · subst t; simp [restrictV,stepAt]; rfl
  · have q := (pick_inj h).ne e
    simp [restrictV,stepAt,Function.update_of_ne q,e]; rfl

theorem restrict_outside {j k : ℕ} (h : j ≤ k) (p : Vec s k) (i : Fin (k + 1)) (r : Bool)
    (outside : i ∉ Finset.univ.image (pick h)) :
    restrictV s h (stepAt s i p r) = restrictV s h p := by
  funext t
  have ne : pick h t ≠ i := fun e => outside (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩)
  simp [restrictV,stepAt,ne]; rfl

theorem concrete_prefix {j k : ℕ} (h : j ≤ k)
    (a : Vec s k → ℝ) (ha h₀) (b : Vec s j → ℝ) (hb hb₀) (v : Vec s j → ℝ) (p : Vec s k) :
    (concrete s a ha h₀).res (v ∘ restrictV s h) p = (concrete s b hb hb₀).res v (restrictV s h
      p) := by
  classical
  rw [concrete_res,concrete_res]
  simp only [Function.comp_apply]
  congr 1
  let g (i : Fin (k+1)) := 2*scale i*(v (restrictV s h p) - v (restrictV s h (stepAt s i p true)))+
                          scale i*(v (restrictV s h p) - v (restrictV s h (stepAt s i p false)))
  change ∑ i, g i = _
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image (pick h))) (by
    intro i _ hi; simp only [g,restrict_outside s h p i _ hi,sub_self,mul_zero,add_zero])]
  rw [Finset.sum_image (pick_inj h).injOn]
  apply Finset.sum_congr rfl; intro i _; dsimp only [g]; rw [restrict_step,restrict_step]; rfl

theorem stop_sum (c : ℕ → ℝ) (J : ℕ) : (∑ l : Fin (J+1), stop J c l.val)=1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => stop J c i),Finset.sum_range_succ]
  have eq : (∑ i ∈ Finset.range J, stop J c i) = ∑ i ∈ Finset.range J, survival c i*(1-c i) :=
    Finset.sum_congr rfl fun i hi => by simp [stop,(Finset.mem_range.mp hi).ne]
  rw [eq,show stop J c J=survival c J by simp [stop]]; exact prefix_stop_partition c J

variable {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M] {J H : ℕ}
/-- Family of prefix rings indexed by the branch level, independent of the mark. -/
abbrev Nets (s : ℕ → ℕ) (M : Type*) (J : ℕ) := fun (_ : M) (l : Fin (J+1)) => Vec s l.val
/-- Projection from the full ring product to the prefix used by a given branch. -/
def cut (s : ℕ → ℕ) (M : Type*) (J : ℕ) : (m : M) → (l : Fin (J+1)) → Vec s J → Nets s M J m l :=
  fun _ l => restrictV s (Nat.le_of_lt_succ l.isLt)

/-- Primitive finite assembly. The clocks in the given Doob machine must be
the explicit wrapped products, and starts their original marginal rows.
The cell family is tested on the previous wrapped reading, not the full path. -/
structure Inputs (A : Machine W M (Fin (J + 1)) (Nets s M J)) (H : ℕ) where
  /-- Initial probability weights on the full ring product. -/
  a : Vec s J → ℝ
  mass : ∑ x, a x = 1
  nonneg : ∀ x, 0≤a x
  starts : ∀ m l (v : Vec s l.val → ℝ), (∑ z, a z*v (cut s M J m l z)) = ∑ i, (A.D m l).a i*v i
  clocks : ∀ m l, (A.D m l).toClock = concrete s (A.D m l).a (A.D m l).unitStart (A.D m
    l).startNonneg
  room : ∀ i≤J, 0<s i
  large : ∀ i<J, scale i≤(s i+1:ℕ)
  /-- Integer representatives for the sites on each level’s ring. -/
  signed : (i : ℕ) → ZMod (s i+1) ↪ ℤ
  /-- Threshold centers indexed by level and cell. -/
  center : ℕ → Fin H → ℝ
  /-- Subset of each ring selected by each threshold cell. -/
  cells : (i : ℕ) → Fin H → Finset (ZMod (s i+1))
  /-- Tolerance assigned to each refinement level. -/
  width : ℕ → ℝ
  width0 : ∀ i<J, 0≤width i
  widthMax : ∀ i<J, width i ≤ (1/(2:ℝ)^i)*Real.sqrt ((2:ℝ)^J/(2:ℝ)^i)
  band : ∀ i<J, ∀ d, ∀ x ∈ cells i d, center i d-scale i*width i ≤ (signed i x:ℝ) ∧
       (signed i x:ℝ) ≤ center i d+scale i*width i
  /-- Continuation probabilities on full ring states at every level. -/
  c : Vec s J → ℕ → ℝ
  valid : ∀ z i, 0≤c z i ∧ c z i≤1
  rule : ∀ i (hi : i<J) z, c z i = (1-d (4*J))*
    (if z ⟨i,by omega⟩ ∈ Finset.univ.biUnion (cells i) then 1 else 0)+d (4*J)/2
  markFactor : ∀ z l, ∃ row : M → ℝ, (∑ m, row m)=1 ∧
    ∀ m, (A.D m l).b (cut s M J m l z)=stop J (c z) l.val * row m

variable {s} {A : Machine W M (Fin (J + 1)) (Nets s M J)}
/-- Assemble an adaptive machine from the common product clock and its verified ring gates. -/
def assemble (I : Inputs s A H) : Adaptive A (concrete s I.a I.mass I.nonneg) (cut s M J) H where
  lift := {
    init := I.starts
    gen := by intro m l v z; rw [I.clocks]; exact concrete_prefix s _ _ _ _ _ _ _ v z
    part := by
      intro z; rw [Finset.sum_comm,← stop_sum (I.c z) J]; apply Finset.sum_congr rfl
      intro l _; obtain ⟨row,one,eq⟩ := I.markFactor z l
      simp only [eq,←Finset.mul_sum,one,mul_one] }
  c := I.c
  valid := I.valid
  gates i hi := {
    predSize := s i
    large := I.large i hi
    site := fun z => z ⟨i,by omega⟩
    gen := concrete_coordinate s I.a I.mass I.nonneg ⟨i,by omega⟩
    signed := I.signed i
    cells := I.cells i
    center := I.center i
    width := I.width i
    width0 := I.width0 i hi
    widthMax := (I.widthMax i hi).trans (actual_width_le J i hi.le)
    band := I.band i hi
    decision := I.rule i hi }
  markFactor := I.markFactor
  escape := by intro m l i; rw [I.clocks]; apply concrete_escape; intro t; exact I.room _ (by omega)

theorem concrete_payment (I : Inputs s A H) {k C : ℕ} (S : CounterInputs A J k C) :
    traffic A ≤ (3+36*(6*(H:ℝ)+1))*(2:ℝ)^J ∧
    entropy A ≤ (Real.log 2*(3+36*(6*(H:ℝ)+1))+3*((25+3*(k:ℝ))*Real.log 2))*(2:ℝ)^J :=
  ⟨actual_traffic (assemble I),actual_entropy S (assemble I)⟩
end A62U12.Work
