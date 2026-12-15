/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.C183ConditionedIsing.Native.C183Rooted.Native

/-! Native spatial spill of the absolute rooted series. Nonzero
connected graph products have an actual simple path of true interacting
pockets, so the reserved perimeter exponential pays physical reach. -/

@[expose] public section

namespace C183Rooted
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
omit [NeZero L] in
theorem weighted_walk_on_native_sites {n : ℕ} {G : SimpleGraph (Fin n)}
    (p : Fin n → ℕ) (site : Fin n → C183Cold.Point L)
    (minp : ∀ i, 4 ≤ p i)
    (step : ∀ i j, G.Adj i j → squareShift (4 * (p i + p j + 1)) (site i) (site j))
    {i j : Fin n} (w : G.Walk i j) :
    ∃ d,squareShift d (site i) (site j) ∧ d+4*(p i+p j)≤9*(w.support.map p).sum := by
  induction w with
  | @nil i =>
    refine ⟨0,square_shift_refl 0 _,?_⟩
    simp
    omega
  | @cons i j k ad w ih =>
    obtain ⟨d,h,b⟩ := ih
    refine ⟨4*(p i+p j+1)+d,square_shift_add (step _ _ ad) h,?_⟩
    simp only [SimpleGraph.Walk.support_cons,List.map_cons,List.sum_cons]
    have z := minp i
    omega

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The sum of products of signed atom factors over all connected edge sets. -/
def nativeConnectedSigned {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ}
    (xs : AtomSequence B r n) : ℝ :=
  ∑ G : WholeConnected n,∏ e∈G.val,signedAtomFactor (xs e.1) (xs e.2)

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem connected_nonzero_support_has_physical_path {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ}
    (L4 : 4 ≤ L) (xs : AtomSequence B r n) (nonzero : nativeConnectedSigned xs ≠ 0)
    (i j : Fin n) :
    squareShift (9*(∑ v : Fin n,atomPerimeter (xs v)))
      (physicalAnchor (xs i).val.1) (physicalAnchor (xs j).val.1) := by
  have nz : ∃ G : WholeConnected n, (∏ e∈G.val,signedAtomFactor (xs e.1) (xs e.2))≠0 := by
    by_contra no
    apply nonzero
    apply sum_eq_zero
    intro G _
    by_contra h
    exact no ⟨G,h⟩
  obtain ⟨G,hg⟩ := nz
  have edge (e : IndexEdge n) (h : e∈G.val) : signedAtomFactor (xs e.1) (xs e.2)≠0 :=
    fun z=>hg (Finset.prod_eq_zero h z)
  have con : (edgeGraph G.val).Connected :=
    (SimpleGraph.connected_iff _).mpr
      ⟨fun a b=>(edge_graph_reachable _ _ _).mpr (G.property.2 a b),⟨i⟩⟩
  obtain ⟨w,hpath⟩ := con.exists_isPath i j
  let p (v : Fin n) := atomPerimeter (xs v)
  let site (v : Fin n) := physicalAnchor (xs v).val.1
  have four (v : Fin n) : 4≤p v := (canonical_native_perimeter L4 (xs v).property.1).1
  have bound (a b : Fin n) (adj : (edgeGraph G.val).Adj a b) :
      squareShift (4*(p a+p b+1)) (site a) (site b) := by
    have ne : signedAtomFactor (xs a) (xs b)≠0 := by
      rcases adj.2 with h|h
      · exact edge (a,b) h
      · rw [signed_atom_factor_symm]
        exact edge (b,a) h
    have nzpair : physicalPairFactor (xs a).val.1 (xs b).val.1 (xs a).val.2 (xs b).val.2≠1 := by
      intro h
      apply ne
      unfold signedAtomFactor atomPair
      rw [h,sub_self]
    exact native_partner_anchor_reach (xs a).property.1 (xs b).property.1 nzpair
  obtain ⟨d,reach,hd⟩ := weighted_walk_on_native_sites p site four bound w
  have sz : (w.support.map p).sum≤∑ v : Fin n,p v := by
    rw [←List.sum_toFinset p hpath.support_nodup]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  change squareShift (9*(∑ v,p v)) (site i) (site j)
  exact square_shift_mono (by omega) reach

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- Sites where the pocket grid is nonzero or which are the stored coordinates of its cut bonds. -/
def actualPocketRegion (u : C183Walls.Grid L) (x : C183Cold.Point L) : Prop :=
  (∃ e∈gridCuts u,e.2=x) ∨ u x.1 x.2≠0

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem nonzero_path_reaches_actual_pocket_region {B : Mark L}
    {R : ℕ} {r : R ≤ L} {n : ℕ} (L4 : 4 ≤ L) (xs : AtomSequence B r n)
    (nz : nativeConnectedSigned xs ≠ 0) (i j : Fin n) {x : C183Cold.Point L}
    (site : actualPocketRegion (xs j).val.1 x) :
    squareShift (14*(∑ v : Fin n,atomPerimeter (xs v))) (physicalAnchor (xs i).val.1) x := by
  have anchored := connected_nonzero_support_has_physical_path L4 xs nz i j
  have near : squareShift (4*atomPerimeter (xs j)+1) (physicalAnchor (xs j).val.1) x := by
    rcases site with ⟨e,he,rfl⟩|hx
    · exact native_support_anchor_reach (xs j).property.1 he
    · exact original_compact_pocket_anchor_reach (xs j).property.1 _ hx
  have p : atomPerimeter (xs j)≤∑ v : Fin n,atomPerimeter (xs v) :=
    single_le_sum (fun v _=>Nat.zero_le (atomPerimeter (xs v))) (mem_univ j)
  have four : 4≤atomPerimeter (xs j) := (canonical_native_perimeter L4 (xs j).property.1).1
  have h := square_shift_add anchored near
  exact square_shift_mono (by omega) h

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The absolute rooted coefficient restricted to configurations whose pocket region leaves the
specified box. -/
def actualRootedSpill (β J t ζ : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (D m : ℕ) : ℝ :=
  (∑ ys : ↥(nonrootIndices m)→Atom B r,
    let xs := extendLabels (nonrootIndices m) root ys
    if ∃ j x,actualPocketRegion (xs j).val.1 x ∧
        ¬squareShift (14*(atomPerimeter root+D)) (physicalAnchor root.val.1) x then
      |nativeConnectedSigned xs| * ∏ i∈nonrootIndices m,nativeTiltedAbsAtom β J t ζ a (xs i)
    else 0)/(Nat.factorial m:ℝ)

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem actualRootedSpill_nonnegative (β J t ζ : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (D m : ℕ) :
    0≤actualRootedSpill β J t ζ a root D m := by
  unfold actualRootedSpill
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro ys _
  dsimp only
  split
  · unfold nativeTiltedAbsAtom; positivity
  · exact le_rfl

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem spill_reserves_native_perimeter (β J t ζ ξ : ℝ) (a : Mark L) (L4 : 4 ≤ L)
    (ξ0 : 0 ≤ ξ) {B : Mark L} {R : ℕ} {r : R ≤ L} (root : Atom B r) (D m : ℕ) :
    actualRootedSpill β J t ζ a root D m≤
      Real.exp (-ξ*D)*nativeAnchoredAbsolute β J t (ζ+ξ) a root m := by
  let S := nonrootIndices m
  unfold actualRootedSpill nativeAnchoredAbsolute rootedAbsoluteCoefficient
  rw [←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro ys _
  let xs : AtomSequence B r (m+1) := extendLabels S root ys
  change (if ∃ j x,actualPocketRegion (xs j).val.1 x ∧
        ¬squareShift (14*(atomPerimeter root+D)) (physicalAnchor root.val.1) x then
      |nativeConnectedSigned xs| * ∏ i∈S,nativeTiltedAbsAtom β J t ζ a (xs i) else 0)≤
      Real.exp (-ξ*D)*(|nativeConnectedSigned xs| *
        ∏ i∈S,nativeTiltedAbsAtom β J t (ζ+ξ) a (xs i))
  by_cases event : ∃ j x,actualPocketRegion (xs j).val.1 x ∧
        ¬squareShift (14*(atomPerimeter root+D)) (physicalAnchor root.val.1) x
  · rw [ite_eq_left event]
    by_cases nz : nativeConnectedSigned xs=0
    · simp [nz]
    · obtain ⟨j,x,site,out⟩ := event
      have root0 : xs 0=root := by simp [xs,S,extendLabels,nonrootIndices]
      have total : (∑ i,atomPerimeter (xs i))=atomPerimeter root+∑ i∈S,atomPerimeter (xs i) := by
        rw [←add_sum_erase univ (fun i=>atomPerimeter (xs i)) (mem_univ (0:Fin (m+1))),root0]
        rfl
      have large : D≤∑ i∈S,atomPerimeter (xs i) := by
        by_contra no
        apply out
        have h := nonzero_path_reaches_actual_pocket_region L4 xs nz 0 j site
        rw [root0,total] at h
        exact square_shift_mono (by omega) h
      have fac (i : Fin (m+1)) :
          nativeTiltedAbsAtom β J t (ζ+ξ) a (xs i)=
          Real.exp (ξ*(atomPerimeter (xs i):ℝ))*nativeTiltedAbsAtom β J t ζ a (xs i) := by
        unfold nativeTiltedAbsAtom
        rw [add_mul,Real.exp_add]
        ring
      simp_rw [fac,prod_mul_distrib,←Real.exp_sum,←mul_sum]
      let c := |nativeConnectedSigned xs| * ∏ i∈S,nativeTiltedAbsAtom β J t ζ a (xs i)
      have cw : 0≤c := by unfold c nativeTiltedAbsAtom; positivity
      have factor : 1≤Real.exp (-ξ*(D:ℝ))*Real.exp (ξ*∑ i∈S,(atomPerimeter (xs i):ℝ)) := by
        rw [←Real.exp_add,←Real.exp_zero]
        have h : (D:ℝ)≤∑ i∈S,(atomPerimeter (xs i):ℝ) := by exact_mod_cast large
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ξ0 (sub_nonneg.mpr h)])
      calc
        _=1*c := by unfold c; ring
        _≤(Real.exp (-ξ*(D:ℝ))*Real.exp (ξ*∑ i∈S,(atomPerimeter (xs i):ℝ)))*c :=
          mul_le_mul_of_nonneg_right factor cw
        _=_ := by unfold c; ring
  · rw [ite_eq_right event]
    unfold nativeTiltedAbsAtom
    positivity

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem eventual_native_spill_has_exponential_reach {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (ζ ξ : ℝ) (ξ0 : 0 ≤ ξ) (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L), R≤⌈β^2⌉₊ →
      ∀ (a B : Mark L) (root : Atom B r) (D : ℕ),
        Summable (actualRootedSpill β J t ζ a root D) ∧
        (∑' m,actualRootedSpill β J t ζ a root D m)≤2*Real.exp 1*Real.exp (-ξ*D) := by
  filter_upwards [eventual_native_absolute_anchored_series t0 gap (ζ+ξ) L4] with β h
  intro R r poly a B root D
  obtain ⟨sm,tail⟩ := h R r poly a B root
  have g := sm.mul_left (Real.exp (-ξ*(D:ℝ)))
  have bound := spill_reserves_native_perimeter β J t ζ ξ a L4 ξ0 root D
  have sm' := Summable.of_nonneg_of_le (actualRootedSpill_nonnegative β J t ζ a root D) bound g
  refine ⟨sm',?_⟩
  have total := tail 0
  simp only [zero_add,pow_zero,mul_one] at total
  calc
    _≤∑' m,Real.exp (-ξ*(D:ℝ))*nativeAnchoredAbsolute β J t (ζ+ξ) a root m :=
      sm'.tsum_le_tsum bound g
    _=Real.exp (-ξ*(D:ℝ))*(∑' m,nativeAnchoredAbsolute β J t (ζ+ξ) a root m) := by
      rw [sm.tsum_mul_left]
    _≤Real.exp (-ξ*(D:ℝ))*(2*Real.exp 1) := mul_le_mul_of_nonneg_left total (Real.exp_nonneg _)
    _=_ := by ring

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- Combine the label at zero and the nonroot labels into a labeling of all vertices. -/
def splitDistinguishedLabels (m : ℕ) (A : Type*) :
    (A×(↥(nonrootIndices m)→A))≃(Fin (m+1)→A) where
  toFun y := extendLabels (nonrootIndices m) y.1 y.2
  invFun x := (x 0,fun i=>x i.val)
  left_inv y := by
    apply Prod.ext
    · simp [extendLabels,nonrootIndices]
    · funext i
      simp [extendLabels,i.property]
  right_inv x := by
    funext i
    by_cases zi : i=0
    · subst i
      simp [extendLabels,nonrootIndices]
    · simp [extendLabels,(nonroot_index_iff m i).mpr zi]

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem actual_connected_mass_splits_distinguished_atom (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (m : ℕ) :
    standardConnectedMass β J t a B r (m+1)=
      ∑ root : Atom B r,atomWeight β J t a root*
        ∑ ys : ↥(nonrootIndices m)→Atom B r,
          let xs := extendLabels (nonrootIndices m) root ys
          nativeConnectedSigned xs*∏ i∈nonrootIndices m,atomWeight β J t a (xs i) := by
  unfold standardConnectedMass
  rw [ite_eq_right (Nat.succ_ne_zero m)]
  let F (xs : AtomSequence B r (m+1)) :=
    (∏ i,atomWeight β J t a (xs i))*nativeConnectedSigned xs
  change (∑ xs,F xs)=_
  rw [←(splitDistinguishedLabels m (Atom B r)).sum_comp F,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro root _
  rw [mul_sum]
  apply sum_congr rfl
  intro ys _
  let xs := extendLabels (nonrootIndices m) root ys
  change (∏ x,atomWeight β J t a (xs x))*nativeConnectedSigned xs =
    atomWeight β J t a root *
      (nativeConnectedSigned xs*∏ i∈nonrootIndices m,atomWeight β J t a (xs i))
  have root0 : xs 0=root := by simp [xs,extendLabels,nonrootIndices]
  have eq := (mul_prod_erase univ (fun i=>atomWeight β J t a (xs i))
    (mem_univ (0:Fin (m+1)))).symm
  rw [eq,root0]
  unfold nonrootIndices
  ring

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem actual_connected_coefficient_anchored_majorization (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (m : ℕ) :
    |standardConnectedMass β J t a B r (m+1)|/(Nat.factorial m:ℝ)≤
      ∑ root : Atom B r,|atomWeight β J t a root| *nativeAnchoredAbsolute β J t 0 a root m := by
  rw [actual_connected_mass_splits_distinguished_atom]
  have root (root : Atom B r) :
      |atomWeight β J t a root*
        ∑ ys : ↥(nonrootIndices m)→Atom B r,
          let xs := extendLabels (nonrootIndices m) root ys
          nativeConnectedSigned xs*∏ i∈nonrootIndices m,atomWeight β J t a (xs i)| ≤
        |atomWeight β J t a root| *
          ∑ ys : ↥(nonrootIndices m)→Atom B r,
            let xs := extendLabels (nonrootIndices m) root ys
            |nativeConnectedSigned xs| *∏ i∈nonrootIndices m,nativeTiltedAbsAtom β J t 0 a
              (xs i) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro ys _
    dsimp only
    rw [abs_mul,Finset.abs_prod]
    simp [nativeTiltedAbsAtom]
  apply le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity))
  rw [sum_div]
  apply sum_le_sum
  intro x _
  apply (div_le_div_of_nonneg_right (root x) (by positivity)).trans_eq
  rw [mul_div_assoc]
  rfl

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
/-- The total connected mass of size `n` divided by `n!`. -/
def nativeFullConnectedCoefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (n : ℕ) : ℝ :=
  standardConnectedMass β J t a B r n/(Nat.factorial n:ℝ)

open Classical Finset Filter Topology C183Dipole C183Compat C183Reach C183Coeff C183Penrose in
theorem eventual_native_connected_absolute_coefficient_sum {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (L4 : 4 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ (R : ℕ) (r : R≤L),R≤⌈β^2⌉₊→∀ a B : Mark L,
      Summable (fun n=>|nativeFullConnectedCoefficient β J t a B r n|) := by
  filter_upwards [eventually_native_anchored_size_coefficient t0 gap 0 L4] with β h
  intro R r poly a B
  apply (summable_nat_add_iff 1).mp
  let C := ∑ x : Atom B r,|atomWeight β J t a x|
  have sm := (summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).mul_left (C*Real.exp 1)
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ sm
  intro m
  have fs : (Nat.factorial m:ℝ)≤Nat.factorial (m+1) := by
    rw [Nat.factorial_succ,Nat.cast_mul]
    calc
      _=1*(Nat.factorial m:ℝ) := by ring
      _≤_ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) (by positivity)
  calc
    _=|standardConnectedMass β J t a B r (m+1)|/(Nat.factorial (m+1):ℝ) := by
      unfold nativeFullConnectedCoefficient
      rw [abs_div,abs_of_nonneg (show (0:ℝ)≤(Nat.factorial (m+1):ℝ) by positivity)]
    _≤|standardConnectedMass β J t a B r (m+1)|/(Nat.factorial m:ℝ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) fs
    _≤∑ x : Atom B r,|atomWeight β J t a x| *nativeAnchoredAbsolute β J t 0 a x m :=
      actual_connected_coefficient_anchored_majorization β J t a B r m
    _≤∑ x : Atom B r,|atomWeight β J t a x| *(Real.exp 1*(1/2:ℝ)^m) :=
      sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h R r poly a B x m) (abs_nonneg _))
    _=_ := by unfold C; rw [←sum_mul]; ring

end
end C183Rooted
