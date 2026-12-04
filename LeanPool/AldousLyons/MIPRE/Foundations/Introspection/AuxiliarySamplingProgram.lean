/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.AuxiliaryReadProgram
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.SourceCompilerCost

/-! # A total clocked full-register sampling check

The program reads `(level, role, n, Q, R, s, left, right)` with binary
parameters. Both answers contain Q-bit registers; only the Introspect
register must vanish past s. The Sample seed is freely supported on the
full register. The actual source marginal query receives its first s bits
at index 2^n. A timeout or malformed source result rejects.
-/

@[expose] public section

noncomputable section
namespace MIPRE.Introspection.AuxiliaryProgram
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program
open SourceCompiler (GuardInput inputIndex inputQ inputR inputDim inputLeft inputRight
  leftParts rightParts readInput readInput_encode)

/-- The sampling level, player role, and prepared padded-source fields. -/
abbrev SamplingInput := ℕ × Bool × GuardInput

/-- Read the CL level of the marginal sampling query. -/
def samplingLevel : PolyTimeFun SamplingInput ℕ := fst
/-- Read the player whose marginal query is requested. -/
def samplingRole : PolyTimeFun SamplingInput Bool := fst.comp snd
/-- Read the source query index, dimensions, and answers. -/
def samplingFields : PolyTimeFun SamplingInput GuardInput := snd.comp snd

/-- Interpret the encoding of true as the second-player role. -/
def readRole : PolyTimeFun Data Bool := equal (PolyTimeFun.id Data) (const (encode true))

theorem readRole_encode (w : Bool) : readRole (encode w) = w := by
  cases w <;> simp [readRole,equal]

/-- Read the level, role, and source fields from the encoded query. -/
def readSamplingInput : PolyTimeFun Data SamplingInput :=
  (readNat.comp treeHead).pair (((readRole.comp treeHead).comp treeTail).pair
    (readInput.comp (treeTail.comp treeTail)))

@[simp] theorem readSamplingInput_encode (x : SamplingInput) :
    readSamplingInput (encode x) = x := by
  rcases x with ⟨j,w,x⟩
  change (readNat (encode j), readRole (encode w), readInput (encode x)) = _
  rw [readNat_encode, readRole_encode, readInput_encode]

/-- The register-validity and answer-sharing conditions for calling the source sampler. -/
def SamplingReady (x : SamplingInput) : Prop :=
  1 ≤ x.1 ∧ inputDim x.2.2 ≤ inputQ x.2.2 ∧
  outerCheck x.2.2 = true ∧ pairLeft x.2.2 = true ∧ pairRight x.2.2 = true ∧
  SourceCompiler.InSource (inputDim x.2.2) (leftParts x.2.2).1 ∧
  (leftParts x.2.2).2 = (rightParts x.2.2).2

instance (x : SamplingInput) : Decidable (SamplingReady x) := inferInstanceAs (Decidable (_ ∧ _))

/-- Check the validity conditions before issuing the source marginal query. -/
def samplingReady : PolyTimeFun SamplingInput Bool :=
  andCheck (ap₂ leNat (const 1) samplingLevel) <|
  (andCheck (ap₂ leNat inputDim inputQ) <|
    andCheck outerCheck <| andCheck pairLeft <| andCheck pairRight <|
      andCheck (SourceCompiler.sourceCheck.comp ((fst.comp leftParts).pair inputDim))
        (equal (snd.comp leftParts) (snd.comp rightParts))).comp samplingFields

theorem samplingReady_iff (x : SamplingInput) : samplingReady x = true ↔ SamplingReady x := by
  simp only [samplingReady,andCheck_iff,ap₂_apply,const_apply,leNat_apply,decide_eq_true_eq,
    comp_apply,samplingLevel,samplingFields,fst_apply,snd_apply,SourceCompiler.sourceCheck_iff,
    pair_apply,equal_iff,SamplingReady]

/-- The raw query has canonical encoding and passes the sampling guard. -/
def SamplingRawReady (x : Data) : Prop :=
  x = encode (readSamplingInput x) ∧ SamplingReady (readSamplingInput x)

instance (x : Data) : Decidable (SamplingRawReady x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The marginal query contains the original seed length, not the padded length. -/
def samplingCall : PolyTimeFun SamplingInput Data :=
  let fields := samplingFields
  let z := DynamicParser.takeBits.comp (((fst.comp rightParts).comp fields).pair (inputDim.comp
    fields))
  encoded.comp ((inputIndex.comp fields).pair
    ((const (1 : ℕ)).pair (samplingRole.pair (samplingLevel.pair (z.pair (const ([] : BitStr)))))))

theorem samplingCall_apply (x : SamplingInput) : samplingCall x =
    encode (inputIndex x.2.2, CL.Sampler.Query.marginal (Player.ofBool x.2.1) x.1
      ((rightParts x.2.2).1.take (inputDim x.2.2))) := by
  cases hw : x.2.1 <;>
    simp [samplingCall,samplingFields,samplingRole,samplingLevel,DynamicParser.takeBits_apply,
      Player.ofBool,hw,encode_prod]
  <;> rfl

/-- Route a guarded sampling query to one source call and reject malformed data immediately. -/
def samplingRoute : PolyTimeFun Data (Bool × Data) :=
  let call := (const true).pair (ap₂ treePair (samplingCall.comp readSamplingInput)
    (PolyTimeFun.id Data))
  ite (andCheck (equal (PolyTimeFun.id Data) (encoded.comp readSamplingInput))
      (samplingReady.comp readSamplingInput)) call (const (false,encode false))

theorem samplingRoute_apply (x : Data) : samplingRoute x = if SamplingRawReady x then
    (true,.cons (samplingCall (readSamplingInput x)) x) else (false,encode false) := by
  simp only [samplingRoute,PolyTimeFun.ite_apply,andCheck_iff,equal_iff,id_apply,comp_apply,
    encoded_apply, samplingReady_iff, SamplingRawReady, pair_apply, const_apply,
    ap₂_apply, treePair_apply]
  congr 1

/-- Encode the expected successful response with the original-width part of the reported seed. -/
def samplingExpected : PolyTimeFun SamplingInput Data :=
  ap₂ treePair (const (encode true)) (encoded.comp (DynamicParser.takeBits.comp
    (((fst.comp leftParts).comp samplingFields).pair (inputDim.comp samplingFields))))

theorem samplingExpected_apply (x : SamplingInput) : samplingExpected x =
    .cons (encode true) (encode ((leftParts x.2.2).1.take (inputDim x.2.2))) := by
  simp [samplingExpected,samplingFields,DynamicParser.takeBits_apply]

/-- Accept the response exactly when it agrees with the expected source output. -/
def samplingPost : PolyTimeFun (Data × Data) Data :=
  encoded.comp (equal snd (samplingExpected.comp (readSamplingInput.comp fst)))

theorem samplingPost_apply (x r : Data) : samplingPost (x,r) =
    encode (decide (r = samplingExpected (readSamplingInput x))) := by
  simp [samplingPost,equal]

/-- Execute the guarded source marginal query with a clock and test its response. -/
def samplingProg (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) : Prog :=
  routeOneCall samplingRoute (ClockSimulation.prog k lam U S) samplingPost

/-- The clocked execution result for the reindexed marginal query. -/
def samplingResult (k lam : ℕ) (S : Prog) (x : SamplingInput) : Data :=
  clockedResult S (ClockSimulation.reindexed (samplingCall x))
    (ansBound k lam (ClockSimulation.indexReader (samplingCall x)))
theorem samplingProg_run (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x : Data) :
    ∃ t, (samplingProg k lam U S).Runs x
      (if SamplingRawReady x then encode (decide
        (samplingResult k lam S (readSamplingInput x) = samplingExpected (readSamplingInput x)))
       else encode false) t := by
  by_cases h : SamplingRawReady x
  · obtain ⟨t,hr⟩ := ClockSimulation.prog_runs k lam U S (samplingCall (readSamplingInput x))
    obtain ⟨time,ht⟩ := routeOneCall_indirect samplingRoute (ClockSimulation.prog_closed k lam U S)
      samplingPost x _ x _ t (by rw [samplingRoute_apply,ite_eq_left h]) hr
    refine ⟨time,?_⟩
    rw [ite_eq_left h, samplingResult]
    rw [samplingPost_apply] at ht
    exact ht
  · obtain ⟨t,ht⟩ := routeOneCall_direct samplingRoute (ClockSimulation.prog k lam U S)
      samplingPost x (encode false) (by rw [samplingRoute_apply,ite_eq_right h])
    exact ⟨t,by simpa only [samplingProg,ite_eq_right h] using ht⟩

theorem samplingProg_accepts_iff (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x : Data) :
    (∃ t, (samplingProg k lam U S).Runs x (encode true) t) ↔
      SamplingRawReady x ∧ samplingResult k lam S (readSamplingInput x) =
        samplingExpected (readSamplingInput x) := by
  obtain ⟨t,ht⟩ := samplingProg_run k lam U S x
  by_cases h : SamplingRawReady x
  · rw [ite_eq_left h] at ht
    constructor
    · rintro ⟨ta,ha⟩
      exact ⟨h,of_decide_eq_true (encode_injective (ht.deterministic ha).1)⟩
    · rintro ⟨_,hr⟩
      exact ⟨t,by simpa only [hr,decide_true] using ht⟩
  · rw [ite_eq_right h] at ht
    constructor
    · rintro ⟨ta,ha⟩
      cases encode_injective (ht.deterministic ha).1
    · rintro ⟨hr,_⟩
      exact (h hr).elim

end MIPRE.Introspection.AuxiliaryProgram
end

end
