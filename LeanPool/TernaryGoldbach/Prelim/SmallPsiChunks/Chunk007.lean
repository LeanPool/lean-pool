/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 7 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`2374\` through \`2500\`. -/
def gs7 : List (ℕ × ℕ × ℕ) := [(7, 7775275844, 7775275849), (7, 7778211472, 7778211477), (7,
  7781138507, 7781138512), (7, 7784057000, 7784057005), (7, 7786967000, 7786967005), (7, 7789868557,
  7789868562), (7, 7792761718, 7792761723), (7, 7795646534, 7795646539), (7, 7798523051,
  7798523056), (7, 7801391318, 7801391323), (7, 7804251381, 7804251386), (7, 7807103288,
  7807103293), (7, 7809947084, 7809947089), (7, 7812782816, 7812782821), (7, 7815610530,
  7815610535), (7, 7818430270, 7818430275), (7, 7821242081, 7821242086), (7, 7824046008,
  7824046013)]

theorem chunk7 : resEq (outer 1 1 23662 10000 2374 2308585330272 2309211661195 62819236017
  62819236187 7772331573 7772331578 gs7) 2500 2433247711734 2433920267152 64765146164 64765146339
  7824046008 7824046013 = true := by
  decide +kernel

theorem sum7 : 2374 + (gs7.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
