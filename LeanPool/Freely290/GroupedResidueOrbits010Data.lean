/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GroupedResidueOrbits

/-! # Grouped residue orbits 010 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The finite residue data for grouped residue orbits 010 rep at words. -/
def groupedResidueOrbits010RepAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x19c66194640dc340,
            0xcc320741c06c1a0641805c160541404c120441003c0e0340c02c0a0140200400],
          freelyPackedNat%[0x21c862148420c822,
            0x04801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a468],
          freelyPackedNat%[0x29ca6294a428ca22,
            0x84a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a22488],
          freelyPackedNat%[0x31cc6314c430cc23,
            0x04c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a8],
          freelyPackedNat%[0x39ce6394e438ce23,
            0x84e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c8],
          freelyPackedNat%[0x41d064150440d024,
            0x05003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e8],
          freelyPackedNat%[0x49d264952448d224,
            0x852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a42508],
          freelyPackedNat%[0x8ae2889e26846108,
            0x3e0e8360c82e0a8260881e068160480e02806007fdfe7e5f67d5f44ad2a4a528]] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 010 rep at. -/
def groupedResidueOrbits010RepAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits010RepAtWords (k / 32)) >>> (10 * (k % 32))) % 1024
/-- The finite residue data for grouped residue orbits 010 map at words. -/
def groupedResidueOrbits010MapAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x7102b0e70dd0d30c90bf0b50ab0a109,
            0x708d08307906f06505b05104703d03302901301d01101702701b00d01500b009],
          freelyPackedNat%[0x990b70d508f10310d10110711710b0f,
            0xd1050fb0f90d90bb09d0e30c50a70ed0cf0b109304906708503f05d07b035053],
          freelyPackedNat%[0x6306d07708108b03109f0a90b30bd0c,
            0x70d10db0e50ef09507505703907f06104308906b04d02f0ad0cb0e90a30c10df],
          freelyPackedNat%[0x22721d2132091ff1f51eb1e11d71cd1c,
            0x31b91af1a519b19118717d17316915f15514b14113712d12311903b04504f059],
          freelyPackedNat%[0x36735d35334933f33532b32131730d30,
            0x32f92ef2e52db2d12c72bd2b32a929f29528b28127726d26325924f24523b231],
          freelyPackedNat%[0x4a749d49348947f47546b46145744d44,
            0x343942f42541b4114073fd3f33e93df3d53cb3c13b73ad3a339938f38537b371],
          freelyPackedNat%[0x5e75dd5d35c95bf5b55ab5a159758d58,
            0x357956f56555b55154753d53352951f51550b5014f74ed4e34d94cf4c54bb4b1],
          freelyPackedNat%[0x72771d7137096ff6f56eb6e16d76cd6c,
            0x36b96af6a569b69168767d67366965f65564b64163762d62361960f6055fb5f1],
          freelyPackedNat%[0x86785d85384983f83582b82181780d80,
            0x37f97ef7e57db7d17c77bd7b37a979f79578b78177776d76375974f74573b731],
          freelyPackedNat%[0x3f54134313eb4094273e13ff41d3d713,
            0x915717512f14d16b12514316111b8df8d58cb8c18b78ad8a389988f88587b871],
          freelyPackedNat%[0x35530f45947749544f46d48b44546348,
            0x143b19d1bb1d91931b11cf1891a71c517f2c92e73052bf2dd2fb2b52d32f12ab],
          freelyPackedNat%[0x37d39b3b93734bd4db4f94b34d14ef4a,
            0x94c74e549f20121f23d1f72152331ed20b2291e332d34b36932334135f319337],
          freelyPackedNat%[0x66564768d66f65163354d52f51155753,
            0x951b5615435255072652832a125b27929725126f28d2473913af3cd3873a53c3],
          freelyPackedNat%[0x5d961f6015e362960b5ed5cf8d18b389,
            0x58db8bd89f8e58c78a988b7a57877697af7917737b979b77d75f67965b63d683],
          freelyPackedNat%[0x5b15935755bb59d57f5c55a758956b86,
            0xd84f83187785983b88186384582774172370574b72d70f7557377196fb6155f7],
          freelyPackedNat%[0x91b9118fb9058f98ff90f9038f58fd8f,
            0x38f18097eb7cd8137f57d781d7ff7e17c36dd6bf6a16e76c96ab6f16d36b5697],
          freelyPackedNat%[0x9d59b799997b93194f96d92794596391,
            0xd93b9599139cf9c59bb9b19a799d99398997f97596b96195794d94393992f925],
          freelyPackedNat%[0x94992b9719539359179959b39d198b9a,
            0x99c798199f9bd9779eb9f59e99ef9ff9f39e59ed9e39e19c19a39859cb9ad98f],
          freelyPackedNat%[0x55d51753555350d52b54950392392d93,
            0x794194b95595f96997391998799199b9a59af9b99c39cd9d797d95d93f921967],
          freelyPackedNat%[0x5855a35c157b5995b757158f5ad5676b,
            0x16cf6ed6a76c56e369d6bb6d96937dd7fb8197d37f180f7c97e78057bf52153f],
          freelyPackedNat%[0x8cd8875e96076255df5fd61b5d55f361,
            0x15cb71573375170b72974770171f73d6f784185f87d83785587382d84b869823],
          freelyPackedNat%[0x17915b13d11f64d66b68964366167f63,
            0x965767562f7797977b576f78d7ab7657837a175b8a58c38e189b8b98d78918af],
          freelyPackedNat%[0x4d54b74fd4df4c14a33bd39f3813c73a,
            0x938b3d13b339537729127325529b27d25f2a528726924b16514712916f151133],
          freelyPackedNat%[0x44948f47145349947b45d43f35933b31,
            0xd36334532736d34f33131322d20f1f12372191fb2412232051e74e94cb4ad4f3],
          freelyPackedNat%[0x4214033e542b40d3ef4354173f93db2f,
            0x52d72b92ff2e12c33092eb2cd2af1c91ab18d1d31b51971dd1bf1a1183485467],
          freelyPackedNat%[0x81f7c583383d84785185b86586f87988,
            0x38298978a18ab8b58bf8c98d38dd8e788d51351d52753153b54554f559563509],
          freelyPackedNat%[0x6df6e96f369970771171b72572f73974,
            0x374d7576fd76b77577f78979379d7a77b17bb7617cf7d97e37ed7f780180b815],
          freelyPackedNat%[0x59f5a95b35bd5c756d5db5e55ef5f960,
            0x360d61762162b5d163f64965365d66767167b68568f6356a36ad6b76c16cb6d5],
          freelyPackedNat%[0x45f46947347d48749149b4414af4b94c,
            0x34cd4d74e14eb4f54ff4a512b13513f14915315d16717117b12157758158b595],
          freelyPackedNat%[0x31f32933333d34735135b36536f31538,
            0x338d3973a13ab3b53bf3c93d33793e73f13fb40540f41942342d4373dd44b455],
          freelyPackedNat%[0x1df1851f31fd20721121b22522f23924,
            0x31e925726126b27527f28929329d2a724d2bb2c52cf2d92e32ed2f730130b2b1],
          7719714363506179706879521237] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 010 map at. -/
def groupedResidueOrbits010MapAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits010MapAtWords (k / 32)) >>> (12 * (k % 32))) % 4096
/-- The finite residue data for grouped residue orbits 010 rep. -/
def groupedResidueOrbits010Rep (s : Fin 256) : Fin 3 → Fin 10 :=
  let v := groupedResidueOrbits010RepAt s.val
  ![⟨v / 100 % 10, Nat.mod_lt _ (by decide)⟩, ⟨v / 10 % 10, Nat.mod_lt _ (by decide)⟩,
    ⟨v % 10, Nat.mod_lt _ (by decide)⟩]
/-- The finite indices used in the grouped residue orbits 010 table. -/
def groupedResidueOrbits010Code (r : Fin 3 → Fin 10) : ℕ :=
  groupedResidueOrbits010MapAt ((r 0).val * 100 + (r 1).val * 10 + (r 2).val)
/-- The finite residue data for grouped residue orbits 010 orbit. -/
def groupedResidueOrbits010Orbit (r : Fin 3 → Fin 10) : Fin 256 :=
  ⟨(groupedResidueOrbits010Code r / 10) % 256, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 010 unit. -/
def groupedResidueOrbits010Unit (r : Fin 3 → Fin 10) : Fin 10 :=
  ⟨groupedResidueOrbits010Code r % 10, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 010 ok. -/
def groupedResidueOrbits010OK (r : Fin 3 → Fin 10) : Bool :=
  let u := (groupedResidueOrbits010Unit r).val
  let v := groupedResidueOrbits010Rep (groupedResidueOrbits010Orbit r)
  decide (u.Coprime 10 ∧ ∀ j : Fin 3, (r j).val = (u * (v j).val) % 10)

end Freely290
