/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Slices.SparseBounds
public import LeanPool.TopologyByExample.Slices.NatTable
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessCore

/-!
Generated proofs of the signed study properties for explicit witness spaces.

The generator was written by Codex (OpenAI's AI model), Gemini (Google's AI model) and
Claude (Anthropic's AI model) working under the direction of David R. MacIver, who reviews it
and is responsible for it.
-/
open Set Filter Topology Cardinal
@[expose] public section
namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
universe u
/-- The topological proposition at each coordinate of the ordered study. -/
abbrev studyProperty (X : Type u) [TopologicalSpace X] (i : Fin 30) : Prop := Core.studyProperty X i
/-- The truth values of the ordered study properties on a topological space. -/
noncomputable abbrev studyRow (X : Type u) [TopologicalSpace X] : Fin 30 → Bool := Core.studyRow X
/-- The study assignments realised by topological spaces with carriers in `Type`. -/
def realisedRows : Set (Fin 30 → Bool) :=
  {r | ∃ X : Type, ∃ t : TopologicalSpace X, @studyRow X t = r}
/-- Balanced lookup subtree 0 of the witness table. -/
def witnessTableChunk0 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 0) (.leaf 1)) (.branch 1 (.leaf 3) (.leaf
    7))) (.branch 2 (.branch 1 (.leaf 15) (.leaf 31)) (.branch 1 (.leaf 32) (.leaf 47)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 63) (.leaf 96)) (.branch 1 (.leaf 127) (.leaf 128))) (.branch 2
    (.branch 1 (.leaf 129) (.leaf 224)) (.branch 1 (.leaf 255) (.leaf 384))))) (.branch 8 (.branch
    4 (.branch 2 (.branch 1 (.leaf 385) (.leaf 480)) (.branch 1 (.leaf 511) (.leaf 1024))) (.branch
    2 (.branch 1 (.leaf 1025) (.leaf 1027)) (.branch 1 (.leaf 1031) (.leaf 1039)))) (.branch 4
    (.branch 2 (.branch 1 (.leaf 1055) (.leaf 1056)) (.branch 1 (.leaf 1071) (.leaf 1087)))
    (.branch 2 (.branch 1 (.leaf 1120) (.leaf 1151)) (.branch 1 (.leaf 1152) (.leaf 1153))))))
    (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 1248) (.leaf 1279)) (.branch 1
    (.leaf 1408) (.leaf 1409))) (.branch 2 (.branch 1 (.leaf 1504) (.leaf 1535)) (.branch 1 (.leaf
    3072) (.leaf 3073)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 3075) (.leaf 3104)) (.branch 1
    (.leaf 3168) (.leaf 3200))) (.branch 2 (.branch 1 (.leaf 3201) (.leaf 3296)) (.branch 1 (.leaf
    3456) (.leaf 3457))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 3552) (.leaf 7168))
    (.branch 1 (.leaf 7169) (.leaf 7171))) (.branch 2 (.branch 1 (.leaf 7175) (.leaf 7183))
    (.branch 1 (.leaf 7199) (.leaf 7200)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 7215) (.leaf
    7231)) (.branch 1 (.leaf 7264) (.leaf 7295))) (.branch 2 (.branch 1 (.leaf 7296) (.leaf 7297))
    (.branch 1 (.leaf 7392) (.leaf 7423))))))) (.branch 32 (.branch 16 (.branch 8 (.branch 4
    (.branch 2 (.branch 1 (.leaf 7552) (.leaf 7553)) (.branch 1 (.leaf 7648) (.leaf 7679)))
    (.branch 2 (.branch 1 (.leaf 8192) (.leaf 8193)) (.branch 1 (.leaf 8195) (.leaf 8199))))
    (.branch 4 (.branch 2 (.branch 1 (.leaf 8207) (.leaf 8223)) (.branch 1 (.leaf 8224) (.leaf
    8239))) (.branch 2 (.branch 1 (.leaf 8255) (.leaf 8288)) (.branch 1 (.leaf 8319) (.leaf
    8320))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 8321) (.leaf 8416)) (.branch 1
    (.leaf 8447) (.leaf 8576))) (.branch 2 (.branch 1 (.leaf 8577) (.leaf 8672)) (.branch 1 (.leaf
    8703) (.leaf 9216)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 9217) (.leaf 9219)) (.branch 1
    (.leaf 9223) (.leaf 9231))) (.branch 2 (.branch 1 (.leaf 9247) (.leaf 9248)) (.branch 1 (.leaf
    9263) (.leaf 9279)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 9312)
    (.leaf 9343)) (.branch 1 (.leaf 9344) (.leaf 9345))) (.branch 2 (.branch 1 (.leaf 9440) (.leaf
    9471)) (.branch 1 (.leaf 9600) (.leaf 9601)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 9696)
    (.leaf 9727)) (.branch 1 (.leaf 11264) (.leaf 11265))) (.branch 2 (.branch 1 (.leaf 11267)
    (.leaf 11296)) (.branch 1 (.leaf 11360) (.leaf 11392))))) (.branch 8 (.branch 4 (.branch 2
    (.branch 1 (.leaf 11393) (.leaf 11488)) (.branch 1 (.leaf 11648) (.leaf 11649))) (.branch 2
    (.branch 1 (.leaf 11744) (.leaf 15360)) (.branch 1 (.leaf 15361) (.leaf 15363)))) (.branch 4
    (.branch 2 (.branch 1 (.leaf 15367) (.leaf 15375)) (.branch 1 (.leaf 15391) (.leaf 15392)))
    (.branch 2 (.branch 1 (.leaf 15407) (.leaf 15423)) (.branch 1 (.leaf 15456) (.leaf
    15487))))))))
/-- Balanced lookup subtree 1 of the witness table. -/
def witnessTableChunk1 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 15488) (.leaf 15489)) (.branch 1 (.leaf
    15584) (.leaf 15615))) (.branch 2 (.branch 1 (.leaf 15744) (.leaf 15745)) (.branch 1 (.leaf
    15840) (.leaf 15871)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 24576) (.leaf 24577)) (.branch
    1 (.leaf 24579) (.leaf 24608))) (.branch 2 (.branch 1 (.leaf 24672) (.leaf 24704)) (.branch 1
    (.leaf 24705) (.leaf 24800))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 24960)
    (.leaf 24961)) (.branch 1 (.leaf 25056) (.leaf 27648))) (.branch 2 (.branch 1 (.leaf 27649)
    (.leaf 27651)) (.branch 1 (.leaf 27680) (.leaf 27744)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 27776) (.leaf 27777)) (.branch 1 (.leaf 27872) (.leaf 28032))) (.branch 2 (.branch 1
    (.leaf 28033) (.leaf 28128)) (.branch 1 (.leaf 31744) (.leaf 31745)))))) (.branch 16 (.branch 8
    (.branch 4 (.branch 2 (.branch 1 (.leaf 31747) (.leaf 31776)) (.branch 1 (.leaf 31840) (.leaf
    31872))) (.branch 2 (.branch 1 (.leaf 31873) (.leaf 31968)) (.branch 1 (.leaf 32128) (.leaf
    32129)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 32224) (.leaf 57344)) (.branch 1 (.leaf
    57345) (.leaf 57347))) (.branch 2 (.branch 1 (.leaf 57351) (.leaf 57359)) (.branch 1 (.leaf
    57375) (.leaf 57376))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 57391) (.leaf
    57407)) (.branch 1 (.leaf 57440) (.leaf 57471))) (.branch 2 (.branch 1 (.leaf 57472) (.leaf
    57473)) (.branch 1 (.leaf 57568) (.leaf 57599)))) (.branch 4 (.branch 2 (.branch 1 (.leaf
    57728) (.leaf 57729)) (.branch 1 (.leaf 57824) (.leaf 57855))) (.branch 2 (.branch 1 (.leaf
    60416) (.leaf 60417)) (.branch 1 (.leaf 60419) (.leaf 64512))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 64513) (.leaf 64515)) (.branch 1 (.leaf
    64519) (.leaf 64527))) (.branch 2 (.branch 1 (.leaf 64543) (.leaf 64544)) (.branch 1 (.leaf
    64559) (.leaf 64575)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 64608) (.leaf 64639)) (.branch
    1 (.leaf 64640) (.leaf 64641))) (.branch 2 (.branch 1 (.leaf 64736) (.leaf 64767)) (.branch 1
    (.leaf 64896) (.leaf 64897))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 64992)
    (.leaf 65023)) (.branch 1 (.leaf 197633) (.leaf 197761))) (.branch 2 (.branch 1 (.leaf 198017)
    (.leaf 263168)) (.branch 1 (.leaf 263169) (.leaf 263171)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 263175) (.leaf 263183)) (.branch 1 (.leaf 263200) (.leaf 263215))) (.branch 2 (.branch 1
    (.leaf 265216) (.leaf 265217)) (.branch 1 (.leaf 265219) (.leaf 265248)))))) (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 265344) (.leaf 265345)) (.branch 1 (.leaf
    265600) (.leaf 265601))) (.branch 2 (.branch 1 (.leaf 269312) (.leaf 269313)) (.branch 1 (.leaf
    269315) (.leaf 269319)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 269327) (.leaf 269344))
    (.branch 1 (.leaf 269359) (.leaf 269440))) (.branch 2 (.branch 1 (.leaf 269441) (.leaf 269696))
    (.branch 1 (.leaf 269697) (.leaf 271360))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    271361) (.leaf 271363)) (.branch 1 (.leaf 271367) (.leaf 271375))) (.branch 2 (.branch 1 (.leaf
    271392) (.leaf 271407)) (.branch 1 (.leaf 273408) (.leaf 273409)))) (.branch 4 (.branch 2
    (.branch 1 (.leaf 273411) (.leaf 273440)) (.branch 1 (.leaf 273536) (.leaf 273537))) (.branch 2
    (.branch 1 (.leaf 273792) (.leaf 273793)) (.branch 1 (.leaf 277504) (.leaf 277505))))))))
/-- Balanced lookup subtree 2 of the witness table. -/
def witnessTableChunk2 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 277507) (.leaf 277511)) (.branch 1 (.leaf
    277519) (.leaf 277536))) (.branch 2 (.branch 1 (.leaf 277551) (.leaf 277632)) (.branch 1 (.leaf
    277633) (.leaf 277888)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 277889) (.leaf 289792))
    (.branch 1 (.leaf 289793) (.leaf 289795))) (.branch 2 (.branch 1 (.leaf 289824) (.leaf 289920))
    (.branch 1 (.leaf 289921) (.leaf 290176))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    290177) (.leaf 293888)) (.branch 1 (.leaf 293889) (.leaf 293891))) (.branch 2 (.branch 1 (.leaf
    293920) (.leaf 294016)) (.branch 1 (.leaf 294017) (.leaf 294272)))) (.branch 4 (.branch 2
    (.branch 1 (.leaf 294273) (.leaf 322560)) (.branch 1 (.leaf 322561) (.leaf 322563))) (.branch 2
    (.branch 1 (.leaf 326656) (.leaf 326657)) (.branch 1 (.leaf 326659) (.leaf 326663))))))
    (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 326671) (.leaf 326688)) (.branch
    1 (.leaf 326703) (.leaf 326784))) (.branch 2 (.branch 1 (.leaf 326785) (.leaf 327040)) (.branch
    1 (.leaf 327041) (.leaf 459777)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 486401) (.leaf
    524291)) (.branch 1 (.leaf 524295) (.leaf 524303))) (.branch 2 (.branch 1 (.leaf 524319) (.leaf
    524335)) (.branch 1 (.leaf 524351) (.leaf 524415))))) (.branch 8 (.branch 4 (.branch 2 (.branch
    1 (.leaf 524543) (.leaf 524799)) (.branch 1 (.leaf 525315) (.leaf 525319))) (.branch 2 (.branch
    1 (.leaf 525327) (.leaf 525343)) (.branch 1 (.leaf 525359) (.leaf 525375)))) (.branch 4
    (.branch 2 (.branch 1 (.leaf 525439) (.leaf 525567)) (.branch 1 (.leaf 525823) (.leaf 532483)))
    (.branch 2 (.branch 1 (.leaf 532487) (.leaf 532495)) (.branch 1 (.leaf 532511) (.leaf
    532527))))))) (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    532543) (.leaf 532607)) (.branch 1 (.leaf 532735) (.leaf 532991))) (.branch 2 (.branch 1 (.leaf
    533507) (.leaf 533511)) (.branch 1 (.leaf 533519) (.leaf 533535)))) (.branch 4 (.branch 2
    (.branch 1 (.leaf 533551) (.leaf 533567)) (.branch 1 (.leaf 533631) (.leaf 533759))) (.branch 2
    (.branch 1 (.leaf 534015) (.leaf 590851)) (.branch 1 (.leaf 590855) (.leaf 590863))))) (.branch
    8 (.branch 4 (.branch 2 (.branch 1 (.leaf 590879) (.leaf 590895)) (.branch 1 (.leaf 590911)
    (.leaf 590975))) (.branch 2 (.branch 1 (.leaf 591103) (.leaf 591359)) (.branch 1 (.leaf 721923)
    (.leaf 721927)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 721935) (.leaf 721951)) (.branch 1
    (.leaf 721967) (.leaf 721983))) (.branch 2 (.branch 1 (.leaf 722047) (.leaf 722175)) (.branch 1
    (.leaf 722431) (.leaf 787459)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1
    (.leaf 787463) (.leaf 787471)) (.branch 1 (.leaf 787503) (.leaf 795651))) (.branch 2 (.branch 1
    (.leaf 795655) (.leaf 795663)) (.branch 1 (.leaf 795695) (.leaf 852995)))) (.branch 4 (.branch
    2 (.branch 1 (.leaf 852999) (.leaf 853007)) (.branch 1 (.leaf 853039) (.leaf 861187))) (.branch
    2 (.branch 1 (.leaf 984067) (.leaf 984071)) (.branch 1 (.leaf 984079) (.leaf 984111)))))
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 1572867) (.leaf 1572871)) (.branch 1 (.leaf
    1572879) (.leaf 1572895))) (.branch 2 (.branch 1 (.leaf 1572911) (.leaf 1572927)) (.branch 1
    (.leaf 1572991) (.leaf 1573119)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 1573375) (.leaf
    3670047)) (.branch 1 (.leaf 3670079) (.leaf 3670143))) (.branch 2 (.branch 1 (.leaf 3670271)
    (.leaf 3670527)) (.branch 1 (.leaf 4194400) (.leaf 4194528))))))))
/-- Balanced lookup subtree 3 of the witness table. -/
def witnessTableChunk3 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 4194784) (.leaf 7864447)) (.branch 1 (.leaf
    7864575) (.leaf 7864831))) (.branch 2 (.branch 1 (.leaf 8388609) (.leaf 8388737)) (.branch 1
    (.leaf 8388993) (.leaf 8389633)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 8389761) (.leaf
    8396801)) (.branch 1 (.leaf 8396929) (.leaf 8413185))) (.branch 2 (.branch 1 (.leaf 8413313)
    (.leaf 8413569)) (.branch 1 (.leaf 8651777) (.leaf 8653825))))) (.branch 8 (.branch 4 (.branch
    2 (.branch 1 (.leaf 8653953) (.leaf 8654209)) (.branch 1 (.leaf 8659969) (.leaf 8662017)))
    (.branch 2 (.branch 1 (.leaf 8662145) (.leaf 8678401)) (.branch 1 (.leaf 8678529) (.leaf
    8678785)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 8848385) (.leaf 8875009)) (.branch 1 (.leaf
    9961475) (.leaf 9961479))) (.branch 2 (.branch 1 (.leaf 9961487) (.leaf 9961503)) (.branch 1
    (.leaf 9961519) (.leaf 9961535)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1
    (.leaf 9961599) (.leaf 9961727)) (.branch 1 (.leaf 12058655) (.leaf 12058687))) (.branch 2
    (.branch 1 (.leaf 12058751) (.leaf 12058879)) (.branch 1 (.leaf 16253055) (.leaf 16253183))))
    (.branch 4 (.branch 2 (.branch 1 (.leaf 16253439) (.leaf 134217728)) (.branch 1 (.leaf
    134217729) (.leaf 134217731))) (.branch 2 (.branch 1 (.leaf 134217735) (.leaf 134217743))
    (.branch 1 (.leaf 134217759) (.leaf 134217760))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1
    (.leaf 134217775) (.leaf 134217791)) (.branch 1 (.leaf 134217824) (.leaf 134217855))) (.branch
    2 (.branch 1 (.leaf 134217856) (.leaf 134217857)) (.branch 1 (.leaf 134217952) (.leaf
    134217983)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 134218112) (.leaf 134218113)) (.branch 1
    (.leaf 134218208) (.leaf 134218239))) (.branch 2 (.branch 1 (.leaf 134218720) (.leaf
    134218751)) (.branch 1 (.leaf 134218752) (.leaf 134218753))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134218755) (.leaf 134218759)) (.branch 1
    (.leaf 134218767) (.leaf 134218783))) (.branch 2 (.branch 1 (.leaf 134218784) (.leaf
    134218799)) (.branch 1 (.leaf 134218815) (.leaf 134218848)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134218879) (.leaf 134218880)) (.branch 1 (.leaf 134218881) (.leaf 134218976))) (.branch
    2 (.branch 1 (.leaf 134219007) (.leaf 134219136)) (.branch 1 (.leaf 134219137) (.leaf
    134219232))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134219263) (.leaf 134219744))
    (.branch 1 (.leaf 134219775) (.leaf 134220800))) (.branch 2 (.branch 1 (.leaf 134220801) (.leaf
    134220803)) (.branch 1 (.leaf 134220832) (.leaf 134220896)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134220928) (.leaf 134220929)) (.branch 1 (.leaf 134221024) (.leaf 134221184))) (.branch
    2 (.branch 1 (.leaf 134221185) (.leaf 134221280)) (.branch 1 (.leaf 134221792) (.leaf
    134224896)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134224897)
    (.leaf 134224899)) (.branch 1 (.leaf 134224903) (.leaf 134224911))) (.branch 2 (.branch 1
    (.leaf 134224927) (.leaf 134224928)) (.branch 1 (.leaf 134224943) (.leaf 134224959)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 134224992) (.leaf 134225023)) (.branch 1 (.leaf 134225024)
    (.leaf 134225025))) (.branch 2 (.branch 1 (.leaf 134225120) (.leaf 134225151)) (.branch 1
    (.leaf 134225280) (.leaf 134225281))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    134225376) (.leaf 134225407)) (.branch 1 (.leaf 134225888) (.leaf 134225919))) (.branch 2
    (.branch 1 (.leaf 134225920) (.leaf 134225921)) (.branch 1 (.leaf 134225923) (.leaf
    134225927)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 134225935) (.leaf 134225951)) (.branch 1
    (.leaf 134225952) (.leaf 134225967))) (.branch 2 (.branch 1 (.leaf 134225983) (.leaf
    134226016)) (.branch 1 (.leaf 134226047) (.leaf 134226048))))))))
/-- Balanced lookup subtree 4 of the witness table. -/
def witnessTableChunk4 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134226049) (.leaf 134226144)) (.branch 1
    (.leaf 134226175) (.leaf 134226304))) (.branch 2 (.branch 1 (.leaf 134226305) (.leaf
    134226400)) (.branch 1 (.leaf 134226431) (.leaf 134226912)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134226943) (.leaf 134226944)) (.branch 1 (.leaf 134226945) (.leaf 134226947))) (.branch
    2 (.branch 1 (.leaf 134226951) (.leaf 134226959)) (.branch 1 (.leaf 134226975) (.leaf
    134226976))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134226991) (.leaf 134227007))
    (.branch 1 (.leaf 134227040) (.leaf 134227071))) (.branch 2 (.branch 1 (.leaf 134227072) (.leaf
    134227073)) (.branch 1 (.leaf 134227168) (.leaf 134227199)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134227328) (.leaf 134227329)) (.branch 1 (.leaf 134227424) (.leaf 134227455))) (.branch
    2 (.branch 1 (.leaf 134227936) (.leaf 134227967)) (.branch 1 (.leaf 134228992) (.leaf
    134228993)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134228995)
    (.leaf 134229024)) (.branch 1 (.leaf 134229088) (.leaf 134229120))) (.branch 2 (.branch 1
    (.leaf 134229121) (.leaf 134229216)) (.branch 1 (.leaf 134229376) (.leaf 134229377)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 134229472) (.leaf 134229984)) (.branch 1 (.leaf 134233088)
    (.leaf 134233089))) (.branch 2 (.branch 1 (.leaf 134233091) (.leaf 134233095)) (.branch 1
    (.leaf 134233103) (.leaf 134233119))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    134233120) (.leaf 134233135)) (.branch 1 (.leaf 134233151) (.leaf 134233184))) (.branch 2
    (.branch 1 (.leaf 134233215) (.leaf 134233216)) (.branch 1 (.leaf 134233217) (.leaf
    134233312)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 134233343) (.leaf 134233472)) (.branch 1
    (.leaf 134233473) (.leaf 134233568))) (.branch 2 (.branch 1 (.leaf 134233599) (.leaf
    134234080)) (.branch 1 (.leaf 134234111) (.leaf 134242304))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134242305) (.leaf 134242307)) (.branch 1
    (.leaf 134242336) (.leaf 134242400))) (.branch 2 (.branch 1 (.leaf 134242432) (.leaf
    134242433)) (.branch 1 (.leaf 134242528) (.leaf 134242688)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134242689) (.leaf 134242784)) (.branch 1 (.leaf 134243296) (.leaf 134245376))) (.branch
    2 (.branch 1 (.leaf 134245377) (.leaf 134245379)) (.branch 1 (.leaf 134245408) (.leaf
    134245472))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134245504) (.leaf 134245505))
    (.branch 1 (.leaf 134245600) (.leaf 134245760))) (.branch 2 (.branch 1 (.leaf 134245761) (.leaf
    134245856)) (.branch 1 (.leaf 134246368) (.leaf 134249472)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134249473) (.leaf 134249475)) (.branch 1 (.leaf 134249504) (.leaf 134249568))) (.branch
    2 (.branch 1 (.leaf 134249600) (.leaf 134249601)) (.branch 1 (.leaf 134249696) (.leaf
    134249856)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134249857)
    (.leaf 134249952)) (.branch 1 (.leaf 134250464) (.leaf 134275072))) (.branch 2 (.branch 1
    (.leaf 134275073) (.leaf 134275075)) (.branch 1 (.leaf 134275079) (.leaf 134275087)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 134275103) (.leaf 134275104)) (.branch 1 (.leaf 134275119)
    (.leaf 134275135))) (.branch 2 (.branch 1 (.leaf 134275168) (.leaf 134275199)) (.branch 1
    (.leaf 134275200) (.leaf 134275201))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    134275296) (.leaf 134275327)) (.branch 1 (.leaf 134275456) (.leaf 134275457))) (.branch 2
    (.branch 1 (.leaf 134275552) (.leaf 134275583)) (.branch 1 (.leaf 134276064) (.leaf
    134276095)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 134278144) (.leaf 134278145)) (.branch 1
    (.leaf 134278147) (.leaf 134282240))) (.branch 2 (.branch 1 (.leaf 134282241) (.leaf
    134282243)) (.branch 1 (.leaf 134282247) (.leaf 134282255))))))))
/-- Balanced lookup subtree 5 of the witness table. -/
def witnessTableChunk5 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134282271) (.leaf 134282272)) (.branch 1
    (.leaf 134282287) (.leaf 134282303))) (.branch 2 (.branch 1 (.leaf 134282336) (.leaf
    134282367)) (.branch 1 (.leaf 134282368) (.leaf 134282369)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134282464) (.leaf 134282495)) (.branch 1 (.leaf 134282624) (.leaf 134282625))) (.branch
    2 (.branch 1 (.leaf 134282720) (.leaf 134282751)) (.branch 1 (.leaf 134283232) (.leaf
    134283263))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134415361) (.leaf 134415489))
    (.branch 1 (.leaf 134415745) (.leaf 134480896))) (.branch 2 (.branch 1 (.leaf 134480897) (.leaf
    134480899)) (.branch 1 (.leaf 134480903) (.leaf 134480911)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134480928) (.leaf 134480943)) (.branch 1 (.leaf 134482944) (.leaf 134482945))) (.branch
    2 (.branch 1 (.leaf 134482947) (.leaf 134482976)) (.branch 1 (.leaf 134483072) (.leaf
    134483073)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134483328)
    (.leaf 134483329)) (.branch 1 (.leaf 134487040) (.leaf 134487041))) (.branch 2 (.branch 1
    (.leaf 134487043) (.leaf 134487047)) (.branch 1 (.leaf 134487055) (.leaf 134487072)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 134487087) (.leaf 134487168)) (.branch 1 (.leaf 134487169)
    (.leaf 134487424))) (.branch 2 (.branch 1 (.leaf 134487425) (.leaf 134489088)) (.branch 1
    (.leaf 134489089) (.leaf 134489091))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    134489095) (.leaf 134489103)) (.branch 1 (.leaf 134489120) (.leaf 134489135))) (.branch 2
    (.branch 1 (.leaf 134491136) (.leaf 134491137)) (.branch 1 (.leaf 134491139) (.leaf
    134491168)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 134491264) (.leaf 134491265)) (.branch 1
    (.leaf 134491520) (.leaf 134491521))) (.branch 2 (.branch 1 (.leaf 134495232) (.leaf
    134495233)) (.branch 1 (.leaf 134495235) (.leaf 134495239))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134495247) (.leaf 134495264)) (.branch 1
    (.leaf 134495279) (.leaf 134495360))) (.branch 2 (.branch 1 (.leaf 134495361) (.leaf
    134495616)) (.branch 1 (.leaf 134495617) (.leaf 134507520)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134507521) (.leaf 134507523)) (.branch 1 (.leaf 134507552) (.leaf 134507648))) (.branch
    2 (.branch 1 (.leaf 134507649) (.leaf 134507904)) (.branch 1 (.leaf 134507905) (.leaf
    134511616))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134511617) (.leaf 134511619))
    (.branch 1 (.leaf 134511648) (.leaf 134511744))) (.branch 2 (.branch 1 (.leaf 134511745) (.leaf
    134512000)) (.branch 1 (.leaf 134512001) (.leaf 134540288)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134540289) (.leaf 134540291)) (.branch 1 (.leaf 134544384) (.leaf 134544385))) (.branch
    2 (.branch 1 (.leaf 134544387) (.leaf 134544391)) (.branch 1 (.leaf 134544399) (.leaf
    134544416)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134544431)
    (.leaf 134544512)) (.branch 1 (.leaf 134544513) (.leaf 134544768))) (.branch 2 (.branch 1
    (.leaf 134544769) (.leaf 134677505)) (.branch 1 (.leaf 134704129) (.leaf 134742019)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 134742023) (.leaf 134742031)) (.branch 1 (.leaf 134742047)
    (.leaf 134742063))) (.branch 2 (.branch 1 (.leaf 134742079) (.leaf 134742143)) (.branch 1
    (.leaf 134742271) (.leaf 134742527))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    134743039) (.leaf 134743043)) (.branch 1 (.leaf 134743047) (.leaf 134743055))) (.branch 2
    (.branch 1 (.leaf 134743071) (.leaf 134743087)) (.branch 1 (.leaf 134743103) (.leaf
    134743167)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 134743295) (.leaf 134743551)) (.branch 1
    (.leaf 134744063) (.leaf 134750211))) (.branch 2 (.branch 1 (.leaf 134750215) (.leaf
    134750223)) (.branch 1 (.leaf 134750239) (.leaf 134750255))))))))
/-- Balanced lookup subtree 6 of the witness table. -/
def witnessTableChunk6 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134750271) (.leaf 134750335)) (.branch 1
    (.leaf 134750463) (.leaf 134750719))) (.branch 2 (.branch 1 (.leaf 134751231) (.leaf
    134751235)) (.branch 1 (.leaf 134751239) (.leaf 134751247)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134751263) (.leaf 134751279)) (.branch 1 (.leaf 134751295) (.leaf 134751359))) (.branch
    2 (.branch 1 (.leaf 134751487) (.leaf 134751743)) (.branch 1 (.leaf 134752255) (.leaf
    134808579))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134808583) (.leaf 134808591))
    (.branch 1 (.leaf 134808607) (.leaf 134808623))) (.branch 2 (.branch 1 (.leaf 134808639) (.leaf
    134808703)) (.branch 1 (.leaf 134808831) (.leaf 134809087)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 134809599) (.leaf 134939651)) (.branch 1 (.leaf 134939655) (.leaf 134939663))) (.branch
    2 (.branch 1 (.leaf 134939679) (.leaf 134939695)) (.branch 1 (.leaf 134939711) (.leaf
    134939775)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 134939903)
    (.leaf 134940159)) (.branch 1 (.leaf 134940671) (.leaf 135005187))) (.branch 2 (.branch 1
    (.leaf 135005191) (.leaf 135005199)) (.branch 1 (.leaf 135005231) (.leaf 135013379)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 135013383) (.leaf 135013391)) (.branch 1 (.leaf 135013423)
    (.leaf 135070723))) (.branch 2 (.branch 1 (.leaf 135070727) (.leaf 135070735)) (.branch 1
    (.leaf 135070767) (.leaf 135078915))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    135201795) (.leaf 135201799)) (.branch 1 (.leaf 135201807) (.leaf 135201839))) (.branch 2
    (.branch 1 (.leaf 135790595) (.leaf 135790599)) (.branch 1 (.leaf 135790607) (.leaf
    135790623)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 135790639) (.leaf 135790655)) (.branch 1
    (.leaf 135790719) (.leaf 135790847))) (.branch 2 (.branch 1 (.leaf 135791103) (.leaf
    135791615)) (.branch 1 (.leaf 137887775) (.leaf 137887807))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 137887871) (.leaf 137887999)) (.branch 1
    (.leaf 137888255) (.leaf 137888767))) (.branch 2 (.branch 1 (.leaf 138412128) (.leaf
    138412256)) (.branch 1 (.leaf 138412512) (.leaf 138413024)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 142082175) (.leaf 142082303)) (.branch 1 (.leaf 142082559) (.leaf 142083071))) (.branch
    2 (.branch 1 (.leaf 142606337) (.leaf 142606465)) (.branch 1 (.leaf 142606721) (.leaf
    142607361))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 142607489) (.leaf 142614529))
    (.branch 1 (.leaf 142614657) (.leaf 142630913))) (.branch 2 (.branch 1 (.leaf 142631041) (.leaf
    142631297)) (.branch 1 (.leaf 142869505) (.leaf 142871553)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 142871681) (.leaf 142871937)) (.branch 1 (.leaf 142877697) (.leaf 142879745))) (.branch
    2 (.branch 1 (.leaf 142879873) (.leaf 142896129)) (.branch 1 (.leaf 142896257) (.leaf
    142896513)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 143066113)
    (.leaf 143092737)) (.branch 1 (.leaf 144179203) (.leaf 144179207))) (.branch 2 (.branch 1
    (.leaf 144179215) (.leaf 144179231)) (.branch 1 (.leaf 144179247) (.leaf 144179263)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 144179327) (.leaf 144179455)) (.branch 1 (.leaf 146276383)
    (.leaf 146276415))) (.branch 2 (.branch 1 (.leaf 146276479) (.leaf 146276607)) (.branch 1
    (.leaf 150470783) (.leaf 150470911))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    150471167) (.leaf 150471679)) (.branch 1 (.leaf 671088640) (.leaf 671088641))) (.branch 2
    (.branch 1 (.leaf 671088643) (.leaf 671088768)) (.branch 1 (.leaf 671088769) (.leaf
    671088864)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 671088895) (.leaf 671089024)) (.branch 1
    (.leaf 671089025) (.leaf 671089120))) (.branch 2 (.branch 1 (.leaf 671089151) (.leaf
    671089632)) (.branch 1 (.leaf 671089663) (.leaf 671089664))))))))
/-- Balanced lookup subtree 7 of the witness table. -/
def witnessTableChunk7 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671089665) (.leaf 671089667)) (.branch 1
    (.leaf 671089792) (.leaf 671089793))) (.branch 2 (.branch 1 (.leaf 671089888) (.leaf
    671089919)) (.branch 1 (.leaf 671090048) (.leaf 671090049)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671090144) (.leaf 671090175)) (.branch 1 (.leaf 671090656) (.leaf 671090687))) (.branch
    2 (.branch 1 (.leaf 671091712) (.leaf 671091713)) (.branch 1 (.leaf 671091715) (.leaf
    671091840))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671091841) (.leaf 671091936))
    (.branch 1 (.leaf 671092096) (.leaf 671092097))) (.branch 2 (.branch 1 (.leaf 671092192) (.leaf
    671092704)) (.branch 1 (.leaf 671095808) (.leaf 671095809)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671095811) (.leaf 671095936)) (.branch 1 (.leaf 671095937) (.leaf 671096032))) (.branch
    2 (.branch 1 (.leaf 671096063) (.leaf 671096192)) (.branch 1 (.leaf 671096193) (.leaf
    671096288)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671096319)
    (.leaf 671096800)) (.branch 1 (.leaf 671096831) (.leaf 671096832))) (.branch 2 (.branch 1
    (.leaf 671096833) (.leaf 671096835)) (.branch 1 (.leaf 671096960) (.leaf 671096961)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 671097056) (.leaf 671097087)) (.branch 1 (.leaf 671097216)
    (.leaf 671097217))) (.branch 2 (.branch 1 (.leaf 671097312) (.leaf 671097343)) (.branch 1
    (.leaf 671097824) (.leaf 671097855))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    671097856) (.leaf 671097857)) (.branch 1 (.leaf 671097859) (.leaf 671097984))) (.branch 2
    (.branch 1 (.leaf 671097985) (.leaf 671098080)) (.branch 1 (.leaf 671098111) (.leaf
    671098240)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 671098241) (.leaf 671098336)) (.branch 1
    (.leaf 671098367) (.leaf 671098848))) (.branch 2 (.branch 1 (.leaf 671098879) (.leaf
    671099904)) (.branch 1 (.leaf 671099905) (.leaf 671099907))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671100032) (.leaf 671100033)) (.branch 1
    (.leaf 671100128) (.leaf 671100288))) (.branch 2 (.branch 1 (.leaf 671100289) (.leaf
    671100384)) (.branch 1 (.leaf 671100896) (.leaf 671104000)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671104001) (.leaf 671104003)) (.branch 1 (.leaf 671104128) (.leaf 671104129))) (.branch
    2 (.branch 1 (.leaf 671104224) (.leaf 671104255)) (.branch 1 (.leaf 671104384) (.leaf
    671104385))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671104480) (.leaf 671104511))
    (.branch 1 (.leaf 671104992) (.leaf 671105023))) (.branch 2 (.branch 1 (.leaf 671113216) (.leaf
    671113217)) (.branch 1 (.leaf 671113219) (.leaf 671113344)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671113345) (.leaf 671113440)) (.branch 1 (.leaf 671113600) (.leaf 671113601))) (.branch
    2 (.branch 1 (.leaf 671113696) (.leaf 671114208)) (.branch 1 (.leaf 671116288) (.leaf
    671116289)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671116291)
    (.leaf 671116416)) (.branch 1 (.leaf 671116417) (.leaf 671116512))) (.branch 2 (.branch 1
    (.leaf 671116672) (.leaf 671116673)) (.branch 1 (.leaf 671116768) (.leaf 671117280)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 671120384) (.leaf 671120385)) (.branch 1 (.leaf 671120387)
    (.leaf 671120512))) (.branch 2 (.branch 1 (.leaf 671120513) (.leaf 671120608)) (.branch 1
    (.leaf 671120768) (.leaf 671120769))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    671120864) (.leaf 671121376)) (.branch 1 (.leaf 671145984) (.leaf 671145985))) (.branch 2
    (.branch 1 (.leaf 671145987) (.leaf 671146112)) (.branch 1 (.leaf 671146113) (.leaf
    671146208)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 671146239) (.leaf 671146368)) (.branch 1
    (.leaf 671146369) (.leaf 671146464))) (.branch 2 (.branch 1 (.leaf 671146495) (.leaf
    671146976)) (.branch 1 (.leaf 671147007) (.leaf 671149056))))))))
/-- Balanced lookup subtree 8 of the witness table. -/
def witnessTableChunk8 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671149057) (.leaf 671149059)) (.branch 1
    (.leaf 671153152) (.leaf 671153153))) (.branch 2 (.branch 1 (.leaf 671153155) (.leaf
    671153280)) (.branch 1 (.leaf 671153281) (.leaf 671153376)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671153407) (.leaf 671153536)) (.branch 1 (.leaf 671153537) (.leaf 671153632))) (.branch
    2 (.branch 1 (.leaf 671153663) (.leaf 671154144)) (.branch 1 (.leaf 671154175) (.leaf
    671286273))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671286401) (.leaf 671286657))
    (.branch 1 (.leaf 671351808) (.leaf 671351809))) (.branch 2 (.branch 1 (.leaf 671351811) (.leaf
    671353856)) (.branch 1 (.leaf 671353857) (.leaf 671353859)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671357952) (.leaf 671357953)) (.branch 1 (.leaf 671357955) (.leaf 671360000))) (.branch
    2 (.branch 1 (.leaf 671360001) (.leaf 671360003)) (.branch 1 (.leaf 671362048) (.leaf
    671362049)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671362051)
    (.leaf 671366144)) (.branch 1 (.leaf 671366145) (.leaf 671366147))) (.branch 2 (.branch 1
    (.leaf 671378432) (.leaf 671378433)) (.branch 1 (.leaf 671378435) (.leaf 671382528)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 671382529) (.leaf 671382531)) (.branch 1 (.leaf 671411200)
    (.leaf 671411201))) (.branch 2 (.branch 1 (.leaf 671411203) (.leaf 671415296)) (.branch 1
    (.leaf 671415297) (.leaf 671415299))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    671548417) (.leaf 671612931)) (.branch 1 (.leaf 671613183) (.leaf 671613439))) (.branch 2
    (.branch 1 (.leaf 671613951) (.leaf 671613955)) (.branch 1 (.leaf 671614207) (.leaf
    671614463)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 671614975) (.leaf 671621123)) (.branch 1
    (.leaf 671621375) (.leaf 671621631))) (.branch 2 (.branch 1 (.leaf 671622143) (.leaf
    671622147)) (.branch 1 (.leaf 671622399) (.leaf 671622655))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 671623167) (.leaf 671679491)) (.branch 1
    (.leaf 671679743) (.leaf 671679999))) (.branch 2 (.branch 1 (.leaf 671680511) (.leaf
    671810563)) (.branch 1 (.leaf 671810815) (.leaf 671811071)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 671811583) (.leaf 671876099)) (.branch 1 (.leaf 671884291) (.leaf 671941635))) (.branch
    2 (.branch 1 (.leaf 672072707) (.leaf 672661507)) (.branch 1 (.leaf 672661759) (.leaf
    672662015))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 672662527) (.leaf 674758911))
    (.branch 1 (.leaf 674759167) (.leaf 674759679))) (.branch 2 (.branch 1 (.leaf 675283168) (.leaf
    675283424)) (.branch 1 (.leaf 675283936) (.leaf 675308512)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 675341280) (.leaf 678953215)) (.branch 1 (.leaf 678953471) (.leaf 678953983))) (.branch
    2 (.branch 1 (.leaf 679477249) (.leaf 679477377)) (.branch 1 (.leaf 679477633) (.leaf
    679478273)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 679485441)
    (.leaf 679485569)) (.branch 1 (.leaf 679501825) (.leaf 679501953))) (.branch 2 (.branch 1
    (.leaf 679502209) (.leaf 679740417)) (.branch 1 (.leaf 679742465) (.leaf 679748609)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 679750657) (.leaf 679767041)) (.branch 1 (.leaf 681050115)
    (.leaf 687341823))) (.branch 2 (.branch 1 (.leaf 687342079) (.leaf 687342591)) (.branch 1
    (.leaf 704644095) (.leaf 704645119))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    704651263) (.leaf 704652287)) (.branch 1 (.leaf 704653311) (.leaf 704659455))) (.branch 2
    (.branch 1 (.leaf 704701439) (.leaf 704708607)) (.branch 1 (.leaf 705168383) (.leaf
    705169407)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 705176575) (.leaf 705177599)) (.branch 1
    (.leaf 705366015) (.leaf 706216959))) (.branch 2 (.branch 1 (.leaf 708314111) (.leaf
    712508415)) (.branch 1 (.leaf 771752959) (.leaf 771753983))))))))
/-- Balanced lookup subtree 9 of the witness table. -/
def witnessTableChunk9 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 771760127) (.leaf 771810303)) (.branch 1
    (.leaf 771817471) (.leaf 772277247))) (.branch 2 (.branch 1 (.leaf 772278271) (.leaf
    772474879)) (.branch 1 (.leaf 773325823) (.leaf 775422975)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 779617279) (.leaf 788005887)) (.branch 1 (.leaf 804840447) (.leaf 939524096))) (.branch
    2 (.branch 1 (.leaf 939524097) (.leaf 939524099)) (.branch 1 (.leaf 939524224) (.leaf
    939524225))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939524320) (.leaf 939524351))
    (.branch 1 (.leaf 939524480) (.leaf 939524481))) (.branch 2 (.branch 1 (.leaf 939524576) (.leaf
    939524607)) (.branch 1 (.leaf 939525088) (.leaf 939525119)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939525120) (.leaf 939525121)) (.branch 1 (.leaf 939525123) (.leaf 939525248))) (.branch
    2 (.branch 1 (.leaf 939525249) (.leaf 939525344)) (.branch 1 (.leaf 939525375) (.leaf
    939525504)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939525505)
    (.leaf 939525600)) (.branch 1 (.leaf 939525631) (.leaf 939526112))) (.branch 2 (.branch 1
    (.leaf 939526143) (.leaf 939527168)) (.branch 1 (.leaf 939527169) (.leaf 939527171)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 939527296) (.leaf 939527297)) (.branch 1 (.leaf 939527392)
    (.leaf 939527552))) (.branch 2 (.branch 1 (.leaf 939527553) (.leaf 939527648)) (.branch 1
    (.leaf 939528160) (.leaf 939531264))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    939531265) (.leaf 939531267)) (.branch 1 (.leaf 939531392) (.leaf 939531393))) (.branch 2
    (.branch 1 (.leaf 939531488) (.leaf 939531519)) (.branch 1 (.leaf 939531648) (.leaf
    939531649)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 939531744) (.leaf 939531775)) (.branch 1
    (.leaf 939532256) (.leaf 939532287))) (.branch 2 (.branch 1 (.leaf 939532288) (.leaf
    939532289)) (.branch 1 (.leaf 939532291) (.leaf 939532416))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939532417) (.leaf 939532512)) (.branch 1
    (.leaf 939532543) (.leaf 939532672))) (.branch 2 (.branch 1 (.leaf 939532673) (.leaf
    939532768)) (.branch 1 (.leaf 939532799) (.leaf 939533312)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939533313) (.leaf 939533315)) (.branch 1 (.leaf 939533440) (.leaf 939533441))) (.branch
    2 (.branch 1 (.leaf 939533536) (.leaf 939533567)) (.branch 1 (.leaf 939533696) (.leaf
    939533697))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939533792) (.leaf 939533823))
    (.branch 1 (.leaf 939535360) (.leaf 939535361))) (.branch 2 (.branch 1 (.leaf 939535363) (.leaf
    939535488)) (.branch 1 (.leaf 939535489) (.leaf 939535584)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939535744) (.leaf 939535745)) (.branch 1 (.leaf 939535840) (.leaf 939539456))) (.branch
    2 (.branch 1 (.leaf 939539457) (.leaf 939539459)) (.branch 1 (.leaf 939539584) (.leaf
    939539585)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939539680)
    (.leaf 939539711)) (.branch 1 (.leaf 939539840) (.leaf 939539841))) (.branch 2 (.branch 1
    (.leaf 939539936) (.leaf 939539967)) (.branch 1 (.leaf 939548672) (.leaf 939548673)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 939548675) (.leaf 939548800)) (.branch 1 (.leaf 939548801)
    (.leaf 939548896))) (.branch 2 (.branch 1 (.leaf 939549056) (.leaf 939549057)) (.branch 1
    (.leaf 939549152) (.leaf 939549664))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    939551744) (.leaf 939551745)) (.branch 1 (.leaf 939551747) (.leaf 939551872))) (.branch 2
    (.branch 1 (.leaf 939551873) (.leaf 939551968)) (.branch 1 (.leaf 939552128) (.leaf
    939552129)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 939552224) (.leaf 939552736)) (.branch 1
    (.leaf 939555840) (.leaf 939555841))) (.branch 2 (.branch 1 (.leaf 939555843) (.leaf
    939555968)) (.branch 1 (.leaf 939555969) (.leaf 939556064))))))))
/-- Balanced lookup subtree 10 of the witness table. -/
def witnessTableChunk10 : TopologyByExample.Slices.NatTable := (.branch 64 (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939556224) (.leaf 939556225)) (.branch 1
    (.leaf 939556320) (.leaf 939556832))) (.branch 2 (.branch 1 (.leaf 939581440) (.leaf
    939581441)) (.branch 1 (.leaf 939581443) (.leaf 939581568)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939581569) (.leaf 939581664)) (.branch 1 (.leaf 939581695) (.leaf 939581824))) (.branch
    2 (.branch 1 (.leaf 939581825) (.leaf 939581920)) (.branch 1 (.leaf 939581951) (.leaf
    939582432))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939584512) (.leaf 939584513))
    (.branch 1 (.leaf 939584515) (.leaf 939588608))) (.branch 2 (.branch 1 (.leaf 939588609) (.leaf
    939588611)) (.branch 1 (.leaf 939588736) (.leaf 939588737)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939588832) (.leaf 939588863)) (.branch 1 (.leaf 939588992) (.leaf 939588993))) (.branch
    2 (.branch 1 (.leaf 939589088) (.leaf 939589119)) (.branch 1 (.leaf 939589600) (.leaf
    939721729)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939787264)
    (.leaf 939787265)) (.branch 1 (.leaf 939787267) (.leaf 939789312))) (.branch 2 (.branch 1
    (.leaf 939789313) (.leaf 939789315)) (.branch 1 (.leaf 939789440) (.leaf 939789441)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 939789696) (.leaf 939789697)) (.branch 1 (.leaf 939793408)
    (.leaf 939793409))) (.branch 2 (.branch 1 (.leaf 939793411) (.leaf 939793536)) (.branch 1
    (.leaf 939793537) (.leaf 939793792))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    939793793) (.leaf 939795456)) (.branch 1 (.leaf 939795457) (.leaf 939795459))) (.branch 2
    (.branch 1 (.leaf 939797504) (.leaf 939797505)) (.branch 1 (.leaf 939797507) (.leaf
    939797632)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 939797633) (.leaf 939797888)) (.branch 1
    (.leaf 939797889) (.leaf 939801600))) (.branch 2 (.branch 1 (.leaf 939801601) (.leaf
    939801603)) (.branch 1 (.leaf 939801728) (.leaf 939801729))))))) (.branch 32 (.branch 16
    (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939801984) (.leaf 939801985)) (.branch 1
    (.leaf 939813888) (.leaf 939813889))) (.branch 2 (.branch 1 (.leaf 939813891) (.leaf
    939814016)) (.branch 1 (.leaf 939814017) (.leaf 939814272)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939814273) (.leaf 939817984)) (.branch 1 (.leaf 939817985) (.leaf 939817987))) (.branch
    2 (.branch 1 (.leaf 939818112) (.leaf 939818113)) (.branch 1 (.leaf 939818368) (.leaf
    939818369))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 939846656) (.leaf 939846657))
    (.branch 1 (.leaf 939846659) (.leaf 939850752))) (.branch 2 (.branch 1 (.leaf 939850753) (.leaf
    939850755)) (.branch 1 (.leaf 939850880) (.leaf 939850881)))) (.branch 4 (.branch 2 (.branch 1
    (.leaf 939851136) (.leaf 939851137)) (.branch 1 (.leaf 939879808) (.leaf 939983873))) (.branch
    2 (.branch 1 (.leaf 939986049) (.leaf 939986305)) (.branch 1 (.leaf 940010497) (.leaf
    940048387)))))) (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf 940048639)
    (.leaf 940048895)) (.branch 1 (.leaf 940049407) (.leaf 940049411))) (.branch 2 (.branch 1
    (.leaf 940049663) (.leaf 940049919)) (.branch 1 (.leaf 940050431) (.leaf 940056579)))) (.branch
    4 (.branch 2 (.branch 1 (.leaf 940056831) (.leaf 940057087)) (.branch 1 (.leaf 940057603)
    (.leaf 940057855))) (.branch 2 (.branch 1 (.leaf 940058111) (.leaf 940114947)) (.branch 1
    (.leaf 940246019) (.leaf 940311555))))) (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf
    940319747) (.leaf 940377091)) (.branch 1 (.leaf 940385283) (.leaf 940508163))) (.branch 2
    (.branch 1 (.leaf 941096963) (.leaf 943718624)) (.branch 1 (.leaf 943718880) (.leaf
    943719392)))) (.branch 4 (.branch 2 (.branch 1 (.leaf 943743968) (.leaf 943776736)) (.branch 1
    (.leaf 944009184) (.leaf 944046048))) (.branch 2 (.branch 1 (.leaf 944074720) (.leaf
    944205792)) (.branch 1 (.leaf 947388671) (.leaf 947388927))))))))
/-- Balanced lookup subtree 11 of the witness table. -/
def witnessTableChunk11 : TopologyByExample.Slices.NatTable := (.branch 20 (.branch 10 (.branch 5
    (.branch 2 (.branch 1 (.leaf 947389439) (.leaf 947912705)) (.branch 1 (.leaf 947912833)
    (.branch 1 (.leaf 947913089) (.leaf 947920897)))) (.branch 2 (.branch 1 (.leaf 947921025)
    (.leaf 947937281)) (.branch 1 (.leaf 947937409) (.branch 1 (.leaf 947937665) (.leaf
    948175873))))) (.branch 5 (.branch 2 (.branch 1 (.leaf 948177921) (.leaf 948178049)) (.branch 1
    (.leaf 948178305) (.branch 1 (.leaf 948184065) (.leaf 948186113)))) (.branch 2 (.branch 1
    (.leaf 948186241) (.leaf 948202497)) (.branch 1 (.leaf 948202625) (.branch 1 (.leaf 948202881)
    (.leaf 948268417)))))) (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf 948372481) (.leaf
    948374657)) (.branch 1 (.leaf 948374913) (.branch 1 (.leaf 948399105) (.leaf 948399489))))
    (.branch 2 (.branch 1 (.leaf 949485571) (.leaf 955777279)) (.branch 1 (.leaf 955777535)
    (.branch 1 (.leaf 1040188415) (.leaf 1040189439))))) (.branch 5 (.branch 2 (.branch 1 (.leaf
    1040195583) (.leaf 1040245759)) (.branch 1 (.leaf 1040252927) (.branch 1 (.leaf 1040712703)
    (.leaf 1040713727)))) (.branch 2 (.branch 1 (.leaf 1048052735) (.leaf 1056441343)) (.branch 1
    (.leaf 1073275903) (.branch 1 (.leaf 1073610751) (.leaf 1073741823)))))))
/-- The increasing witness table, checked structurally in one traversal. -/
def witnessTable : TopologyByExample.Slices.NatTable := (.branch 768 (.branch 384 (.branch 128
    witnessTableChunk0 (.branch 128 witnessTableChunk1 witnessTableChunk2)) (.branch 128
    witnessTableChunk3 (.branch 128 witnessTableChunk4 witnessTableChunk5))) (.branch 384 (.branch
    128 witnessTableChunk6 (.branch 128 witnessTableChunk7 witnessTableChunk8)) (.branch 128
    witnessTableChunk9 (.branch 128 witnessTableChunk10 witnessTableChunk11))))
/-- The strictly increasing natural-number encodings of the selected witness assignments. -/
def witnessWord (i : Fin 1448) : Nat := witnessTable.get i.val
/-- The selected witness assignments in increasing order of their natural-number encodings. -/
def witnessRows (i : Fin 1448) (j : Fin 30) : Bool := (witnessWord i).testBit j.val
private theorem witnessTable_checked : witnessTable.summary = some ⟨1448, 0, 1073741823⟩ := by
    decide +kernel
theorem witnessWord_strictMono : StrictMono witnessWord :=
  TopologyByExample.Slices.NatTable.strictMono_get witnessTable_checked
theorem witnessWord_bounded : ∀ i, witnessWord i < 2 ^ 30 := fun i ↦
  Nat.lt_of_le_of_lt (witnessWord_strictMono.monotone (show i ≤ ⟨1447, of_decide_eq_true rfl⟩ from
    Nat.le_of_lt_succ i.isLt)) (by decide +kernel)
theorem witnessRows_injective : Function.Injective witnessRows :=
  TopologyByExample.Slices.Sparse.bitRows_injective witnessWord witnessWord_bounded
    witnessWord_strictMono.injective

/-- Transfer a witness across equality of its index. -/
theorem witness_mem_of_val_eq (i j : Fin 1448) (equal : i.val = j.val)
    (witness : witnessRows j ∈ realisedRows) : witnessRows i ∈ realisedRows :=
  (Fin.ext equal).symm ▸ witness

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses
