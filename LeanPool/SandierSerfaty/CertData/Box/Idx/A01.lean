/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

import LeanPool.SandierSerfaty.CertData.PackedNatural

public import LeanPool.SandierSerfaty.Certificate.Box.NumDef

/-!
# Index-range proposals `a`, rows 48–86 (data)

One literal per row: the index range `(i0, i1)` proposed for the query `k` is its `24`-bit digit `k`
(`i0` in the low `12` bits).
-/

@[expose] public section

open scoped SandierSerfaty.CertificateNumerals

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

/-- The packed index ranges of row `48`. -/
def aRow_48 : Nat :=
  hexadecimalNat [
    "f07ebaf07e6cec2e1fe75dd2e29d86dddd3ad91cefd46ca4cfcc5acb2c10c68bc6c1fb7dbd7b35b8eaedb47aa5",
    "b00a5eab9a18a739d2a2e98d9e99489a59049618c091e87d8db83b8997f98587d58177c57dd7b57cd7a57bd795",
    "7ae78679e77678f76778075877174976273a75372b74471d73670f72870171a6f370c6e56ff6d76f16ca6e46bd",
    "6d76b06ca6a36bd6976b168a6a467e69867268c66668165b67564f66a64465f63965462f64a62463f61a635610",
    "62b6066215fc6185f360f5ea6055db5fd5c95f45b85ec5a85e05985d05895c157a5b256b5a355d596550588543",
    "57b53656f52b56351f55851454d50a5435005394f75304ee5274e551f4de5174d65104d05094c95034c44fd4bf",
    "4f84ba4f44b64f04b24ec4af4e94ad4e74ab4e54aa4e44a94e34a9"]

/-- The packed index ranges of row `49`. -/
def aRow_49 : Nat :=
  hexadecimalNat [
    "f07ec2f07e75ecbe29e7fddde34d91de9d46d9ecfcd54cb2d0ac68cc1c1fc78bd7c30b8ebe9b47ba1b00b5bab9",
    "b15a73acfa2ea8a9e9a469a5a029619be91e97b8db9398998f88588b78178767dd8367cd7f77bd7d67ae7c679e",
    "7b778f7a778079877178976277b75376c74475e73674f72874171a73370c7266ff7186f170b6e46fe6d76f16ca",
    "6e46bd6d76b16cb6a46bf6986b368c6a768169b67569066a68565f67a65466f64a66563f65a63565062b646621",
    "63d61863360f62a6056215fd6185f46105ec6075e05ff5d05f85c15f05b25e95a35dc5965ce5885c157b5b456f",
    "5a856359c55859154d58654357c53957253056952756051f55851755051054950954350353d4fd5374f85324f4",
    "52d4f05294ec5264e95234e75214e551f4e451d4e351d4e3"]

/-- The packed index ranges of row `50`. -/
def aRow_50 : Nat :=
  hexadecimalNat [
    "f07ecbf07e7fed6e34e8bde9e40d9edf6d54dacd0ad63cc1d1ac78cd2c30c8abe9c43ba1bfcb5bbb6b15b70acf",
    "b2ba8aae6a46aa2a02a5f9bea1c97b9d99399988f89568b79168768d68368967f78577d68197c67df7b77cf7a7",
    "7c07987b17897a277b79476c78575e77774f76974175b73374d72673f71873270b7256fe7176f170b6e46fe6d7",
    "6f16cb6e56bf6d96b36cd6a76c169b6b66906ab6856a067a69566f68a66568065a67565066b64666163d658633",
    "64f62a64562163d61863461062b6076235ff61b5f86135f060c5e96055dc5fe5ce5f75c15f05b45ea5a85e059c",
    "5d55915ca5865bf57c5b55725ab5695a256059955859155058a54958354357c53d57653757153256c52d567529",
    "56352656052355d52155a51f55951d55751d55751c"]

/-- The packed index ranges of row `51`. -/
def aRow_51 : Nat :=
  hexadecimalNat [
    "f07ed6f07e8bee2e40e98df6e4edace05d63dbcd1ad74cd2d2cc8ace4c43c9ebfcc57bb6c11b70bccb2bb87ae6",
    "b43aa2affa5fabca1ca7a9d9a389989f69569b69169758d69368968f78578b881987a7df83d7cf8017c07d97b1",
    "7ca7a27bb7947ad78579e77779076978275b77474d76673f75973274b72573e71773170b7256fe7186f170c6e5",
    "6ff6d96f36cd6e86c16dc6b66d16ab6c56a06ba6956b068a6a568069b67569066b68666167d65867364f66a645",
    "66163d65863464f62b64762363f61b63761362f60c6286056215fe61a5f76135f060c5ea6065e06005d55fa5ca",
    "5f55bf5f05b55eb5ab5e45a25db5995d35915cb58a5c35835bc57c5b65765b05715aa56c5a55675a156359d560",
    "59a55d59755a594559592557591557590556"]

/-- The packed index ranges of row `52`. -/
def aRow_52 : Nat :=
  hexadecimalNat [
    "f07ee2f07e98ef0e4eea7e05e5edbce16d74dced2cd86ce4d3fc9ecf9c57cb3c11c6dbccc28b87be4b43ba0aff",
    "b5dabcb1aa7aad8a38a969f6a559b6a159759d59369968f79578b891987a8dc83d89f8018637d98277ca7ec7bb",
    "7d47ad7c679e7b77907a978279b77478d76678075977274b76573e75873174b72573f71873270c7266ff71a6f3",
    "70e6e87026dc6f66d16eb6c56e06ba6d56b06ca6a56c069b6b66906ac6866a267d69867368f66a68566167c658",
    "67464f66b64766363f65b63765362f64b62864462163d61a63661362f60c62960662260061d5fa6175f56115f0",
    "60c5eb6075e46025db5fe5d35fa5cb5f65c35f25bc5ef5b65eb5b05e85aa5e45a55df5a15db59d5d759a5d3597",
    "5d05945ce5925cc5915cb5905ca590"]

/-- The packed index ranges of row `53`. -/
def aRow_53 : Nat :=
  hexadecimalNat [
    "f07ef0f07ea7f00e5eeb7e16e6fdcee28d86de1d3fd9acf9d54cb3d0ec6dcc9c28c85be4c41ba0bfdb5dbbbb1a",
    "b78ad8b36a96af5a55ab5a15a759d5a359969f69579b891997a8dc93d89f9018638c582788a7ec8507d48167c6",
    "7df7b77d17a97c379b7b578d7a778079977278c76577f75877274b76573f75973274c72674071a73470e728702",
    "71d6f67116eb7066e06fb6d56f06ca6e56c06db6b66d16ac6c76a26bd6986b368f6aa6856a167c69867468f66b",
    "68766367f65b67765366f64b66764466063d65963665262f64b62964562263f61d63961763361162e60c629607",
    "62460261f5fe61b5fa6165f66125f260f5ef60b5eb6085e86055e46025df6005db5fe5d75fc5d35fa5d05f95ce",
    "5f85cc5f75cb5f65ca5f65ca"]

/-- The packed index ranges of row `54`. -/
def aRow_54 : Nat :=
  hexadecimalNat [
    "f07f00f07eb7f07e6fec9e28e82de1e3bd9adf5d54db0d0ed6acc9d26c85ce2c41c9ebfdc5bbbbc18b78bd7b36",
    "b95af5b54ab5b14a75ad4a35a959f6a579b8a1997a9dc93d99f9019638c592888a8ed8508b38168797df8417d1",
    "8097c37dc7b57ce7a77c17997b378c7a677f79977278c76577f75977374c76674075a73474e72874371d737711",
    "72c7067216fb7166f070b6e57006db6f66d16ec6c76e26bd6d86b36cf6aa6c56a16bc6986b468f6ab6876a367f",
    "69a67769266f68b66768366067c65967565266e64b66764566163f65b63965563365062e64a62964562464061f",
    "63c61b63761663361262f60f62b60b62860862560562260261f60061d5fe61b5fc6195fa6175f96165f86155f7",
    "6145f66135f66135f6"]

/-- The packed index ranges of row `55`. -/
def aRow_55 : Nat :=
  hexadecimalNat [
    "f07ec9f07e82edde3be97df5e51db0e0bd6adc7d26d82ce2d3fc9ecfbc5bcb9c18c77bd7c35b95bf4b54bb4b14",
    "b74ad4b35a95af6a57ab8a19a7a9dca3d99fa019639c692898b8ed9508b39168798dd8418a580986d7dc8367ce",
    "8007c17da7b37cd7a67c07997b378c7a677f79977378d76678175a77574e76974375d73775272c74672173b716",
    "73070b72670071b6f67116ec7076e26fd6d86f46cf6ea6c56e16bc6d86b46cf6ab6c76a36be69a6b66926ae68b",
    "6a768369f67c69867569166e68a66768466167d65b67765567265066c64a66764566264065d63c658637654633",
    "65062f64c62b64862864562564262263f61f63c61d63a61b638619636617634616633615632614631613630613",
    "630613"]

/-- The packed index ranges of row `56`. -/
def aRow_56 : Nat :=
  hexadecimalNat [
    "f07eddf07e97ef2e51eade0be68dc7e23d82ddfd3fd9ccfbd59cb9d17c77cd5c35c94bf4c53bb4c13b74bd4b35",
    "b95af6b57ab8b19a7aadca3da9fa01a649c6a2898b9ee9509b491697a8dd9428a590a86d8d283689c8008667da",
    "8307cd7fc7c07da7b37cd7a67c07997b378d7a778179b77578f76978375d77875276c74676173b75673074b726",
    "74171b73671172c7077226fd7186f470f6ea7056e16fc6d86f36cf6eb6c76e26be6da6b66d26ae6ca6a76c269f",
    "6bb6986b46916ad68a6a66846a067d69a67769467268e66c68866768366267e65d67965867565467065066c64c",
    "66864866564566164265e63f65c63c65963a65763865463665363465163365063264e63164e63064d63064d62f"]

/-- The packed index ranges of row `57`. -/
def aRow_57 : Nat :=
  hexadecimalNat [
    "f07ef2f07eadf07e68ec4e23e80ddfe3dd9cdfad59db7d17d75cd5d34c94cf3c53cb3c13c73bd4c34b95bf6b57",
    "bb8b19b7aadcb3ea9fb02a64ac6a28a8b9eea519b4a1797a9de9429a690a96e8d293789c9018668cb8308967fc",
    "8627da82f7cd7fc7c07da7b37ce7a77c179b7b578f7a978379e77879276c78776177c75677174b76674175c736",
    "75172c74772273d71873470f72a7057216fc7186f370f6eb7066e26fe6da6f66d26ee6ca6e66c26de6bb6d76b4",
    "6d06ad6c96a66c36a06bc69a6b66946b068e6aa6886a56836a067e69b67969667569167068d66c689668685665",
    "68266167e65e67b65c67865967665767365467165366f65166e65066c64e66b64e66a64d66a64d66964c"]

/-- The packed index ranges of row `58`. -/
def aRow_58 : Nat :=
  hexadecimalNat [
    "f07ec4f07e80edde3de9adfae58db7e15d75dd4d34d93cf3d53cb3d13c73cd3c34c95bf6c57bb8c19b7abdcb3e",
    "ba0b02b64ac6b29a8baeea51ab4a17a7b9dea439a6a0b96e9d393799d9019678cb9318968fd8628c982f8967fc",
    "8637da8317ce8007c17dc7b57d07a97c479e7b87927ad7877a277c79777178c76678175c77775176c74776273d",
    "75973474f72a74672173c71873370f72b7067226fe71a6f67116ee70a6e67026de6fa6d76f36d06ec6c96e56c3",
    "6df6bc6d86b66d26b06cc6aa6c76a56c16a06bc69b6b76966b26916ae68d6aa6896a66856a268269e67e69b67b",
    "69867869567669367369067168e66f68c66e68b66c68966b68866a68766a687669686669"]

/-- The packed index ranges of row `59`. -/
def aRow_59 : Nat :=
  hexadecimalNat [
    "f07eddf07e9aef8e58eb6e15e74dd4e33d93df2d53db2d13d73cd3d34c95cf5c57cb8c19c7abdcc3eba0c02b64",
    "bc7b29b8caeeb52ab4b18a7badfa43aa7a0ba6f9d3a3899da029679cd9319988fd9638c99308968fd8638cb831",
    "8998008697dc8397d08097c47de7b87d37ad7c77a27bc7977b178c7a778179c77779276c78876277e75977474f",
    "76a74676173c75873374f72b74672273e71a73571172d70a72570271e6fa7166f370f6ec7086e57016df6fb6d8",
    "6f56d26ef6cc6e96c76e36c16de6bc6d96b76d46b26cf6ae6ca6aa6c66a66c26a26be69e6bb69b6b86986b5695",
    "6b26936af6906ad68e6ab68c6a968b6a86896a66886a56876a46876a46866a3686"]

/-- The packed index ranges of row `60`. -/
def aRow_60 : Nat :=
  hexadecimalNat [
    "f07ef8f07eb6f07e74ed3e33e92df2e52db2e12d73dd3d34d94cf5d56cb8d19c7acdcc3eca0c02c64bc7c29b8c",
    "befb52bb5b18b7cadfb43aa7b0ca6fad4a38a9ea02a689cda339989fe9639ca9309978fd9648cb932899901869",
    "8d18398a18098727de8447d38177c77ea7bc7d77b17cc7a77c279c7b77927ad7887a377e79977478f76a786761",
    "77c75877374f76a74676273e75973575172d74972574171e73a71673270f72b70872470171e6fb7176f57116ef",
    "70b6e97056e36ff6de6fa6d96f56d46f06cf6eb6ca6e76c66e36c26df6be6db6bb6d86b86d46b56d16b26cf6af",
    "6cc6ad6ca6ab6c86a96c66a86c46a66c36a56c26a46c16a46c16a36c06a3"]

/-- The packed index ranges of row `61`. -/
def aRow_61 : Nat :=
  hexadecimalNat [
    "f07ed3f07e92ef1e52eb1e12e72dd3e33d94df5d56db8d19d7bcdcd3eca0d02c64cc7c29c8cbefc52bb5c19b7c",
    "be0b43ba8b0cb70ad4b39a9eb03a68acea33a999fea659caa319979fe9649cc93299a90196a8d193a8a190a872",
    "8dc8448ae8178807ea8547d78287cc7fe7c27dc7b77d27ad7c87a37be7997b478f7aa7867a177c79877378f76a",
    "78676277d75977575176d74976574175d73a75673274e72b74772474071e73a71773371172d70b7277057216ff",
    "71c6fa7176f57116f070d6eb7086e77046e36ff6df6fc6db6f86d86f46d46f16d16ee6cf6eb6cc6e96ca6e76c8",
    "6e56c66e36c46e16c36e06c26df6c16de6c16dd6c06dd6c0"]

/-- The packed index ranges of row `62`. -/
def aRow_62 : Nat :=
  hexadecimalNat [
    "f07ef1f07eb1f07e72ed3e33e94df5e56db8e19d7bddcd3eda0d02d65cc7d2ac8ccf0c52cb6c19c7dbe0c44ba8",
    "c0db70bd5b39b9fb03b69aceb34a99affa65acba31a989fea659cca3499aa0296a9d293a9a290a9738dc9458ae",
    "9178808ea8548be8288937fe8687dc83f7d28167c87ed7be7d97b47cf7aa7c67a17bc7987b378f7aa7867a277d",
    "79977579176d78976578175d77975677274e76a74776374075d73a75673375072d74972774372173e71c738717",
    "73371172e70d7297087257047206ff71c6fc7186f87156f47116f170e6ee70b6eb7086e97066e77046e57026e3",
    "7006e16fe6e06fd6df6fc6de6fb6dd6fa6dd6fa6dd"]

/-- The packed index ranges of row `63`. -/
def aRow_63 : Nat :=
  hexadecimalNat [
    "f07ed3f07e94ef5e56eb8e19e7bddce3eda0e03d65dc8d2ad8dcf0d53cb6d1ac7dce1c44ca9c0dc71bd5c3bb9f",
    "c04b69bcfb34b9aaffb66acbb32a98affa65acda34a9ca02a6b9d2a3b9a2a0b9739dc9459ae9179818ea9558be",
    "9298938fe8688d383f8aa8168817ed8597d98327cf80b7c67e67bc7d87b37cf7aa7c67a27bd7997b57917ad789",
    "7a478179d77979577278e76a78676377f75d77975677275076c74976674376073e75a73875573374f72e74a729",
    "74672574172073d71c73971873571573171172e70e72b70b72870872570672370472070271e70071d6fe71b6fd",
    "71a6fc7196fb7186fa7176fa7176fa"]

/-- The packed index ranges of row `64`. -/
def aRow_64 : Nat :=
  hexadecimalNat [
    "f07ef5f07eb8f07e7bedde3eea1e03e65dc8e2bd8ddf0d53db7d1ad7ece1d45ca9d0ec71cd6c3bca0c04c6abcf",
    "c35b9ac00b66bccb32b99affb67acdb35a9cb04a6bad3a3baa3a0ba749dca469aea189819eb9559bf9299938fe",
    "9698d393f8aa9158818ed8598c583289e80b8787e68537d882e7cf80a7c67e77bd7d97b57d07ad7c87a47c079d",
    "7b97957b178e7aa7867a277f79c77979577278e76c78876678276077c75a77775577174f76c74a767746762741",
    "75e73d75973975573575273174e72e74b72b74772874572574272373f72073d71e73b71d73971b73871a737719",
    "736718735717734717734717"]

/-- The packed index ranges of row `65`. -/
def aRow_65 : Nat :=
  hexadecimalNat [
    "f07eddf07ea1f03e65ec8e2be8edf0e54db7e1bd7ede2d45daad0ed72cd6d3cca0d06c6acd0c35c9bc00c67bcc",
    "c33b99c00b67bceb35b9db04b6cad3b3caa3b0ca74adda46aafa18a829eba559bfa299939fe9699d493f9aa915",
    "9818ed9598c593189e90b8788e58538c082e89b80a8787e78557d98337d08127c87f27c07dc7b97d47b17cd7aa",
    "7c67a27bf79c7b87957b178e7ab7887a478279e77c79877779377178e76c78876778376277f75e77a759776755",
    "77275276e74e76b74b76774776474576174275f73f75c73d75a73b758739756738755737754736753735752734",
    "751734751734"]

/-- The packed index ranges of row `66`. -/
def aRow_66 : Nat :=
  hexadecimalNat [
    "f07f03f07ec8f07e8eef1e54eb8e1be7fde2e46daae0fd72dd8d3cda1d06d6bcd0d36c9bd02c67ccec33c9ac00",
    "c68bcec36b9dc05b6cbd4b3cba4b0cb75addb47aafb19a82aeca55abfa29a949fea699d4a3f9aaa159819ed959",
    "9c593199d90b9778e59518c092d89b9088788e58558c38338a18128807f28607dc8417d48227cd8057c67e87bf",
    "7db7b87d47b17cd7ab7c77a47c179e7bb7987b57937af78e7aa7887a57837a077f79b77a79777679377278f76e",
    "78b76b78776778476478176177e75f77b75c77975a77775877575677375577275477075376f75276f75176e751",
    "76e751"]

/-- The packed index ranges of row `67`. -/
def aRow_67 : Nat :=
  hexadecimalNat [
    "f07ef1f07eb8f07e7fee3e46eabe0fe74dd8e3dda1e07d6bdd1d36d9cd02d68cced35c9ad02c68ccfc36c9ec05",
    "c6dbd4c3dba4c0db75bdeb47bb0b19b83aecb56abfb2aa94afea69ad4a3faaaa15a819eda589c5a3199da0a977",
    "9e49519be92d99a9089768e59538c39318a190f8808ee8608cf8418b08228918058747e88577db83c7d48217cd",
    "8077c77ed7c17dd7bb7d77b57d17af7cc7aa7c67a57c17a07bd79b7b87977b47937af78f7ab78b7a87877a4784",
    "7a178179e77e79b77b79877979677779477579277379077278f77078d76f78c76f78c76e78b76e78b76e"]

/-- The packed index ranges of row `68`. -/
def aRow_68 : Nat :=
  hexadecimalNat [
    "f07ee3f07eabf07e74ed9e3dea2e07e6cdd1e37d9ce03d68dcfd35d9cd02d69ccfd37c9ed06c6dcd5c3dca5c0d",
    "c76bdec47bb0c1ab83becb56bc0b2ab94afeb69ad4b3faaab15a81aeca58ac4a31a9da0aa769e4a509bea2b99a",
    "a079769e39539c193199f90f97d8ee95d8cf93d8b091e8919008748e38578c783c8ab8218918078777ed85e7dd",
    "8457d782e7d18177cc8027c67ed7c17de7bd7d97b87d47b47d07af7cc7ab7c87a87c47a47c17a17be79e7bb79b",
    "7b87987b57967b37947b17927af7907ad78f7ac78d7aa78c7a978c7a878b7a878b7a878b"]

/-- The packed index ranges of row `69`. -/
def aRow_69 : Nat :=
  hexadecimalNat [
    "f07ed9f07ea2f07e6ced2e37e9ee03e69dcfe36d9ce03d69dd1d37d9fd06d6ecd5d3eca5d0ec76cdfc47cb1c1a",
    "c83becc56bc0c2ab94bffb69bd4b3fbaab15b81aecb58ac4b30a9db09a76ae3a50abda2ba98a07a749e3a519c1",
    "a2e99fa0d97d9ec95d9cb93d9ac91e98d9009708e39538c79368ab91b8919008778e785e8ce8458b682e89f817",
    "8888028737ed85e7de84a7d98377d48257d08147cc8047c87f47c47e67c17de7be7da7bb7d77b87d57b57d27b3",
    "7d07b17cd7af7cc7ad7ca7ac7c87aa7c77a97c67a87c57a87c57a87c47a7"]

/-- The packed index ranges of row `70`. -/
def aRow_70 : Nat :=
  hexadecimalNat [
    "f07ed2f07e9ef04e69ed0e36e9de03e6add1e38d9fe07d6edd6d3eda6d0ed77cdfd48cb1d1ac83cedc56cc0c2a",
    "c95bffc69bd4c3fbaac15b81becb58bc4b30b9cb09b75ae3b4fabdb2aa98b05a74ae1a51abea2ea9ca0da7b9ec",
    "a5a9cba3a9aca1b98d9fc9709df9539c29369a691b98b9009708e79578ce93e8b692689f90f8888f98738e485e",
    "8cf84a8bc8378a98258978148868048757f48667e68587de84a7da83d7d78317d58267d281c7d08137cd80a7cc",
    "8037ca7fc7c87f67c77f27c67ee7c57ea7c57e87c47e77c4"]

/-- The packed index ranges of row `71`. -/
def aRow_71 : Nat :=
  hexadecimalNat [
    "f07f04f07ed0f07e9df04e6aed2e38ea0e07e6fdd6e3fda6e0fd77de0d48db2d1ad84cedd57cc0d2bc95cffc69",
    "cd4c3fcaac15c80becc58bc4c30b9cc08b75be2b4fbbcb2ab97b05b73ae1b4fabeb2ca9cb0aa7bae9a5aac8a3a",
    "aa8a1ba8a9fca6b9dfa4e9c2a319a6a1698b9fb9709e19579c793e9af92699790f9808f996a8e49558cf9418bc",
    "92d8a991a8979088868f78758e78668d88588ca84a8bc83d8af8318a482689981c88f81388580a87d8038767fc",
    "86f7f68697f28647ee8607ea85d7e885b7e785a7e6"]

/-- The packed index ranges of row `72`. -/
def aRow_72 : Nat :=
  hexadecimalNat [
    "f07f04f07ed2f07ea0f07e6fed7e3fea7e0fe78de0e49db2e1bd84deed57dc1d2bd95cffd6acd4d3fcaad15c80",
    "cecc58cc3c30c9cc08c75be2c4ebbcc29b97c04b73be0b4fbbcb2cb9ab0ab78ae9b57ac8b37aa8b17a8aaf8a6b",
    "adaa4eabda31aa1a16a859fba6b9e1a519c7a379afa1f997a089809f196a9db9559c69419b292d99e91a98c908",
    "97a8f79698e79598d894a8ca93c8bc92e8af9228a491689990b88f9018858f887d8f08768e886f8e28698dc864",
    "8d78608d385d8d085b8ce85a8cd859"]

/-- The packed index ranges of row `73`. -/
def aRow_73 : Nat :=
  hexadecimalNat [
    "f07ed7f07ea7f07e78ee1e49eb2e1be85deee58dc1e2bd95dffd6add4d3fdaad15d80cecd58cc3d2fc9cd08c75",
    "ce1c4ecbbc29c96c04c71be0c4dbbcc2ab9ac08b78be6b57bc5b37ba5b17b86af8b67adab4aabdb2daa1b10a85",
    "af5a6badba51ac1a37aa8a1fa90a08a789f1a629dba4c9c6a379b2a2399ea1098c9fd97a9ec9699db9599cb94a",
    "9bc93c9ae92e9a192299491698890b97e9019748f896b8f09628e895b8e29558dc94f8d794a8d39468d09438ce",
    "9418cd9408cc"]

/-- The packed index ranges of row `74`. -/
def aRow_74 : Nat :=
  hexadecimalNat [
    "f07ee1f07eb2f07e85eeee58ec2e2be95dffe6add4e3fdaae15d80decd58dc3d2fd9bd08d74ce1d4dcbbd28c96",
    "d03c71cdec4dcbbc2ac98c08c76be6c54bc5c34ba5c14b86bf5b67bd6b4abb9b2db9cb10b80af5b65adbb4bac1",
    "b31aa8b18a90b00a78ae9a62ad3a4cabda37aa8a23a94a10a819fda6f9eca5e9dba4d9cba3d9bca2e9aea209a1",
    "a13994a069889fb97e9f09749e696b9dd9629d595b9ce9559c794f9c294a9bd9469b99439b69419b49409b393f"]

/-- The packed index ranges of row `75`. -/
def aRow_75 : Nat :=
  hexadecimalNat [
    "f07eeef07ec2f07e95f00e6aed5e3feaae15e80dece57dc3e2fd9be07d74de0d4ddbad28d94d03d70cded4bcbb",
    "d28c98d05c76ce4c54cc2c34ca2c14c82bf5c64bd6c45bb9c28b9cc0cb80bf0b65bd5b4bbbbb31ba1b18b89b00",
    "b71ae9b5aad3b43abdb2eaa8b19a94b06a81af3a6fae1a5eacfa4dabfa3daafa2eaa0a20a92a13a85a06a799fb",
    "a6d9f0a639e6a599dda509d5a489cea419c7a3a9c2a359bda309b9a2c9b6a299b4a279b3a269b2"]

/-- The packed index ranges of row `76`. -/
def aRow_76 : Nat :=
  hexadecimalNat [
    "f07f00f07ed5f07eaaf07e80eece57ec3e2fe9be07e73de0e4ddbae27d94e01d70dddd4bdb9d28d96d05d73ce4",
    "d52cc2d31ca2d10c82cf1c64cd2c45cb5c28c97c0cc7bbf0c5fbd5c45bbbc2bba1c11b89bf9b71be1b5abcab43",
    "bb4b2eb9fb19b8bb06b77af3b64ae1b52acfb41abfb31aafb21aa0b12a92b04a85af7a79aeba6dae0a63ad5a59",
    "acba50ac3a48abba41ab3a3aaada35aa8a30aa3a2ca9fa29a9ca27a9aa26a99a25"]

/-- The packed index ranges of row `77`. -/
def aRow_77 : Nat :=
  hexadecimalNat [
    "f07eecf07ec3f07e9bf07e73ee0e4deb9e27e93e01e6eddde4adb9e26d96e03d73de1d52dc0d31d9fd10d7fcf1",
    "d60cd2d41cb5d24c97d07c7bcebc5fccfc45cb5c2bc9bc11c82bf9c69be1c52bcac3bbb4c25b9fc10b8bbfcb77",
    "be8b64bd6b52bc4b41bb3b31ba2b21b93b12b84b04b77af7b6aaebb5eae0b52ad5b48acbb3eac3b35abbb2dab3",
    "b26aadb20aa8b1aaa3b16a9fb12a9cb0fa9ab0da99b0ca98"]

/-- The packed index ranges of row `78`. -/
def aRow_78 : Nat :=
  hexadecimalNat [
    "f07f07f07ee0f07eb9f07e93f00e6eedbe4aeb7e26e94e03e71de1e4fdc0e2ed9fe0dd7fdeed60dcfd41db0d24",
    "d93d07d76cebd5accfd3fcb5d25c9bd0bc82cf2c69cdac52cc3c3bcacc25c96c10c81bfcc6dbe8c5abd6c47bc4",
    "c35bb3c25ba2c14b93c05b84bf7b77be9b6abdcb5ebd0b52bc5b48bbab3ebb1b35ba8b2dba0b26b99b20b93b1a",
    "b8db16b89b12b85b0fb82b0db80b0cb7fb0b"]

/-- The packed index ranges of row `79`. -/
def aRow_79 : Nat :=
  hexadecimalNat [
    "f07f00f07edbf07eb7f07e94f01e71edfe4febde2ee9ce0de7cdeee5cdcfe3edb0e1fd93e02d76de6d5adcad3f",
    "dafd25d95d0bd7bcf2d62cdad4acc3d33cacd1dc96d07c81cf2c6dcdec5accbc47cb9c35ca7c25c96c14c86c05",
    "c77bf7c69be9c5bbdcc4ebd0c42bc5c37bbac2dbb1c23ba8c1bba0c13b99c0cb93c05b8dc00b89bfcb85bf8b82",
    "bf5b80bf3b7fbf2b7e"]

/-- The packed index ranges of row `80`. -/
def aRow_80 : Nat :=
  hexadecimalNat [
    "f07f01f07edff07ebdf07e9cf07e7ceeae5cecbe3eeace1fe8fe02e71de6e55dcae3adafe1fd95e05d7bdebd62",
    "dd3d4adbbd33da4d1dd8ed07d78cf2d64cded50ccbd3dcb9d2aca7d19c96d08c86cf8c77ce9c69cdbc5bccdc4e",
    "cc1c42cb5c37caac2dc9fc23c96c1bc8dc13c85c0cc7ec05c78c00c73bfcc6ebf8c6bbf5c68bf3c66bf2c65bf1"]

/-- The packed index ranges of row `81`. -/
def aRow_81 : Nat :=
  hexadecimalNat [
    "f07eeaf07ecbf07eacf07e8fefee71ee1e55ec5e3aea9e1fe8fe05e75debe5cdd3e43dbbe2cda4e15d8edffd78",
    "de9d64dd5d50dc1d3ddaed2ad9cd19d8bd08d7acf8d6ace9d5bcdbd4dccdd40cc1d33cb5d27caad1cc9fd12c96",
    "d09c8dd00c85cf8c7ecf1c78cebc73ce6c6ece1c6bcdec68cdbc66cd9c65cd8c64"]

/-- The packed index ranges of row `82`. -/
def aRow_82 : Nat :=
  hexadecimalNat [
    "f07efef07ee1f07ec5f07ea9f07e8feffe75ee5e5cecce43eb4e2ce9ce15e85dffe70de9e5add5e46dc1e32dae",
    "e20d9ce0ed8bdfcd7adecd6addcd5bdcdd4ddbfd40db2d33da5d27d9ad1cd8fd12d84d09d7bd00d73cf8d6bcf1",
    "d64cebd5ece6d59ce1d54cded51cdbd4ecd9d4ccd8d4bcd7"]

/-- The packed index ranges of row `83`. -/
def aRow_83 : Nat :=
  hexadecimalNat [
    "f07efff07ee5f07eccf07eb4f07e9cf07e85ef6e70ee1e5aecce46eb7e32ea4e20e91e0ee7fdfce6edece5eddc",
    "e4edcde3fdbfe31db2e24da5e18d9ae0cd8fe01d84df7d7bdeed73de5d6bdded64dd7d5edd1d59dccd54dc7d51",
    "dc4d4edc1d4cdbfd4bdbdd4a"]

/-- The packed index ranges of row `84`. -/
def aRow_84 : Nat :=
  hexadecimalNat [
    "f07ef6f07ee1f07eccf07eb7f07ea4f07e91f03e7fef1e6eee0e5eecfe4eec0e3feb1e31ea3e24e96e18e8ae0c",
    "e7ee01e74df7e6adeee60de5e58ddee50dd7e4add1e44dcce3edc7e3adc4e36dc1e34dbfe32dbde30dbd"]

/-- The packed index ranges of row `85`. -/
def aRow_85 : Nat :=
  hexadecimalNat [
    "f07f03f07ef1f07ee0f07ecff07ec0f07eb1f07ea3f07e96f07e8aefce7eef1e74ee6e6aedce60ed3e58ecbe50",
    "ec3e4aebce44eb7e3eeb1e3aeade36ea9e34ea7e32ea5e30ea3e30"]

/-- The packed index ranges of row `86`. -/
def aRow_86 : Nat :=
  hexadecimalNat [
    "f07efcf07ef1f07ee6f07edcf07ed3f07ecbf07ec3f07ebcf07eb7f07eb1f07eadf07ea9f07ea7f07ea5f07ea3",
    "f07ea3"]

/-- The packed rows `48 + i`. -/
def aRowP1 (i : Nat) : Nat :=
  cond (Nat.blt i 19) (cond (Nat.blt i 9) (cond (Nat.blt i 4) (cond (Nat.blt i 2) (cond (Nat.blt i
    1) (
    aRow_48) (
    aRow_49)) (cond (Nat.blt i 3) (
    aRow_50) (
    aRow_51))) (cond (Nat.blt i 6) (cond (Nat.blt i 5) (
    aRow_52) (
    aRow_53)) (cond (Nat.blt i 7) (
    aRow_54) (cond (Nat.blt i 8) (
    aRow_55) (
    aRow_56))))) (cond (Nat.blt i 14) (cond (Nat.blt i 11) (cond (Nat.blt i 10) (
    aRow_57) (
    aRow_58)) (cond (Nat.blt i 12) (
    aRow_59) (cond (Nat.blt i 13) (
    aRow_60) (
    aRow_61)))) (cond (Nat.blt i 16) (cond (Nat.blt i 15) (
    aRow_62) (
    aRow_63)) (cond (Nat.blt i 17) (
    aRow_64) (cond (Nat.blt i 18) (
    aRow_65) (
    aRow_66)))))) (cond (Nat.blt i 29) (cond (Nat.blt i 24) (cond (Nat.blt i 21) (cond (Nat.blt i
      20) (
    aRow_67) (
    aRow_68)) (cond (Nat.blt i 22) (
    aRow_69) (cond (Nat.blt i 23) (
    aRow_70) (
    aRow_71)))) (cond (Nat.blt i 26) (cond (Nat.blt i 25) (
    aRow_72) (
    aRow_73)) (cond (Nat.blt i 27) (
    aRow_74) (cond (Nat.blt i 28) (
    aRow_75) (
    aRow_76))))) (cond (Nat.blt i 34) (cond (Nat.blt i 31) (cond (Nat.blt i 30) (
    aRow_77) (
    aRow_78)) (cond (Nat.blt i 32) (
    aRow_79) (cond (Nat.blt i 33) (
    aRow_80) (
    aRow_81)))) (cond (Nat.blt i 36) (cond (Nat.blt i 35) (
    aRow_82) (
    aRow_83)) (cond (Nat.blt i 37) (
    aRow_84) (cond (Nat.blt i 38) (
    aRow_85) (
    aRow_86))))))

end SandierSerfaty.CertData.Box
