/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GroupedResidueOrbits

/-! # Grouped residue orbits 014 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The finite residue data for grouped residue orbits 014 rep at words. -/
def groupedResidueOrbits014RepAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x520a01382604a0901182204,
            0x20800f81e03a0700d81a0320600b81602a050098120220400780e00e00800800],
          freelyPackedNat%[0x1be3786e8dc1b63686c8d81a,
            0xe3586a8d41a6348688d019e338668cc196328648c818e318628c40d219031862],
          freelyPackedNat%[0x1fe3f87e8fc1f63e87c8f81e,
            0xe3d87a8f41e63c8788f01de3b8768ec1d63a8748e81ce398728e41c6388708e0],
          freelyPackedNat%[0x23e4788e91c2364688c91822,
            0xe4588a9142264488891021e4388690c2164288490820e4188290420640880900],
          freelyPackedNat%[0x27e4f89e93c2764e89c93826,
            0xe4d89a9342664c89893025e4b89692c2564a89492824e4989292424648890920],
          freelyPackedNat%[0x2be578ae95c2b6568ac9582a,
            0xe558aa9542a6548a895029e538a694c296528a494828e518a2944286508a0940],
          freelyPackedNat%[0x2fe5f8be97c2f65e8bc9782e,
            0xe5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ce598b29642c6588b0960],
          freelyPackedNat%[0x33e678ce99c336668cc99832,
            0xe658ca994326648c899031e638c698c316628c498830e618c2984306608c0980],
          freelyPackedNat%[0x37e6f8de9bc3766e8dc9b836,
            0xe6d8da9b43666c8d89b035e6b8d69ac3566a8d49a834e698d29a4346688d09a0],
          freelyPackedNat%[0x3be778ee9dc3b6768ec9d83a,
            0xe758ea9d43a6748e89d039e738e69cc396728e49c838e718e29c4386708e09c0],
          freelyPackedNat%[0x3fe7f8fe9fc3f67e8fc9f83e,
            0xe7d8fa9f43e67c8f89f03de7b8f69ec3d67a8f49e83ce798f29e43c6788f09e0],
          freelyPackedNat%[0x43e8790ea1c4368690ca1842,
            0xe8590aa1442684908a1041e83906a0c41682904a0840e81902a0440680900a00],
          freelyPackedNat%[0x47e8f91ea3c4768e91ca3846,
            0xe8d91aa344668c918a3045e8b916a2c4568a914a2844e89912a2444688910a20],
          freelyPackedNat%[0xaf35e2bbd76aeb5d2b9d72ae,
            0x35c2b7d6eadb5b2b5d6aac757aaed5c49692924a4848e91922a4448690920a40],
          69110044334671699314443081265236081178969330263252346] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 014 rep at. -/
def groupedResidueOrbits014RepAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits014RepAtWords (k / 32)) >>> (11 * (k % 32))) % 2048
/-- The finite residue data for grouped residue orbits 014 map at words part 0. -/
def groupedResidueOrbits014MapAtWordsPart0 : Array ℕ :=
  #[freelyPackedNat%[0x9384642160fd07783841a60c505b82a413608d0,
      0x3f81c40c605502380e403602900c808402e02701b807c026025008807401e00d],
    freelyPackedNat%[0xb386443761210a585d433e10505c81cc1e20ab0,
      0x32838c13a05706a823c0920c704080ec3661a50cb86242f616d0af8544286135],
    freelyPackedNat%[0xda85bc2521a70b0846c332153086862c28a0ff0,
      0x6b82b4106059079832413e075025839417609103380f425e1590c186b422613d],
    freelyPackedNat%[0x6d810429a19308a856c3421230b486bc2621770,
      0xde84fc30a1070ed87a43b21e10eb879c3ee1df0e987943a21dd0e787342fa137],
    freelyPackedNat%[0x3682cc1f207b060810c3361710a3847436e18d0,
      0xb184e421e1a90bf8554256101035825417e0e902781e41460cd07b817410e0b1],
    freelyPackedNat%[0x45826414e0b506183441be0ed07d811422e1250,
      0x99850429e15d0b585e430e1950d186c437e109044833c0a209706e817c14a0eb],
    freelyPackedNat%[0x1b98d946ae34919d8cb463e3111818bd45ce2d91,
      0x658af455e2a11498a144ee26912d893447e231111885440e1f902981840de07d],
    freelyPackedNat%[0x2999494a2e50927d93b49be4d126192d494e4992,
      0x4591f48de461229911486e42920d90347fe3f11f18f5478e3b91d58e7471e381],
    freelyPackedNat%[0x3799b94dae6c935d9ab4d3e69134199d4cce6593,
      0x2598f4c5e6213099814bee5e92ed9734b7e5b12d19654b0e5792b59574a9e541],
    freelyPackedNat%[0x459a29512e88943da1b50be851421a0d504e8194,
      0x059ff4fde7e13e99f14f6e7a93cd9e34efe7713b19d54e8e7393959c74e1e701],
    freelyPackedNat%[0x539a9954aea4951da8b543ea11501a7d53ce9d94,
      0xe5a6f535e9a14c9a6152ee9694ada53527e931491a45520e8f9475a37519e8c1],
    freelyPackedNat%[0x619b09582ec095fdafb57bebd15e1aed574eb995,
      0xc5adf56deb615a9ad1566eb2958dac355feaf1571ab5558eab9555aa7551ea81],
    freelyPackedNat%[0x6f9b795baedc96ddb6b5b3ed916c1b5d5aced596,
      0xa5b4f5a5ed21689b4159eece966db33597ecb1651b25590ec79635b17589ec41],
    freelyPackedNat%[0x7d9be95f2ef897bdbdb5ebef517a1bcd5e4ef197,
      0x85bbf5ddeee1769bb15d6eea974dba35cfee71731b955c8ee39715b875c1ee01],
    freelyPackedNat%[0x8b9c5962af14989dc4b623f111881c3d61cf0d98,
      0x65c2f615f0a1849c2160ef06982dc13607f031811c05600eff97f5bf75f9efc1],
    freelyPackedNat%[0x999cc9662f30997dcbb65bf2d1961cad654f2999,
      0x45c9f64df261929c91646f22990dc8363ff1f18f1c75638f1b98d5c67631f181],
    freelyPackedNat%[0xa79d3969af4c9a5dd2b693f491a41d1d68cf459a,
      0x25d0f685f421a09d0167ef3e99edcf3677f3b19d1ce5670f3799b5cd7669f341],
    freelyPackedNat%[0xb59da96d2f689b3dd9b6cbf651b21d8d6c4f619b,
      0x05d7f6bdf5e1ae9d716b6f5a9acdd636aff571ab1d556a8f539a95d476a1f501],
    freelyPackedNat%[0x334988cbba65b30a973c4f223315889ac44a2a31,
      0x2e885c52a24f1048a1c4821fbbaddd36e7f731b91dc56e0f6f9b75db76d9f6c1],
    freelyPackedNat%[0x1748d9c6422db1ac8c4c59a34b1828afd4429db5,
      0x2ca84d39aa4b502a6fd47a9f74d8a8bd3d29a3326981cd0a63f2fc99dcc625eb],
    freelyPackedNat%[0x572aa7d63aad7548ac3d592a83580aaed4eaaf35,
      0x56a99ce226cb3a49c0cd7a73b37a9abce5a6e73509c7cdb269319e8bdc6ea32f],
    freelyPackedNat%[0x59caedd6e2b2b3ea9e3d01a7c73c09ffcf727733,
      0xf89eaceca7e33ce9d5c8023bb21c8fcc75a42b1f28e7c83a3d71c8903c792383],
    freelyPackedNat%[0x43ea0dd16a86f414a29d0c281b26291fc9fa4b72,
      0x3893bc952463270926c8aa4d3246911d752b635f0ae6d6aabd35c6ad1d78ab7f],
    freelyPackedNat%[0x2e095eca6a5b32b6949cb4a55f28c965caa250b6,
      0x36b09d94ac5f60cb25d8a2c0b644b10d7fac7b61aafbd132853468a22d08a8c3],
    freelyPackedNat%[0xadfd4959c6d0d69bb58598ecf168db515adecd56,
      0x7fb4a5aa6cb94aea45d32a94f484a61d2828fb4bca4cd1da96b492a37cb12543],
    freelyPackedNat%[0x8a1c2a61a70fd893c23660732d9abce065cf3119,
      0x9dcd9671f2f598fcd266e72d9aa7d5e6b475cda99d576b0f5b1aedd506ad7595],
    freelyPackedNat%[0xb5ddb96e1f739bb1db26de771dba3dab5cd6e957,
      0x5fbba5c9ee79751bb35deee5d743bac5db6e4185bc38621713584dc3161df119],
    freelyPackedNat%[0x91fc9a65272bd911c9364ef2a1965c8c64b72859,
      0x57c8569174b5a6fd4268df499a61d3b6a2f47da53d3469f7461b6bdc06e57755],
    freelyPackedNat%[0xb17d966d075e96d3b745bf6e256c5b6d5bbee097,
      0x19b665b86ded70bb5f5fe701d823c1c5faf001815c1560fefe5807c0e60c6fc9],
    freelyPackedNat%[0x8d9c77640f16d8cbc7063d71519e3cfc68374459,
      0xd5cf567ff429a29cee67c740da1bce76c2763db33da46bef621b25d9d6d3f605],
    freelyPackedNat%[0x121886456628912f88d44162a513d894444e1fd7,
      0x97bd65f06fad789bcf5ecef917ddbc85e96f757cfbc162f71a58e7c7e62bf189],
    freelyPackedNat%[0x485a384e5e70536d9ac4e9672137b9b34d4673d3,
      0x899ba4d7e69527192e491e46527f935495648122b93c498e49d239912452e26d],
    freelyPackedNat%[0x1678da467e3151758b0578eb9d5b9ad257c6bb95,
      0xc7ad95676bd55d5ae056aeb2d4bda54524e8fd4cba5b5286919477a6252be935],
    freelyPackedNat%[0x4079f94f767913b3a004fae7ad3c19d64b4e57d2,
      0xa994a4b865992b79514a365b52c59584a6e50d1ad8cc460e2dd1bb8d346462f9],
    freelyPackedNat%[0x645b18586ec0d653b1f58a6c295ffb2658dec456,
      0x0dafc547ea154f5a7054b6a31503a775366a4d511a7e539e9a53f99f24f3e775],
    freelyPackedNat%[0x44da1c508e81d3359904c2e5ed3439974c666092,
      0xef99e4c9e6252fd974483e3f51e58e848764111f38ef472642d2018f6475e385],
    freelyPackedNat%[0x68ab33da9ad07660b4fd9f2cb3581ab6555ea855,
      0x8fabd5596aa153bac455ceabd549a9a516e88d431a0e51a68a943fa1550568c5],
    freelyPackedNat%[0xa88d32e90b503a5ed1de9eb4afa34d39e94345b8,
      0x82c2fe27b0f7858c4be1d30a3890c36e12b113866c21da62ceb6b4b48d9bad5b],
    freelyPackedNat%[0xab2d47e393183900c6ee2eb1f38d6c59e3cb19f8,
      0xacc75e32314b6fab6bdc5ade76d0b87dbb2d93708b72db0ae036deb5de9b3493],
    freelyPackedNat%[0x954c98e43b29b92ac83dd72e73778baadccaee37,
      0x4eb95ddaae8f724bb1dd02e3baced55ebab58faa4d71eb0353badcd5cea5b5ab],
    freelyPackedNat%[0x794be9dec2f1b7ccbd4de1af8b7a2bbfecc361bb,
      0x4cd94ec1b68bb22d7fecfb637af8d9bec535e3946c91e58b27f91ccade4e322b],
    freelyPackedNat%[0xb92db7eebb717b68dd3ee136c3ba0dbeed6b733b,
      0x76da9e6a330b9c4cd0e5fb37b99acbbe6db327970cd7e6332d37bebcddf6af6f],
    freelyPackedNat%[0xbbcde16eef775a0acf3e89b4079e0d0fe7f33b3a,
      0x18cfae74b4239eece5e082ffb83cc0cdfdb06b812bf7e0bb0177e8c13e012fc3],
    freelyPackedNat%[0xc63e2e715789dc47e2070e7865c2be12707782dc,
      0x0fe0470077f5bf3df66f977bdbd7de86f07791bc0de26eff78fbcfde1eef778d],
    freelyPackedNat%[0xc75e4570f78a5c67e3e7247889c59e37720f86dc,
      0x10df6f0b3813be6e12f00b7bfc1edfdef6382fbf4de8f23790dc7fe3c71c78d5],
    freelyPackedNat%[0xc9be4d71cb89fc8ee35f12390fc64e20f2038bbc,
      0x3ae3cf15b867c1fe056fd77c1c2de0c700f7ddbd9e1370477f9be7de9712f8c1],
    freelyPackedNat%[0xc2fdf16fdf819c21dea716b8fbc3ee30f21388bc,
      0x68e45f1338dfc92e29f1db86fca1e547283949c9fe53f2bf947c9de537273945],
    freelyPackedNat%[0xc22df1f01b853beae06f0c37e3c14deaf2078d9c,
      0x57e21723f8f5c65e2870ef911c73e2f7127869be9dff704f851bdbdf87017835],
    freelyPackedNat%[0xbdddf26faf7e5bf9e00701f81dc15e0e708f855c,
      0x31deb70ff88dc4de2a716f8c5c69e3871df8fdc85e46724f871bf8e0def737ff],
    freelyPackedNat%[0x840c00e092fcb9f2d0ae75b3f3a1cceee8034479,
      0xe4d03e8ab3d7a0ece7da02d47664b43daaacd768eb58d9cad2b6b8b3cda72cbb],
    freelyPackedNat%[0x99ece0e60b34b9c8cc4e6b32dbb7adceed7b703b,
      0xa4db2ee23757b6cdc7eecb6e7b96dabe0230577ecc07e0cafe7816c1cdfeb03b],
    freelyPackedNat%[0xafcd8fed0b607b26da4ec2b65bb50d88ecd35eb7,
      0xa6be4de2af5b7d0bc8ded2faf798bdddf7af3f7c2bc1e643367974ccbe6eb2f7],
    freelyPackedNat%[0xad2d49dd12ecf728ba5ddbae5f752bbadcdaeb37,
      0x7cb9edd82e4392eca8e44b26b958c8ce4f32bf920ca1e59b24f94ac85ec63677],
    freelyPackedNat%[0x6d4b7bdc6adb76feb5fe3331df8b0c69e3db16f8,
      0xdac7ee2fb1c3904c62e3a3153ab6d6cea6b57bae0d50eb135cfaa8d65ebbb55f],
    freelyPackedNat%[0x894c2ae1e313785cc3fe28b0c7886c23e9534efa,
      0x38d2de9fb47fa62d42e91b4d3a8cd26e9c34636e2b82db1add370cb66dbc2e27],
    freelyPackedNat%[0x54bab055d6b1553daa9559eaf9591aa25566add5,
      0x83a9b445625513f8aa441e2391318a3456e21d12389c453620186ac46e13b0e3],
    freelyPackedNat%[0x1e78fe48463892ff98a4ca667d2f19834c6e6613,
      0x4597c4c36645337975509687544fa32505e859441a2b51ae83d433a245176821],
    freelyPackedNat%[0x505a8d54be9c54f7a8654869a960fb1258e6c9d6,
      0x01b0b58aec81655b045876c65647afd47663dd20390c472e3c11f5905487e3a5],
    freelyPackedNat%[0x2c796e4a3e5492b99674b8e52d2ab9604b565113,
      0xc39ec4fb68053b59e54f7e7e94099de4f467cd3fb9d753a69fd513a94536e9e1],
    freelyPackedNat%[0x4bfa3956b6b855d7af6567eb695c9aef57ceb4d5,
      0xbbae85796b311778c6468636d1698bf464e3511bd8b846163351af8b14a76565],
    freelyPackedNat%[0x28191a49264bd2739134d866ed38b9d04d4e6d13,
      0x7d9c94e9e6b536f9c24e66699487a4e52c698d479a47528e9714cda405256955],
    freelyPackedNat%[0x7dbbe35ec6f39787bea5efef55795bc05a9ed256,
      0x7db345ad6d4168bb3b5986d5d699b4259becb523b92849964f522d921495e4d9],
    freelyPackedNat%[0xa19d0267bf3b5a27d0967f73d19d3d10682f3ed9,
      0xe1ce663cf1bd8c9c5a64071d98d7c6162b71f58e5c6862ef14d7cdbdc5e8ef1d],
    freelyPackedNat%[0x821c065fdefc5709b7a5b7ed95717b815bb6db16,
      0xc3b885beedcd6d1b5e6cff655b15d806d37671b23d876be768db31d8e6c1f5e5]]
/-- The finite residue data for grouped residue orbits 014 map at words part 1. -/
def groupedResidueOrbits014MapAtWordsPart1 : Array ℕ :=
  #[freelyPackedNat%[0xa5fd2568d7505a6dd2c690f45d955ca064af22d9,
      0x63ca764e724990fcae651f26591dc8460bf035805bf860f7051813bff5fa706d],
    freelyPackedNat%[0x741b965de6ec974fb9d5c96ee575dba45ccee3db,
      0xa1dc66ddf6c5bafdcd6e176e1b5bdd46e4f6fdb69daa69ef4cda51d1e6a274e9],
    freelyPackedNat%[0xaa5d4866df34598dcbc671736199bcc365c737d9,
      0xa9cca65ff2d5891c3e619f0a589fc4561d70c184bc4c620f0dd859c225daeead],
    freelyPackedNat%[0x488a55d33a91f4b2a39c49228f108895c53a21f1,
      0x328aac45a27315c88ec502203addd646acf53daebd6b6b07559a97d726b3f575],
    freelyPackedNat%[0x648b04d8b2c9f610b19d95ac2f63aafdcab259f2,
      0x90959cb5a52f2ba96eca7a5832e4952cb22513496a5cd1ea93b4c0a40d29298f],
    freelyPackedNat%[0x24a936c8ba4a327491ac9624f723c92fca0a4872,
      0x66913d0d28af418a1dd17a83f442a32d09a89346ca16d14282361eb20d80ac4b],
    freelyPackedNat%[0x2208f0c81238b3d29faceda7b33fc9decf828073,
      0xc49f3d02a7973ee9d7d6f2bbf5a0ae1d79ab4f5caaf6d6baba35f4adad762b33],
    freelyPackedNat%[0x37e9d0cd8a70b3a89b4ce3269b55aabed4faac35,
      0x84aa2d5a2b1754cab7d64aaa7576a9bc7a24171cc8f7c84a3a71f690cc76a3fb],
    freelyPackedNat%[0x4dca7fd48a9c7506a94d3aaa1b530a78d4529ab1,
      0x868d4c5aa31b1b08b8c65236f1788cdc6fa2ff1a28b1cdc27273549bbce6a6b7],
    freelyPackedNat%[0xbb3dac5996cd9673b3d5a06d1168fb4b5a76d496,
      0xabb595ae6cbd30e998cbca62b33897ccc7267f300991cd1a60f32a975d3e2a37],
    freelyPackedNat%[0xad3d6d6b875d1aefd4a6bf7609b0bd896c67641b,
      0x27d976cd7679b43da56d475edb5fdb36db76e9b7bdc16e27721b97dcf6e97759],
    freelyPackedNat%[0x9f3cfd6807411a0fd0b6877449a2bce868e7481a,
      0x47d2769574b9a63d3569c74f1a7fd436a37465a9bd516aa7561ab7d5f6b17599],
    freelyPackedNat%[0x913c8d648725192fc9b64f728994bca965672c19,
      0x67c8665d72f9983cc5664733199fcd366b73699bbce167272dd9d7cef67973d9],
    freelyPackedNat%[0x833c1d6106fcd84fc2b61770c986bc3961e71018,
      0x87c4762571398a3c2462c71718bfc6363371a98dbc7163a71e18f7c7f6417155],
    freelyPackedNat%[0x753bad5d86ed176fbbb5df6e4578bbc95e66f417,
      0xa7bd75ed6f797c3be55f46fb17dfbc25fb6fe97fbc016027021817c0f6097059],
    freelyPackedNat%[0x11788f449625913389d450629114f8ab45762056,
      0xc7b675b56db96e3b755bc6df16ffb835c36e2971bb605ca6e61737b9f5d16e99],
    freelyPackedNat%[0x593a9c5686b515afadb56f6b895cbae95766bc15,
      0xe7af757d6b35603b055846c3161fb1358b6c6963bb215926ca1657afe4426221],
    freelyPackedNat%[0x4b3a5d53069914cfa3a53769c94eba7953e6a015,
      0x07a875456a39523a9554c69ad53faa35536aa955bab155a6ae1577abf5616b19],
    freelyPackedNat%[0x3d39ed4f867d13ef9fb4ff680940b9d850668414,
      0x27a1750d6879443a2551468b145fa3351b682547ba415226921497a4f5296959],
    freelyPackedNat%[0x2f397d4c0661130f98b4c7664932b9994ce66813,
      0x479764d566b93639b54dc66f137f9c34e3672939b9d14ea669d3b79df4f16799],
    freelyPackedNat%[0x21390d488638d22f91b48f648924b92949664c12,
      0x6793749d64f92839144a4653129f9534ab65692bb9614b265a12d796f4b96515],
    freelyPackedNat%[0x16b8b945e63011,
      0x878c746563391a38d546c63711bf8b247363a91db8f147a63e11f78ff4816419]]

/-- The finite residue data for grouped residue orbits 014 map at words. -/
def groupedResidueOrbits014MapAtWords (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => groupedResidueOrbits014MapAtWordsPart0
    | 1 => groupedResidueOrbits014MapAtWordsPart1
    | _ => #[]
  part.getD (j % 64) 0

/-- The finite residue data for grouped residue orbits 014 map at. -/
def groupedResidueOrbits014MapAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits014MapAtWords (k / 32)) >>> (13 * (k % 32))) % 8192
/-- The finite residue data for grouped residue orbits 014 rep. -/
def groupedResidueOrbits014Rep (s : Fin 464) : Fin 3 → Fin 14 :=
  let v := groupedResidueOrbits014RepAt s.val
  ![⟨v / 196 % 14, Nat.mod_lt _ (by decide)⟩, ⟨v / 14 % 14, Nat.mod_lt _ (by decide)⟩,
    ⟨v % 14, Nat.mod_lt _ (by decide)⟩]
/-- The finite indices used in the grouped residue orbits 014 table. -/
def groupedResidueOrbits014Code (r : Fin 3 → Fin 14) : ℕ :=
  groupedResidueOrbits014MapAt ((r 0).val * 196 + (r 1).val * 14 + (r 2).val)
/-- The finite residue data for grouped residue orbits 014 orbit. -/
def groupedResidueOrbits014Orbit (r : Fin 3 → Fin 14) : Fin 464 :=
  ⟨(groupedResidueOrbits014Code r / 14) % 464, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 014 unit. -/
def groupedResidueOrbits014Unit (r : Fin 3 → Fin 14) : Fin 14 :=
  ⟨groupedResidueOrbits014Code r % 14, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 014 ok. -/
def groupedResidueOrbits014OK (r : Fin 3 → Fin 14) : Bool :=
  let u := (groupedResidueOrbits014Unit r).val
  let v := groupedResidueOrbits014Rep (groupedResidueOrbits014Orbit r)
  decide (u.Coprime 14 ∧ ∀ j : Fin 3, (r j).val = (u * (v j).val) % 14)

end Freely290
