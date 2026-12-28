import BookCrossing.K8.Small.E35.Cert
import BookCrossing.Cyclic.LocTest
namespace BookCrossing.K8.Small.E35
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def l35_87 : LocC where
  n := 34
  N := 14
  t := 36
  K := 268435456
  k := 376990
  B := 20714081232
  E := [[134, 2321], [], [], [3321, 3323, 3399, 3861, 5505, 5508, 5509, 5510, 5586, 6291], [], [5833, 5841], [], []]
  O := [0, 2, 2, 2, 12, 12, 14, 14]
  T := wide2 12 36 4 0 0xec195b354fbc52e4e705bffe78bd4c4c947fe4919c
  H := wide2 29 36 4 0 0x1e845426edb0674963c78743a5e06a4092f39235764a95fb3453ee45d5e2fbf51b1733b608f47a3cc74ee9d5dcdb9051211ac5
  oh := 0
  S := 315068174
  G := [⟨1, 15140, 16, wide2 16 36 4 0 0x4b11292e2bde3afc5e8c4fa5535c61260b9d8c6371ff3c060000155e, 125, 125⟩,
    ⟨1, 10083, 15, wide2 15 36 4 0 0x5978eaad647311100a305891ff98f2213ce569e6ea8801548000, 1202, 1202⟩,
    ⟨1, 12497, 15, wide2 15 36 4 0 0xe720837520f822b378e27e00017d7ea3ba7c1431caacdceac2d1, 586, 586⟩,
    ⟨1, 17763, 16, wide2 16 36 4 0 0x9ba85126765d09851b466e6b503f16c475ab000029cc887525af2d74, 282, 282⟩,
    ⟨1, 6929, 14, wide2 14 36 4 0 0x25e9736ac3a38cfe1764f67d66f7ad77a2865ab56aecd4, 2560, 2560⟩,
    ⟨1, 18384, 15, wide2 15 36 4 0 0x22d1d3ba5df10f9afa500002db91bb231bbe2f987392f1cad534c, -925, -925⟩,
    ⟨1, 12326, 15, wide2 15 36 4 0 0x24b9c203731ed82d480b24ccdf829e298419ba4612b6e0000100c, -400, -400⟩,
    ⟨1, 29787, 16, wide2 16 36 4 0 0x84fc5f2da37fcc93bded9c4a70b78e339c92adcba4c693400e620000, -174, -174⟩]
  P := []
  u := 0
theorem k35_87 : l35_87.Ok 114 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_87 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 19, l35_87.El false, fun _ => [], l35_87.Ol false, fun i => Nat.mul 170996 (dgt l35_87.t l35_87.T i), false⟩
noncomputable def r35_87m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 122, l35_87.El true, fun _ => [], l35_87.Ol true, fun i => Nat.mul 170996 (dgt l35_87.t l35_87.T i), false⟩
noncomputable def l35_88 : LocC where
  n := 34
  N := 14
  t := 36
  K := 268435456
  k := 293638
  B := 20694102629
  E := [[], [], [], [1206, 1207, 3393, 3399, 3401, 3636, 5580], [], [1948, 3659, 4138, 4387, 5836, 5845, 5846], [], []]
  O := [0, 0, 0, 0, 7, 7, 14, 14]
  T := wide2 12 36 4 0 0xc698e401c747a77ecfb64ffe028fd44c10b09676e8
  H := wide2 29 36 4 0 0x23d9a37b2aec6b193f4f224a1548b61e216551a3d74384d9e10450f51d6634c32108c37de9275bd5cbe2bbba3be0f3122560df
  oh := 0
  S := 320496016
  G := [⟨1, 15861, 15, wide2 15 36 4 0 0x3058c36aa5130cbef0adea8976d6718e8d303379766f7c0002a08, -512, -512⟩,
    ⟨1, 22208, 16, wide2 16 36 4 0 0x291b1f2a5171000042fa1cf26d06a3ee7b27934d9f996fda7e8c80e6, 611, 611⟩,
    ⟨1, 19233, 16, wide2 16 36 4 0 0x141502fb00001616856f341e253d89cf7c4276ef8062871e8efb9126, 854, 854⟩,
    ⟨1, 13916, 15, wide2 15 36 4 0 0x29a6b4bcafeca51c60dc836425e00001eb37795802ccf89f996b1, -1179, -1179⟩,
    ⟨1, 5419, 15, wide2 15 36 4 0 0x1e134e593b8088580003e560e68c1b0b9c26e04d90b5bc4392202, 3472, 3472⟩,
    ⟨1, 20076, 16, wide2 16 36 4 0 0x16661aef1576305d6c58000028fd84669b176e3f67f99d587bdd91ba, 560, 560⟩,
    ⟨1, 11745, 15, wide2 15 36 4 0 0x2c495ba93ce540e17b9ad0fcb141b36349248400004a70511c32d, 91, 91⟩,
    ⟨1, 12799, 15, wide2 15 36 4 0 0x6c08177000050e390983984440f7ae67dbb4d66b0e08d56ec2a2, -2605, -2605⟩]
  P := []
  u := 0
theorem k35_88 : l35_88.Ok 131 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_88 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 35, l35_88.El false, fun _ => [], l35_88.Ol false, fun i => Nat.mul 171193 (dgt l35_88.t l35_88.T i), false⟩
noncomputable def r35_88m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 138, l35_88.El true, fun _ => [], l35_88.Ol true, fun i => Nat.mul 171193 (dgt l35_88.t l35_88.T i), false⟩
noncomputable def l35_89 : LocC where
  n := 34
  N := 13
  t := 36
  K := 268435456
  k := 250683
  B := 20683312690
  E := [[3183, 3185], [], [], [217, 238, 2423, 4590, 4592], [1470, 6087], [353, 6191, 6208, 6209], [], []]
  O := [0, 2, 2, 2, 7, 9, 13, 13]
  T := wide2 12 36 4 0 0xef72fa770c1f5e2cf20f47e9198ffed36d4f041
  H := wide2 29 36 4 0 0x11f070bc97afe5fc96888d21335f2d11376867d75cb3c7475b221768de92a125649070eaf3ff09badfb6249f169141d
  oh := 0
  S := 318110911
  G := [⟨1, 11564, 15, wide2 15 36 4 0 0x2bf879a302761cbbd7475db7948b6c21b3877aad740000c30, -33, -33⟩,
    ⟨1, 14614, 16, wide2 16 36 4 0 0x296930ee017b156438504f5c5c964ec484c09c8734e500360000, -337, -337⟩,
    ⟨1, 22536, 16, wide2 16 36 4 0 0xdf9000019747e597d203224a0739ecf36962ee57a01991da4af, -8, -8⟩,
    ⟨1, 22135, 16, wide2 16 36 4 0 0x15b134c10000123174e9414a58b15ee879696e8b737d8d8496fd, 140, 140⟩,
    ⟨1, 15168, 15, wide2 15 36 4 0 0x792c9905393212554365a92cb2a56e5d69e9d313bc00013a8, 2278, 2278⟩,
    ⟨1, 17259, 15, wide2 15 36 4 0 0x4e2f596d3dd748000003bf92e424bd2f577601b8755473aca, -638, -638⟩,
    ⟨1, 14176, 15, wide2 15 36 4 0 0x5f708ebb788a04db81cde1200023cf2b5110466165110c7b8, -248, -248⟩,
    ⟨1, 14849, 15, wide2 15 36 4 0 0x2c7381f736dffa557ee5444ecc6b31baf4321317c458e8000, -1835, -1835⟩]
  P := []
  u := 0
theorem k35_89 : l35_89.Ok 753 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_89 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 69, l35_89.El false, fun _ => [], l35_89.Ol false, fun i => Nat.mul 171150 (dgt l35_89.t l35_89.T i), false⟩
noncomputable def r35_89m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 172, l35_89.El true, fun _ => [], l35_89.Ol true, fun i => Nat.mul 171150 (dgt l35_89.t l35_89.T i), false⟩
noncomputable def l35_90 : LocC where
  n := 34
  N := 12
  t := 36
  K := 268435456
  k := 112208
  B := 20649753845
  E := [[3294, 3296, 3375, 3377, 3379, 5566], [], [], [4, 4378, 6319, 6485], [], [38, 6234], [], []]
  O := [0, 6, 6, 6, 10, 10, 12, 12]
  T := wide2 12 36 4 0 0xe70ffe773db3c0ae9f8e56a30249d6e8a4b5
  H := wide2 29 36 4 0 0x89f0a9b44cd52ca38ba96f2fd14da866829d427cdf9a091046d030ed788258223be89a68e1dd05930efd869
  oh := 0
  S := 318575834
  G := [⟨1, 18302, 16, wide2 16 36 4 0 0x4d865ad080966d1887d91faa36d8495c33c024002ff1, -482, -482⟩,
    ⟨1, 13359, 15, wide2 15 36 4 0 0x8aa67fb01a680005a71538334f50f8896ec950e49cd7b, -504, -504⟩,
    ⟨1, 13678, 15, wide2 15 36 4 0 0x448aa5678bcf0572ca4b0a2113a1070040b5000000d75, -1629, -1629⟩,
    ⟨1, 15679, 16, wide2 16 36 4 0 0x902d1a5420673c04000008e936903d001cbd49013505458a, -932, -932⟩,
    ⟨1, 21897, 16, wide2 16 36 4 0 0x44f52ca664c9abb14e3160fd534635412f5c45fa00003873, 284, 284⟩,
    ⟨1, 23157, 16, wide2 16 36 4 0 0x630b6ea159930000414a671d749a757a880da1636f207dc0, 1278, 1278⟩,
    ⟨1, 8491, 15, wide2 15 36 4 0 0x2654cf1106a91edad3001869c83b6e168247500004fd0, -13, -13⟩,
    ⟨1, 10068, 15, wide2 15 36 4 0 0x86cb43068218000042a14ca8784cbb4768abbc0fc215f, -1835, -1835⟩]
  P := []
  u := 0
theorem k35_90 : l35_90.Ok 461 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_90 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 64, l35_90.El false, fun _ => [], l35_90.Ol false, fun i => Nat.mul 170680 (dgt l35_90.t l35_90.T i), false⟩
noncomputable def r35_90m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 167, l35_90.El true, fun _ => [], l35_90.Ol true, fun i => Nat.mul 170680 (dgt l35_90.t l35_90.T i), false⟩
noncomputable def l35_91 : LocC where
  n := 34
  N := 12
  t := 36
  K := 268435456
  k := 229742
  B := 20688343854
  E := [[3321, 3323], [], [], [], [649, 650, 2107, 4212, 4294], [1104, 1106, 1131, 3318, 3320], [], []]
  O := [0, 2, 2, 2, 2, 7, 12, 12]
  T := wide2 12 36 4 0 0xa7c6239c811ffebffe0aed09be20de51801a
  H := wide2 29 36 4 0 0x8f1d78448851ea23abcbc741aaef5928d9b0c52c3422446f0c11c2a57a8a7b2334a3342de19699ad18f17bf
  oh := 0
  S := 337293045
  G := [⟨1, 10671, 15, wide2 15 36 4 0 0x262077191f2b28745e346cc7f834728ec2a7700001dc3, -606, -606⟩,
    ⟨1, 27123, 16, wide2 16 36 4 0 0x80d55e69512c629c85a5b638a654af1b9c3998d71a870000, 305, 305⟩,
    ⟨1, 7944, 15, wide2 15 36 4 0 0x2d16b1a2a094c822bee5615d2493a40aa455785568000, -656, -656⟩,
    ⟨1, 6901, 15, wide2 15 36 4 0 0x788017d4000400739702030e229b5e1b70b2dce461f19, 126, 126⟩,
    ⟨1, 22928, 16, wide2 16 36 4 0 0x5f9d62e9654a92997d0c8fd976f2a5949a9ca51e00000b91, 3350, 3350⟩,
    ⟨1, 31572, 16, wide2 16 36 4 0 0x257a5223582300001da1b7288955cb22b4dfd5af8617990f, -136, -136⟩,
    ⟨1, 20773, 16, wide2 16 36 4 0 0x8d31997290878530b75d09355b270f2f00001540304e461a, -204, -204⟩,
    ⟨1, 15581, 15, wide2 15 36 4 0 0x99a3c6179474dbf781cb43b592ae5226de70a88968000, -2285, -2285⟩]
  P := []
  u := 0
theorem k35_91 : l35_91.Ok 893 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_91 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 76, l35_91.El false, fun _ => [], l35_91.Ol false, fun i => Nat.mul 145416 (dgt l35_91.t l35_91.T i), false⟩
noncomputable def r35_91m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 179, l35_91.El true, fun _ => [], l35_91.Ol true, fun i => Nat.mul 145416 (dgt l35_91.t l35_91.T i), false⟩
noncomputable def l35_92 : LocC where
  n := 34
  N := 12
  t := 37
  K := 268435456
  k := 283810
  B := 20703254715
  E := [[1079, 3266], [], [], [80, 241, 2266, 2267, 2428], [1057, 3296, 5428, 5429, 5431], [], [], []]
  O := [0, 2, 2, 2, 7, 12, 12, 12]
  T := wide2 12 37 4 0 0xd6fc7cd20afbd1ffe62f9c6138a83026518
  H := wide2 29 37 4 0 0x929343f43635b2e2c1baf126d5d9b878893a4802abca4662d13191b70f9e5fd9cc75db812308b5b70b77cc0
  oh := 0
  S := 332135225
  G := [⟨1, 22094, 16, wide2 16 37 4 0 0x87b0832c8db876217cc18101372d4fc27d6c60bd00001088, 564, 564⟩,
    ⟨1, 19050, 16, wide2 16 37 4 0 0x30511e3700004a0b346a911476a86ede84bb6501253a2c3f, -619, -619⟩,
    ⟨1, 12580, 15, wide2 15 37 4 0 0x6b41eb85a2b102102a31a853c67b2b48c8b368f81, -564, -564⟩,
    ⟨1, 20246, 15, wide2 15 37 4 0 0x56601bc000065b540493c5748b7709a3afcc2fa367b1b, -196, -196⟩,
    ⟨1, 22674, 16, wide2 16 37 4 0 0x4a0e61d05976807261d59e1f9d959303a08faf1f000010af, 3255, 3255⟩,
    ⟨1, 23334, 16, wide2 16 37 4 0 0x24b0285e0a700c0976726ef76c177acd80e667bb89b8, -1087, -1087⟩,
    ⟨1, 23085, 16, wide2 16 37 4 0 0x9a38a42c96e162c6b054000037f72eae0193240348c96be4, -611, -611⟩,
    ⟨1, 15276, 15, wide2 15 37 4 0 0x933f94fedc4da775ade845a1f8c3fc60d6d8600988000, -2411, -2411⟩]
  P := []
  u := 0
theorem k35_92 : l35_92.Ok 1068 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_92 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 91, l35_92.El false, fun _ => [], l35_92.Ol false, fun i => Nat.mul 146485 (dgt l35_92.t l35_92.T i), false⟩
noncomputable def r35_92m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 194, l35_92.El true, fun _ => [], l35_92.Ol true, fun i => Nat.mul 146485 (dgt l35_92.t l35_92.T i), false⟩
noncomputable def l35_93 : LocC where
  n := 34
  N := 11
  t := 36
  K := 268435456
  k := 523956
  B := 20759839901
  E := [[230], [], [], [2061, 2064, 4251, 6435, 6438], [], [2212, 2213, 2924, 2941, 2942], [], []]
  O := [0, 1, 1, 1, 6, 6, 11, 11]
  T := wide2 12 36 4 0 0x52194202c026ceb079a00febd29b95ffe
  H := wide2 29 36 4 0 0x4a2a7e1234272172f9244a9f5999342e1029e6f309bf0e8ffba7f7e96240c804de18bb93ad119488
  oh := 0
  S := 334181158
  G := [⟨1, 28656, 16, wide2 16 36 4 0 0xac81b44fb359af17c482000029e910322031225e84a6, -1039, -1039⟩,
    ⟨1, 10563, 15, wide2 15 36 4 0 0xbdcd00b9c2d97495372df6d6463b52a8a98e78000, 634, 634⟩,
    ⟨1, 14683, 15, wide2 15 36 4 0 0xbb8ab2bd7451228f0e55058000282279cc4626ec8, -1802, -1802⟩,
    ⟨1, 27399, 16, wide2 16 36 4 0 0x79c49a202aa15458f3d9aa79b5a974c94fcaefd, -706, -706⟩,
    ⟨1, 13500, 15, wide2 15 36 4 0 0x123724145e3a4200f7b97cd23a22e667bdc00052e6, 1152, 1152⟩,
    ⟨1, 13970, 15, wide2 15 36 4 0 0x10a6247c80002b10b5daf004c34ae47aa1a4b8a15f, 547, 547⟩,
    ⟨1, 22974, 16, wide2 16 36 4 0 0x4f4e2ff5367d651e35fc314832c5000016c6174dc153, -2764, -2764⟩,
    ⟨1, 10612, 15, wide2 15 36 4 0 0x138e62512b664ec2b2aa2720d4c4d62b17800018b3, -1791, -1791⟩]
  P := []
  u := 0
theorem k35_93 : l35_93.Ok 959 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_93 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 78, l35_93.El false, fun _ => [], l35_93.Ol false, fun i => Nat.mul 158790 (dgt l35_93.t l35_93.T i), false⟩
noncomputable def r35_93m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 181, l35_93.El true, fun _ => [], l35_93.Ol true, fun i => Nat.mul 158790 (dgt l35_93.t l35_93.T i), false⟩
noncomputable def l35_94 : LocC where
  n := 34
  N := 10
  t := 37
  K := 268435456
  k := 154075
  B := 20660187768
  E := [[998, 1052, 3239], [], [], [241, 1417, 2259, 2428], [], [1782, 4698, 5454], [], []]
  O := [0, 3, 3, 3, 7, 7, 10, 10]
  T := wide2 12 37 4 0 0xdf8d7db2ab1adead7fffe5ab01a210
  H := wide2 29 37 4 0 0x255d3ffb1150e6f8c92e95cd3273c619a5885110738d9946d09c349fc66313d07107bfeb5
  oh := 0
  S := 323788017
  G := [⟨1, 16531, 16, wide2 16 37 4 0 0x82a14a1d64c25ab20b7736f0545625820ffe0000, -806, -806⟩,
    ⟨1, 21335, 16, wide2 16 37 4 0 0x1f8546539ad29c7462166df051db39e04b13, -359, -359⟩,
    ⟨1, 17417, 15, wide2 15 37 4 0 0x3fdff8e55d223f0603ce08e0000b1d14edbc17, -1388, -1388⟩,
    ⟨1, 20943, 16, wide2 16 37 4 0 0x7acf2ee53a0866e661eb2c688b3779ada236, 699, 699⟩,
    ⟨1, 16705, 15, wide2 15 37 4 0 0x32cad6499fcf25e262eb3aea8ef055c0002e6d, 1135, 1135⟩,
    ⟨1, 20246, 15, wide2 15 37 4 0 0x15b700003cd9f11b3c94506fb97a51232cc910, -224, -224⟩,
    ⟨1, 26696, 16, wide2 16 37 4 0 0x92617aadb26606a65d9c92cf000048ca39dc9f61, -722, -722⟩,
    ⟨1, 18078, 16, wide2 16 37 4 0 0x68f551f6356518ee5ba384260000283325c43dc8, -2124, -2124⟩]
  P := []
  u := 0
theorem k35_94 : l35_94.Ok 993 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_94 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 84, l35_94.El false, fun _ => [], l35_94.Ol false, fun i => Nat.mul 169669 (dgt l35_94.t l35_94.T i), false⟩
noncomputable def r35_94m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 187, l35_94.El true, fun _ => [], l35_94.Ol true, fun i => Nat.mul 169669 (dgt l35_94.t l35_94.T i), false⟩
noncomputable def l35_95 : LocC where
  n := 34
  N := 4
  t := 36
  K := 268435456
  k := 30607
  B := 20631301049
  E := [[53, 160, 161], [], [], [], [5490], [], [], []]
  O := [0, 3, 3, 3, 3, 4, 4, 4]
  T := wide2 12 36 2 0 0xffea7001a01d
  H := wide2 29 36 2 0 0x93e37e13f3df37a00efe190b8ecdf
  oh := 0
  S := 310144962
  G := [⟨1, 18261, 15, wide2 15 36 2 0 0x19ec679a4b5b, 625, 625⟩,
    ⟨1, 11158, 15, wide2 15 36 2 0 0x80820001aeb275c, 175, 175⟩,
    ⟨1, 13111, 15, wide2 15 36 2 0 0x106b75c6c7b5, 284, 284⟩,
    ⟨1, 11103, 15, wide2 15 36 2 0 0x1149a9f72eba, 111, 111⟩]
  P := []
  u := 0
theorem k35_95 : l35_95.Ok 889 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_95 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 75, l35_95.El false, fun _ => [], l35_95.Ol false, fun i => Nat.mul 139399 (dgt l35_95.t l35_95.T i), false⟩
noncomputable def r35_95m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 178, l35_95.El true, fun _ => [], l35_95.Ol true, fun i => Nat.mul 139399 (dgt l35_95.t l35_95.T i), false⟩
noncomputable def l35_96 : LocC where
  n := 34
  N := 4
  t := 36
  K := 268435456
  k := 30592
  B := 20631320669
  E := [[1079, 3239, 3266], [], [], [], [5914], [], [], []]
  O := [0, 3, 3, 3, 3, 4, 4, 4]
  T := wide2 12 36 2 0 0xffea6202301d
  H := wide2 29 36 2 0 0x93f1ef4bf3ec69a1c19e16fe682bb
  oh := 0
  S := 310263273
  G := [⟨1, 20465, 15, wide2 15 36 2 0 0x1c8f1f66f23a, 614, 614⟩,
    ⟨1, 11618, 15, wide2 15 36 2 0 0x8fb80001c7a269e, 196, 196⟩,
    ⟨1, 11370, 15, wide2 15 36 2 0 0xdd8ab125104, 320, 320⟩,
    ⟨1, 8477, 14, wide2 14 36 2 0 0x36b8fdaef3d, 161, 161⟩]
  P := []
  u := 0
theorem k35_96 : l35_96.Ok 1072 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_96 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 92, l35_96.El false, fun _ => [], l35_96.Ol false, fun i => Nat.mul 139045 (dgt l35_96.t l35_96.T i), false⟩
noncomputable def r35_96m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 195, l35_96.El true, fun _ => [], l35_96.Ol true, fun i => Nat.mul 139045 (dgt l35_96.t l35_96.T i), false⟩
noncomputable def l35_97 : LocC where
  n := 34
  N := 3
  t := 36
  K := 268435456
  k := 25384
  B := 20629896196
  E := [[3264, 3266], [], [], [], [4432], [], [], []]
  O := [0, 2, 2, 2, 2, 3, 3, 3]
  T := wide2 12 36 2 0 0xc8a021ffe
  H := wide2 29 36 2 0 0x48bebd2a16e9053087d84e
  oh := 0
  S := 305114954
  G := [⟨1, 0, 14, wide2 14 36 2 0 0x29ba0d6c406, 0, 0⟩,
    ⟨1, 4388, 14, wide2 14 36 2 0 0x2f720000cea, 0, 0⟩,
    ⟨1, 5765, 14, wide2 14 36 2 0 0x885eb03, 0, 0⟩]
  P := []
  u := 0
theorem k35_97 : l35_97.Ok 321 := LocC.okD_sound (by decide +kernel)
noncomputable def r35_97 : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 41, l35_97.El false, fun _ => [], l35_97.Ol false, fun i => Nat.mul 136377 (dgt l35_97.t l35_97.T i), false⟩
noncomputable def r35_97m : DC.LR := ⟨(68, 1, 503501081), (68, 1, 513893013), 144, l35_97.El true, fun _ => [], l35_97.Ol true, fun i => Nat.mul 136377 (dgt l35_97.t l35_97.T i), false⟩
end BookCrossing.K8.Small.E35
