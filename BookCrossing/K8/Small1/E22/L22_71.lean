import BookCrossing.K8.Small1.E22.Cert
import BookCrossing.Cyclic.LocTest
namespace BookCrossing.K8.Small1.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def l22_179 : LocC where
  n := 21
  N := 14
  t := 36
  K := 268435456
  k := 638074
  B := 12672808883
  E := [[1115, 5489], [], [], [4294, 4348, 4349, 6481], [1104, 1106, 1131, 1212, 3399, 5505, 5586], [], [5836], []]
  O := [0, 2, 2, 2, 6, 13, 13, 14]
  T := wide2 12 36 4 0 0x19929993cd48f96646a2f51575fb1d99ffece1e03
  H := wide2 29 36 4 0 0x226eff00e8bcd638172bffb1ed7359d5e716d17fc7b17bdf7d5abe7943627505a4a7ee9ad5bde645301344913c0bfea8cc41b8
  oh := 0
  S := 293586865
  G := [⟨1, 25121, 16, wide2 16 36 4 0 0x5b7a6fb0942c7bb2927e949f84fda1090000319631a11cf852796def, -801, -801⟩,
    ⟨1, 12023, 15, wide2 15 36 4 0 0x10b73244d3acc254f65b6607d615dd10400b78000023682051587, -1585, -1585⟩,
    ⟨1, 8613, 15, wide2 15 36 4 0 0xd3a03860000464a284b47e05869969aef38124a26ae1469e1253, -904, -904⟩,
    ⟨1, 18131, 16, wide2 16 36 4 0 0x95530b013eb0039c00003fce1e641b0c767f48573b888b37195e26c7, -2018, -2018⟩,
    ⟨1, 18838, 16, wide2 16 36 4 0 0x205471db88184fdb4d7e8ec85346633d4df339a049c44b90000026ee, 3742, 3742⟩,
    ⟨1, 22534, 16, wide2 16 36 4 0 0x6c11615809454d84529f00001a4e3e94a2d28c4584b9a3c9727c8d73, 757, 757⟩,
    ⟨1, 6951, 15, wide2 15 36 4 0 0x60e1c200d80a50c8538a8992c824dd118a9130ab243e000038ff, -828, -828⟩,
    ⟨1, 13541, 15, wide2 15 36 4 0 0xf6ca48434f72972a04265300005059da6698892a8aae8b94a826, -4071, -4071⟩]
  P := []
  u := 0
theorem k22_179 : l22_179.Ok 380 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_179 : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 78, l22_179.El false, fun _ => [], l22_179.Ol false, fun i => Nat.mul 239193 (dgt l22_179.t l22_179.T i), false⟩
noncomputable def r22_179m : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 229, l22_179.El true, fun _ => [], l22_179.Ol true, fun i => Nat.mul 239193 (dgt l22_179.t l22_179.T i), false⟩
noncomputable def l22_180 : LocC where
  n := 21
  N := 13
  t := 36
  K := 268435456
  k := 161996
  B := 12469667981
  E := [[], [], [5836, 6076, 6327, 6329], [2837, 5427], [375, 376, 377, 1104, 1105, 1131], [4388], [], []]
  O := [0, 0, 0, 4, 6, 12, 13, 13]
  T := wide2 12 36 4 0 0xb9d28c422019d19f65ffee05e00ecfec8c624bb
  H := wide2 29 36 4 0 0x122a214899d9848c7931dc261c57ed197db86870c18944777c82098e8db081b4f475d649fbb116f060ef60b9189a070
  oh := 0
  S := 322646161
  G := [⟨1, 17011, 16, wide2 16 36 4 0 0x1e4e47ad63126f75594c5eec80e71a292f3e5f3b34422a8f0000, -286, -286⟩,
    ⟨1, 12887, 15, wide2 15 36 4 0 0x715db28fca159c37f6c83bb33b16495c4688c84286520000, -162, -162⟩,
    ⟨1, 11073, 15, wide2 15 36 4 0 0x5227feb3117a3fd45835d90ddab2900002640e618cb08d85, 268, 268⟩,
    ⟨1, 9440, 15, wide2 15 36 4 0 0x2d3981ee39dc000426a36b82b69ef0b2960dbafce56703d83, 1014, 1014⟩,
    ⟨1, 16032, 15, wide2 15 36 4 0 0x723d4bee85fd43dd6b452d8e7c638b78d260bceff40005149, 1903, 1903⟩,
    ⟨1, 22972, 16, wide2 16 36 4 0 0x79752f4348d559b600000b7b4e964fb05a38619c88d8509bab9e, -1232, -1232⟩,
    ⟨1, 15482, 15, wide2 15 36 4 0 0x31b0400ec290a491ec9a1fc0003591511a398c9ce494bca93, -2842, -2842⟩,
    ⟨1, 26863, 16, wide2 16 36 4 0 0x138b9744a811a298793370898218a7a900006184709945d72f78, -3029, -3029⟩]
  P := []
  u := 0
theorem k22_180 : l22_180.Ok 154 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_180 : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 43, l22_180.El false, fun _ => [], l22_180.Ol false, fun i => Nat.mul 237847 (dgt l22_180.t l22_180.T i), false⟩
noncomputable def r22_180m : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 194, l22_180.El true, fun _ => [], l22_180.Ol true, fun i => Nat.mul 237847 (dgt l22_180.t l22_180.T i), false⟩
noncomputable def l22_181 : LocC where
  n := 21
  N := 13
  t := 39
  K := 1073741824
  k := 28968
  B := 50360284392
  E := [[1078, 1132, 3265], [108, 109, 2295], [], [79, 241, 2211, 2212], [974, 5427, 5481], [], [], []]
  O := [0, 3, 6, 6, 10, 13, 13, 13]
  T := wide2 18 39 4 0 0x1d7dc3b143af9565f03540b3eb3c0532a7c47ffd3d4a1252f6bfc129f77
  H := wide2 31 39 4 0 0x45c1ef4697354e90ccbf3dd5dcb40f2b1afd7169acebe732cb7d729949c321294211ed58d3f088cdc178b1a816d95b0b9b1d3
  oh := 0
  S := 1298620217
  G := [⟨1, 34182, 17, wide2 17 39 4 0 0x6eee000018755a2d2d5ea72a6c9f4895ee851264ee0fb7ca4164798, -605, -605⟩,
    ⟨1, 35603, 17, wide2 17 39 4 0 0xd2138b97a7b00e2aa6c7c3a05a74919004c4b45f54000004cca1b27, -1738, -1738⟩,
    ⟨1, 47345, 17, wide2 17 39 4 0 0x53d7000025c3a12a8efd448c2baf723a34cf9166c9547ca38655b0d, 3270, 3270⟩,
    ⟨1, 33803, 17, wide2 17 39 4 0 0x3fae545a1d38028ce5cdb0fd2800013d30a06b3feb45bcdc6a91451, 1166, 1166⟩,
    ⟨1, 28743, 17, wide2 17 39 4 0 0x106e76aec35588b9eeb6992fada012ce8585ebd38218eaf000003f32, 6433, 6433⟩,
    ⟨1, 33469, 16, wide2 16 39 4 0 0xa893b7fcb3a3a3ac230c000083cd738f7c1888c3d7b753e9ce11, 248, 248⟩,
    ⟨1, 27265, 16, wide2 16 39 4 0 0xb7828a9e919354b77e6b5e1c0000bb8dace351512a390e5d3f87, -2045, -2045⟩,
    ⟨1, 50989, 17, wide2 17 39 4 0 0xd2be90ead31ba3344f60500001e3de4de536247f62b175876d8c520, -3448, -3448⟩]
  P := []
  u := 0
theorem k22_181 : l22_181.Ok 348 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_181 : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 56, l22_181.El false, fun _ => [], l22_181.Ol false, fun i => Nat.mul 3882 (dgt l22_181.t l22_181.T i), false⟩
noncomputable def r22_181m : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 207, l22_181.El true, fun _ => [], l22_181.Ol true, fun i => Nat.mul 3882 (dgt l22_181.t l22_181.T i), false⟩
noncomputable def l22_182 : LocC where
  n := 21
  N := 13
  t := 37
  K := 268435456
  k := 463655
  B := 12590090658
  E := [[1078, 1132, 3265], [108, 109, 2295], [], [79, 241, 2211, 2212], [974, 5427, 5481], [], [], []]
  O := [0, 3, 6, 6, 10, 13, 13, 13]
  T := wide2 12 37 4 0 0x75d3afeba65fd503ec017a7cffed4a94cbfda7e
  H := wide2 29 37 4 0 0x1171150d973a4cb3333d041dcada6ac6b98749acbffecb2aeb2d94937c4a50711658d0b28336ef16da80118ac2e00bf
  oh := 0
  S := 324632573
  G := [⟨1, 17091, 16, wide2 16 37 4 0 0x3777000030eb68b46af572a793e9257c428964ee1f71290623cd, -302, -302⟩,
    ⟨1, 17801, 16, wide2 16 37 4 0 0x69098b964f5f38a9363d3a044e91640062595f53000013320d94, -869, -869⟩,
    ⟨1, 23672, 16, wide2 16 37 4 0 0x29eb00004b8784aa77ea48c375ee8e8c67c866c9a8f98e19ad86, 1635, 1635⟩,
    ⟨1, 16901, 16, wide2 16 37 4 0 0x1fd6545a3a6f0a332e6d0fd200004f4b50353feb8b7971a98a27, 583, 583⟩,
    ⟨1, 14372, 16, wide2 16 37 4 0 0x83736aec6ab02e7c5b4d2fae40263a172f5f38221d5e00001f99, 3216, 3216⟩,
    ⟨1, 16735, 15, wide2 15 37 4 0 0x544ab7fd67468eb91860001079dce43e0c88c5af714fa6708, 124, 124⟩,
    ⟨1, 13632, 15, wide2 15 37 4 0 0x5bc08a9d232152dbf355e1a0002ee35671515054703971fc3, -1023, -1023⟩,
    ⟨1, 25495, 16, wide2 16 37 4 0 0x695f90eaa6378cd17b0200003c7b93799b127f6362eb1db66290, -1725, -1725⟩]
  P := []
  u := 0
theorem k22_182 : l22_182.Ok 349 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_182 : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 57, l22_182.El false, fun _ => [], l22_182.Ol false, fun i => Nat.mul 248512 (dgt l22_182.t l22_182.T i), false⟩
noncomputable def r22_182m : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 208, l22_182.El true, fun _ => [], l22_182.Ol true, fun i => Nat.mul 248512 (dgt l22_182.t l22_182.T i), false⟩
noncomputable def l22_183 : LocC where
  n := 21
  N := 13
  t := 36
  K := 268435456
  k := 887786
  B := 12763950543
  E := [[25, 52, 53, 159, 160], [], [], [], [3318], [2228, 2309, 4387, 4388, 4414, 4415, 4496], [], []]
  O := [0, 5, 5, 5, 5, 6, 13, 13]
  T := wide2 12 36 4 0 0x4a7e147aaf9014616c7bffe952e9ae1bda8f63
  H := wide2 29 36 4 0 0x110212cb6aa120e3f15bfada297fa34d92faa6a56f2929d8018d4f18c0c9de53bc31483dc1a8bf844faa0a4a7ab07da
  oh := 0
  S := 349777834
  G := [⟨1, 27537, 16, wide2 16 36 4 0 0x8515b4369f56b4bbc1629655c10f00006c6967c55a26550cb323, 3774, 3774⟩,
    ⟨1, 17239, 15, wide2 15 36 4 0 0x298c63c426a0254000089d12212c29c35b7b44e4e0d6c91f9, -4561, -4561⟩,
    ⟨1, 27296, 16, wide2 16 36 4 0 0x5f4a781e7a80b528ad9a54aa86e7aca80000046a77cc56ae5d27, -675, -675⟩,
    ⟨1, 12254, 15, wide2 15 36 4 0 0x57766fa065800036771eb81f61e1cb8bb7e2f44e98989846, -1305, -1305⟩,
    ⟨1, 19047, 16, wide2 16 36 4 0 0x540d29e4245e3a11500637b94497ab6c2ad6213b464a0000194a, -281, -281⟩,
    ⟨1, 17550, 15, wide2 15 36 4 0 0x56444d253442a420000379f43ab194db1e8a01c121ec74d1e, 21, 21⟩,
    ⟨1, 11341, 15, wide2 15 36 4 0 0x2cd608d098a4a358a15a5c00001af4236c438a5c102372c0c, -2920, -2920⟩,
    ⟨1, 16773, 15, wide2 15 36 4 0 0x3bfdabdd81732a947186ca92dc552900000b3f331550b425a, -3887, -3887⟩]
  P := []
  u := 0
theorem k22_183 : l22_183.Ok 889 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_183 : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 107, l22_183.El false, fun _ => [], l22_183.Ol false, fun i => Nat.mul 249907 (dgt l22_183.t l22_183.T i), false⟩
noncomputable def r22_183m : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 258, l22_183.El true, fun _ => [], l22_183.Ol true, fun i => Nat.mul 249907 (dgt l22_183.t l22_183.T i), false⟩
noncomputable def l22_184 : LocC where
  n := 21
  N := 13
  t := 36
  K := 268435456
  k := 341497
  B := 12539073279
  E := [[1052, 1079, 1214, 3239, 5453], [], [], [79, 241, 2211, 2212, 2265, 2266, 2428], [5427], [], [], []]
  O := [0, 5, 5, 5, 12, 13, 13, 13]
  T := wide2 12 36 4 0 0xffeb077f5c9305e62b01a488e94e1ff6994fdb3
  H := wide2 29 36 4 0 0x10f9e173862e13b3f35e6d1e7cdfe313877b67bd070acf51b34225e4996b50cb106088cd134fd2361a60b99ec4b3cd0
  oh := 0
  S := 332688592
  G := [⟨1, 11035, 15, wide2 15 36 4 0 0x215761e101ea821385f714db88c5581d02900866180002f21, 310, 310⟩,
    ⟨1, 17308, 16, wide2 16 36 4 0 0x3058a47d578242173594631493ae74810000469e478105223f62, 606, 606⟩,
    ⟨1, 13583, 16, wide2 16 36 4 0 0x4fea50cd823f6378296d6f2f6a212f7c1d445ef636fa498d, 2456, 2456⟩,
    ⟨1, 9658, 15, wide2 15 36 4 0 0x9a76580447bc67d4a3265a9febc65210777dc649d2915, 1795, 1795⟩,
    ⟨1, 23337, 16, wide2 16 36 4 0 0xccb16ae05303562d6ed0399d5fe3618b0b7f4c83433700004a05, 770, 770⟩,
    ⟨1, 16288, 15, wide2 15 36 4 0 0x550971b72342a1300001bf9237d9b4ab7c8d5963d53a9cb32, -1034, -1034⟩,
    ⟨1, 8271, 15, wide2 15 36 4 0 0x25cd56fcf225125253aadb209e1ff29aa9000038780a0ca09, 44, 44⟩,
    ⟨1, 23554, 16, wide2 16 36 4 0 0x9bb9a110a24c725d66bd947a942f4a8b5550856e3a5f7a50, 317, 317⟩]
  P := []
  u := 0
theorem k22_184 : l22_184.Ok 1072 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_184 : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 134, l22_184.El false, fun _ => [], l22_184.Ol false, fun i => Nat.mul 249619 (dgt l22_184.t l22_184.T i), false⟩
noncomputable def r22_184m : DC.LR := ⟨(42, 1, 472614066), (42, 1, 498081456), 285, l22_184.El true, fun _ => [], l22_184.Ol true, fun i => Nat.mul 249619 (dgt l22_184.t l22_184.T i), false⟩
end BookCrossing.K8.Small1.E22
