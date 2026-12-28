import BookCrossing.K8.Small.E31.Cert
import BookCrossing.Cyclic.LocTest
namespace BookCrossing.K8.Small.E31
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def l31_45 : LocC where
  n := 30
  N := 14
  t := 36
  K := 268435456
  k := 118488
  B := 18126470587
  E := [[998, 5351], [], [716, 6450], [238, 807, 3154, 4608, 5332, 5341], [], [1109, 5481, 6190, 6208], [], []]
  O := [0, 2, 2, 4, 10, 10, 14, 14]
  T := wide2 12 36 4 0 0x3d0e08061c83ffeb203937ec41d4a13e24a908e095
  H := wide2 29 36 4 0 0x24a83d1d266677c9ac670849d29e46393f20928826c98c55873c9be079a243f34b220542e9147b36cbdf8ec1fbd0d35198f195
  oh := 0
  S := 324587024
  G := [⟨1, 22915, 16, wide2 16 36 4 0 0x9e4f9041703e775c75de8da57ba38cf9413d6ff6834d62e0196a0000, 1376, 1376⟩,
    ⟨1, 12931, 15, wide2 15 36 4 0 0x15b98000e33eed3dc253f93b6b7d6164aadbb0904d1794aeaac47, 1594, 1594⟩,
    ⟨1, 12079, 15, wide2 15 36 4 0 0xf3900003a66b49b731d96a5079413ec7bc5973fdb17f5d742d7d, 803, 803⟩,
    ⟨1, 9831, 15, wide2 15 36 4 0 0x139280009d3c129050ec20a35d46ac10da25c1187f1a5c75cdad9, -10, -10⟩,
    ⟨1, 12740, 15, wide2 15 36 4 0 0x14c6742da15eee5c875602715f86585d01000084d572611bf2b76, 2518, 2518⟩,
    ⟨1, 18413, 16, wide2 16 36 4 0 0x59246f134c9365ef445a0a85000033333b8e1afc55a480820cef562d, -1051, -1051⟩,
    ⟨1, 9942, 15, wide2 15 36 4 0 0x74780005e4d34f0f670d3d8eea1185f0d1cb82c0cb27154750ed, -378, -378⟩,
    ⟨1, 23758, 16, wide2 16 36 4 0 0x7a226d9688fe9c18971e8e1b705b75ca88cda64163d1814a00000a15, 366, 366⟩]
  P := []
  u := 0
theorem k31_45 : l31_45.Ok 977 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_45 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 81, l31_45.El false, fun _ => [], l31_45.Ol false, fun i => Nat.mul 34388 (dgt l31_45.t l31_45.T i), false⟩
noncomputable def r31_45m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 184, l31_45.El true, fun _ => [], l31_45.Ol true, fun i => Nat.mul 34388 (dgt l31_45.t l31_45.T i), false⟩
noncomputable def l31_46 : LocC where
  n := 30
  N := 13
  t := 36
  K := 268435456
  k := 70570
  B := 18117680693
  E := [[377, 1106], [], [5836], [80, 3384, 3393, 3618, 3620], [2265, 2428], [2940, 2941], [], [3618]]
  O := [0, 2, 2, 3, 8, 10, 12, 12]
  T := wide2 12 36 4 0 0xffeb132c71020d02cf07ddb107545d0d3c7d06d
  H := wide2 29 36 4 0 0x1196ada99411b3acacd5b0e565a64d4198795940fc4ccaea459a51c7e45188164e969da0aca06035a1406ca50677a55
  oh := 0
  S := 337217429
  G := [⟨1, 9648, 15, wide2 15 36 4 0 0x379858eadf8a1b1ba7e6e038010729287fafc0c3580002254, 1024, 1024⟩,
    ⟨1, 13940, 15, wide2 15 36 4 0 0x4dadf79d84d134655cbaa7985437a89115d62aae0404f0000, 956, 956⟩,
    ⟨1, 13034, 16, wide2 16 36 4 0 0x1932000000126b956c9f0f2239d6605584042e423c79111e0ae1, -363, -363⟩,
    ⟨1, 14627, 15, wide2 15 36 4 0 0xabd2494c82ee25d48b81f3164e48eb37a7b99d7ec3a4a, -627, -627⟩,
    ⟨1, 23757, 16, wide2 16 36 4 0 0x9327835c80334b19aaaa5b3c54f67dcb60839faa7f1300002798, 2964, 2964⟩,
    ⟨1, 20310, 15, wide2 15 36 4 0 0x4ded7a3945133c00000507b5530f074f63a613e79212879c7, -785, -785⟩,
    ⟨1, 9386, 15, wide2 15 36 4 0 0x36260e1a4578f5d2701b5340002755452839fc606c393995b, -540, -540⟩,
    ⟨1, 22994, 16, wide2 16 36 4 0 0x5ac8612d83ec98d4833051cc615a907a5a0774b771dd13ec0000, -1232, -1232⟩]
  P := []
  u := 0
theorem k31_46 : l31_46.Ok 374 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_46 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 57, l31_46.El false, fun _ => [], l31_46.Ol false, fun i => Nat.mul 27802 (dgt l31_46.t l31_46.T i), false⟩
noncomputable def r31_46m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 160, l31_46.El true, fun _ => [], l31_46.Ol true, fun i => Nat.mul 27802 (dgt l31_46.t l31_46.T i), false⟩
noncomputable def l31_47 : LocC where
  n := 30
  N := 11
  t := 36
  K := 268435456
  k := 40053
  B := 18106319504
  E := [[5117], [], [], [129, 130, 2308, 2311, 2318, 5237], [], [2109], [2078, 2104, 3393], []]
  O := [0, 1, 1, 1, 7, 7, 8, 11]
  T := wide2 12 36 4 0 0x8540c4cfeadffe0a06b95991d51410bd
  H := wide2 29 36 4 0 0x4eb1be0a64ffee32cb0456880fc934933d16e6537d452295ff594ab9924adc514262e1e7b025ff51
  oh := 0
  S := 330067842
  G := [⟨1, 11174, 15, wide2 15 36 4 0 0xa27deb633f45bff77a000021275a525a708cfb460, -708, -708⟩,
    ⟨1, 21147, 16, wide2 16 36 4 0 0x411e49215efc97ab90f16af94b3556ba48657582, 427, 427⟩,
    ⟨1, 10045, 15, wide2 15 36 4 0 0x3a37374dc292905478f356372c22252db1baf8000, 647, 647⟩,
    ⟨1, 17113, 15, wide2 15 36 4 0 0xe6266816f85122367a599e7f8dbf030975e96, 1160, 1160⟩,
    ⟨1, 15089, 15, wide2 15 36 4 0 0xc90981ccc9d59d937ce6d1b0165b9eed800006eb5, 1450, 1450⟩,
    ⟨1, 18652, 15, wide2 15 36 4 0 0xfee2b440000416d433dc4d41aaa7e9a47db5fcdd4, -837, -837⟩,
    ⟨1, 22740, 16, wide2 16 36 4 0 0x819c6275461d97cd0d9752cc4d4600f41b1700008a13, -2079, -2079⟩,
    ⟨1, 27655, 16, wide2 16 36 4 0 0xaea7aa7a8b7a652566e3a50b94c16f957eb854400000, -934, -934⟩]
  P := []
  u := 0
theorem k31_47 : l31_47.Ok 743 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_47 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 68, l31_47.El false, fun _ => [], l31_47.Ol false, fun i => Nat.mul 29009 (dgt l31_47.t l31_47.T i), false⟩
noncomputable def r31_47m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 171, l31_47.El true, fun _ => [], l31_47.Ol true, fun i => Nat.mul 29009 (dgt l31_47.t l31_47.T i), false⟩
noncomputable def l31_48 : LocC where
  n := 30
  N := 11
  t := 36
  K := 268435456
  k := 120906
  B := 18125887356
  E := [[5580], [], [5836, 5844, 6319], [], [161, 403, 404, 1077, 1079], [133, 2319], [], []]
  O := [0, 1, 1, 4, 4, 9, 11, 11]
  T := wide2 12 36 4 0 0xddd6c408bffe46dc9207a0ff0848dbd27
  H := wide2 29 36 4 0 0x47623a7a4b3b92533dedae901fe0eccbb71ea54c14532cf84e58dfcc80d099256a70903550508b07
  oh := 0
  S := 338053466
  G := [⟨1, 12172, 15, wide2 15 36 4 0 0x14e7efdc39aa760f8da07952a7449ea000026c3cc4, -300, -300⟩,
    ⟨1, 17850, 16, wide2 16 36 4 0 0x2fd52b0a336e46e582b37474570923dc2a8100007503, -463, -463⟩,
    ⟨1, 10389, 15, wide2 15 36 4 0 0x7b869c1d7b101b9601ad662f730000397855ba47e, -562, -562⟩,
    ⟨1, 25437, 16, wide2 16 36 4 0 0x71f83f340694ae16efb6ebc600da2a07734773f, -392, -392⟩,
    ⟨1, 17510, 16, wide2 16 36 4 0 0x16dc1f4f4dfe1f3c6a224da22f7a334a39ae00008e65, 617, 617⟩,
    ⟨1, 17433, 15, wide2 15 36 4 0 0x10b1228f000045cb6f05e3abff3787d5e05ac135fb, -949, -949⟩,
    ⟨1, 26929, 16, wide2 16 36 4 0 0x65915aae54df794561d18e0b824766fc000026b9c86d, -877, -877⟩,
    ⟨1, 14571, 16, wide2 16 36 4 0 0x7ae7797f4f8f30236414855f68b5225403f20000109b, -914, -914⟩]
  P := []
  u := 0
theorem k31_48 : l31_48.Ok 1126 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_48 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 98, l31_48.El false, fun _ => [], l31_48.Ol false, fun i => Nat.mul 35384 (dgt l31_48.t l31_48.T i), false⟩
noncomputable def r31_48m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 201, l31_48.El true, fun _ => [], l31_48.Ol true, fun i => Nat.mul 35384 (dgt l31_48.t l31_48.T i), false⟩
noncomputable def l31_49 : LocC where
  n := 30
  N := 10
  t := 36
  K := 268435456
  k := 37194
  B := 18108279925
  E := [[4749], [], [], [407, 2594, 2891, 4781, 5587], [6235], [], [1219, 3406, 6485], []]
  O := [0, 1, 1, 1, 6, 7, 7, 10]
  T := wide2 12 36 4 0 0xffe0b7c9664a405924bbbf989180bc
  H := wide2 29 36 4 0 0x24df105d250e99d8e383c8c802050a69ccb212c6572c93808d44c0e9a2e71d5a4509eeabd
  oh := 0
  S := 328117538
  G := [⟨1, 13912, 15, wide2 15 36 4 0 0x2510c12f5c75c1dc0001a2b7f261e1867edcd4, -888, -888⟩,
    ⟨1, 7883, 15, wide2 15 36 4 0 0xa4d059651e7234291aafc33d0c6f280000be4, -154, -154⟩,
    ⟨1, 12202, 15, wide2 15 36 4 0 0x34ff5df84a1efc8a78a36ad3de918e93680000, -214, -214⟩,
    ⟨1, 10907, 15, wide2 15 36 4 0 0x2b557655b200001a7b400d20fd630993f982c, 206, 206⟩,
    ⟨1, 21939, 16, wide2 16 36 4 0 0x417b60d52df8527c59fd3e1040703eba0000a1ab, 106, 106⟩,
    ⟨1, 20869, 16, wide2 16 36 4 0 0x5ae300000c74613e716c3de1878867da3d3d6c71, -123, -123⟩,
    ⟨1, 17710, 15, wide2 15 36 4 0 0x17ccb628d7447871f9445680ed64d100006255, -1983, -1983⟩,
    ⟨1, 23414, 16, wide2 16 36 4 0 0x9c3d658c65776a46976f8de461257e1159f80000, -403, -403⟩]
  P := []
  u := 0
theorem k31_49 : l31_49.Ok 369 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_49 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 53, l31_49.El false, fun _ => [], l31_49.Ol false, fun i => Nat.mul 23232 (dgt l31_49.t l31_49.T i), false⟩
noncomputable def r31_49m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 156, l31_49.El true, fun _ => [], l31_49.Ol true, fun i => Nat.mul 23232 (dgt l31_49.t l31_49.T i), false⟩
noncomputable def l31_50 : LocC where
  n := 30
  N := 9
  t := 36
  K := 268435456
  k := 61336
  B := 18113555398
  E := [[1106], [], [5836], [980, 3321, 3384, 3399], [2428], [], [1948, 6322], []]
  O := [0, 1, 1, 2, 6, 7, 7, 9]
  T := wide2 12 36 4 0 0x128ffe094f8a07d072cd10488fa
  H := wide2 29 36 4 0 0x1340ac3493f39e74abb8a865f158e52ecb68a9b16919c9d4ec065f33a670daee49
  oh := 0
  S := 325243443
  G := [⟨1, 15095, 15, wide2 15 36 4 0 0x48e4773bcb64000121175444dacde5ef1a, -664, -664⟩,
    ⟨1, 19176, 16, wide2 16 36 4 0 0x37d2649676ef91195a2669f05c822df30000, 92, 92⟩,
    ⟨1, 11314, 15, wide2 15 36 4 0 0x4f390000dd71f73a6831868a2448da3b5b, -819, -819⟩,
    ⟨1, 11130, 15, wide2 15 36 4 0 0x4f6e429818ea5952712431b66a19248000, -102, -102⟩,
    ⟨1, 17458, 15, wide2 15 36 4 0 0x747da9270f1eca2205b73312bdc0005429, 939, 939⟩,
    ⟨1, 23565, 16, wide2 16 36 4 0 0x14696f8d3e85cce855f16b134a8a959e, 289, 289⟩,
    ⟨1, 22088, 16, wide2 16 36 4 0 0x308d59b42abf4aa02fd900000a20181ba813, -2619, -2619⟩,
    ⟨1, 17834, 16, wide2 16 36 4 0 0x1b52000052ba6c33809b4137418f27fb3b3b, -1628, -1628⟩]
  P := []
  u := 0
theorem k31_50 : l31_50.Ok 371 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_50 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 55, l31_50.El false, fun _ => [], l31_50.Ol false, fun i => Nat.mul 28917 (dgt l31_50.t l31_50.T i), false⟩
noncomputable def r31_50m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 158, l31_50.El true, fun _ => [], l31_50.Ol true, fun i => Nat.mul 28917 (dgt l31_50.t l31_50.T i), false⟩
noncomputable def l31_51 : LocC where
  n := 30
  N := 9
  t := 37
  K := 268435456
  k := 53506
  B := 18117380905
  E := [[202], [], [], [], [1984, 3603, 3605, 4332, 4576], [2213, 2265, 3178], [], []]
  O := [0, 1, 1, 1, 1, 6, 9, 9]
  T := wide2 12 37 4 0 0x260d5fc4680f06cffefbfb010a4
  H := wide2 29 37 4 0 0x12bde442985ac02cf603bd643a9e7d36ff8a99427cac489fd3964efe7cf1a59130
  oh := 0
  S := 332926709
  G := [⟨1, 25354, 16, wide2 16 37 4 0 0x6caf6e94946f2acb016d000006823d909b96, -2435, -2435⟩,
    ⟨1, 26774, 16, wide2 16 37 4 0 0x6206b092d175a69649d224c643c060c50000, -730, -730⟩,
    ⟨1, 8364, 15, wide2 15 37 4 0 0x513200ba9e69a26b63f4796b9e000019ad, -192, -192⟩,
    ⟨1, 16097, 16, wide2 16 37 4 0 0x68e016c500005d6e93d589a594e5433a2e15, 1498, 1498⟩,
    ⟨1, 19064, 16, wide2 16 37 4 0 0x5fa65542610a55c039a52ab73c0400008a92, 930, 930⟩,
    ⟨1, 22321, 16, wide2 16 37 4 0 0xf75000014df3fa066026f33787a3c3f94e8, -820, -820⟩,
    ⟨1, 21775, 16, wide2 16 37 4 0 0x52217ec9387c4c571aa017cd29ff00008aaa, -1953, -1953⟩,
    ⟨1, 14573, 15, wide2 15 37 4 0 0x4cc800005d0f3bf73e3b1e73ddcf5b06af, -1090, -1090⟩]
  P := []
  u := 0
theorem k31_51 : l31_51.Ok 446 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_51 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 63, l31_51.El false, fun _ => [], l31_51.Ol false, fun i => Nat.mul 21385 (dgt l31_51.t l31_51.T i), false⟩
noncomputable def r31_51m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 166, l31_51.El true, fun _ => [], l31_51.Ol true, fun i => Nat.mul 21385 (dgt l31_51.t l31_51.T i), false⟩
noncomputable def l31_52 : LocC where
  n := 30
  N := 6
  t := 36
  K := 268435456
  k := 71404
  B := 18120397797
  E := [[1207], [], [5845], [], [], [125, 620, 2312], [5836], []]
  O := [0, 1, 1, 2, 2, 2, 5, 6]
  T := wide2 12 36 3 0 0x67bdd0a0686414ffe
  H := wide2 29 36 3 0 0x24555e7325161a3929f4274b0fd23e642e280fb30380
  oh := 0
  S := 320958784
  G := [⟨1, 25965, 16, wide2 16 36 3 0 0x823a202145180000c34e5868, -636, -636⟩,
    ⟨1, 10715, 15, wide2 15 36 3 0 0x1e8615418058411a8e78000, -472, -472⟩,
    ⟨1, 13683, 15, wide2 15 36 3 0 0x1d7e00003a98221d83df6d3, 156, 156⟩,
    ⟨1, 17904, 16, wide2 16 36 3 0 0x4c926db7a6ed3c2300004940, 819, 819⟩,
    ⟨1, 19629, 16, wide2 16 36 3 0 0x611847c643ea416280f50000, 466, 466⟩,
    ⟨1, 7322, 15, wide2 15 36 3 0 0x127198d64ff62a080004f8e, -105, -105⟩]
  P := []
  u := 0
theorem k31_52 : l31_52.Ok 478 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_52 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 66, l31_52.El false, fun _ => [], l31_52.Ol false, fun i => Nat.mul 24971 (dgt l31_52.t l31_52.T i), false⟩
noncomputable def r31_52m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 169, l31_52.El true, fun _ => [], l31_52.Ol true, fun i => Nat.mul 24971 (dgt l31_52.t l31_52.T i), false⟩
noncomputable def l31_53 : LocC where
  n := 30
  N := 6
  t := 36
  K := 268435456
  k := 81306
  B := 18119671052
  E := [[133, 3075, 3077], [], [], [1211, 2403, 4608], [], [], [], []]
  O := [0, 3, 3, 3, 6, 6, 6, 6]
  T := wide2 12 36 3 0 0xf04ffe09f655b3caaf
  H := wide2 29 36 3 0 0x25492025294658192ff59e40452f85ee1ace9020fa16
  oh := 0
  S := 312774674
  G := [⟨1, 18608, 15, wide2 15 36 3 0 0x137ac8049ff0000294ace20, -560, -560⟩,
    ⟨1, 9497, 15, wide2 15 36 3 0 0x190aa13f9bd87c560160000, -127, -127⟩,
    ⟨1, 18838, 16, wide2 16 36 3 0 0x17621643a3f506fc00c, -9, -9⟩,
    ⟨1, 9383, 15, wide2 15 36 3 0 0x195a431697123168e918000, 375, 375⟩,
    ⟨1, 7469, 15, wide2 15 36 3 0 0x259c51483db00000b67a646, 1339, 1339⟩,
    ⟨1, 10818, 14, wide2 14 36 3 0 0x823a678a10a21094b4000, -883, -883⟩]
  P := []
  u := 0
theorem k31_53 : l31_53.Ok 862 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_53 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 74, l31_53.El false, fun _ => [], l31_53.Ol false, fun i => Nat.mul 29251 (dgt l31_53.t l31_53.T i), false⟩
noncomputable def r31_53m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 177, l31_53.El true, fun _ => [], l31_53.Ol true, fun i => Nat.mul 29251 (dgt l31_53.t l31_53.T i), false⟩
noncomputable def l31_54 : LocC where
  n := 30
  N := 5
  t := 36
  K := 268435456
  k := 19919
  B := 18104048359
  E := [[2321], [], [], [2421, 3134, 4608], [], [743], [], []]
  O := [0, 1, 1, 1, 4, 4, 5, 5]
  T := wide2 12 36 3 0 0x325ffec2e3570b2
  H := wide2 29 36 3 0 0x123bf01998f16db4d6632b25f86977070b5b0
  oh := 0
  S := 324635820
  G := [⟨1, 11804, 15, wide2 15 36 3 0 0x2eeb000052d1230d9c7, -42, -42⟩,
    ⟨1, 19746, 16, wide2 16 36 3 0 0x79115342540984db0000, -252, -252⟩,
    ⟨1, 27394, 16, wide2 16 36 3 0 0x55c42014000043d4c9bf, -790, -790⟩,
    ⟨1, 9077, 14, wide2 14 36 3 0 0x2e5071bd7440003ad1, -160, -160⟩,
    ⟨1, 1475, 14, wide2 14 36 3 0 0x1c02b3f045f000118c, 865, 865⟩]
  P := []
  u := 0
theorem k31_54 : l31_54.Ok 130 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_54 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 34, l31_54.El false, fun _ => [], l31_54.Ol false, fun i => Nat.mul 16911 (dgt l31_54.t l31_54.T i), false⟩
noncomputable def r31_54m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 137, l31_54.El true, fun _ => [], l31_54.Ol true, fun i => Nat.mul 16911 (dgt l31_54.t l31_54.T i), false⟩
noncomputable def l31_55 : LocC where
  n := 30
  N := 4
  t := 36
  K := 268435456
  k := 29032
  B := 18102802879
  E := [[134, 2321], [], [], [1212, 2891], [], [], [], []]
  O := [0, 2, 2, 2, 4, 4, 4, 4]
  T := wide2 12 36 2 0 0xdd815a066ffe
  H := wide2 29 36 2 0 0x92bb0874ebf248600f3f36f926d58
  oh := 0
  S := 330287393
  G := [⟨1, 19047, 15, wide2 15 36 2 0 0x1045eb06ecc8, 617, 617⟩,
    ⟨1, 14328, 15, wide2 15 36 2 0 0x61f00003c7b6eb1, 827, 827⟩,
    ⟨1, 27410, 16, wide2 16 36 2 0 0x43330000b48ea300, -170, -170⟩,
    ⟨1, 11011, 15, wide2 15 36 2 0 0x2728000251b3090, -352, -352⟩]
  P := []
  u := 0
theorem k31_55 : l31_55.Ok 127 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_55 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 31, l31_55.El false, fun _ => [], l31_55.Ol false, fun i => Nat.mul 27634 (dgt l31_55.t l31_55.T i), false⟩
noncomputable def r31_55m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 134, l31_55.El true, fun _ => [], l31_55.Ol true, fun i => Nat.mul 27634 (dgt l31_55.t l31_55.T i), false⟩
noncomputable def l31_56 : LocC where
  n := 30
  N := 4
  t := 36
  K := 268435456
  k := 19041
  B := 18101910999
  E := [[], [], [], [3393, 3399, 3636], [], [5836], [], []]
  O := [0, 0, 0, 0, 3, 3, 4, 4]
  T := wide2 12 36 2 0 0x60092110ffe
  H := wide2 29 36 2 0 0x92df9974a91ec8e4e1f1c127f0e5f
  oh := 0
  S := 312769315
  G := [⟨1, 18926, 16, wide2 16 36 2 0 0x883f5585891e, 1478, 1478⟩,
    ⟨1, 10964, 15, wide2 15 36 2 0 0xa3ba0001a73a444, 340, 340⟩,
    ⟨1, 17209, 15, wide2 15 36 2 0 0x1900bef4fb82, 667, 667⟩,
    ⟨1, 12932, 15, wide2 15 36 2 0 0x154eadd94d29, 345, 345⟩]
  P := []
  u := 0
theorem k31_56 : l31_56.Ok 131 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_56 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 35, l31_56.El false, fun _ => [], l31_56.Ol false, fun i => Nat.mul 19976 (dgt l31_56.t l31_56.T i), false⟩
noncomputable def r31_56m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 138, l31_56.El true, fun _ => [], l31_56.Ol true, fun i => Nat.mul 19976 (dgt l31_56.t l31_56.T i), false⟩
noncomputable def l31_57 : LocC where
  n := 30
  N := 3
  t := 36
  K := 268435456
  k := 4287
  B := 18101845779
  E := [[], [], [], [6438], [], [2213, 2924], [], []]
  O := [0, 0, 0, 0, 1, 1, 3, 3]
  T := wide2 12 36 2 0 0xffe4144bc
  H := wide2 29 36 2 0 0x4907b9f66f3056f3a377af
  oh := 0
  S := 329480111
  G := [⟨1, 35437, 16, wide2 16 36 2 0 0xa3fea3a40000, -1167, -1167⟩,
    ⟨1, 1474, 14, wide2 14 36 2 0 0x2a520000b2f, 233, 233⟩,
    ⟨1, 27980, 16, wide2 16 36 2 0 0x463c0000a9ce, -831, -831⟩]
  P := []
  u := 0
theorem k31_57 : l31_57.Ok 959 := LocC.okD_sound (by decide +kernel)
noncomputable def r31_57 : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 78, l31_57.El false, fun _ => [], l31_57.Ol false, fun i => Nat.mul 4517 (dgt l31_57.t l31_57.T i), false⟩
noncomputable def r31_57m : DC.LR := ⟨(60, 1, 499587041), (60, 1, 502017239), 181, l31_57.El true, fun _ => [], l31_57.Ol true, fun i => Nat.mul 4517 (dgt l31_57.t l31_57.T i), false⟩
end BookCrossing.K8.Small.E31
