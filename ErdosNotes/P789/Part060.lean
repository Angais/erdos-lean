import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v30712 : checked 14 30712 = true := by decide +kernel
theorem v61426 : checked 15 61426 = true := by decide +kernel
theorem v122854 : checked 16 122854 = true := by decide +kernel
theorem v245710 : checked 17 245710 = true := by decide +kernel
theorem v491422 : checked 18 491422 = true := by decide +kernel
theorem v982846 : checked 19 982846 = true := by decide +kernel
theorem v1965694 : checked 20 1965694 = true := by decide +kernel
theorem v3931390 : checked 21 3931390 = true := by decide +kernel
theorem v7862782 : checked 22 7862782 = true := by decide +kernel
theorem v15725566 : checked 23 15725566 = true := by decide +kernel
theorem v31451134 : checked 24 31451134 = true := by decide +kernel
theorem v62902270 : checked 25 62902270 = true := by decide +kernel
theorem v62902271 : checked 25 62902271 = true := by decide +kernel
theorem v31451135 : checked 24 31451135 = true := join 24 31451135 (by decide +kernel) v62902270 v62902271
theorem v15725567 : checked 23 15725567 = true := join 23 15725567 (by decide +kernel) v31451134 v31451135
theorem v7862783 : checked 22 7862783 = true := join 22 7862783 (by decide +kernel) v15725566 v15725567
theorem v3931391 : checked 21 3931391 = true := join 21 3931391 (by decide +kernel) v7862782 v7862783
theorem v1965695 : checked 20 1965695 = true := join 20 1965695 (by decide +kernel) v3931390 v3931391
theorem v982847 : checked 19 982847 = true := join 19 982847 (by decide +kernel) v1965694 v1965695
theorem v491423 : checked 18 491423 = true := join 18 491423 (by decide +kernel) v982846 v982847
theorem v245711 : checked 17 245711 = true := join 17 245711 (by decide +kernel) v491422 v491423
theorem v122855 : checked 16 122855 = true := join 16 122855 (by decide +kernel) v245710 v245711
theorem v61427 : checked 15 61427 = true := join 15 61427 (by decide +kernel) v122854 v122855
theorem v30713 : checked 14 30713 = true := join 14 30713 (by decide +kernel) v61426 v61427
theorem v15356 : checked 13 15356 = true := join 13 15356 (by decide +kernel) v30712 v30713
theorem v61428 : checked 15 61428 = true := by decide +kernel
theorem v122858 : checked 16 122858 = true := by decide +kernel
theorem v245718 : checked 17 245718 = true := by decide +kernel
theorem v491438 : checked 18 491438 = true := by decide +kernel
theorem v982878 : checked 19 982878 = true := by decide +kernel
theorem v1965758 : checked 20 1965758 = true := by decide +kernel
theorem v1965759 : checked 20 1965759 = true := by decide +kernel
theorem v982879 : checked 19 982879 = true := join 19 982879 (by decide +kernel) v1965758 v1965759
theorem v491439 : checked 18 491439 = true := join 18 491439 (by decide +kernel) v982878 v982879
theorem v245719 : checked 17 245719 = true := join 17 245719 (by decide +kernel) v491438 v491439
theorem v122859 : checked 16 122859 = true := join 16 122859 (by decide +kernel) v245718 v245719
theorem v61429 : checked 15 61429 = true := join 15 61429 (by decide +kernel) v122858 v122859
theorem v30714 : checked 14 30714 = true := join 14 30714 (by decide +kernel) v61428 v61429
theorem v122860 : checked 16 122860 = true := by decide +kernel
theorem v122861 : checked 16 122861 = true := by decide +kernel
theorem v61430 : checked 15 61430 = true := join 15 61430 (by decide +kernel) v122860 v122861
theorem v245724 : checked 17 245724 = true := by decide +kernel
theorem v491450 : checked 18 491450 = true := by decide +kernel
theorem v982902 : checked 19 982902 = true := by decide +kernel
theorem v982903 : checked 19 982903 = true := by decide +kernel
theorem v491451 : checked 18 491451 = true := join 18 491451 (by decide +kernel) v982902 v982903
theorem v245725 : checked 17 245725 = true := join 17 245725 (by decide +kernel) v491450 v491451
theorem v122862 : checked 16 122862 = true := join 16 122862 (by decide +kernel) v245724 v245725
theorem v245726 : checked 17 245726 = true := by decide +kernel
theorem v491454 : checked 18 491454 = true := by decide +kernel
theorem v982910 : checked 19 982910 = true := by decide +kernel
theorem v1965822 : checked 20 1965822 = true := by decide +kernel
theorem v3931646 : checked 21 3931646 = true := by decide +kernel
theorem v7863294 : checked 22 7863294 = true := by decide +kernel
theorem v15726590 : checked 23 15726590 = true := by decide +kernel
theorem v31453182 : checked 24 31453182 = true := by decide +kernel
theorem v62906366 : checked 25 62906366 = true := by decide +kernel
theorem v125812734 : checked 26 125812734 = true := by decide +kernel
theorem v251625470 : checked 27 251625470 = true := by decide +kernel
theorem v503250942 : checked 28 503250942 = true := by decide +kernel
theorem v1006501886 : checked 29 1006501886 = true := by decide +kernel
theorem v2013003774 : checked 30 2013003774 = true := by decide +kernel
theorem v4026007550 : checked 31 4026007550 = true := by decide +kernel
theorem v8052015102 : checked 32 8052015102 = true := by decide +kernel
theorem v16104030206 : checked 33 16104030206 = true := by decide +kernel
theorem v32208060414 : checked 34 32208060414 = true := by decide +kernel
theorem v64416120830 : checked 35 64416120830 = true := by decide +kernel
theorem v128832241662 : checked 36 128832241662 = true := by decide +kernel
theorem v257664483326 : checked 37 257664483326 = true := by decide +kernel
theorem v515328966654 : checked 38 515328966654 = true := by decide +kernel
theorem v1030657933310 : checked 39 1030657933310 = true := by decide +kernel
theorem v2061315866622 : checked 40 2061315866622 = true := by decide +kernel
theorem v4122631733246 : checked 41 4122631733246 = true := by decide +kernel
theorem v8245263466494 : checked 42 8245263466494 = true := by decide +kernel
theorem v16490526932990 : checked 43 16490526932990 = true := by decide +kernel
theorem v16490526932991 : checked 43 16490526932991 = true := by decide +kernel
theorem v8245263466495 : checked 42 8245263466495 = true := join 42 8245263466495 (by decide +kernel) v16490526932990 v16490526932991
theorem v4122631733247 : checked 41 4122631733247 = true := join 41 4122631733247 (by decide +kernel) v8245263466494 v8245263466495
theorem v2061315866623 : checked 40 2061315866623 = true := join 40 2061315866623 (by decide +kernel) v4122631733246 v4122631733247
theorem v1030657933311 : checked 39 1030657933311 = true := join 39 1030657933311 (by decide +kernel) v2061315866622 v2061315866623
theorem v515328966655 : checked 38 515328966655 = true := join 38 515328966655 (by decide +kernel) v1030657933310 v1030657933311
theorem v257664483327 : checked 37 257664483327 = true := join 37 257664483327 (by decide +kernel) v515328966654 v515328966655
theorem v128832241663 : checked 36 128832241663 = true := join 36 128832241663 (by decide +kernel) v257664483326 v257664483327
theorem v64416120831 : checked 35 64416120831 = true := join 35 64416120831 (by decide +kernel) v128832241662 v128832241663
theorem v32208060415 : checked 34 32208060415 = true := join 34 32208060415 (by decide +kernel) v64416120830 v64416120831
theorem v16104030207 : checked 33 16104030207 = true := join 33 16104030207 (by decide +kernel) v32208060414 v32208060415
theorem v8052015103 : checked 32 8052015103 = true := join 32 8052015103 (by decide +kernel) v16104030206 v16104030207
theorem v4026007551 : checked 31 4026007551 = true := join 31 4026007551 (by decide +kernel) v8052015102 v8052015103
theorem v2013003775 : checked 30 2013003775 = true := join 30 2013003775 (by decide +kernel) v4026007550 v4026007551
theorem v1006501887 : checked 29 1006501887 = true := join 29 1006501887 (by decide +kernel) v2013003774 v2013003775
theorem v503250943 : checked 28 503250943 = true := join 28 503250943 (by decide +kernel) v1006501886 v1006501887
theorem v251625471 : checked 27 251625471 = true := join 27 251625471 (by decide +kernel) v503250942 v503250943
theorem v125812735 : checked 26 125812735 = true := join 26 125812735 (by decide +kernel) v251625470 v251625471
theorem v62906367 : checked 25 62906367 = true := join 25 62906367 (by decide +kernel) v125812734 v125812735
theorem v31453183 : checked 24 31453183 = true := join 24 31453183 (by decide +kernel) v62906366 v62906367
theorem v15726591 : checked 23 15726591 = true := join 23 15726591 (by decide +kernel) v31453182 v31453183
theorem v7863295 : checked 22 7863295 = true := join 22 7863295 (by decide +kernel) v15726590 v15726591
theorem v3931647 : checked 21 3931647 = true := join 21 3931647 (by decide +kernel) v7863294 v7863295
theorem v1965823 : checked 20 1965823 = true := join 20 1965823 (by decide +kernel) v3931646 v3931647
theorem v982911 : checked 19 982911 = true := join 19 982911 (by decide +kernel) v1965822 v1965823
theorem v491455 : checked 18 491455 = true := join 18 491455 (by decide +kernel) v982910 v982911
theorem v245727 : checked 17 245727 = true := join 17 245727 (by decide +kernel) v491454 v491455
theorem v122863 : checked 16 122863 = true := join 16 122863 (by decide +kernel) v245726 v245727
theorem v61431 : checked 15 61431 = true := join 15 61431 (by decide +kernel) v122862 v122863
theorem v30715 : checked 14 30715 = true := join 14 30715 (by decide +kernel) v61430 v61431
theorem v15357 : checked 13 15357 = true := join 13 15357 (by decide +kernel) v30714 v30715
theorem v7678 : checked 12 7678 = true := join 12 7678 (by decide +kernel) v15356 v15357
theorem v61432 : checked 15 61432 = true := by decide +kernel
theorem v122866 : checked 16 122866 = true := by decide +kernel
theorem v245734 : checked 17 245734 = true := by decide +kernel
theorem v491470 : checked 18 491470 = true := by decide +kernel
theorem v982942 : checked 19 982942 = true := by decide +kernel
theorem v1965886 : checked 20 1965886 = true := by decide +kernel
theorem v3931774 : checked 21 3931774 = true := by decide +kernel
theorem v7863550 : checked 22 7863550 = true := by decide +kernel
theorem v15727102 : checked 23 15727102 = true := by decide +kernel
theorem v31454206 : checked 24 31454206 = true := by decide +kernel
theorem v62908414 : checked 25 62908414 = true := by decide +kernel
theorem v125816830 : checked 26 125816830 = true := by decide +kernel
theorem v251633662 : checked 27 251633662 = true := by decide +kernel
theorem v503267326 : checked 28 503267326 = true := by decide +kernel
theorem v1006534654 : checked 29 1006534654 = true := by decide +kernel
theorem v1006534655 : checked 29 1006534655 = true := by decide +kernel
theorem v503267327 : checked 28 503267327 = true := join 28 503267327 (by decide +kernel) v1006534654 v1006534655
theorem v251633663 : checked 27 251633663 = true := join 27 251633663 (by decide +kernel) v503267326 v503267327
theorem v125816831 : checked 26 125816831 = true := join 26 125816831 (by decide +kernel) v251633662 v251633663
theorem v62908415 : checked 25 62908415 = true := join 25 62908415 (by decide +kernel) v125816830 v125816831
theorem v31454207 : checked 24 31454207 = true := join 24 31454207 (by decide +kernel) v62908414 v62908415
theorem v15727103 : checked 23 15727103 = true := join 23 15727103 (by decide +kernel) v31454206 v31454207
theorem v7863551 : checked 22 7863551 = true := join 22 7863551 (by decide +kernel) v15727102 v15727103
theorem v3931775 : checked 21 3931775 = true := join 21 3931775 (by decide +kernel) v7863550 v7863551
theorem v1965887 : checked 20 1965887 = true := join 20 1965887 (by decide +kernel) v3931774 v3931775
theorem v982943 : checked 19 982943 = true := join 19 982943 (by decide +kernel) v1965886 v1965887
theorem v491471 : checked 18 491471 = true := join 18 491471 (by decide +kernel) v982942 v982943
theorem v245735 : checked 17 245735 = true := join 17 245735 (by decide +kernel) v491470 v491471
theorem v122867 : checked 16 122867 = true := join 16 122867 (by decide +kernel) v245734 v245735
theorem v61433 : checked 15 61433 = true := join 15 61433 (by decide +kernel) v122866 v122867
theorem v30716 : checked 14 30716 = true := join 14 30716 (by decide +kernel) v61432 v61433
theorem v122868 : checked 16 122868 = true := by decide +kernel
theorem v245738 : checked 17 245738 = true := by decide +kernel
theorem v491478 : checked 18 491478 = true := by decide +kernel
theorem v982958 : checked 19 982958 = true := by decide +kernel
theorem v1965918 : checked 20 1965918 = true := by decide +kernel
theorem v3931838 : checked 21 3931838 = true := by decide +kernel
theorem v7863678 : checked 22 7863678 = true := by decide +kernel
theorem v15727358 : checked 23 15727358 = true := by decide +kernel
theorem v31454718 : checked 24 31454718 = true := by decide +kernel
theorem v62909438 : checked 25 62909438 = true := by decide +kernel
theorem v125818878 : checked 26 125818878 = true := by decide +kernel
theorem v125818879 : checked 26 125818879 = true := by decide +kernel
theorem v62909439 : checked 25 62909439 = true := join 25 62909439 (by decide +kernel) v125818878 v125818879
theorem v31454719 : checked 24 31454719 = true := join 24 31454719 (by decide +kernel) v62909438 v62909439
theorem v15727359 : checked 23 15727359 = true := join 23 15727359 (by decide +kernel) v31454718 v31454719
theorem v7863679 : checked 22 7863679 = true := join 22 7863679 (by decide +kernel) v15727358 v15727359
theorem v3931839 : checked 21 3931839 = true := join 21 3931839 (by decide +kernel) v7863678 v7863679
theorem v1965919 : checked 20 1965919 = true := join 20 1965919 (by decide +kernel) v3931838 v3931839
theorem v982959 : checked 19 982959 = true := join 19 982959 (by decide +kernel) v1965918 v1965919
theorem v491479 : checked 18 491479 = true := join 18 491479 (by decide +kernel) v982958 v982959
theorem v245739 : checked 17 245739 = true := join 17 245739 (by decide +kernel) v491478 v491479
theorem v122869 : checked 16 122869 = true := join 16 122869 (by decide +kernel) v245738 v245739
theorem v61434 : checked 15 61434 = true := join 15 61434 (by decide +kernel) v122868 v122869

end Erdos789
