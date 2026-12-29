import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v30708 : checked 14 30708 = true := by decide +kernel
theorem v61418 : checked 15 61418 = true := by decide +kernel
theorem v122838 : checked 16 122838 = true := by decide +kernel
theorem v245678 : checked 17 245678 = true := by decide +kernel
theorem v491358 : checked 18 491358 = true := by decide +kernel
theorem v982718 : checked 19 982718 = true := by decide +kernel
theorem v1965438 : checked 20 1965438 = true := by decide +kernel
theorem v3930878 : checked 21 3930878 = true := by decide +kernel
theorem v7861758 : checked 22 7861758 = true := by decide +kernel
theorem v15723518 : checked 23 15723518 = true := by decide +kernel
theorem v31447038 : checked 24 31447038 = true := by decide +kernel
theorem v62894078 : checked 25 62894078 = true := by decide +kernel
theorem v125788158 : checked 26 125788158 = true := by decide +kernel
theorem v251576318 : checked 27 251576318 = true := by decide +kernel
theorem v503152638 : checked 28 503152638 = true := by decide +kernel
theorem v1006305278 : checked 29 1006305278 = true := by decide +kernel
theorem v2012610558 : checked 30 2012610558 = true := by decide +kernel
theorem v4025221118 : checked 31 4025221118 = true := by decide +kernel
theorem v4025221119 : checked 31 4025221119 = true := by decide +kernel
theorem v2012610559 : checked 30 2012610559 = true := join 30 2012610559 (by decide +kernel) v4025221118 v4025221119
theorem v1006305279 : checked 29 1006305279 = true := join 29 1006305279 (by decide +kernel) v2012610558 v2012610559
theorem v503152639 : checked 28 503152639 = true := join 28 503152639 (by decide +kernel) v1006305278 v1006305279
theorem v251576319 : checked 27 251576319 = true := join 27 251576319 (by decide +kernel) v503152638 v503152639
theorem v125788159 : checked 26 125788159 = true := join 26 125788159 (by decide +kernel) v251576318 v251576319
theorem v62894079 : checked 25 62894079 = true := join 25 62894079 (by decide +kernel) v125788158 v125788159
theorem v31447039 : checked 24 31447039 = true := join 24 31447039 (by decide +kernel) v62894078 v62894079
theorem v15723519 : checked 23 15723519 = true := join 23 15723519 (by decide +kernel) v31447038 v31447039
theorem v7861759 : checked 22 7861759 = true := join 22 7861759 (by decide +kernel) v15723518 v15723519
theorem v3930879 : checked 21 3930879 = true := join 21 3930879 (by decide +kernel) v7861758 v7861759
theorem v1965439 : checked 20 1965439 = true := join 20 1965439 (by decide +kernel) v3930878 v3930879
theorem v982719 : checked 19 982719 = true := join 19 982719 (by decide +kernel) v1965438 v1965439
theorem v491359 : checked 18 491359 = true := join 18 491359 (by decide +kernel) v982718 v982719
theorem v245679 : checked 17 245679 = true := join 17 245679 (by decide +kernel) v491358 v491359
theorem v122839 : checked 16 122839 = true := join 16 122839 (by decide +kernel) v245678 v245679
theorem v61419 : checked 15 61419 = true := join 15 61419 (by decide +kernel) v122838 v122839
theorem v30709 : checked 14 30709 = true := join 14 30709 (by decide +kernel) v61418 v61419
theorem v15354 : checked 13 15354 = true := join 13 15354 (by decide +kernel) v30708 v30709
theorem v61420 : checked 15 61420 = true := by decide +kernel
theorem v122842 : checked 16 122842 = true := by decide +kernel
theorem v245686 : checked 17 245686 = true := by decide +kernel
theorem v491374 : checked 18 491374 = true := by decide +kernel
theorem v982750 : checked 19 982750 = true := by decide +kernel
theorem v1965502 : checked 20 1965502 = true := by decide +kernel
theorem v3931006 : checked 21 3931006 = true := by decide +kernel
theorem v7862014 : checked 22 7862014 = true := by decide +kernel
theorem v15724030 : checked 23 15724030 = true := by decide +kernel
theorem v31448062 : checked 24 31448062 = true := by decide +kernel
theorem v62896126 : checked 25 62896126 = true := by decide +kernel
theorem v125792254 : checked 26 125792254 = true := by decide +kernel
theorem v125792255 : checked 26 125792255 = true := by decide +kernel
theorem v62896127 : checked 25 62896127 = true := join 25 62896127 (by decide +kernel) v125792254 v125792255
theorem v31448063 : checked 24 31448063 = true := join 24 31448063 (by decide +kernel) v62896126 v62896127
theorem v15724031 : checked 23 15724031 = true := join 23 15724031 (by decide +kernel) v31448062 v31448063
theorem v7862015 : checked 22 7862015 = true := join 22 7862015 (by decide +kernel) v15724030 v15724031
theorem v3931007 : checked 21 3931007 = true := join 21 3931007 (by decide +kernel) v7862014 v7862015
theorem v1965503 : checked 20 1965503 = true := join 20 1965503 (by decide +kernel) v3931006 v3931007
theorem v982751 : checked 19 982751 = true := join 19 982751 (by decide +kernel) v1965502 v1965503
theorem v491375 : checked 18 491375 = true := join 18 491375 (by decide +kernel) v982750 v982751
theorem v245687 : checked 17 245687 = true := join 17 245687 (by decide +kernel) v491374 v491375
theorem v122843 : checked 16 122843 = true := join 16 122843 (by decide +kernel) v245686 v245687
theorem v61421 : checked 15 61421 = true := join 15 61421 (by decide +kernel) v122842 v122843
theorem v30710 : checked 14 30710 = true := join 14 30710 (by decide +kernel) v61420 v61421
theorem v122844 : checked 16 122844 = true := by decide +kernel
theorem v245690 : checked 17 245690 = true := by decide +kernel
theorem v491382 : checked 18 491382 = true := by decide +kernel
theorem v982766 : checked 19 982766 = true := by decide +kernel
theorem v1965534 : checked 20 1965534 = true := by decide +kernel
theorem v3931070 : checked 21 3931070 = true := by decide +kernel
theorem v7862142 : checked 22 7862142 = true := by decide +kernel
theorem v15724286 : checked 23 15724286 = true := by decide +kernel
theorem v15724287 : checked 23 15724287 = true := by decide +kernel
theorem v7862143 : checked 22 7862143 = true := join 22 7862143 (by decide +kernel) v15724286 v15724287
theorem v3931071 : checked 21 3931071 = true := join 21 3931071 (by decide +kernel) v7862142 v7862143
theorem v1965535 : checked 20 1965535 = true := join 20 1965535 (by decide +kernel) v3931070 v3931071
theorem v982767 : checked 19 982767 = true := join 19 982767 (by decide +kernel) v1965534 v1965535
theorem v491383 : checked 18 491383 = true := join 18 491383 (by decide +kernel) v982766 v982767
theorem v245691 : checked 17 245691 = true := join 17 245691 (by decide +kernel) v491382 v491383
theorem v122845 : checked 16 122845 = true := join 16 122845 (by decide +kernel) v245690 v245691
theorem v61422 : checked 15 61422 = true := join 15 61422 (by decide +kernel) v122844 v122845
theorem v245692 : checked 17 245692 = true := by decide +kernel
theorem v491386 : checked 18 491386 = true := by decide +kernel
theorem v982774 : checked 19 982774 = true := by decide +kernel
theorem v1965550 : checked 20 1965550 = true := by decide +kernel
theorem v3931102 : checked 21 3931102 = true := by decide +kernel
theorem v7862206 : checked 22 7862206 = true := by decide +kernel
theorem v15724414 : checked 23 15724414 = true := by decide +kernel
theorem v15724415 : checked 23 15724415 = true := by decide +kernel
theorem v7862207 : checked 22 7862207 = true := join 22 7862207 (by decide +kernel) v15724414 v15724415
theorem v3931103 : checked 21 3931103 = true := join 21 3931103 (by decide +kernel) v7862206 v7862207
theorem v1965551 : checked 20 1965551 = true := join 20 1965551 (by decide +kernel) v3931102 v3931103
theorem v982775 : checked 19 982775 = true := join 19 982775 (by decide +kernel) v1965550 v1965551
theorem v491387 : checked 18 491387 = true := join 18 491387 (by decide +kernel) v982774 v982775
theorem v245693 : checked 17 245693 = true := join 17 245693 (by decide +kernel) v491386 v491387
theorem v122846 : checked 16 122846 = true := join 16 122846 (by decide +kernel) v245692 v245693
theorem v491388 : checked 18 491388 = true := by decide +kernel
theorem v982778 : checked 19 982778 = true := by decide +kernel
theorem v1965558 : checked 20 1965558 = true := by decide +kernel
theorem v3931118 : checked 21 3931118 = true := by decide +kernel
theorem v7862238 : checked 22 7862238 = true := by decide +kernel
theorem v15724478 : checked 23 15724478 = true := by decide +kernel
theorem v31448958 : checked 24 31448958 = true := by decide +kernel
theorem v62897918 : checked 25 62897918 = true := by decide +kernel
theorem v125795838 : checked 26 125795838 = true := by decide +kernel
theorem v251591678 : checked 27 251591678 = true := by decide +kernel
theorem v503183358 : checked 28 503183358 = true := by decide +kernel
theorem v503183359 : checked 28 503183359 = true := by decide +kernel
theorem v251591679 : checked 27 251591679 = true := join 27 251591679 (by decide +kernel) v503183358 v503183359
theorem v125795839 : checked 26 125795839 = true := join 26 125795839 (by decide +kernel) v251591678 v251591679
theorem v62897919 : checked 25 62897919 = true := join 25 62897919 (by decide +kernel) v125795838 v125795839
theorem v31448959 : checked 24 31448959 = true := join 24 31448959 (by decide +kernel) v62897918 v62897919
theorem v15724479 : checked 23 15724479 = true := join 23 15724479 (by decide +kernel) v31448958 v31448959
theorem v7862239 : checked 22 7862239 = true := join 22 7862239 (by decide +kernel) v15724478 v15724479
theorem v3931119 : checked 21 3931119 = true := join 21 3931119 (by decide +kernel) v7862238 v7862239
theorem v1965559 : checked 20 1965559 = true := join 20 1965559 (by decide +kernel) v3931118 v3931119
theorem v982779 : checked 19 982779 = true := join 19 982779 (by decide +kernel) v1965558 v1965559
theorem v491389 : checked 18 491389 = true := join 18 491389 (by decide +kernel) v982778 v982779
theorem v245694 : checked 17 245694 = true := join 17 245694 (by decide +kernel) v491388 v491389
theorem v982780 : checked 19 982780 = true := by decide +kernel
theorem v1965562 : checked 20 1965562 = true := by decide +kernel
theorem v3931126 : checked 21 3931126 = true := by decide +kernel
theorem v7862254 : checked 22 7862254 = true := by decide +kernel
theorem v7862255 : checked 22 7862255 = true := by decide +kernel
theorem v3931127 : checked 21 3931127 = true := join 21 3931127 (by decide +kernel) v7862254 v7862255
theorem v1965563 : checked 20 1965563 = true := join 20 1965563 (by decide +kernel) v3931126 v3931127
theorem v982781 : checked 19 982781 = true := join 19 982781 (by decide +kernel) v1965562 v1965563
theorem v491390 : checked 18 491390 = true := join 18 491390 (by decide +kernel) v982780 v982781
theorem v1965564 : checked 20 1965564 = true := by decide +kernel
theorem v3931130 : checked 21 3931130 = true := by decide +kernel
theorem v7862262 : checked 22 7862262 = true := by decide +kernel
theorem v15724526 : checked 23 15724526 = true := by decide +kernel
theorem v31449054 : checked 24 31449054 = true := by decide +kernel
theorem v62898110 : checked 25 62898110 = true := by decide +kernel
theorem v125796222 : checked 26 125796222 = true := by decide +kernel
theorem v125796223 : checked 26 125796223 = true := by decide +kernel
theorem v62898111 : checked 25 62898111 = true := join 25 62898111 (by decide +kernel) v125796222 v125796223
theorem v31449055 : checked 24 31449055 = true := join 24 31449055 (by decide +kernel) v62898110 v62898111
theorem v15724527 : checked 23 15724527 = true := join 23 15724527 (by decide +kernel) v31449054 v31449055
theorem v7862263 : checked 22 7862263 = true := join 22 7862263 (by decide +kernel) v15724526 v15724527
theorem v3931131 : checked 21 3931131 = true := join 21 3931131 (by decide +kernel) v7862262 v7862263
theorem v1965565 : checked 20 1965565 = true := join 20 1965565 (by decide +kernel) v3931130 v3931131
theorem v982782 : checked 19 982782 = true := join 19 982782 (by decide +kernel) v1965564 v1965565
theorem v3931132 : checked 21 3931132 = true := by decide +kernel
theorem v7862266 : checked 22 7862266 = true := by decide +kernel
theorem v7862267 : checked 22 7862267 = true := by decide +kernel
theorem v3931133 : checked 21 3931133 = true := join 21 3931133 (by decide +kernel) v7862266 v7862267
theorem v1965566 : checked 20 1965566 = true := join 20 1965566 (by decide +kernel) v3931132 v3931133
theorem v7862268 : checked 22 7862268 = true := by decide +kernel
theorem v15724538 : checked 23 15724538 = true := by decide +kernel
theorem v31449078 : checked 24 31449078 = true := by decide +kernel
theorem v62898158 : checked 25 62898158 = true := by decide +kernel
theorem v62898159 : checked 25 62898159 = true := by decide +kernel
theorem v31449079 : checked 24 31449079 = true := join 24 31449079 (by decide +kernel) v62898158 v62898159
theorem v15724539 : checked 23 15724539 = true := join 23 15724539 (by decide +kernel) v31449078 v31449079
theorem v7862269 : checked 22 7862269 = true := join 22 7862269 (by decide +kernel) v15724538 v15724539
theorem v3931134 : checked 21 3931134 = true := join 21 3931134 (by decide +kernel) v7862268 v7862269
theorem v15724540 : checked 23 15724540 = true := by decide +kernel
theorem v31449082 : checked 24 31449082 = true := by decide +kernel
theorem v62898166 : checked 25 62898166 = true := by decide +kernel
theorem v125796334 : checked 26 125796334 = true := by decide +kernel
theorem v251592670 : checked 27 251592670 = true := by decide +kernel
theorem v503185342 : checked 28 503185342 = true := by decide +kernel
theorem v1006370686 : checked 29 1006370686 = true := by decide +kernel
theorem v2012741374 : checked 30 2012741374 = true := by decide +kernel
theorem v2012741375 : checked 30 2012741375 = true := by decide +kernel
theorem v1006370687 : checked 29 1006370687 = true := join 29 1006370687 (by decide +kernel) v2012741374 v2012741375
theorem v503185343 : checked 28 503185343 = true := join 28 503185343 (by decide +kernel) v1006370686 v1006370687
theorem v251592671 : checked 27 251592671 = true := join 27 251592671 (by decide +kernel) v503185342 v503185343
theorem v125796335 : checked 26 125796335 = true := join 26 125796335 (by decide +kernel) v251592670 v251592671
theorem v62898167 : checked 25 62898167 = true := join 25 62898167 (by decide +kernel) v125796334 v125796335
theorem v31449083 : checked 24 31449083 = true := join 24 31449083 (by decide +kernel) v62898166 v62898167
theorem v15724541 : checked 23 15724541 = true := join 23 15724541 (by decide +kernel) v31449082 v31449083
theorem v7862270 : checked 22 7862270 = true := join 22 7862270 (by decide +kernel) v15724540 v15724541
theorem v31449084 : checked 24 31449084 = true := by decide +kernel
theorem v62898170 : checked 25 62898170 = true := by decide +kernel
theorem v125796342 : checked 26 125796342 = true := by decide +kernel
theorem v125796343 : checked 26 125796343 = true := by decide +kernel
theorem v62898171 : checked 25 62898171 = true := join 25 62898171 (by decide +kernel) v125796342 v125796343
theorem v31449085 : checked 24 31449085 = true := join 24 31449085 (by decide +kernel) v62898170 v62898171
theorem v15724542 : checked 23 15724542 = true := join 23 15724542 (by decide +kernel) v31449084 v31449085
theorem v31449086 : checked 24 31449086 = true := by decide +kernel
theorem v125796348 : checked 26 125796348 = true := by decide +kernel
theorem v125796349 : checked 26 125796349 = true := by decide +kernel
theorem v62898174 : checked 25 62898174 = true := join 25 62898174 (by decide +kernel) v125796348 v125796349
theorem v251592700 : checked 27 251592700 = true := by decide +kernel
theorem v503185402 : checked 28 503185402 = true := by decide +kernel
theorem v503185403 : checked 28 503185403 = true := by decide +kernel
theorem v251592701 : checked 27 251592701 = true := join 27 251592701 (by decide +kernel) v503185402 v503185403
theorem v125796350 : checked 26 125796350 = true := join 26 125796350 (by decide +kernel) v251592700 v251592701
theorem v503185404 : checked 28 503185404 = true := by decide +kernel
theorem v1006370810 : checked 29 1006370810 = true := by decide +kernel
theorem v2012741622 : checked 30 2012741622 = true := by decide +kernel
theorem v4025483246 : checked 31 4025483246 = true := by decide +kernel
theorem v4025483247 : checked 31 4025483247 = true := by decide +kernel
theorem v2012741623 : checked 30 2012741623 = true := join 30 2012741623 (by decide +kernel) v4025483246 v4025483247
theorem v1006370811 : checked 29 1006370811 = true := join 29 1006370811 (by decide +kernel) v2012741622 v2012741623
theorem v503185405 : checked 28 503185405 = true := join 28 503185405 (by decide +kernel) v1006370810 v1006370811
theorem v251592702 : checked 27 251592702 = true := join 27 251592702 (by decide +kernel) v503185404 v503185405
theorem v503185406 : checked 28 503185406 = true := by decide +kernel
theorem v1006370814 : checked 29 1006370814 = true := by decide +kernel
theorem v2012741630 : checked 30 2012741630 = true := by decide +kernel
theorem v4025483262 : checked 31 4025483262 = true := by decide +kernel
theorem v8050966526 : checked 32 8050966526 = true := by decide +kernel
theorem v16101933054 : checked 33 16101933054 = true := by decide +kernel
theorem v32203866110 : checked 34 32203866110 = true := by decide +kernel
theorem v64407732222 : checked 35 64407732222 = true := by decide +kernel
theorem v128815464446 : checked 36 128815464446 = true := by decide +kernel
theorem v257630928894 : checked 37 257630928894 = true := by decide +kernel
theorem v515261857790 : checked 38 515261857790 = true := by decide +kernel
theorem v1030523715582 : checked 39 1030523715582 = true := by decide +kernel
theorem v2061047431166 : checked 40 2061047431166 = true := by decide +kernel
theorem v4122094862334 : checked 41 4122094862334 = true := by decide +kernel
theorem v8244189724670 : checked 42 8244189724670 = true := by decide +kernel
theorem v16488379449342 : checked 43 16488379449342 = true := by decide +kernel
theorem v32976758898686 : checked 44 32976758898686 = true := by decide +kernel
theorem v65953517797374 : checked 45 65953517797374 = true := by decide +kernel
theorem v131907035594750 : checked 46 131907035594750 = true := by decide +kernel
theorem v263814071189502 : checked 47 263814071189502 = true := by decide +kernel
theorem v263814071189503 : checked 47 263814071189503 = true := by decide +kernel
theorem v131907035594751 : checked 46 131907035594751 = true := join 46 131907035594751 (by decide +kernel) v263814071189502 v263814071189503
theorem v65953517797375 : checked 45 65953517797375 = true := join 45 65953517797375 (by decide +kernel) v131907035594750 v131907035594751
theorem v32976758898687 : checked 44 32976758898687 = true := join 44 32976758898687 (by decide +kernel) v65953517797374 v65953517797375
theorem v16488379449343 : checked 43 16488379449343 = true := join 43 16488379449343 (by decide +kernel) v32976758898686 v32976758898687
theorem v8244189724671 : checked 42 8244189724671 = true := join 42 8244189724671 (by decide +kernel) v16488379449342 v16488379449343
theorem v4122094862335 : checked 41 4122094862335 = true := join 41 4122094862335 (by decide +kernel) v8244189724670 v8244189724671
theorem v2061047431167 : checked 40 2061047431167 = true := join 40 2061047431167 (by decide +kernel) v4122094862334 v4122094862335
theorem v1030523715583 : checked 39 1030523715583 = true := join 39 1030523715583 (by decide +kernel) v2061047431166 v2061047431167
theorem v515261857791 : checked 38 515261857791 = true := join 38 515261857791 (by decide +kernel) v1030523715582 v1030523715583
theorem v257630928895 : checked 37 257630928895 = true := join 37 257630928895 (by decide +kernel) v515261857790 v515261857791
theorem v128815464447 : checked 36 128815464447 = true := join 36 128815464447 (by decide +kernel) v257630928894 v257630928895
theorem v64407732223 : checked 35 64407732223 = true := join 35 64407732223 (by decide +kernel) v128815464446 v128815464447
theorem v32203866111 : checked 34 32203866111 = true := join 34 32203866111 (by decide +kernel) v64407732222 v64407732223
theorem v16101933055 : checked 33 16101933055 = true := join 33 16101933055 (by decide +kernel) v32203866110 v32203866111
theorem v8050966527 : checked 32 8050966527 = true := join 32 8050966527 (by decide +kernel) v16101933054 v16101933055
theorem v4025483263 : checked 31 4025483263 = true := join 31 4025483263 (by decide +kernel) v8050966526 v8050966527
theorem v2012741631 : checked 30 2012741631 = true := join 30 2012741631 (by decide +kernel) v4025483262 v4025483263
theorem v1006370815 : checked 29 1006370815 = true := join 29 1006370815 (by decide +kernel) v2012741630 v2012741631
theorem v503185407 : checked 28 503185407 = true := join 28 503185407 (by decide +kernel) v1006370814 v1006370815
theorem v251592703 : checked 27 251592703 = true := join 27 251592703 (by decide +kernel) v503185406 v503185407
theorem v125796351 : checked 26 125796351 = true := join 26 125796351 (by decide +kernel) v251592702 v251592703
theorem v62898175 : checked 25 62898175 = true := join 25 62898175 (by decide +kernel) v125796350 v125796351
theorem v31449087 : checked 24 31449087 = true := join 24 31449087 (by decide +kernel) v62898174 v62898175
theorem v15724543 : checked 23 15724543 = true := join 23 15724543 (by decide +kernel) v31449086 v31449087
theorem v7862271 : checked 22 7862271 = true := join 22 7862271 (by decide +kernel) v15724542 v15724543
theorem v3931135 : checked 21 3931135 = true := join 21 3931135 (by decide +kernel) v7862270 v7862271
theorem v1965567 : checked 20 1965567 = true := join 20 1965567 (by decide +kernel) v3931134 v3931135
theorem v982783 : checked 19 982783 = true := join 19 982783 (by decide +kernel) v1965566 v1965567
theorem v491391 : checked 18 491391 = true := join 18 491391 (by decide +kernel) v982782 v982783
theorem v245695 : checked 17 245695 = true := join 17 245695 (by decide +kernel) v491390 v491391
theorem v122847 : checked 16 122847 = true := join 16 122847 (by decide +kernel) v245694 v245695
theorem v61423 : checked 15 61423 = true := join 15 61423 (by decide +kernel) v122846 v122847
theorem v30711 : checked 14 30711 = true := join 14 30711 (by decide +kernel) v61422 v61423
theorem v15355 : checked 13 15355 = true := join 13 15355 (by decide +kernel) v30710 v30711
theorem v7677 : checked 12 7677 = true := join 12 7677 (by decide +kernel) v15354 v15355

end Erdos789
