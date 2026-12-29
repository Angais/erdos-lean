import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v8 : checked 3 8 = true := by decide +kernel
theorem v36 : checked 5 36 = true := by decide +kernel
theorem v37 : checked 5 37 = true := by decide +kernel
theorem v18 : checked 4 18 = true := join 4 18 (by decide +kernel) v36 v37
theorem v38 : checked 5 38 = true := by decide +kernel
theorem v78 : checked 6 78 = true := by decide +kernel
theorem v158 : checked 7 158 = true := by decide +kernel
theorem v318 : checked 8 318 = true := by decide +kernel
theorem v638 : checked 9 638 = true := by decide +kernel
theorem v1278 : checked 10 1278 = true := by decide +kernel
theorem v2558 : checked 11 2558 = true := by decide +kernel
theorem v5118 : checked 12 5118 = true := by decide +kernel
theorem v10238 : checked 13 10238 = true := by decide +kernel
theorem v20478 : checked 14 20478 = true := by decide +kernel
theorem v40958 : checked 15 40958 = true := by decide +kernel
theorem v81918 : checked 16 81918 = true := by decide +kernel
theorem v163838 : checked 17 163838 = true := by decide +kernel
theorem v327678 : checked 18 327678 = true := by decide +kernel
theorem v655358 : checked 19 655358 = true := by decide +kernel
theorem v1310718 : checked 20 1310718 = true := by decide +kernel
theorem v2621438 : checked 21 2621438 = true := by decide +kernel
theorem v5242878 : checked 22 5242878 = true := by decide +kernel
theorem v10485758 : checked 23 10485758 = true := by decide +kernel
theorem v20971518 : checked 24 20971518 = true := by decide +kernel
theorem v41943038 : checked 25 41943038 = true := by decide +kernel
theorem v83886078 : checked 26 83886078 = true := by decide +kernel
theorem v167772158 : checked 27 167772158 = true := by decide +kernel
theorem v167772159 : checked 27 167772159 = true := by decide +kernel
theorem v83886079 : checked 26 83886079 = true := join 26 83886079 (by decide +kernel) v167772158 v167772159
theorem v41943039 : checked 25 41943039 = true := join 25 41943039 (by decide +kernel) v83886078 v83886079
theorem v20971519 : checked 24 20971519 = true := join 24 20971519 (by decide +kernel) v41943038 v41943039
theorem v10485759 : checked 23 10485759 = true := join 23 10485759 (by decide +kernel) v20971518 v20971519
theorem v5242879 : checked 22 5242879 = true := join 22 5242879 (by decide +kernel) v10485758 v10485759
theorem v2621439 : checked 21 2621439 = true := join 21 2621439 (by decide +kernel) v5242878 v5242879
theorem v1310719 : checked 20 1310719 = true := join 20 1310719 (by decide +kernel) v2621438 v2621439
theorem v655359 : checked 19 655359 = true := join 19 655359 (by decide +kernel) v1310718 v1310719
theorem v327679 : checked 18 327679 = true := join 18 327679 (by decide +kernel) v655358 v655359
theorem v163839 : checked 17 163839 = true := join 17 163839 (by decide +kernel) v327678 v327679
theorem v81919 : checked 16 81919 = true := join 16 81919 (by decide +kernel) v163838 v163839
theorem v40959 : checked 15 40959 = true := join 15 40959 (by decide +kernel) v81918 v81919
theorem v20479 : checked 14 20479 = true := join 14 20479 (by decide +kernel) v40958 v40959
theorem v10239 : checked 13 10239 = true := join 13 10239 (by decide +kernel) v20478 v20479
theorem v5119 : checked 12 5119 = true := join 12 5119 (by decide +kernel) v10238 v10239
theorem v2559 : checked 11 2559 = true := join 11 2559 (by decide +kernel) v5118 v5119
theorem v1279 : checked 10 1279 = true := join 10 1279 (by decide +kernel) v2558 v2559
theorem v639 : checked 9 639 = true := join 9 639 (by decide +kernel) v1278 v1279
theorem v319 : checked 8 319 = true := join 8 319 (by decide +kernel) v638 v639
theorem v159 : checked 7 159 = true := join 7 159 (by decide +kernel) v318 v319
theorem v79 : checked 6 79 = true := join 6 79 (by decide +kernel) v158 v159
theorem v39 : checked 5 39 = true := join 5 39 (by decide +kernel) v78 v79
theorem v19 : checked 4 19 = true := join 4 19 (by decide +kernel) v38 v39
theorem v9 : checked 3 9 = true := join 3 9 (by decide +kernel) v18 v19
theorem v4 : checked 2 4 = true := join 2 4 (by decide +kernel) v8 v9
theorem v40 : checked 5 40 = true := by decide +kernel
theorem v82 : checked 6 82 = true := by decide +kernel
theorem v166 : checked 7 166 = true := by decide +kernel
theorem v334 : checked 8 334 = true := by decide +kernel
theorem v670 : checked 9 670 = true := by decide +kernel
theorem v1342 : checked 10 1342 = true := by decide +kernel
theorem v2686 : checked 11 2686 = true := by decide +kernel
theorem v5374 : checked 12 5374 = true := by decide +kernel
theorem v5375 : checked 12 5375 = true := by decide +kernel
theorem v2687 : checked 11 2687 = true := join 11 2687 (by decide +kernel) v5374 v5375
theorem v1343 : checked 10 1343 = true := join 10 1343 (by decide +kernel) v2686 v2687
theorem v671 : checked 9 671 = true := join 9 671 (by decide +kernel) v1342 v1343
theorem v335 : checked 8 335 = true := join 8 335 (by decide +kernel) v670 v671
theorem v167 : checked 7 167 = true := join 7 167 (by decide +kernel) v334 v335
theorem v83 : checked 6 83 = true := join 6 83 (by decide +kernel) v166 v167
theorem v41 : checked 5 41 = true := join 5 41 (by decide +kernel) v82 v83
theorem v20 : checked 4 20 = true := join 4 20 (by decide +kernel) v40 v41
theorem v42 : checked 5 42 = true := by decide +kernel
theorem v86 : checked 6 86 = true := by decide +kernel
theorem v174 : checked 7 174 = true := by decide +kernel
theorem v350 : checked 8 350 = true := by decide +kernel
theorem v702 : checked 9 702 = true := by decide +kernel
theorem v1406 : checked 10 1406 = true := by decide +kernel
theorem v2814 : checked 11 2814 = true := by decide +kernel
theorem v5630 : checked 12 5630 = true := by decide +kernel
theorem v11262 : checked 13 11262 = true := by decide +kernel
theorem v22526 : checked 14 22526 = true := by decide +kernel
theorem v45054 : checked 15 45054 = true := by decide +kernel
theorem v90110 : checked 16 90110 = true := by decide +kernel
theorem v180222 : checked 17 180222 = true := by decide +kernel
theorem v360446 : checked 18 360446 = true := by decide +kernel
theorem v720894 : checked 19 720894 = true := by decide +kernel
theorem v1441790 : checked 20 1441790 = true := by decide +kernel
theorem v2883582 : checked 21 2883582 = true := by decide +kernel
theorem v5767166 : checked 22 5767166 = true := by decide +kernel
theorem v11534334 : checked 23 11534334 = true := by decide +kernel
theorem v23068670 : checked 24 23068670 = true := by decide +kernel
theorem v46137342 : checked 25 46137342 = true := by decide +kernel
theorem v92274686 : checked 26 92274686 = true := by decide +kernel
theorem v92274687 : checked 26 92274687 = true := by decide +kernel
theorem v46137343 : checked 25 46137343 = true := join 25 46137343 (by decide +kernel) v92274686 v92274687
theorem v23068671 : checked 24 23068671 = true := join 24 23068671 (by decide +kernel) v46137342 v46137343
theorem v11534335 : checked 23 11534335 = true := join 23 11534335 (by decide +kernel) v23068670 v23068671
theorem v5767167 : checked 22 5767167 = true := join 22 5767167 (by decide +kernel) v11534334 v11534335
theorem v2883583 : checked 21 2883583 = true := join 21 2883583 (by decide +kernel) v5767166 v5767167
theorem v1441791 : checked 20 1441791 = true := join 20 1441791 (by decide +kernel) v2883582 v2883583
theorem v720895 : checked 19 720895 = true := join 19 720895 (by decide +kernel) v1441790 v1441791
theorem v360447 : checked 18 360447 = true := join 18 360447 (by decide +kernel) v720894 v720895
theorem v180223 : checked 17 180223 = true := join 17 180223 (by decide +kernel) v360446 v360447
theorem v90111 : checked 16 90111 = true := join 16 90111 (by decide +kernel) v180222 v180223
theorem v45055 : checked 15 45055 = true := join 15 45055 (by decide +kernel) v90110 v90111
theorem v22527 : checked 14 22527 = true := join 14 22527 (by decide +kernel) v45054 v45055
theorem v11263 : checked 13 11263 = true := join 13 11263 (by decide +kernel) v22526 v22527
theorem v5631 : checked 12 5631 = true := join 12 5631 (by decide +kernel) v11262 v11263
theorem v2815 : checked 11 2815 = true := join 11 2815 (by decide +kernel) v5630 v5631
theorem v1407 : checked 10 1407 = true := join 10 1407 (by decide +kernel) v2814 v2815
theorem v703 : checked 9 703 = true := join 9 703 (by decide +kernel) v1406 v1407
theorem v351 : checked 8 351 = true := join 8 351 (by decide +kernel) v702 v703
theorem v175 : checked 7 175 = true := join 7 175 (by decide +kernel) v350 v351
theorem v87 : checked 6 87 = true := join 6 87 (by decide +kernel) v174 v175
theorem v43 : checked 5 43 = true := join 5 43 (by decide +kernel) v86 v87
theorem v21 : checked 4 21 = true := join 4 21 (by decide +kernel) v42 v43
theorem v10 : checked 3 10 = true := join 3 10 (by decide +kernel) v20 v21
theorem v44 : checked 5 44 = true := by decide +kernel
theorem v180 : checked 7 180 = true := by decide +kernel
theorem v362 : checked 8 362 = true := by decide +kernel
theorem v726 : checked 9 726 = true := by decide +kernel
theorem v727 : checked 9 727 = true := by decide +kernel
theorem v363 : checked 8 363 = true := join 8 363 (by decide +kernel) v726 v727
theorem v181 : checked 7 181 = true := join 7 181 (by decide +kernel) v362 v363
theorem v90 : checked 6 90 = true := join 6 90 (by decide +kernel) v180 v181
theorem v182 : checked 7 182 = true := by decide +kernel
theorem v366 : checked 8 366 = true := by decide +kernel
theorem v734 : checked 9 734 = true := by decide +kernel
theorem v1470 : checked 10 1470 = true := by decide +kernel
theorem v2942 : checked 11 2942 = true := by decide +kernel
theorem v5886 : checked 12 5886 = true := by decide +kernel
theorem v11774 : checked 13 11774 = true := by decide +kernel
theorem v23550 : checked 14 23550 = true := by decide +kernel
theorem v47102 : checked 15 47102 = true := by decide +kernel
theorem v94206 : checked 16 94206 = true := by decide +kernel
theorem v188414 : checked 17 188414 = true := by decide +kernel
theorem v376830 : checked 18 376830 = true := by decide +kernel
theorem v753662 : checked 19 753662 = true := by decide +kernel
theorem v1507326 : checked 20 1507326 = true := by decide +kernel
theorem v3014654 : checked 21 3014654 = true := by decide +kernel
theorem v6029310 : checked 22 6029310 = true := by decide +kernel
theorem v12058622 : checked 23 12058622 = true := by decide +kernel
theorem v24117246 : checked 24 24117246 = true := by decide +kernel
theorem v48234494 : checked 25 48234494 = true := by decide +kernel
theorem v96468990 : checked 26 96468990 = true := by decide +kernel
theorem v192937982 : checked 27 192937982 = true := by decide +kernel
theorem v192937983 : checked 27 192937983 = true := by decide +kernel
theorem v96468991 : checked 26 96468991 = true := join 26 96468991 (by decide +kernel) v192937982 v192937983
theorem v48234495 : checked 25 48234495 = true := join 25 48234495 (by decide +kernel) v96468990 v96468991
theorem v24117247 : checked 24 24117247 = true := join 24 24117247 (by decide +kernel) v48234494 v48234495
theorem v12058623 : checked 23 12058623 = true := join 23 12058623 (by decide +kernel) v24117246 v24117247
theorem v6029311 : checked 22 6029311 = true := join 22 6029311 (by decide +kernel) v12058622 v12058623
theorem v3014655 : checked 21 3014655 = true := join 21 3014655 (by decide +kernel) v6029310 v6029311
theorem v1507327 : checked 20 1507327 = true := join 20 1507327 (by decide +kernel) v3014654 v3014655
theorem v753663 : checked 19 753663 = true := join 19 753663 (by decide +kernel) v1507326 v1507327
theorem v376831 : checked 18 376831 = true := join 18 376831 (by decide +kernel) v753662 v753663
theorem v188415 : checked 17 188415 = true := join 17 188415 (by decide +kernel) v376830 v376831
theorem v94207 : checked 16 94207 = true := join 16 94207 (by decide +kernel) v188414 v188415
theorem v47103 : checked 15 47103 = true := join 15 47103 (by decide +kernel) v94206 v94207
theorem v23551 : checked 14 23551 = true := join 14 23551 (by decide +kernel) v47102 v47103
theorem v11775 : checked 13 11775 = true := join 13 11775 (by decide +kernel) v23550 v23551
theorem v5887 : checked 12 5887 = true := join 12 5887 (by decide +kernel) v11774 v11775
theorem v2943 : checked 11 2943 = true := join 11 2943 (by decide +kernel) v5886 v5887
theorem v1471 : checked 10 1471 = true := join 10 1471 (by decide +kernel) v2942 v2943
theorem v735 : checked 9 735 = true := join 9 735 (by decide +kernel) v1470 v1471
theorem v367 : checked 8 367 = true := join 8 367 (by decide +kernel) v734 v735
theorem v183 : checked 7 183 = true := join 7 183 (by decide +kernel) v366 v367
theorem v91 : checked 6 91 = true := join 6 91 (by decide +kernel) v182 v183
theorem v45 : checked 5 45 = true := join 5 45 (by decide +kernel) v90 v91
theorem v22 : checked 4 22 = true := join 4 22 (by decide +kernel) v44 v45
theorem v92 : checked 6 92 = true := by decide +kernel
theorem v186 : checked 7 186 = true := by decide +kernel
theorem v374 : checked 8 374 = true := by decide +kernel
theorem v750 : checked 9 750 = true := by decide +kernel
theorem v1502 : checked 10 1502 = true := by decide +kernel
theorem v3006 : checked 11 3006 = true := by decide +kernel
theorem v6014 : checked 12 6014 = true := by decide +kernel
theorem v12030 : checked 13 12030 = true := by decide +kernel
theorem v24062 : checked 14 24062 = true := by decide +kernel
theorem v48126 : checked 15 48126 = true := by decide +kernel
theorem v96254 : checked 16 96254 = true := by decide +kernel
theorem v192510 : checked 17 192510 = true := by decide +kernel
theorem v385022 : checked 18 385022 = true := by decide +kernel
theorem v770046 : checked 19 770046 = true := by decide +kernel
theorem v1540094 : checked 20 1540094 = true := by decide +kernel
theorem v3080190 : checked 21 3080190 = true := by decide +kernel
theorem v6160382 : checked 22 6160382 = true := by decide +kernel
theorem v12320766 : checked 23 12320766 = true := by decide +kernel
theorem v24641534 : checked 24 24641534 = true := by decide +kernel
theorem v24641535 : checked 24 24641535 = true := by decide +kernel
theorem v12320767 : checked 23 12320767 = true := join 23 12320767 (by decide +kernel) v24641534 v24641535
theorem v6160383 : checked 22 6160383 = true := join 22 6160383 (by decide +kernel) v12320766 v12320767
theorem v3080191 : checked 21 3080191 = true := join 21 3080191 (by decide +kernel) v6160382 v6160383
theorem v1540095 : checked 20 1540095 = true := join 20 1540095 (by decide +kernel) v3080190 v3080191
theorem v770047 : checked 19 770047 = true := join 19 770047 (by decide +kernel) v1540094 v1540095
theorem v385023 : checked 18 385023 = true := join 18 385023 (by decide +kernel) v770046 v770047
theorem v192511 : checked 17 192511 = true := join 17 192511 (by decide +kernel) v385022 v385023
theorem v96255 : checked 16 96255 = true := join 16 96255 (by decide +kernel) v192510 v192511
theorem v48127 : checked 15 48127 = true := join 15 48127 (by decide +kernel) v96254 v96255
theorem v24063 : checked 14 24063 = true := join 14 24063 (by decide +kernel) v48126 v48127
theorem v12031 : checked 13 12031 = true := join 13 12031 (by decide +kernel) v24062 v24063
theorem v6015 : checked 12 6015 = true := join 12 6015 (by decide +kernel) v12030 v12031
theorem v3007 : checked 11 3007 = true := join 11 3007 (by decide +kernel) v6014 v6015
theorem v1503 : checked 10 1503 = true := join 10 1503 (by decide +kernel) v3006 v3007
theorem v751 : checked 9 751 = true := join 9 751 (by decide +kernel) v1502 v1503
theorem v375 : checked 8 375 = true := join 8 375 (by decide +kernel) v750 v751
theorem v187 : checked 7 187 = true := join 7 187 (by decide +kernel) v374 v375
theorem v93 : checked 6 93 = true := join 6 93 (by decide +kernel) v186 v187
theorem v46 : checked 5 46 = true := join 5 46 (by decide +kernel) v92 v93
theorem v188 : checked 7 188 = true := by decide +kernel
theorem v378 : checked 8 378 = true := by decide +kernel
theorem v758 : checked 9 758 = true := by decide +kernel
theorem v1518 : checked 10 1518 = true := by decide +kernel
theorem v3038 : checked 11 3038 = true := by decide +kernel
theorem v6078 : checked 12 6078 = true := by decide +kernel
theorem v12158 : checked 13 12158 = true := by decide +kernel
theorem v24318 : checked 14 24318 = true := by decide +kernel
theorem v48638 : checked 15 48638 = true := by decide +kernel
theorem v97278 : checked 16 97278 = true := by decide +kernel
theorem v194558 : checked 17 194558 = true := by decide +kernel
theorem v389118 : checked 18 389118 = true := by decide +kernel
theorem v778238 : checked 19 778238 = true := by decide +kernel
theorem v1556478 : checked 20 1556478 = true := by decide +kernel
theorem v3112958 : checked 21 3112958 = true := by decide +kernel
theorem v6225918 : checked 22 6225918 = true := by decide +kernel
theorem v12451838 : checked 23 12451838 = true := by decide +kernel
theorem v12451839 : checked 23 12451839 = true := by decide +kernel
theorem v6225919 : checked 22 6225919 = true := join 22 6225919 (by decide +kernel) v12451838 v12451839
theorem v3112959 : checked 21 3112959 = true := join 21 3112959 (by decide +kernel) v6225918 v6225919
theorem v1556479 : checked 20 1556479 = true := join 20 1556479 (by decide +kernel) v3112958 v3112959
theorem v778239 : checked 19 778239 = true := join 19 778239 (by decide +kernel) v1556478 v1556479
theorem v389119 : checked 18 389119 = true := join 18 389119 (by decide +kernel) v778238 v778239
theorem v194559 : checked 17 194559 = true := join 17 194559 (by decide +kernel) v389118 v389119
theorem v97279 : checked 16 97279 = true := join 16 97279 (by decide +kernel) v194558 v194559
theorem v48639 : checked 15 48639 = true := join 15 48639 (by decide +kernel) v97278 v97279
theorem v24319 : checked 14 24319 = true := join 14 24319 (by decide +kernel) v48638 v48639
theorem v12159 : checked 13 12159 = true := join 13 12159 (by decide +kernel) v24318 v24319
theorem v6079 : checked 12 6079 = true := join 12 6079 (by decide +kernel) v12158 v12159
theorem v3039 : checked 11 3039 = true := join 11 3039 (by decide +kernel) v6078 v6079
theorem v1519 : checked 10 1519 = true := join 10 1519 (by decide +kernel) v3038 v3039
theorem v759 : checked 9 759 = true := join 9 759 (by decide +kernel) v1518 v1519
theorem v379 : checked 8 379 = true := join 8 379 (by decide +kernel) v758 v759
theorem v189 : checked 7 189 = true := join 7 189 (by decide +kernel) v378 v379
theorem v94 : checked 6 94 = true := join 6 94 (by decide +kernel) v188 v189

end Erdos789.Middle
