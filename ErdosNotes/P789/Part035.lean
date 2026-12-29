import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v14076 : checked 13 14076 = true := by decide +kernel
theorem v28154 : checked 14 28154 = true := by decide +kernel
theorem v56310 : checked 15 56310 = true := by decide +kernel
theorem v112622 : checked 16 112622 = true := by decide +kernel
theorem v225246 : checked 17 225246 = true := by decide +kernel
theorem v450494 : checked 18 450494 = true := by decide +kernel
theorem v900990 : checked 19 900990 = true := by decide +kernel
theorem v1801982 : checked 20 1801982 = true := by decide +kernel
theorem v3603966 : checked 21 3603966 = true := by decide +kernel
theorem v7207934 : checked 22 7207934 = true := by decide +kernel
theorem v7207935 : checked 22 7207935 = true := by decide +kernel
theorem v3603967 : checked 21 3603967 = true := join 21 3603967 (by decide +kernel) v7207934 v7207935
theorem v1801983 : checked 20 1801983 = true := join 20 1801983 (by decide +kernel) v3603966 v3603967
theorem v900991 : checked 19 900991 = true := join 19 900991 (by decide +kernel) v1801982 v1801983
theorem v450495 : checked 18 450495 = true := join 18 450495 (by decide +kernel) v900990 v900991
theorem v225247 : checked 17 225247 = true := join 17 225247 (by decide +kernel) v450494 v450495
theorem v112623 : checked 16 112623 = true := join 16 112623 (by decide +kernel) v225246 v225247
theorem v56311 : checked 15 56311 = true := join 15 56311 (by decide +kernel) v112622 v112623
theorem v28155 : checked 14 28155 = true := join 14 28155 (by decide +kernel) v56310 v56311
theorem v14077 : checked 13 14077 = true := join 13 14077 (by decide +kernel) v28154 v28155
theorem v7038 : checked 12 7038 = true := join 12 7038 (by decide +kernel) v14076 v14077
theorem v28156 : checked 14 28156 = true := by decide +kernel
theorem v56314 : checked 15 56314 = true := by decide +kernel
theorem v112630 : checked 16 112630 = true := by decide +kernel
theorem v225262 : checked 17 225262 = true := by decide +kernel
theorem v450526 : checked 18 450526 = true := by decide +kernel
theorem v901054 : checked 19 901054 = true := by decide +kernel
theorem v1802110 : checked 20 1802110 = true := by decide +kernel
theorem v3604222 : checked 21 3604222 = true := by decide +kernel
theorem v7208446 : checked 22 7208446 = true := by decide +kernel
theorem v14416894 : checked 23 14416894 = true := by decide +kernel
theorem v28833790 : checked 24 28833790 = true := by decide +kernel
theorem v57667582 : checked 25 57667582 = true := by decide +kernel
theorem v57667583 : checked 25 57667583 = true := by decide +kernel
theorem v28833791 : checked 24 28833791 = true := join 24 28833791 (by decide +kernel) v57667582 v57667583
theorem v14416895 : checked 23 14416895 = true := join 23 14416895 (by decide +kernel) v28833790 v28833791
theorem v7208447 : checked 22 7208447 = true := join 22 7208447 (by decide +kernel) v14416894 v14416895
theorem v3604223 : checked 21 3604223 = true := join 21 3604223 (by decide +kernel) v7208446 v7208447
theorem v1802111 : checked 20 1802111 = true := join 20 1802111 (by decide +kernel) v3604222 v3604223
theorem v901055 : checked 19 901055 = true := join 19 901055 (by decide +kernel) v1802110 v1802111
theorem v450527 : checked 18 450527 = true := join 18 450527 (by decide +kernel) v901054 v901055
theorem v225263 : checked 17 225263 = true := join 17 225263 (by decide +kernel) v450526 v450527
theorem v112631 : checked 16 112631 = true := join 16 112631 (by decide +kernel) v225262 v225263
theorem v56315 : checked 15 56315 = true := join 15 56315 (by decide +kernel) v112630 v112631
theorem v28157 : checked 14 28157 = true := join 14 28157 (by decide +kernel) v56314 v56315
theorem v14078 : checked 13 14078 = true := join 13 14078 (by decide +kernel) v28156 v28157
theorem v56316 : checked 15 56316 = true := by decide +kernel
theorem v112634 : checked 16 112634 = true := by decide +kernel
theorem v225270 : checked 17 225270 = true := by decide +kernel
theorem v450542 : checked 18 450542 = true := by decide +kernel
theorem v901086 : checked 19 901086 = true := by decide +kernel
theorem v1802174 : checked 20 1802174 = true := by decide +kernel
theorem v3604350 : checked 21 3604350 = true := by decide +kernel
theorem v7208702 : checked 22 7208702 = true := by decide +kernel
theorem v14417406 : checked 23 14417406 = true := by decide +kernel
theorem v28834814 : checked 24 28834814 = true := by decide +kernel
theorem v57669630 : checked 25 57669630 = true := by decide +kernel
theorem v57669631 : checked 25 57669631 = true := by decide +kernel
theorem v28834815 : checked 24 28834815 = true := join 24 28834815 (by decide +kernel) v57669630 v57669631
theorem v14417407 : checked 23 14417407 = true := join 23 14417407 (by decide +kernel) v28834814 v28834815
theorem v7208703 : checked 22 7208703 = true := join 22 7208703 (by decide +kernel) v14417406 v14417407
theorem v3604351 : checked 21 3604351 = true := join 21 3604351 (by decide +kernel) v7208702 v7208703
theorem v1802175 : checked 20 1802175 = true := join 20 1802175 (by decide +kernel) v3604350 v3604351
theorem v901087 : checked 19 901087 = true := join 19 901087 (by decide +kernel) v1802174 v1802175
theorem v450543 : checked 18 450543 = true := join 18 450543 (by decide +kernel) v901086 v901087
theorem v225271 : checked 17 225271 = true := join 17 225271 (by decide +kernel) v450542 v450543
theorem v112635 : checked 16 112635 = true := join 16 112635 (by decide +kernel) v225270 v225271
theorem v56317 : checked 15 56317 = true := join 15 56317 (by decide +kernel) v112634 v112635
theorem v28158 : checked 14 28158 = true := join 14 28158 (by decide +kernel) v56316 v56317
theorem v112636 : checked 16 112636 = true := by decide +kernel
theorem v225274 : checked 17 225274 = true := by decide +kernel
theorem v450550 : checked 18 450550 = true := by decide +kernel
theorem v901102 : checked 19 901102 = true := by decide +kernel
theorem v1802206 : checked 20 1802206 = true := by decide +kernel
theorem v3604414 : checked 21 3604414 = true := by decide +kernel
theorem v7208830 : checked 22 7208830 = true := by decide +kernel
theorem v14417662 : checked 23 14417662 = true := by decide +kernel
theorem v28835326 : checked 24 28835326 = true := by decide +kernel
theorem v57670654 : checked 25 57670654 = true := by decide +kernel
theorem v57670655 : checked 25 57670655 = true := by decide +kernel
theorem v28835327 : checked 24 28835327 = true := join 24 28835327 (by decide +kernel) v57670654 v57670655
theorem v14417663 : checked 23 14417663 = true := join 23 14417663 (by decide +kernel) v28835326 v28835327
theorem v7208831 : checked 22 7208831 = true := join 22 7208831 (by decide +kernel) v14417662 v14417663
theorem v3604415 : checked 21 3604415 = true := join 21 3604415 (by decide +kernel) v7208830 v7208831
theorem v1802207 : checked 20 1802207 = true := join 20 1802207 (by decide +kernel) v3604414 v3604415
theorem v901103 : checked 19 901103 = true := join 19 901103 (by decide +kernel) v1802206 v1802207
theorem v450551 : checked 18 450551 = true := join 18 450551 (by decide +kernel) v901102 v901103
theorem v225275 : checked 17 225275 = true := join 17 225275 (by decide +kernel) v450550 v450551
theorem v112637 : checked 16 112637 = true := join 16 112637 (by decide +kernel) v225274 v225275
theorem v56318 : checked 15 56318 = true := join 15 56318 (by decide +kernel) v112636 v112637
theorem v225276 : checked 17 225276 = true := by decide +kernel
theorem v450554 : checked 18 450554 = true := by decide +kernel
theorem v901110 : checked 19 901110 = true := by decide +kernel
theorem v1802222 : checked 20 1802222 = true := by decide +kernel
theorem v3604446 : checked 21 3604446 = true := by decide +kernel
theorem v7208894 : checked 22 7208894 = true := by decide +kernel
theorem v14417790 : checked 23 14417790 = true := by decide +kernel
theorem v28835582 : checked 24 28835582 = true := by decide +kernel
theorem v57671166 : checked 25 57671166 = true := by decide +kernel
theorem v115342334 : checked 26 115342334 = true := by decide +kernel
theorem v230684670 : checked 27 230684670 = true := by decide +kernel
theorem v461369342 : checked 28 461369342 = true := by decide +kernel
theorem v922738686 : checked 29 922738686 = true := by decide +kernel
theorem v1845477374 : checked 30 1845477374 = true := by decide +kernel
theorem v1845477375 : checked 30 1845477375 = true := by decide +kernel
theorem v922738687 : checked 29 922738687 = true := join 29 922738687 (by decide +kernel) v1845477374 v1845477375
theorem v461369343 : checked 28 461369343 = true := join 28 461369343 (by decide +kernel) v922738686 v922738687
theorem v230684671 : checked 27 230684671 = true := join 27 230684671 (by decide +kernel) v461369342 v461369343
theorem v115342335 : checked 26 115342335 = true := join 26 115342335 (by decide +kernel) v230684670 v230684671
theorem v57671167 : checked 25 57671167 = true := join 25 57671167 (by decide +kernel) v115342334 v115342335
theorem v28835583 : checked 24 28835583 = true := join 24 28835583 (by decide +kernel) v57671166 v57671167
theorem v14417791 : checked 23 14417791 = true := join 23 14417791 (by decide +kernel) v28835582 v28835583
theorem v7208895 : checked 22 7208895 = true := join 22 7208895 (by decide +kernel) v14417790 v14417791
theorem v3604447 : checked 21 3604447 = true := join 21 3604447 (by decide +kernel) v7208894 v7208895
theorem v1802223 : checked 20 1802223 = true := join 20 1802223 (by decide +kernel) v3604446 v3604447
theorem v901111 : checked 19 901111 = true := join 19 901111 (by decide +kernel) v1802222 v1802223
theorem v450555 : checked 18 450555 = true := join 18 450555 (by decide +kernel) v901110 v901111
theorem v225277 : checked 17 225277 = true := join 17 225277 (by decide +kernel) v450554 v450555
theorem v112638 : checked 16 112638 = true := join 16 112638 (by decide +kernel) v225276 v225277
theorem v450556 : checked 18 450556 = true := by decide +kernel
theorem v901114 : checked 19 901114 = true := by decide +kernel
theorem v1802230 : checked 20 1802230 = true := by decide +kernel
theorem v3604462 : checked 21 3604462 = true := by decide +kernel
theorem v7208926 : checked 22 7208926 = true := by decide +kernel
theorem v14417854 : checked 23 14417854 = true := by decide +kernel
theorem v28835710 : checked 24 28835710 = true := by decide +kernel
theorem v57671422 : checked 25 57671422 = true := by decide +kernel
theorem v115342846 : checked 26 115342846 = true := by decide +kernel
theorem v230685694 : checked 27 230685694 = true := by decide +kernel
theorem v461371390 : checked 28 461371390 = true := by decide +kernel
theorem v461371391 : checked 28 461371391 = true := by decide +kernel
theorem v230685695 : checked 27 230685695 = true := join 27 230685695 (by decide +kernel) v461371390 v461371391
theorem v115342847 : checked 26 115342847 = true := join 26 115342847 (by decide +kernel) v230685694 v230685695
theorem v57671423 : checked 25 57671423 = true := join 25 57671423 (by decide +kernel) v115342846 v115342847
theorem v28835711 : checked 24 28835711 = true := join 24 28835711 (by decide +kernel) v57671422 v57671423
theorem v14417855 : checked 23 14417855 = true := join 23 14417855 (by decide +kernel) v28835710 v28835711
theorem v7208927 : checked 22 7208927 = true := join 22 7208927 (by decide +kernel) v14417854 v14417855
theorem v3604463 : checked 21 3604463 = true := join 21 3604463 (by decide +kernel) v7208926 v7208927
theorem v1802231 : checked 20 1802231 = true := join 20 1802231 (by decide +kernel) v3604462 v3604463
theorem v901115 : checked 19 901115 = true := join 19 901115 (by decide +kernel) v1802230 v1802231
theorem v450557 : checked 18 450557 = true := join 18 450557 (by decide +kernel) v901114 v901115
theorem v225278 : checked 17 225278 = true := join 17 225278 (by decide +kernel) v450556 v450557
theorem v901116 : checked 19 901116 = true := by decide +kernel
theorem v1802234 : checked 20 1802234 = true := by decide +kernel
theorem v3604470 : checked 21 3604470 = true := by decide +kernel
theorem v7208942 : checked 22 7208942 = true := by decide +kernel
theorem v7208943 : checked 22 7208943 = true := by decide +kernel
theorem v3604471 : checked 21 3604471 = true := join 21 3604471 (by decide +kernel) v7208942 v7208943
theorem v1802235 : checked 20 1802235 = true := join 20 1802235 (by decide +kernel) v3604470 v3604471
theorem v901117 : checked 19 901117 = true := join 19 901117 (by decide +kernel) v1802234 v1802235
theorem v450558 : checked 18 450558 = true := join 18 450558 (by decide +kernel) v901116 v901117
theorem v1802236 : checked 20 1802236 = true := by decide +kernel
theorem v3604474 : checked 21 3604474 = true := by decide +kernel
theorem v7208950 : checked 22 7208950 = true := by decide +kernel
theorem v14417902 : checked 23 14417902 = true := by decide +kernel
theorem v28835806 : checked 24 28835806 = true := by decide +kernel
theorem v57671614 : checked 25 57671614 = true := by decide +kernel
theorem v115343230 : checked 26 115343230 = true := by decide +kernel
theorem v230686462 : checked 27 230686462 = true := by decide +kernel
theorem v461372926 : checked 28 461372926 = true := by decide +kernel
theorem v461372927 : checked 28 461372927 = true := by decide +kernel
theorem v230686463 : checked 27 230686463 = true := join 27 230686463 (by decide +kernel) v461372926 v461372927
theorem v115343231 : checked 26 115343231 = true := join 26 115343231 (by decide +kernel) v230686462 v230686463
theorem v57671615 : checked 25 57671615 = true := join 25 57671615 (by decide +kernel) v115343230 v115343231
theorem v28835807 : checked 24 28835807 = true := join 24 28835807 (by decide +kernel) v57671614 v57671615
theorem v14417903 : checked 23 14417903 = true := join 23 14417903 (by decide +kernel) v28835806 v28835807
theorem v7208951 : checked 22 7208951 = true := join 22 7208951 (by decide +kernel) v14417902 v14417903
theorem v3604475 : checked 21 3604475 = true := join 21 3604475 (by decide +kernel) v7208950 v7208951
theorem v1802237 : checked 20 1802237 = true := join 20 1802237 (by decide +kernel) v3604474 v3604475
theorem v901118 : checked 19 901118 = true := join 19 901118 (by decide +kernel) v1802236 v1802237
theorem v3604476 : checked 21 3604476 = true := by decide +kernel
theorem v7208954 : checked 22 7208954 = true := by decide +kernel
theorem v14417910 : checked 23 14417910 = true := by decide +kernel
theorem v28835822 : checked 24 28835822 = true := by decide +kernel
theorem v28835823 : checked 24 28835823 = true := by decide +kernel
theorem v14417911 : checked 23 14417911 = true := join 23 14417911 (by decide +kernel) v28835822 v28835823
theorem v7208955 : checked 22 7208955 = true := join 22 7208955 (by decide +kernel) v14417910 v14417911
theorem v3604477 : checked 21 3604477 = true := join 21 3604477 (by decide +kernel) v7208954 v7208955
theorem v1802238 : checked 20 1802238 = true := join 20 1802238 (by decide +kernel) v3604476 v3604477
theorem v7208956 : checked 22 7208956 = true := by decide +kernel
theorem v14417914 : checked 23 14417914 = true := by decide +kernel
theorem v28835830 : checked 24 28835830 = true := by decide +kernel
theorem v28835831 : checked 24 28835831 = true := by decide +kernel
theorem v14417915 : checked 23 14417915 = true := join 23 14417915 (by decide +kernel) v28835830 v28835831
theorem v7208957 : checked 22 7208957 = true := join 22 7208957 (by decide +kernel) v14417914 v14417915
theorem v3604478 : checked 21 3604478 = true := join 21 3604478 (by decide +kernel) v7208956 v7208957
theorem v14417916 : checked 23 14417916 = true := by decide +kernel
theorem v28835834 : checked 24 28835834 = true := by decide +kernel
theorem v57671670 : checked 25 57671670 = true := by decide +kernel
theorem v57671671 : checked 25 57671671 = true := by decide +kernel
theorem v28835835 : checked 24 28835835 = true := join 24 28835835 (by decide +kernel) v57671670 v57671671
theorem v14417917 : checked 23 14417917 = true := join 23 14417917 (by decide +kernel) v28835834 v28835835
theorem v7208958 : checked 22 7208958 = true := join 22 7208958 (by decide +kernel) v14417916 v14417917
theorem v28835836 : checked 24 28835836 = true := by decide +kernel
theorem v57671674 : checked 25 57671674 = true := by decide +kernel
theorem v57671675 : checked 25 57671675 = true := by decide +kernel
theorem v28835837 : checked 24 28835837 = true := join 24 28835837 (by decide +kernel) v57671674 v57671675
theorem v14417918 : checked 23 14417918 = true := join 23 14417918 (by decide +kernel) v28835836 v28835837
theorem v28835838 : checked 24 28835838 = true := by decide +kernel
theorem v57671678 : checked 25 57671678 = true := by decide +kernel
theorem v115343358 : checked 26 115343358 = true := by decide +kernel
theorem v230686718 : checked 27 230686718 = true := by decide +kernel
theorem v461373438 : checked 28 461373438 = true := by decide +kernel
theorem v922746878 : checked 29 922746878 = true := by decide +kernel
theorem v1845493758 : checked 30 1845493758 = true := by decide +kernel
theorem v3690987518 : checked 31 3690987518 = true := by decide +kernel
theorem v7381975038 : checked 32 7381975038 = true := by decide +kernel
theorem v14763950078 : checked 33 14763950078 = true := by decide +kernel
theorem v29527900158 : checked 34 29527900158 = true := by decide +kernel
theorem v59055800318 : checked 35 59055800318 = true := by decide +kernel
theorem v118111600638 : checked 36 118111600638 = true := by decide +kernel
theorem v236223201278 : checked 37 236223201278 = true := by decide +kernel
theorem v472446402558 : checked 38 472446402558 = true := by decide +kernel
theorem v944892805118 : checked 39 944892805118 = true := by decide +kernel
theorem v1889785610238 : checked 40 1889785610238 = true := by decide +kernel
theorem v3779571220478 : checked 41 3779571220478 = true := by decide +kernel
theorem v7559142440958 : checked 42 7559142440958 = true := by decide +kernel
theorem v15118284881918 : checked 43 15118284881918 = true := by decide +kernel
theorem v30236569763838 : checked 44 30236569763838 = true := by decide +kernel
theorem v60473139527678 : checked 45 60473139527678 = true := by decide +kernel
theorem v120946279055358 : checked 46 120946279055358 = true := by decide +kernel
theorem v241892558110718 : checked 47 241892558110718 = true := by decide +kernel
theorem v483785116221438 : checked 48 483785116221438 = true := by decide +kernel
theorem v483785116221439 : checked 48 483785116221439 = true := by decide +kernel
theorem v241892558110719 : checked 47 241892558110719 = true := join 47 241892558110719 (by decide +kernel) v483785116221438 v483785116221439
theorem v120946279055359 : checked 46 120946279055359 = true := join 46 120946279055359 (by decide +kernel) v241892558110718 v241892558110719
theorem v60473139527679 : checked 45 60473139527679 = true := join 45 60473139527679 (by decide +kernel) v120946279055358 v120946279055359
theorem v30236569763839 : checked 44 30236569763839 = true := join 44 30236569763839 (by decide +kernel) v60473139527678 v60473139527679
theorem v15118284881919 : checked 43 15118284881919 = true := join 43 15118284881919 (by decide +kernel) v30236569763838 v30236569763839
theorem v7559142440959 : checked 42 7559142440959 = true := join 42 7559142440959 (by decide +kernel) v15118284881918 v15118284881919
theorem v3779571220479 : checked 41 3779571220479 = true := join 41 3779571220479 (by decide +kernel) v7559142440958 v7559142440959
theorem v1889785610239 : checked 40 1889785610239 = true := join 40 1889785610239 (by decide +kernel) v3779571220478 v3779571220479
theorem v944892805119 : checked 39 944892805119 = true := join 39 944892805119 (by decide +kernel) v1889785610238 v1889785610239
theorem v472446402559 : checked 38 472446402559 = true := join 38 472446402559 (by decide +kernel) v944892805118 v944892805119
theorem v236223201279 : checked 37 236223201279 = true := join 37 236223201279 (by decide +kernel) v472446402558 v472446402559
theorem v118111600639 : checked 36 118111600639 = true := join 36 118111600639 (by decide +kernel) v236223201278 v236223201279
theorem v59055800319 : checked 35 59055800319 = true := join 35 59055800319 (by decide +kernel) v118111600638 v118111600639
theorem v29527900159 : checked 34 29527900159 = true := join 34 29527900159 (by decide +kernel) v59055800318 v59055800319
theorem v14763950079 : checked 33 14763950079 = true := join 33 14763950079 (by decide +kernel) v29527900158 v29527900159
theorem v7381975039 : checked 32 7381975039 = true := join 32 7381975039 (by decide +kernel) v14763950078 v14763950079
theorem v3690987519 : checked 31 3690987519 = true := join 31 3690987519 (by decide +kernel) v7381975038 v7381975039
theorem v1845493759 : checked 30 1845493759 = true := join 30 1845493759 (by decide +kernel) v3690987518 v3690987519
theorem v922746879 : checked 29 922746879 = true := join 29 922746879 (by decide +kernel) v1845493758 v1845493759
theorem v461373439 : checked 28 461373439 = true := join 28 461373439 (by decide +kernel) v922746878 v922746879
theorem v230686719 : checked 27 230686719 = true := join 27 230686719 (by decide +kernel) v461373438 v461373439
theorem v115343359 : checked 26 115343359 = true := join 26 115343359 (by decide +kernel) v230686718 v230686719
theorem v57671679 : checked 25 57671679 = true := join 25 57671679 (by decide +kernel) v115343358 v115343359
theorem v28835839 : checked 24 28835839 = true := join 24 28835839 (by decide +kernel) v57671678 v57671679
theorem v14417919 : checked 23 14417919 = true := join 23 14417919 (by decide +kernel) v28835838 v28835839
theorem v7208959 : checked 22 7208959 = true := join 22 7208959 (by decide +kernel) v14417918 v14417919
theorem v3604479 : checked 21 3604479 = true := join 21 3604479 (by decide +kernel) v7208958 v7208959
theorem v1802239 : checked 20 1802239 = true := join 20 1802239 (by decide +kernel) v3604478 v3604479
theorem v901119 : checked 19 901119 = true := join 19 901119 (by decide +kernel) v1802238 v1802239
theorem v450559 : checked 18 450559 = true := join 18 450559 (by decide +kernel) v901118 v901119
theorem v225279 : checked 17 225279 = true := join 17 225279 (by decide +kernel) v450558 v450559
theorem v112639 : checked 16 112639 = true := join 16 112639 (by decide +kernel) v225278 v225279
theorem v56319 : checked 15 56319 = true := join 15 56319 (by decide +kernel) v112638 v112639
theorem v28159 : checked 14 28159 = true := join 14 28159 (by decide +kernel) v56318 v56319
theorem v14079 : checked 13 14079 = true := join 13 14079 (by decide +kernel) v28158 v28159
theorem v7039 : checked 12 7039 = true := join 12 7039 (by decide +kernel) v14078 v14079
theorem v3519 : checked 11 3519 = true := join 11 3519 (by decide +kernel) v7038 v7039
theorem v440 : checked 8 440 = true := by decide +kernel
theorem v882 : checked 9 882 = true := by decide +kernel
theorem v1766 : checked 10 1766 = true := by decide +kernel
theorem v3534 : checked 11 3534 = true := by decide +kernel
theorem v7070 : checked 12 7070 = true := by decide +kernel
theorem v14142 : checked 13 14142 = true := by decide +kernel
theorem v28286 : checked 14 28286 = true := by decide +kernel
theorem v56574 : checked 15 56574 = true := by decide +kernel
theorem v113150 : checked 16 113150 = true := by decide +kernel
theorem v226302 : checked 17 226302 = true := by decide +kernel
theorem v452606 : checked 18 452606 = true := by decide +kernel
theorem v905214 : checked 19 905214 = true := by decide +kernel
theorem v1810430 : checked 20 1810430 = true := by decide +kernel
theorem v3620862 : checked 21 3620862 = true := by decide +kernel
theorem v7241726 : checked 22 7241726 = true := by decide +kernel
theorem v14483454 : checked 23 14483454 = true := by decide +kernel
theorem v28966910 : checked 24 28966910 = true := by decide +kernel
theorem v28966911 : checked 24 28966911 = true := by decide +kernel
theorem v14483455 : checked 23 14483455 = true := join 23 14483455 (by decide +kernel) v28966910 v28966911
theorem v7241727 : checked 22 7241727 = true := join 22 7241727 (by decide +kernel) v14483454 v14483455
theorem v3620863 : checked 21 3620863 = true := join 21 3620863 (by decide +kernel) v7241726 v7241727
theorem v1810431 : checked 20 1810431 = true := join 20 1810431 (by decide +kernel) v3620862 v3620863
theorem v905215 : checked 19 905215 = true := join 19 905215 (by decide +kernel) v1810430 v1810431
theorem v452607 : checked 18 452607 = true := join 18 452607 (by decide +kernel) v905214 v905215
theorem v226303 : checked 17 226303 = true := join 17 226303 (by decide +kernel) v452606 v452607
theorem v113151 : checked 16 113151 = true := join 16 113151 (by decide +kernel) v226302 v226303
theorem v56575 : checked 15 56575 = true := join 15 56575 (by decide +kernel) v113150 v113151
theorem v28287 : checked 14 28287 = true := join 14 28287 (by decide +kernel) v56574 v56575
theorem v14143 : checked 13 14143 = true := join 13 14143 (by decide +kernel) v28286 v28287
theorem v7071 : checked 12 7071 = true := join 12 7071 (by decide +kernel) v14142 v14143
theorem v3535 : checked 11 3535 = true := join 11 3535 (by decide +kernel) v7070 v7071
theorem v1767 : checked 10 1767 = true := join 10 1767 (by decide +kernel) v3534 v3535
theorem v883 : checked 9 883 = true := join 9 883 (by decide +kernel) v1766 v1767
theorem v441 : checked 8 441 = true := join 8 441 (by decide +kernel) v882 v883
theorem v220 : checked 7 220 = true := join 7 220 (by decide +kernel) v440 v441
theorem v884 : checked 9 884 = true := by decide +kernel
theorem v1770 : checked 10 1770 = true := by decide +kernel
theorem v3542 : checked 11 3542 = true := by decide +kernel
theorem v7086 : checked 12 7086 = true := by decide +kernel
theorem v14174 : checked 13 14174 = true := by decide +kernel
theorem v28350 : checked 14 28350 = true := by decide +kernel
theorem v56702 : checked 15 56702 = true := by decide +kernel
theorem v113406 : checked 16 113406 = true := by decide +kernel
theorem v226814 : checked 17 226814 = true := by decide +kernel
theorem v453630 : checked 18 453630 = true := by decide +kernel
theorem v453631 : checked 18 453631 = true := by decide +kernel
theorem v226815 : checked 17 226815 = true := join 17 226815 (by decide +kernel) v453630 v453631
theorem v113407 : checked 16 113407 = true := join 16 113407 (by decide +kernel) v226814 v226815
theorem v56703 : checked 15 56703 = true := join 15 56703 (by decide +kernel) v113406 v113407
theorem v28351 : checked 14 28351 = true := join 14 28351 (by decide +kernel) v56702 v56703
theorem v14175 : checked 13 14175 = true := join 13 14175 (by decide +kernel) v28350 v28351
theorem v7087 : checked 12 7087 = true := join 12 7087 (by decide +kernel) v14174 v14175
theorem v3543 : checked 11 3543 = true := join 11 3543 (by decide +kernel) v7086 v7087
theorem v1771 : checked 10 1771 = true := join 10 1771 (by decide +kernel) v3542 v3543
theorem v885 : checked 9 885 = true := join 9 885 (by decide +kernel) v1770 v1771
theorem v442 : checked 8 442 = true := join 8 442 (by decide +kernel) v884 v885
theorem v1772 : checked 10 1772 = true := by decide +kernel
theorem v3546 : checked 11 3546 = true := by decide +kernel
theorem v7094 : checked 12 7094 = true := by decide +kernel
theorem v14190 : checked 13 14190 = true := by decide +kernel
theorem v28382 : checked 14 28382 = true := by decide +kernel
theorem v56766 : checked 15 56766 = true := by decide +kernel
theorem v113534 : checked 16 113534 = true := by decide +kernel
theorem v227070 : checked 17 227070 = true := by decide +kernel
theorem v454142 : checked 18 454142 = true := by decide +kernel
theorem v908286 : checked 19 908286 = true := by decide +kernel
theorem v908287 : checked 19 908287 = true := by decide +kernel
theorem v454143 : checked 18 454143 = true := join 18 454143 (by decide +kernel) v908286 v908287
theorem v227071 : checked 17 227071 = true := join 17 227071 (by decide +kernel) v454142 v454143
theorem v113535 : checked 16 113535 = true := join 16 113535 (by decide +kernel) v227070 v227071
theorem v56767 : checked 15 56767 = true := join 15 56767 (by decide +kernel) v113534 v113535
theorem v28383 : checked 14 28383 = true := join 14 28383 (by decide +kernel) v56766 v56767
theorem v14191 : checked 13 14191 = true := join 13 14191 (by decide +kernel) v28382 v28383
theorem v7095 : checked 12 7095 = true := join 12 7095 (by decide +kernel) v14190 v14191
theorem v3547 : checked 11 3547 = true := join 11 3547 (by decide +kernel) v7094 v7095
theorem v1773 : checked 10 1773 = true := join 10 1773 (by decide +kernel) v3546 v3547
theorem v886 : checked 9 886 = true := join 9 886 (by decide +kernel) v1772 v1773

end Erdos789
