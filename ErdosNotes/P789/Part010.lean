import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v24316 : checked 14 24316 = true := by decide +kernel
theorem v48634 : checked 15 48634 = true := by decide +kernel
theorem v97270 : checked 16 97270 = true := by decide +kernel
theorem v194542 : checked 17 194542 = true := by decide +kernel
theorem v389086 : checked 18 389086 = true := by decide +kernel
theorem v778174 : checked 19 778174 = true := by decide +kernel
theorem v1556350 : checked 20 1556350 = true := by decide +kernel
theorem v3112702 : checked 21 3112702 = true := by decide +kernel
theorem v6225406 : checked 22 6225406 = true := by decide +kernel
theorem v12450814 : checked 23 12450814 = true := by decide +kernel
theorem v24901630 : checked 24 24901630 = true := by decide +kernel
theorem v49803262 : checked 25 49803262 = true := by decide +kernel
theorem v99606526 : checked 26 99606526 = true := by decide +kernel
theorem v99606527 : checked 26 99606527 = true := by decide +kernel
theorem v49803263 : checked 25 49803263 = true := join 25 49803263 (by decide +kernel) v99606526 v99606527
theorem v24901631 : checked 24 24901631 = true := join 24 24901631 (by decide +kernel) v49803262 v49803263
theorem v12450815 : checked 23 12450815 = true := join 23 12450815 (by decide +kernel) v24901630 v24901631
theorem v6225407 : checked 22 6225407 = true := join 22 6225407 (by decide +kernel) v12450814 v12450815
theorem v3112703 : checked 21 3112703 = true := join 21 3112703 (by decide +kernel) v6225406 v6225407
theorem v1556351 : checked 20 1556351 = true := join 20 1556351 (by decide +kernel) v3112702 v3112703
theorem v778175 : checked 19 778175 = true := join 19 778175 (by decide +kernel) v1556350 v1556351
theorem v389087 : checked 18 389087 = true := join 18 389087 (by decide +kernel) v778174 v778175
theorem v194543 : checked 17 194543 = true := join 17 194543 (by decide +kernel) v389086 v389087
theorem v97271 : checked 16 97271 = true := join 16 97271 (by decide +kernel) v194542 v194543
theorem v48635 : checked 15 48635 = true := join 15 48635 (by decide +kernel) v97270 v97271
theorem v24317 : checked 14 24317 = true := join 14 24317 (by decide +kernel) v48634 v48635
theorem v12158 : checked 13 12158 = true := join 13 12158 (by decide +kernel) v24316 v24317
theorem v48636 : checked 15 48636 = true := by decide +kernel
theorem v97274 : checked 16 97274 = true := by decide +kernel
theorem v194550 : checked 17 194550 = true := by decide +kernel
theorem v389102 : checked 18 389102 = true := by decide +kernel
theorem v778206 : checked 19 778206 = true := by decide +kernel
theorem v1556414 : checked 20 1556414 = true := by decide +kernel
theorem v3112830 : checked 21 3112830 = true := by decide +kernel
theorem v6225662 : checked 22 6225662 = true := by decide +kernel
theorem v12451326 : checked 23 12451326 = true := by decide +kernel
theorem v24902654 : checked 24 24902654 = true := by decide +kernel
theorem v49805310 : checked 25 49805310 = true := by decide +kernel
theorem v99610622 : checked 26 99610622 = true := by decide +kernel
theorem v199221246 : checked 27 199221246 = true := by decide +kernel
theorem v199221247 : checked 27 199221247 = true := by decide +kernel
theorem v99610623 : checked 26 99610623 = true := join 26 99610623 (by decide +kernel) v199221246 v199221247
theorem v49805311 : checked 25 49805311 = true := join 25 49805311 (by decide +kernel) v99610622 v99610623
theorem v24902655 : checked 24 24902655 = true := join 24 24902655 (by decide +kernel) v49805310 v49805311
theorem v12451327 : checked 23 12451327 = true := join 23 12451327 (by decide +kernel) v24902654 v24902655
theorem v6225663 : checked 22 6225663 = true := join 22 6225663 (by decide +kernel) v12451326 v12451327
theorem v3112831 : checked 21 3112831 = true := join 21 3112831 (by decide +kernel) v6225662 v6225663
theorem v1556415 : checked 20 1556415 = true := join 20 1556415 (by decide +kernel) v3112830 v3112831
theorem v778207 : checked 19 778207 = true := join 19 778207 (by decide +kernel) v1556414 v1556415
theorem v389103 : checked 18 389103 = true := join 18 389103 (by decide +kernel) v778206 v778207
theorem v194551 : checked 17 194551 = true := join 17 194551 (by decide +kernel) v389102 v389103
theorem v97275 : checked 16 97275 = true := join 16 97275 (by decide +kernel) v194550 v194551
theorem v48637 : checked 15 48637 = true := join 15 48637 (by decide +kernel) v97274 v97275
theorem v24318 : checked 14 24318 = true := join 14 24318 (by decide +kernel) v48636 v48637
theorem v97276 : checked 16 97276 = true := by decide +kernel
theorem v194554 : checked 17 194554 = true := by decide +kernel
theorem v389110 : checked 18 389110 = true := by decide +kernel
theorem v778222 : checked 19 778222 = true := by decide +kernel
theorem v1556446 : checked 20 1556446 = true := by decide +kernel
theorem v3112894 : checked 21 3112894 = true := by decide +kernel
theorem v6225790 : checked 22 6225790 = true := by decide +kernel
theorem v12451582 : checked 23 12451582 = true := by decide +kernel
theorem v24903166 : checked 24 24903166 = true := by decide +kernel
theorem v49806334 : checked 25 49806334 = true := by decide +kernel
theorem v49806335 : checked 25 49806335 = true := by decide +kernel
theorem v24903167 : checked 24 24903167 = true := join 24 24903167 (by decide +kernel) v49806334 v49806335
theorem v12451583 : checked 23 12451583 = true := join 23 12451583 (by decide +kernel) v24903166 v24903167
theorem v6225791 : checked 22 6225791 = true := join 22 6225791 (by decide +kernel) v12451582 v12451583
theorem v3112895 : checked 21 3112895 = true := join 21 3112895 (by decide +kernel) v6225790 v6225791
theorem v1556447 : checked 20 1556447 = true := join 20 1556447 (by decide +kernel) v3112894 v3112895
theorem v778223 : checked 19 778223 = true := join 19 778223 (by decide +kernel) v1556446 v1556447
theorem v389111 : checked 18 389111 = true := join 18 389111 (by decide +kernel) v778222 v778223
theorem v194555 : checked 17 194555 = true := join 17 194555 (by decide +kernel) v389110 v389111
theorem v97277 : checked 16 97277 = true := join 16 97277 (by decide +kernel) v194554 v194555
theorem v48638 : checked 15 48638 = true := join 15 48638 (by decide +kernel) v97276 v97277
theorem v194556 : checked 17 194556 = true := by decide +kernel
theorem v389114 : checked 18 389114 = true := by decide +kernel
theorem v778230 : checked 19 778230 = true := by decide +kernel
theorem v1556462 : checked 20 1556462 = true := by decide +kernel
theorem v3112926 : checked 21 3112926 = true := by decide +kernel
theorem v6225854 : checked 22 6225854 = true := by decide +kernel
theorem v12451710 : checked 23 12451710 = true := by decide +kernel
theorem v24903422 : checked 24 24903422 = true := by decide +kernel
theorem v49806846 : checked 25 49806846 = true := by decide +kernel
theorem v99613694 : checked 26 99613694 = true := by decide +kernel
theorem v199227390 : checked 27 199227390 = true := by decide +kernel
theorem v199227391 : checked 27 199227391 = true := by decide +kernel
theorem v99613695 : checked 26 99613695 = true := join 26 99613695 (by decide +kernel) v199227390 v199227391
theorem v49806847 : checked 25 49806847 = true := join 25 49806847 (by decide +kernel) v99613694 v99613695
theorem v24903423 : checked 24 24903423 = true := join 24 24903423 (by decide +kernel) v49806846 v49806847
theorem v12451711 : checked 23 12451711 = true := join 23 12451711 (by decide +kernel) v24903422 v24903423
theorem v6225855 : checked 22 6225855 = true := join 22 6225855 (by decide +kernel) v12451710 v12451711
theorem v3112927 : checked 21 3112927 = true := join 21 3112927 (by decide +kernel) v6225854 v6225855
theorem v1556463 : checked 20 1556463 = true := join 20 1556463 (by decide +kernel) v3112926 v3112927
theorem v778231 : checked 19 778231 = true := join 19 778231 (by decide +kernel) v1556462 v1556463
theorem v389115 : checked 18 389115 = true := join 18 389115 (by decide +kernel) v778230 v778231
theorem v194557 : checked 17 194557 = true := join 17 194557 (by decide +kernel) v389114 v389115
theorem v97278 : checked 16 97278 = true := join 16 97278 (by decide +kernel) v194556 v194557
theorem v389116 : checked 18 389116 = true := by decide +kernel
theorem v778234 : checked 19 778234 = true := by decide +kernel
theorem v1556470 : checked 20 1556470 = true := by decide +kernel
theorem v3112942 : checked 21 3112942 = true := by decide +kernel
theorem v6225886 : checked 22 6225886 = true := by decide +kernel
theorem v12451774 : checked 23 12451774 = true := by decide +kernel
theorem v24903550 : checked 24 24903550 = true := by decide +kernel
theorem v49807102 : checked 25 49807102 = true := by decide +kernel
theorem v99614206 : checked 26 99614206 = true := by decide +kernel
theorem v199228414 : checked 27 199228414 = true := by decide +kernel
theorem v199228415 : checked 27 199228415 = true := by decide +kernel
theorem v99614207 : checked 26 99614207 = true := join 26 99614207 (by decide +kernel) v199228414 v199228415
theorem v49807103 : checked 25 49807103 = true := join 25 49807103 (by decide +kernel) v99614206 v99614207
theorem v24903551 : checked 24 24903551 = true := join 24 24903551 (by decide +kernel) v49807102 v49807103
theorem v12451775 : checked 23 12451775 = true := join 23 12451775 (by decide +kernel) v24903550 v24903551
theorem v6225887 : checked 22 6225887 = true := join 22 6225887 (by decide +kernel) v12451774 v12451775
theorem v3112943 : checked 21 3112943 = true := join 21 3112943 (by decide +kernel) v6225886 v6225887
theorem v1556471 : checked 20 1556471 = true := join 20 1556471 (by decide +kernel) v3112942 v3112943
theorem v778235 : checked 19 778235 = true := join 19 778235 (by decide +kernel) v1556470 v1556471
theorem v389117 : checked 18 389117 = true := join 18 389117 (by decide +kernel) v778234 v778235
theorem v194558 : checked 17 194558 = true := join 17 194558 (by decide +kernel) v389116 v389117
theorem v778236 : checked 19 778236 = true := by decide +kernel
theorem v1556474 : checked 20 1556474 = true := by decide +kernel
theorem v3112950 : checked 21 3112950 = true := by decide +kernel
theorem v6225902 : checked 22 6225902 = true := by decide +kernel
theorem v12451806 : checked 23 12451806 = true := by decide +kernel
theorem v24903614 : checked 24 24903614 = true := by decide +kernel
theorem v49807230 : checked 25 49807230 = true := by decide +kernel
theorem v99614462 : checked 26 99614462 = true := by decide +kernel
theorem v99614463 : checked 26 99614463 = true := by decide +kernel
theorem v49807231 : checked 25 49807231 = true := join 25 49807231 (by decide +kernel) v99614462 v99614463
theorem v24903615 : checked 24 24903615 = true := join 24 24903615 (by decide +kernel) v49807230 v49807231
theorem v12451807 : checked 23 12451807 = true := join 23 12451807 (by decide +kernel) v24903614 v24903615
theorem v6225903 : checked 22 6225903 = true := join 22 6225903 (by decide +kernel) v12451806 v12451807
theorem v3112951 : checked 21 3112951 = true := join 21 3112951 (by decide +kernel) v6225902 v6225903
theorem v1556475 : checked 20 1556475 = true := join 20 1556475 (by decide +kernel) v3112950 v3112951
theorem v778237 : checked 19 778237 = true := join 19 778237 (by decide +kernel) v1556474 v1556475
theorem v389118 : checked 18 389118 = true := join 18 389118 (by decide +kernel) v778236 v778237
theorem v1556476 : checked 20 1556476 = true := by decide +kernel
theorem v3112954 : checked 21 3112954 = true := by decide +kernel
theorem v6225910 : checked 22 6225910 = true := by decide +kernel
theorem v12451822 : checked 23 12451822 = true := by decide +kernel
theorem v24903646 : checked 24 24903646 = true := by decide +kernel
theorem v49807294 : checked 25 49807294 = true := by decide +kernel
theorem v99614590 : checked 26 99614590 = true := by decide +kernel
theorem v199229182 : checked 27 199229182 = true := by decide +kernel
theorem v398458366 : checked 28 398458366 = true := by decide +kernel
theorem v796916734 : checked 29 796916734 = true := by decide +kernel
theorem v1593833470 : checked 30 1593833470 = true := by decide +kernel
theorem v3187666942 : checked 31 3187666942 = true := by decide +kernel
theorem v3187666943 : checked 31 3187666943 = true := by decide +kernel
theorem v1593833471 : checked 30 1593833471 = true := join 30 1593833471 (by decide +kernel) v3187666942 v3187666943
theorem v796916735 : checked 29 796916735 = true := join 29 796916735 (by decide +kernel) v1593833470 v1593833471
theorem v398458367 : checked 28 398458367 = true := join 28 398458367 (by decide +kernel) v796916734 v796916735
theorem v199229183 : checked 27 199229183 = true := join 27 199229183 (by decide +kernel) v398458366 v398458367
theorem v99614591 : checked 26 99614591 = true := join 26 99614591 (by decide +kernel) v199229182 v199229183
theorem v49807295 : checked 25 49807295 = true := join 25 49807295 (by decide +kernel) v99614590 v99614591
theorem v24903647 : checked 24 24903647 = true := join 24 24903647 (by decide +kernel) v49807294 v49807295
theorem v12451823 : checked 23 12451823 = true := join 23 12451823 (by decide +kernel) v24903646 v24903647
theorem v6225911 : checked 22 6225911 = true := join 22 6225911 (by decide +kernel) v12451822 v12451823
theorem v3112955 : checked 21 3112955 = true := join 21 3112955 (by decide +kernel) v6225910 v6225911
theorem v1556477 : checked 20 1556477 = true := join 20 1556477 (by decide +kernel) v3112954 v3112955
theorem v778238 : checked 19 778238 = true := join 19 778238 (by decide +kernel) v1556476 v1556477
theorem v3112956 : checked 21 3112956 = true := by decide +kernel
theorem v6225914 : checked 22 6225914 = true := by decide +kernel
theorem v12451830 : checked 23 12451830 = true := by decide +kernel
theorem v24903662 : checked 24 24903662 = true := by decide +kernel
theorem v49807326 : checked 25 49807326 = true := by decide +kernel
theorem v99614654 : checked 26 99614654 = true := by decide +kernel
theorem v199229310 : checked 27 199229310 = true := by decide +kernel
theorem v199229311 : checked 27 199229311 = true := by decide +kernel
theorem v99614655 : checked 26 99614655 = true := join 26 99614655 (by decide +kernel) v199229310 v199229311
theorem v49807327 : checked 25 49807327 = true := join 25 49807327 (by decide +kernel) v99614654 v99614655
theorem v24903663 : checked 24 24903663 = true := join 24 24903663 (by decide +kernel) v49807326 v49807327
theorem v12451831 : checked 23 12451831 = true := join 23 12451831 (by decide +kernel) v24903662 v24903663
theorem v6225915 : checked 22 6225915 = true := join 22 6225915 (by decide +kernel) v12451830 v12451831
theorem v3112957 : checked 21 3112957 = true := join 21 3112957 (by decide +kernel) v6225914 v6225915
theorem v1556478 : checked 20 1556478 = true := join 20 1556478 (by decide +kernel) v3112956 v3112957
theorem v6225916 : checked 22 6225916 = true := by decide +kernel
theorem v12451834 : checked 23 12451834 = true := by decide +kernel
theorem v24903670 : checked 24 24903670 = true := by decide +kernel
theorem v49807342 : checked 25 49807342 = true := by decide +kernel
theorem v49807343 : checked 25 49807343 = true := by decide +kernel
theorem v24903671 : checked 24 24903671 = true := join 24 24903671 (by decide +kernel) v49807342 v49807343
theorem v12451835 : checked 23 12451835 = true := join 23 12451835 (by decide +kernel) v24903670 v24903671
theorem v6225917 : checked 22 6225917 = true := join 22 6225917 (by decide +kernel) v12451834 v12451835
theorem v3112958 : checked 21 3112958 = true := join 21 3112958 (by decide +kernel) v6225916 v6225917
theorem v12451836 : checked 23 12451836 = true := by decide +kernel
theorem v24903674 : checked 24 24903674 = true := by decide +kernel
theorem v49807350 : checked 25 49807350 = true := by decide +kernel
theorem v99614702 : checked 26 99614702 = true := by decide +kernel
theorem v199229406 : checked 27 199229406 = true := by decide +kernel
theorem v199229407 : checked 27 199229407 = true := by decide +kernel
theorem v99614703 : checked 26 99614703 = true := join 26 99614703 (by decide +kernel) v199229406 v199229407
theorem v49807351 : checked 25 49807351 = true := join 25 49807351 (by decide +kernel) v99614702 v99614703
theorem v24903675 : checked 24 24903675 = true := join 24 24903675 (by decide +kernel) v49807350 v49807351
theorem v12451837 : checked 23 12451837 = true := join 23 12451837 (by decide +kernel) v24903674 v24903675
theorem v6225918 : checked 22 6225918 = true := join 22 6225918 (by decide +kernel) v12451836 v12451837
theorem v24903676 : checked 24 24903676 = true := by decide +kernel
theorem v49807354 : checked 25 49807354 = true := by decide +kernel
theorem v99614710 : checked 26 99614710 = true := by decide +kernel
theorem v199229422 : checked 27 199229422 = true := by decide +kernel
theorem v199229423 : checked 27 199229423 = true := by decide +kernel
theorem v99614711 : checked 26 99614711 = true := join 26 99614711 (by decide +kernel) v199229422 v199229423
theorem v49807355 : checked 25 49807355 = true := join 25 49807355 (by decide +kernel) v99614710 v99614711
theorem v24903677 : checked 24 24903677 = true := join 24 24903677 (by decide +kernel) v49807354 v49807355
theorem v12451838 : checked 23 12451838 = true := join 23 12451838 (by decide +kernel) v24903676 v24903677
theorem v24903678 : checked 24 24903678 = true := by decide +kernel
theorem v99614716 : checked 26 99614716 = true := by decide +kernel
theorem v199229434 : checked 27 199229434 = true := by decide +kernel
theorem v199229435 : checked 27 199229435 = true := by decide +kernel
theorem v99614717 : checked 26 99614717 = true := join 26 99614717 (by decide +kernel) v199229434 v199229435
theorem v49807358 : checked 25 49807358 = true := join 25 49807358 (by decide +kernel) v99614716 v99614717
theorem v99614718 : checked 26 99614718 = true := by decide +kernel
theorem v199229438 : checked 27 199229438 = true := by decide +kernel
theorem v398458878 : checked 28 398458878 = true := by decide +kernel
theorem v796917758 : checked 29 796917758 = true := by decide +kernel
theorem v1593835518 : checked 30 1593835518 = true := by decide +kernel
theorem v3187671038 : checked 31 3187671038 = true := by decide +kernel
theorem v6375342078 : checked 32 6375342078 = true := by decide +kernel
theorem v12750684158 : checked 33 12750684158 = true := by decide +kernel
theorem v25501368318 : checked 34 25501368318 = true := by decide +kernel
theorem v51002736638 : checked 35 51002736638 = true := by decide +kernel
theorem v102005473278 : checked 36 102005473278 = true := by decide +kernel
theorem v204010946558 : checked 37 204010946558 = true := by decide +kernel
theorem v408021893118 : checked 38 408021893118 = true := by decide +kernel
theorem v816043786238 : checked 39 816043786238 = true := by decide +kernel
theorem v1632087572478 : checked 40 1632087572478 = true := by decide +kernel
theorem v3264175144958 : checked 41 3264175144958 = true := by decide +kernel
theorem v6528350289918 : checked 42 6528350289918 = true := by decide +kernel
theorem v13056700579838 : checked 43 13056700579838 = true := by decide +kernel
theorem v26113401159678 : checked 44 26113401159678 = true := by decide +kernel
theorem v52226802319358 : checked 45 52226802319358 = true := by decide +kernel
theorem v104453604638718 : checked 46 104453604638718 = true := by decide +kernel
theorem v104453604638719 : checked 46 104453604638719 = true := by decide +kernel
theorem v52226802319359 : checked 45 52226802319359 = true := join 45 52226802319359 (by decide +kernel) v104453604638718 v104453604638719
theorem v26113401159679 : checked 44 26113401159679 = true := join 44 26113401159679 (by decide +kernel) v52226802319358 v52226802319359
theorem v13056700579839 : checked 43 13056700579839 = true := join 43 13056700579839 (by decide +kernel) v26113401159678 v26113401159679
theorem v6528350289919 : checked 42 6528350289919 = true := join 42 6528350289919 (by decide +kernel) v13056700579838 v13056700579839
theorem v3264175144959 : checked 41 3264175144959 = true := join 41 3264175144959 (by decide +kernel) v6528350289918 v6528350289919
theorem v1632087572479 : checked 40 1632087572479 = true := join 40 1632087572479 (by decide +kernel) v3264175144958 v3264175144959
theorem v816043786239 : checked 39 816043786239 = true := join 39 816043786239 (by decide +kernel) v1632087572478 v1632087572479
theorem v408021893119 : checked 38 408021893119 = true := join 38 408021893119 (by decide +kernel) v816043786238 v816043786239
theorem v204010946559 : checked 37 204010946559 = true := join 37 204010946559 (by decide +kernel) v408021893118 v408021893119
theorem v102005473279 : checked 36 102005473279 = true := join 36 102005473279 (by decide +kernel) v204010946558 v204010946559
theorem v51002736639 : checked 35 51002736639 = true := join 35 51002736639 (by decide +kernel) v102005473278 v102005473279
theorem v25501368319 : checked 34 25501368319 = true := join 34 25501368319 (by decide +kernel) v51002736638 v51002736639
theorem v12750684159 : checked 33 12750684159 = true := join 33 12750684159 (by decide +kernel) v25501368318 v25501368319
theorem v6375342079 : checked 32 6375342079 = true := join 32 6375342079 (by decide +kernel) v12750684158 v12750684159
theorem v3187671039 : checked 31 3187671039 = true := join 31 3187671039 (by decide +kernel) v6375342078 v6375342079
theorem v1593835519 : checked 30 1593835519 = true := join 30 1593835519 (by decide +kernel) v3187671038 v3187671039
theorem v796917759 : checked 29 796917759 = true := join 29 796917759 (by decide +kernel) v1593835518 v1593835519
theorem v398458879 : checked 28 398458879 = true := join 28 398458879 (by decide +kernel) v796917758 v796917759
theorem v199229439 : checked 27 199229439 = true := join 27 199229439 (by decide +kernel) v398458878 v398458879
theorem v99614719 : checked 26 99614719 = true := join 26 99614719 (by decide +kernel) v199229438 v199229439
theorem v49807359 : checked 25 49807359 = true := join 25 49807359 (by decide +kernel) v99614718 v99614719
theorem v24903679 : checked 24 24903679 = true := join 24 24903679 (by decide +kernel) v49807358 v49807359
theorem v12451839 : checked 23 12451839 = true := join 23 12451839 (by decide +kernel) v24903678 v24903679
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
theorem v760 : checked 9 760 = true := by decide +kernel
theorem v1522 : checked 10 1522 = true := by decide +kernel
theorem v3046 : checked 11 3046 = true := by decide +kernel
theorem v6094 : checked 12 6094 = true := by decide +kernel
theorem v12190 : checked 13 12190 = true := by decide +kernel
theorem v24382 : checked 14 24382 = true := by decide +kernel
theorem v48766 : checked 15 48766 = true := by decide +kernel
theorem v97534 : checked 16 97534 = true := by decide +kernel
theorem v195070 : checked 17 195070 = true := by decide +kernel
theorem v390142 : checked 18 390142 = true := by decide +kernel
theorem v780286 : checked 19 780286 = true := by decide +kernel
theorem v1560574 : checked 20 1560574 = true := by decide +kernel
theorem v3121150 : checked 21 3121150 = true := by decide +kernel
theorem v6242302 : checked 22 6242302 = true := by decide +kernel
theorem v12484606 : checked 23 12484606 = true := by decide +kernel
theorem v24969214 : checked 24 24969214 = true := by decide +kernel
theorem v49938430 : checked 25 49938430 = true := by decide +kernel
theorem v99876862 : checked 26 99876862 = true := by decide +kernel
theorem v199753726 : checked 27 199753726 = true := by decide +kernel
theorem v399507454 : checked 28 399507454 = true := by decide +kernel
theorem v799014910 : checked 29 799014910 = true := by decide +kernel
theorem v1598029822 : checked 30 1598029822 = true := by decide +kernel
theorem v1598029823 : checked 30 1598029823 = true := by decide +kernel
theorem v799014911 : checked 29 799014911 = true := join 29 799014911 (by decide +kernel) v1598029822 v1598029823
theorem v399507455 : checked 28 399507455 = true := join 28 399507455 (by decide +kernel) v799014910 v799014911
theorem v199753727 : checked 27 199753727 = true := join 27 199753727 (by decide +kernel) v399507454 v399507455
theorem v99876863 : checked 26 99876863 = true := join 26 99876863 (by decide +kernel) v199753726 v199753727
theorem v49938431 : checked 25 49938431 = true := join 25 49938431 (by decide +kernel) v99876862 v99876863
theorem v24969215 : checked 24 24969215 = true := join 24 24969215 (by decide +kernel) v49938430 v49938431
theorem v12484607 : checked 23 12484607 = true := join 23 12484607 (by decide +kernel) v24969214 v24969215
theorem v6242303 : checked 22 6242303 = true := join 22 6242303 (by decide +kernel) v12484606 v12484607
theorem v3121151 : checked 21 3121151 = true := join 21 3121151 (by decide +kernel) v6242302 v6242303
theorem v1560575 : checked 20 1560575 = true := join 20 1560575 (by decide +kernel) v3121150 v3121151
theorem v780287 : checked 19 780287 = true := join 19 780287 (by decide +kernel) v1560574 v1560575
theorem v390143 : checked 18 390143 = true := join 18 390143 (by decide +kernel) v780286 v780287
theorem v195071 : checked 17 195071 = true := join 17 195071 (by decide +kernel) v390142 v390143
theorem v97535 : checked 16 97535 = true := join 16 97535 (by decide +kernel) v195070 v195071
theorem v48767 : checked 15 48767 = true := join 15 48767 (by decide +kernel) v97534 v97535
theorem v24383 : checked 14 24383 = true := join 14 24383 (by decide +kernel) v48766 v48767
theorem v12191 : checked 13 12191 = true := join 13 12191 (by decide +kernel) v24382 v24383
theorem v6095 : checked 12 6095 = true := join 12 6095 (by decide +kernel) v12190 v12191
theorem v3047 : checked 11 3047 = true := join 11 3047 (by decide +kernel) v6094 v6095
theorem v1523 : checked 10 1523 = true := join 10 1523 (by decide +kernel) v3046 v3047
theorem v761 : checked 9 761 = true := join 9 761 (by decide +kernel) v1522 v1523
theorem v380 : checked 8 380 = true := join 8 380 (by decide +kernel) v760 v761

end Erdos789
