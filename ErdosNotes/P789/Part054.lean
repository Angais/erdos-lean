import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v3804 : checked 11 3804 = true := by decide +kernel
theorem v7610 : checked 12 7610 = true := by decide +kernel
theorem v15222 : checked 13 15222 = true := by decide +kernel
theorem v30446 : checked 14 30446 = true := by decide +kernel
theorem v60894 : checked 15 60894 = true := by decide +kernel
theorem v121790 : checked 16 121790 = true := by decide +kernel
theorem v243582 : checked 17 243582 = true := by decide +kernel
theorem v487166 : checked 18 487166 = true := by decide +kernel
theorem v974334 : checked 19 974334 = true := by decide +kernel
theorem v974335 : checked 19 974335 = true := by decide +kernel
theorem v487167 : checked 18 487167 = true := join 18 487167 (by decide +kernel) v974334 v974335
theorem v243583 : checked 17 243583 = true := join 17 243583 (by decide +kernel) v487166 v487167
theorem v121791 : checked 16 121791 = true := join 16 121791 (by decide +kernel) v243582 v243583
theorem v60895 : checked 15 60895 = true := join 15 60895 (by decide +kernel) v121790 v121791
theorem v30447 : checked 14 30447 = true := join 14 30447 (by decide +kernel) v60894 v60895
theorem v15223 : checked 13 15223 = true := join 13 15223 (by decide +kernel) v30446 v30447
theorem v7611 : checked 12 7611 = true := join 12 7611 (by decide +kernel) v15222 v15223
theorem v3805 : checked 11 3805 = true := join 11 3805 (by decide +kernel) v7610 v7611
theorem v1902 : checked 10 1902 = true := join 10 1902 (by decide +kernel) v3804 v3805
theorem v7612 : checked 12 7612 = true := by decide +kernel
theorem v15226 : checked 13 15226 = true := by decide +kernel
theorem v30454 : checked 14 30454 = true := by decide +kernel
theorem v60910 : checked 15 60910 = true := by decide +kernel
theorem v121822 : checked 16 121822 = true := by decide +kernel
theorem v243646 : checked 17 243646 = true := by decide +kernel
theorem v487294 : checked 18 487294 = true := by decide +kernel
theorem v974590 : checked 19 974590 = true := by decide +kernel
theorem v1949182 : checked 20 1949182 = true := by decide +kernel
theorem v3898366 : checked 21 3898366 = true := by decide +kernel
theorem v7796734 : checked 22 7796734 = true := by decide +kernel
theorem v7796735 : checked 22 7796735 = true := by decide +kernel
theorem v3898367 : checked 21 3898367 = true := join 21 3898367 (by decide +kernel) v7796734 v7796735
theorem v1949183 : checked 20 1949183 = true := join 20 1949183 (by decide +kernel) v3898366 v3898367
theorem v974591 : checked 19 974591 = true := join 19 974591 (by decide +kernel) v1949182 v1949183
theorem v487295 : checked 18 487295 = true := join 18 487295 (by decide +kernel) v974590 v974591
theorem v243647 : checked 17 243647 = true := join 17 243647 (by decide +kernel) v487294 v487295
theorem v121823 : checked 16 121823 = true := join 16 121823 (by decide +kernel) v243646 v243647
theorem v60911 : checked 15 60911 = true := join 15 60911 (by decide +kernel) v121822 v121823
theorem v30455 : checked 14 30455 = true := join 14 30455 (by decide +kernel) v60910 v60911
theorem v15227 : checked 13 15227 = true := join 13 15227 (by decide +kernel) v30454 v30455
theorem v7613 : checked 12 7613 = true := join 12 7613 (by decide +kernel) v15226 v15227
theorem v3806 : checked 11 3806 = true := join 11 3806 (by decide +kernel) v7612 v7613
theorem v15228 : checked 13 15228 = true := by decide +kernel
theorem v30458 : checked 14 30458 = true := by decide +kernel
theorem v60918 : checked 15 60918 = true := by decide +kernel
theorem v121838 : checked 16 121838 = true := by decide +kernel
theorem v243678 : checked 17 243678 = true := by decide +kernel
theorem v487358 : checked 18 487358 = true := by decide +kernel
theorem v974718 : checked 19 974718 = true := by decide +kernel
theorem v1949438 : checked 20 1949438 = true := by decide +kernel
theorem v1949439 : checked 20 1949439 = true := by decide +kernel
theorem v974719 : checked 19 974719 = true := join 19 974719 (by decide +kernel) v1949438 v1949439
theorem v487359 : checked 18 487359 = true := join 18 487359 (by decide +kernel) v974718 v974719
theorem v243679 : checked 17 243679 = true := join 17 243679 (by decide +kernel) v487358 v487359
theorem v121839 : checked 16 121839 = true := join 16 121839 (by decide +kernel) v243678 v243679
theorem v60919 : checked 15 60919 = true := join 15 60919 (by decide +kernel) v121838 v121839
theorem v30459 : checked 14 30459 = true := join 14 30459 (by decide +kernel) v60918 v60919
theorem v15229 : checked 13 15229 = true := join 13 15229 (by decide +kernel) v30458 v30459
theorem v7614 : checked 12 7614 = true := join 12 7614 (by decide +kernel) v15228 v15229
theorem v30460 : checked 14 30460 = true := by decide +kernel
theorem v60922 : checked 15 60922 = true := by decide +kernel
theorem v121846 : checked 16 121846 = true := by decide +kernel
theorem v243694 : checked 17 243694 = true := by decide +kernel
theorem v487390 : checked 18 487390 = true := by decide +kernel
theorem v974782 : checked 19 974782 = true := by decide +kernel
theorem v1949566 : checked 20 1949566 = true := by decide +kernel
theorem v3899134 : checked 21 3899134 = true := by decide +kernel
theorem v7798270 : checked 22 7798270 = true := by decide +kernel
theorem v15596542 : checked 23 15596542 = true := by decide +kernel
theorem v31193086 : checked 24 31193086 = true := by decide +kernel
theorem v62386174 : checked 25 62386174 = true := by decide +kernel
theorem v124772350 : checked 26 124772350 = true := by decide +kernel
theorem v249544702 : checked 27 249544702 = true := by decide +kernel
theorem v499089406 : checked 28 499089406 = true := by decide +kernel
theorem v998178814 : checked 29 998178814 = true := by decide +kernel
theorem v1996357630 : checked 30 1996357630 = true := by decide +kernel
theorem v3992715262 : checked 31 3992715262 = true := by decide +kernel
theorem v7985430526 : checked 32 7985430526 = true := by decide +kernel
theorem v15970861054 : checked 33 15970861054 = true := by decide +kernel
theorem v15970861055 : checked 33 15970861055 = true := by decide +kernel
theorem v7985430527 : checked 32 7985430527 = true := join 32 7985430527 (by decide +kernel) v15970861054 v15970861055
theorem v3992715263 : checked 31 3992715263 = true := join 31 3992715263 (by decide +kernel) v7985430526 v7985430527
theorem v1996357631 : checked 30 1996357631 = true := join 30 1996357631 (by decide +kernel) v3992715262 v3992715263
theorem v998178815 : checked 29 998178815 = true := join 29 998178815 (by decide +kernel) v1996357630 v1996357631
theorem v499089407 : checked 28 499089407 = true := join 28 499089407 (by decide +kernel) v998178814 v998178815
theorem v249544703 : checked 27 249544703 = true := join 27 249544703 (by decide +kernel) v499089406 v499089407
theorem v124772351 : checked 26 124772351 = true := join 26 124772351 (by decide +kernel) v249544702 v249544703
theorem v62386175 : checked 25 62386175 = true := join 25 62386175 (by decide +kernel) v124772350 v124772351
theorem v31193087 : checked 24 31193087 = true := join 24 31193087 (by decide +kernel) v62386174 v62386175
theorem v15596543 : checked 23 15596543 = true := join 23 15596543 (by decide +kernel) v31193086 v31193087
theorem v7798271 : checked 22 7798271 = true := join 22 7798271 (by decide +kernel) v15596542 v15596543
theorem v3899135 : checked 21 3899135 = true := join 21 3899135 (by decide +kernel) v7798270 v7798271
theorem v1949567 : checked 20 1949567 = true := join 20 1949567 (by decide +kernel) v3899134 v3899135
theorem v974783 : checked 19 974783 = true := join 19 974783 (by decide +kernel) v1949566 v1949567
theorem v487391 : checked 18 487391 = true := join 18 487391 (by decide +kernel) v974782 v974783
theorem v243695 : checked 17 243695 = true := join 17 243695 (by decide +kernel) v487390 v487391
theorem v121847 : checked 16 121847 = true := join 16 121847 (by decide +kernel) v243694 v243695
theorem v60923 : checked 15 60923 = true := join 15 60923 (by decide +kernel) v121846 v121847
theorem v30461 : checked 14 30461 = true := join 14 30461 (by decide +kernel) v60922 v60923
theorem v15230 : checked 13 15230 = true := join 13 15230 (by decide +kernel) v30460 v30461
theorem v60924 : checked 15 60924 = true := by decide +kernel
theorem v121850 : checked 16 121850 = true := by decide +kernel
theorem v243702 : checked 17 243702 = true := by decide +kernel
theorem v487406 : checked 18 487406 = true := by decide +kernel
theorem v974814 : checked 19 974814 = true := by decide +kernel
theorem v1949630 : checked 20 1949630 = true := by decide +kernel
theorem v3899262 : checked 21 3899262 = true := by decide +kernel
theorem v7798526 : checked 22 7798526 = true := by decide +kernel
theorem v15597054 : checked 23 15597054 = true := by decide +kernel
theorem v15597055 : checked 23 15597055 = true := by decide +kernel
theorem v7798527 : checked 22 7798527 = true := join 22 7798527 (by decide +kernel) v15597054 v15597055
theorem v3899263 : checked 21 3899263 = true := join 21 3899263 (by decide +kernel) v7798526 v7798527
theorem v1949631 : checked 20 1949631 = true := join 20 1949631 (by decide +kernel) v3899262 v3899263
theorem v974815 : checked 19 974815 = true := join 19 974815 (by decide +kernel) v1949630 v1949631
theorem v487407 : checked 18 487407 = true := join 18 487407 (by decide +kernel) v974814 v974815
theorem v243703 : checked 17 243703 = true := join 17 243703 (by decide +kernel) v487406 v487407
theorem v121851 : checked 16 121851 = true := join 16 121851 (by decide +kernel) v243702 v243703
theorem v60925 : checked 15 60925 = true := join 15 60925 (by decide +kernel) v121850 v121851
theorem v30462 : checked 14 30462 = true := join 14 30462 (by decide +kernel) v60924 v60925
theorem v121852 : checked 16 121852 = true := by decide +kernel
theorem v243706 : checked 17 243706 = true := by decide +kernel
theorem v487414 : checked 18 487414 = true := by decide +kernel
theorem v974830 : checked 19 974830 = true := by decide +kernel
theorem v1949662 : checked 20 1949662 = true := by decide +kernel
theorem v1949663 : checked 20 1949663 = true := by decide +kernel
theorem v974831 : checked 19 974831 = true := join 19 974831 (by decide +kernel) v1949662 v1949663
theorem v487415 : checked 18 487415 = true := join 18 487415 (by decide +kernel) v974830 v974831
theorem v243707 : checked 17 243707 = true := join 17 243707 (by decide +kernel) v487414 v487415
theorem v121853 : checked 16 121853 = true := join 16 121853 (by decide +kernel) v243706 v243707
theorem v60926 : checked 15 60926 = true := join 15 60926 (by decide +kernel) v121852 v121853
theorem v243708 : checked 17 243708 = true := by decide +kernel
theorem v487418 : checked 18 487418 = true := by decide +kernel
theorem v974838 : checked 19 974838 = true := by decide +kernel
theorem v1949678 : checked 20 1949678 = true := by decide +kernel
theorem v3899358 : checked 21 3899358 = true := by decide +kernel
theorem v7798718 : checked 22 7798718 = true := by decide +kernel
theorem v7798719 : checked 22 7798719 = true := by decide +kernel
theorem v3899359 : checked 21 3899359 = true := join 21 3899359 (by decide +kernel) v7798718 v7798719
theorem v1949679 : checked 20 1949679 = true := join 20 1949679 (by decide +kernel) v3899358 v3899359
theorem v974839 : checked 19 974839 = true := join 19 974839 (by decide +kernel) v1949678 v1949679
theorem v487419 : checked 18 487419 = true := join 18 487419 (by decide +kernel) v974838 v974839
theorem v243709 : checked 17 243709 = true := join 17 243709 (by decide +kernel) v487418 v487419
theorem v121854 : checked 16 121854 = true := join 16 121854 (by decide +kernel) v243708 v243709
theorem v487420 : checked 18 487420 = true := by decide +kernel
theorem v974842 : checked 19 974842 = true := by decide +kernel
theorem v1949686 : checked 20 1949686 = true := by decide +kernel
theorem v3899374 : checked 21 3899374 = true := by decide +kernel
theorem v7798750 : checked 22 7798750 = true := by decide +kernel
theorem v15597502 : checked 23 15597502 = true := by decide +kernel
theorem v31195006 : checked 24 31195006 = true := by decide +kernel
theorem v31195007 : checked 24 31195007 = true := by decide +kernel
theorem v15597503 : checked 23 15597503 = true := join 23 15597503 (by decide +kernel) v31195006 v31195007
theorem v7798751 : checked 22 7798751 = true := join 22 7798751 (by decide +kernel) v15597502 v15597503
theorem v3899375 : checked 21 3899375 = true := join 21 3899375 (by decide +kernel) v7798750 v7798751
theorem v1949687 : checked 20 1949687 = true := join 20 1949687 (by decide +kernel) v3899374 v3899375
theorem v974843 : checked 19 974843 = true := join 19 974843 (by decide +kernel) v1949686 v1949687
theorem v487421 : checked 18 487421 = true := join 18 487421 (by decide +kernel) v974842 v974843
theorem v243710 : checked 17 243710 = true := join 17 243710 (by decide +kernel) v487420 v487421
theorem v974844 : checked 19 974844 = true := by decide +kernel
theorem v1949690 : checked 20 1949690 = true := by decide +kernel
theorem v3899382 : checked 21 3899382 = true := by decide +kernel
theorem v3899383 : checked 21 3899383 = true := by decide +kernel
theorem v1949691 : checked 20 1949691 = true := join 20 1949691 (by decide +kernel) v3899382 v3899383
theorem v974845 : checked 19 974845 = true := join 19 974845 (by decide +kernel) v1949690 v1949691
theorem v487422 : checked 18 487422 = true := join 18 487422 (by decide +kernel) v974844 v974845
theorem v1949692 : checked 20 1949692 = true := by decide +kernel
theorem v3899386 : checked 21 3899386 = true := by decide +kernel
theorem v3899387 : checked 21 3899387 = true := by decide +kernel
theorem v1949693 : checked 20 1949693 = true := join 20 1949693 (by decide +kernel) v3899386 v3899387
theorem v974846 : checked 19 974846 = true := join 19 974846 (by decide +kernel) v1949692 v1949693
theorem v3899388 : checked 21 3899388 = true := by decide +kernel
theorem v7798778 : checked 22 7798778 = true := by decide +kernel
theorem v15597558 : checked 23 15597558 = true := by decide +kernel
theorem v15597559 : checked 23 15597559 = true := by decide +kernel
theorem v7798779 : checked 22 7798779 = true := join 22 7798779 (by decide +kernel) v15597558 v15597559
theorem v3899389 : checked 21 3899389 = true := join 21 3899389 (by decide +kernel) v7798778 v7798779
theorem v1949694 : checked 20 1949694 = true := join 20 1949694 (by decide +kernel) v3899388 v3899389
theorem v3899390 : checked 21 3899390 = true := by decide +kernel
theorem v7798782 : checked 22 7798782 = true := by decide +kernel
theorem v15597566 : checked 23 15597566 = true := by decide +kernel
theorem v31195134 : checked 24 31195134 = true := by decide +kernel
theorem v62390270 : checked 25 62390270 = true := by decide +kernel
theorem v124780542 : checked 26 124780542 = true := by decide +kernel
theorem v249561086 : checked 27 249561086 = true := by decide +kernel
theorem v499122174 : checked 28 499122174 = true := by decide +kernel
theorem v998244350 : checked 29 998244350 = true := by decide +kernel
theorem v1996488702 : checked 30 1996488702 = true := by decide +kernel
theorem v3992977406 : checked 31 3992977406 = true := by decide +kernel
theorem v7985954814 : checked 32 7985954814 = true := by decide +kernel
theorem v15971909630 : checked 33 15971909630 = true := by decide +kernel
theorem v31943819262 : checked 34 31943819262 = true := by decide +kernel
theorem v63887638526 : checked 35 63887638526 = true := by decide +kernel
theorem v127775277054 : checked 36 127775277054 = true := by decide +kernel
theorem v255550554110 : checked 37 255550554110 = true := by decide +kernel
theorem v511101108222 : checked 38 511101108222 = true := by decide +kernel
theorem v1022202216446 : checked 39 1022202216446 = true := by decide +kernel
theorem v2044404432894 : checked 40 2044404432894 = true := by decide +kernel
theorem v4088808865790 : checked 41 4088808865790 = true := by decide +kernel
theorem v8177617731582 : checked 42 8177617731582 = true := by decide +kernel
theorem v16355235463166 : checked 43 16355235463166 = true := by decide +kernel
theorem v32710470926334 : checked 44 32710470926334 = true := by decide +kernel
theorem v65420941852670 : checked 45 65420941852670 = true := by decide +kernel
theorem v65420941852671 : checked 45 65420941852671 = true := by decide +kernel
theorem v32710470926335 : checked 44 32710470926335 = true := join 44 32710470926335 (by decide +kernel) v65420941852670 v65420941852671
theorem v16355235463167 : checked 43 16355235463167 = true := join 43 16355235463167 (by decide +kernel) v32710470926334 v32710470926335
theorem v8177617731583 : checked 42 8177617731583 = true := join 42 8177617731583 (by decide +kernel) v16355235463166 v16355235463167
theorem v4088808865791 : checked 41 4088808865791 = true := join 41 4088808865791 (by decide +kernel) v8177617731582 v8177617731583
theorem v2044404432895 : checked 40 2044404432895 = true := join 40 2044404432895 (by decide +kernel) v4088808865790 v4088808865791
theorem v1022202216447 : checked 39 1022202216447 = true := join 39 1022202216447 (by decide +kernel) v2044404432894 v2044404432895
theorem v511101108223 : checked 38 511101108223 = true := join 38 511101108223 (by decide +kernel) v1022202216446 v1022202216447
theorem v255550554111 : checked 37 255550554111 = true := join 37 255550554111 (by decide +kernel) v511101108222 v511101108223
theorem v127775277055 : checked 36 127775277055 = true := join 36 127775277055 (by decide +kernel) v255550554110 v255550554111
theorem v63887638527 : checked 35 63887638527 = true := join 35 63887638527 (by decide +kernel) v127775277054 v127775277055
theorem v31943819263 : checked 34 31943819263 = true := join 34 31943819263 (by decide +kernel) v63887638526 v63887638527
theorem v15971909631 : checked 33 15971909631 = true := join 33 15971909631 (by decide +kernel) v31943819262 v31943819263
theorem v7985954815 : checked 32 7985954815 = true := join 32 7985954815 (by decide +kernel) v15971909630 v15971909631
theorem v3992977407 : checked 31 3992977407 = true := join 31 3992977407 (by decide +kernel) v7985954814 v7985954815
theorem v1996488703 : checked 30 1996488703 = true := join 30 1996488703 (by decide +kernel) v3992977406 v3992977407
theorem v998244351 : checked 29 998244351 = true := join 29 998244351 (by decide +kernel) v1996488702 v1996488703
theorem v499122175 : checked 28 499122175 = true := join 28 499122175 (by decide +kernel) v998244350 v998244351
theorem v249561087 : checked 27 249561087 = true := join 27 249561087 (by decide +kernel) v499122174 v499122175
theorem v124780543 : checked 26 124780543 = true := join 26 124780543 (by decide +kernel) v249561086 v249561087
theorem v62390271 : checked 25 62390271 = true := join 25 62390271 (by decide +kernel) v124780542 v124780543
theorem v31195135 : checked 24 31195135 = true := join 24 31195135 (by decide +kernel) v62390270 v62390271
theorem v15597567 : checked 23 15597567 = true := join 23 15597567 (by decide +kernel) v31195134 v31195135
theorem v7798783 : checked 22 7798783 = true := join 22 7798783 (by decide +kernel) v15597566 v15597567
theorem v3899391 : checked 21 3899391 = true := join 21 3899391 (by decide +kernel) v7798782 v7798783
theorem v1949695 : checked 20 1949695 = true := join 20 1949695 (by decide +kernel) v3899390 v3899391
theorem v974847 : checked 19 974847 = true := join 19 974847 (by decide +kernel) v1949694 v1949695
theorem v487423 : checked 18 487423 = true := join 18 487423 (by decide +kernel) v974846 v974847
theorem v243711 : checked 17 243711 = true := join 17 243711 (by decide +kernel) v487422 v487423
theorem v121855 : checked 16 121855 = true := join 16 121855 (by decide +kernel) v243710 v243711
theorem v60927 : checked 15 60927 = true := join 15 60927 (by decide +kernel) v121854 v121855
theorem v30463 : checked 14 30463 = true := join 14 30463 (by decide +kernel) v60926 v60927
theorem v15231 : checked 13 15231 = true := join 13 15231 (by decide +kernel) v30462 v30463
theorem v7615 : checked 12 7615 = true := join 12 7615 (by decide +kernel) v15230 v15231
theorem v3807 : checked 11 3807 = true := join 11 3807 (by decide +kernel) v7614 v7615
theorem v1903 : checked 10 1903 = true := join 10 1903 (by decide +kernel) v3806 v3807
theorem v951 : checked 9 951 = true := join 9 951 (by decide +kernel) v1902 v1903
theorem v952 : checked 9 952 = true := by decide +kernel
theorem v1906 : checked 10 1906 = true := by decide +kernel
theorem v3814 : checked 11 3814 = true := by decide +kernel
theorem v7630 : checked 12 7630 = true := by decide +kernel
theorem v15262 : checked 13 15262 = true := by decide +kernel
theorem v30526 : checked 14 30526 = true := by decide +kernel
theorem v61054 : checked 15 61054 = true := by decide +kernel
theorem v122110 : checked 16 122110 = true := by decide +kernel
theorem v244222 : checked 17 244222 = true := by decide +kernel
theorem v488446 : checked 18 488446 = true := by decide +kernel
theorem v976894 : checked 19 976894 = true := by decide +kernel
theorem v1953790 : checked 20 1953790 = true := by decide +kernel
theorem v3907582 : checked 21 3907582 = true := by decide +kernel
theorem v7815166 : checked 22 7815166 = true := by decide +kernel
theorem v15630334 : checked 23 15630334 = true := by decide +kernel
theorem v31260670 : checked 24 31260670 = true := by decide +kernel
theorem v62521342 : checked 25 62521342 = true := by decide +kernel
theorem v125042686 : checked 26 125042686 = true := by decide +kernel
theorem v250085374 : checked 27 250085374 = true := by decide +kernel
theorem v250085375 : checked 27 250085375 = true := by decide +kernel
theorem v125042687 : checked 26 125042687 = true := join 26 125042687 (by decide +kernel) v250085374 v250085375
theorem v62521343 : checked 25 62521343 = true := join 25 62521343 (by decide +kernel) v125042686 v125042687
theorem v31260671 : checked 24 31260671 = true := join 24 31260671 (by decide +kernel) v62521342 v62521343
theorem v15630335 : checked 23 15630335 = true := join 23 15630335 (by decide +kernel) v31260670 v31260671
theorem v7815167 : checked 22 7815167 = true := join 22 7815167 (by decide +kernel) v15630334 v15630335
theorem v3907583 : checked 21 3907583 = true := join 21 3907583 (by decide +kernel) v7815166 v7815167
theorem v1953791 : checked 20 1953791 = true := join 20 1953791 (by decide +kernel) v3907582 v3907583
theorem v976895 : checked 19 976895 = true := join 19 976895 (by decide +kernel) v1953790 v1953791
theorem v488447 : checked 18 488447 = true := join 18 488447 (by decide +kernel) v976894 v976895
theorem v244223 : checked 17 244223 = true := join 17 244223 (by decide +kernel) v488446 v488447
theorem v122111 : checked 16 122111 = true := join 16 122111 (by decide +kernel) v244222 v244223
theorem v61055 : checked 15 61055 = true := join 15 61055 (by decide +kernel) v122110 v122111
theorem v30527 : checked 14 30527 = true := join 14 30527 (by decide +kernel) v61054 v61055
theorem v15263 : checked 13 15263 = true := join 13 15263 (by decide +kernel) v30526 v30527
theorem v7631 : checked 12 7631 = true := join 12 7631 (by decide +kernel) v15262 v15263
theorem v3815 : checked 11 3815 = true := join 11 3815 (by decide +kernel) v7630 v7631
theorem v1907 : checked 10 1907 = true := join 10 1907 (by decide +kernel) v3814 v3815
theorem v953 : checked 9 953 = true := join 9 953 (by decide +kernel) v1906 v1907
theorem v476 : checked 8 476 = true := join 8 476 (by decide +kernel) v952 v953
theorem v1908 : checked 10 1908 = true := by decide +kernel
theorem v3818 : checked 11 3818 = true := by decide +kernel
theorem v7638 : checked 12 7638 = true := by decide +kernel
theorem v15278 : checked 13 15278 = true := by decide +kernel
theorem v30558 : checked 14 30558 = true := by decide +kernel
theorem v61118 : checked 15 61118 = true := by decide +kernel
theorem v122238 : checked 16 122238 = true := by decide +kernel
theorem v244478 : checked 17 244478 = true := by decide +kernel
theorem v488958 : checked 18 488958 = true := by decide +kernel
theorem v977918 : checked 19 977918 = true := by decide +kernel
theorem v1955838 : checked 20 1955838 = true := by decide +kernel
theorem v3911678 : checked 21 3911678 = true := by decide +kernel
theorem v7823358 : checked 22 7823358 = true := by decide +kernel
theorem v15646718 : checked 23 15646718 = true := by decide +kernel
theorem v31293438 : checked 24 31293438 = true := by decide +kernel
theorem v62586878 : checked 25 62586878 = true := by decide +kernel
theorem v62586879 : checked 25 62586879 = true := by decide +kernel
theorem v31293439 : checked 24 31293439 = true := join 24 31293439 (by decide +kernel) v62586878 v62586879
theorem v15646719 : checked 23 15646719 = true := join 23 15646719 (by decide +kernel) v31293438 v31293439
theorem v7823359 : checked 22 7823359 = true := join 22 7823359 (by decide +kernel) v15646718 v15646719
theorem v3911679 : checked 21 3911679 = true := join 21 3911679 (by decide +kernel) v7823358 v7823359
theorem v1955839 : checked 20 1955839 = true := join 20 1955839 (by decide +kernel) v3911678 v3911679
theorem v977919 : checked 19 977919 = true := join 19 977919 (by decide +kernel) v1955838 v1955839
theorem v488959 : checked 18 488959 = true := join 18 488959 (by decide +kernel) v977918 v977919
theorem v244479 : checked 17 244479 = true := join 17 244479 (by decide +kernel) v488958 v488959
theorem v122239 : checked 16 122239 = true := join 16 122239 (by decide +kernel) v244478 v244479
theorem v61119 : checked 15 61119 = true := join 15 61119 (by decide +kernel) v122238 v122239
theorem v30559 : checked 14 30559 = true := join 14 30559 (by decide +kernel) v61118 v61119
theorem v15279 : checked 13 15279 = true := join 13 15279 (by decide +kernel) v30558 v30559
theorem v7639 : checked 12 7639 = true := join 12 7639 (by decide +kernel) v15278 v15279
theorem v3819 : checked 11 3819 = true := join 11 3819 (by decide +kernel) v7638 v7639
theorem v1909 : checked 10 1909 = true := join 10 1909 (by decide +kernel) v3818 v3819
theorem v954 : checked 9 954 = true := join 9 954 (by decide +kernel) v1908 v1909
theorem v3820 : checked 11 3820 = true := by decide +kernel
theorem v7642 : checked 12 7642 = true := by decide +kernel
theorem v15286 : checked 13 15286 = true := by decide +kernel
theorem v30574 : checked 14 30574 = true := by decide +kernel
theorem v61150 : checked 15 61150 = true := by decide +kernel
theorem v122302 : checked 16 122302 = true := by decide +kernel
theorem v244606 : checked 17 244606 = true := by decide +kernel
theorem v489214 : checked 18 489214 = true := by decide +kernel
theorem v978430 : checked 19 978430 = true := by decide +kernel
theorem v1956862 : checked 20 1956862 = true := by decide +kernel
theorem v3913726 : checked 21 3913726 = true := by decide +kernel
theorem v7827454 : checked 22 7827454 = true := by decide +kernel
theorem v15654910 : checked 23 15654910 = true := by decide +kernel
theorem v31309822 : checked 24 31309822 = true := by decide +kernel
theorem v31309823 : checked 24 31309823 = true := by decide +kernel
theorem v15654911 : checked 23 15654911 = true := join 23 15654911 (by decide +kernel) v31309822 v31309823
theorem v7827455 : checked 22 7827455 = true := join 22 7827455 (by decide +kernel) v15654910 v15654911
theorem v3913727 : checked 21 3913727 = true := join 21 3913727 (by decide +kernel) v7827454 v7827455
theorem v1956863 : checked 20 1956863 = true := join 20 1956863 (by decide +kernel) v3913726 v3913727
theorem v978431 : checked 19 978431 = true := join 19 978431 (by decide +kernel) v1956862 v1956863
theorem v489215 : checked 18 489215 = true := join 18 489215 (by decide +kernel) v978430 v978431
theorem v244607 : checked 17 244607 = true := join 17 244607 (by decide +kernel) v489214 v489215
theorem v122303 : checked 16 122303 = true := join 16 122303 (by decide +kernel) v244606 v244607
theorem v61151 : checked 15 61151 = true := join 15 61151 (by decide +kernel) v122302 v122303
theorem v30575 : checked 14 30575 = true := join 14 30575 (by decide +kernel) v61150 v61151
theorem v15287 : checked 13 15287 = true := join 13 15287 (by decide +kernel) v30574 v30575
theorem v7643 : checked 12 7643 = true := join 12 7643 (by decide +kernel) v15286 v15287
theorem v3821 : checked 11 3821 = true := join 11 3821 (by decide +kernel) v7642 v7643
theorem v1910 : checked 10 1910 = true := join 10 1910 (by decide +kernel) v3820 v3821

end Erdos789
