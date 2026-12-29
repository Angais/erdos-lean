import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v15340 : checked 13 15340 = true := by decide +kernel
theorem v30682 : checked 14 30682 = true := by decide +kernel
theorem v61366 : checked 15 61366 = true := by decide +kernel
theorem v122734 : checked 16 122734 = true := by decide +kernel
theorem v245470 : checked 17 245470 = true := by decide +kernel
theorem v490942 : checked 18 490942 = true := by decide +kernel
theorem v981886 : checked 19 981886 = true := by decide +kernel
theorem v1963774 : checked 20 1963774 = true := by decide +kernel
theorem v3927550 : checked 21 3927550 = true := by decide +kernel
theorem v3927551 : checked 21 3927551 = true := by decide +kernel
theorem v1963775 : checked 20 1963775 = true := join 20 1963775 (by decide +kernel) v3927550 v3927551
theorem v981887 : checked 19 981887 = true := join 19 981887 (by decide +kernel) v1963774 v1963775
theorem v490943 : checked 18 490943 = true := join 18 490943 (by decide +kernel) v981886 v981887
theorem v245471 : checked 17 245471 = true := join 17 245471 (by decide +kernel) v490942 v490943
theorem v122735 : checked 16 122735 = true := join 16 122735 (by decide +kernel) v245470 v245471
theorem v61367 : checked 15 61367 = true := join 15 61367 (by decide +kernel) v122734 v122735
theorem v30683 : checked 14 30683 = true := join 14 30683 (by decide +kernel) v61366 v61367
theorem v15341 : checked 13 15341 = true := join 13 15341 (by decide +kernel) v30682 v30683
theorem v7670 : checked 12 7670 = true := join 12 7670 (by decide +kernel) v15340 v15341
theorem v30684 : checked 14 30684 = true := by decide +kernel
theorem v61370 : checked 15 61370 = true := by decide +kernel
theorem v122742 : checked 16 122742 = true := by decide +kernel
theorem v245486 : checked 17 245486 = true := by decide +kernel
theorem v490974 : checked 18 490974 = true := by decide +kernel
theorem v981950 : checked 19 981950 = true := by decide +kernel
theorem v1963902 : checked 20 1963902 = true := by decide +kernel
theorem v3927806 : checked 21 3927806 = true := by decide +kernel
theorem v7855614 : checked 22 7855614 = true := by decide +kernel
theorem v15711230 : checked 23 15711230 = true := by decide +kernel
theorem v31422462 : checked 24 31422462 = true := by decide +kernel
theorem v62844926 : checked 25 62844926 = true := by decide +kernel
theorem v125689854 : checked 26 125689854 = true := by decide +kernel
theorem v251379710 : checked 27 251379710 = true := by decide +kernel
theorem v502759422 : checked 28 502759422 = true := by decide +kernel
theorem v1005518846 : checked 29 1005518846 = true := by decide +kernel
theorem v2011037694 : checked 30 2011037694 = true := by decide +kernel
theorem v4022075390 : checked 31 4022075390 = true := by decide +kernel
theorem v4022075391 : checked 31 4022075391 = true := by decide +kernel
theorem v2011037695 : checked 30 2011037695 = true := join 30 2011037695 (by decide +kernel) v4022075390 v4022075391
theorem v1005518847 : checked 29 1005518847 = true := join 29 1005518847 (by decide +kernel) v2011037694 v2011037695
theorem v502759423 : checked 28 502759423 = true := join 28 502759423 (by decide +kernel) v1005518846 v1005518847
theorem v251379711 : checked 27 251379711 = true := join 27 251379711 (by decide +kernel) v502759422 v502759423
theorem v125689855 : checked 26 125689855 = true := join 26 125689855 (by decide +kernel) v251379710 v251379711
theorem v62844927 : checked 25 62844927 = true := join 25 62844927 (by decide +kernel) v125689854 v125689855
theorem v31422463 : checked 24 31422463 = true := join 24 31422463 (by decide +kernel) v62844926 v62844927
theorem v15711231 : checked 23 15711231 = true := join 23 15711231 (by decide +kernel) v31422462 v31422463
theorem v7855615 : checked 22 7855615 = true := join 22 7855615 (by decide +kernel) v15711230 v15711231
theorem v3927807 : checked 21 3927807 = true := join 21 3927807 (by decide +kernel) v7855614 v7855615
theorem v1963903 : checked 20 1963903 = true := join 20 1963903 (by decide +kernel) v3927806 v3927807
theorem v981951 : checked 19 981951 = true := join 19 981951 (by decide +kernel) v1963902 v1963903
theorem v490975 : checked 18 490975 = true := join 18 490975 (by decide +kernel) v981950 v981951
theorem v245487 : checked 17 245487 = true := join 17 245487 (by decide +kernel) v490974 v490975
theorem v122743 : checked 16 122743 = true := join 16 122743 (by decide +kernel) v245486 v245487
theorem v61371 : checked 15 61371 = true := join 15 61371 (by decide +kernel) v122742 v122743
theorem v30685 : checked 14 30685 = true := join 14 30685 (by decide +kernel) v61370 v61371
theorem v15342 : checked 13 15342 = true := join 13 15342 (by decide +kernel) v30684 v30685
theorem v61372 : checked 15 61372 = true := by decide +kernel
theorem v122746 : checked 16 122746 = true := by decide +kernel
theorem v245494 : checked 17 245494 = true := by decide +kernel
theorem v490990 : checked 18 490990 = true := by decide +kernel
theorem v981982 : checked 19 981982 = true := by decide +kernel
theorem v1963966 : checked 20 1963966 = true := by decide +kernel
theorem v3927934 : checked 21 3927934 = true := by decide +kernel
theorem v7855870 : checked 22 7855870 = true := by decide +kernel
theorem v15711742 : checked 23 15711742 = true := by decide +kernel
theorem v31423486 : checked 24 31423486 = true := by decide +kernel
theorem v62846974 : checked 25 62846974 = true := by decide +kernel
theorem v125693950 : checked 26 125693950 = true := by decide +kernel
theorem v125693951 : checked 26 125693951 = true := by decide +kernel
theorem v62846975 : checked 25 62846975 = true := join 25 62846975 (by decide +kernel) v125693950 v125693951
theorem v31423487 : checked 24 31423487 = true := join 24 31423487 (by decide +kernel) v62846974 v62846975
theorem v15711743 : checked 23 15711743 = true := join 23 15711743 (by decide +kernel) v31423486 v31423487
theorem v7855871 : checked 22 7855871 = true := join 22 7855871 (by decide +kernel) v15711742 v15711743
theorem v3927935 : checked 21 3927935 = true := join 21 3927935 (by decide +kernel) v7855870 v7855871
theorem v1963967 : checked 20 1963967 = true := join 20 1963967 (by decide +kernel) v3927934 v3927935
theorem v981983 : checked 19 981983 = true := join 19 981983 (by decide +kernel) v1963966 v1963967
theorem v490991 : checked 18 490991 = true := join 18 490991 (by decide +kernel) v981982 v981983
theorem v245495 : checked 17 245495 = true := join 17 245495 (by decide +kernel) v490990 v490991
theorem v122747 : checked 16 122747 = true := join 16 122747 (by decide +kernel) v245494 v245495
theorem v61373 : checked 15 61373 = true := join 15 61373 (by decide +kernel) v122746 v122747
theorem v30686 : checked 14 30686 = true := join 14 30686 (by decide +kernel) v61372 v61373
theorem v122748 : checked 16 122748 = true := by decide +kernel
theorem v245498 : checked 17 245498 = true := by decide +kernel
theorem v490998 : checked 18 490998 = true := by decide +kernel
theorem v981998 : checked 19 981998 = true := by decide +kernel
theorem v1963998 : checked 20 1963998 = true := by decide +kernel
theorem v3927998 : checked 21 3927998 = true := by decide +kernel
theorem v3927999 : checked 21 3927999 = true := by decide +kernel
theorem v1963999 : checked 20 1963999 = true := join 20 1963999 (by decide +kernel) v3927998 v3927999
theorem v981999 : checked 19 981999 = true := join 19 981999 (by decide +kernel) v1963998 v1963999
theorem v490999 : checked 18 490999 = true := join 18 490999 (by decide +kernel) v981998 v981999
theorem v245499 : checked 17 245499 = true := join 17 245499 (by decide +kernel) v490998 v490999
theorem v122749 : checked 16 122749 = true := join 16 122749 (by decide +kernel) v245498 v245499
theorem v61374 : checked 15 61374 = true := join 15 61374 (by decide +kernel) v122748 v122749
theorem v245500 : checked 17 245500 = true := by decide +kernel
theorem v491002 : checked 18 491002 = true := by decide +kernel
theorem v982006 : checked 19 982006 = true := by decide +kernel
theorem v1964014 : checked 20 1964014 = true := by decide +kernel
theorem v3928030 : checked 21 3928030 = true := by decide +kernel
theorem v7856062 : checked 22 7856062 = true := by decide +kernel
theorem v15712126 : checked 23 15712126 = true := by decide +kernel
theorem v31424254 : checked 24 31424254 = true := by decide +kernel
theorem v31424255 : checked 24 31424255 = true := by decide +kernel
theorem v15712127 : checked 23 15712127 = true := join 23 15712127 (by decide +kernel) v31424254 v31424255
theorem v7856063 : checked 22 7856063 = true := join 22 7856063 (by decide +kernel) v15712126 v15712127
theorem v3928031 : checked 21 3928031 = true := join 21 3928031 (by decide +kernel) v7856062 v7856063
theorem v1964015 : checked 20 1964015 = true := join 20 1964015 (by decide +kernel) v3928030 v3928031
theorem v982007 : checked 19 982007 = true := join 19 982007 (by decide +kernel) v1964014 v1964015
theorem v491003 : checked 18 491003 = true := join 18 491003 (by decide +kernel) v982006 v982007
theorem v245501 : checked 17 245501 = true := join 17 245501 (by decide +kernel) v491002 v491003
theorem v122750 : checked 16 122750 = true := join 16 122750 (by decide +kernel) v245500 v245501
theorem v491004 : checked 18 491004 = true := by decide +kernel
theorem v982010 : checked 19 982010 = true := by decide +kernel
theorem v1964022 : checked 20 1964022 = true := by decide +kernel
theorem v3928046 : checked 21 3928046 = true := by decide +kernel
theorem v7856094 : checked 22 7856094 = true := by decide +kernel
theorem v15712190 : checked 23 15712190 = true := by decide +kernel
theorem v31424382 : checked 24 31424382 = true := by decide +kernel
theorem v62848766 : checked 25 62848766 = true := by decide +kernel
theorem v125697534 : checked 26 125697534 = true := by decide +kernel
theorem v251395070 : checked 27 251395070 = true := by decide +kernel
theorem v251395071 : checked 27 251395071 = true := by decide +kernel
theorem v125697535 : checked 26 125697535 = true := join 26 125697535 (by decide +kernel) v251395070 v251395071
theorem v62848767 : checked 25 62848767 = true := join 25 62848767 (by decide +kernel) v125697534 v125697535
theorem v31424383 : checked 24 31424383 = true := join 24 31424383 (by decide +kernel) v62848766 v62848767
theorem v15712191 : checked 23 15712191 = true := join 23 15712191 (by decide +kernel) v31424382 v31424383
theorem v7856095 : checked 22 7856095 = true := join 22 7856095 (by decide +kernel) v15712190 v15712191
theorem v3928047 : checked 21 3928047 = true := join 21 3928047 (by decide +kernel) v7856094 v7856095
theorem v1964023 : checked 20 1964023 = true := join 20 1964023 (by decide +kernel) v3928046 v3928047
theorem v982011 : checked 19 982011 = true := join 19 982011 (by decide +kernel) v1964022 v1964023
theorem v491005 : checked 18 491005 = true := join 18 491005 (by decide +kernel) v982010 v982011
theorem v245502 : checked 17 245502 = true := join 17 245502 (by decide +kernel) v491004 v491005
theorem v982012 : checked 19 982012 = true := by decide +kernel
theorem v1964026 : checked 20 1964026 = true := by decide +kernel
theorem v3928054 : checked 21 3928054 = true := by decide +kernel
theorem v3928055 : checked 21 3928055 = true := by decide +kernel
theorem v1964027 : checked 20 1964027 = true := join 20 1964027 (by decide +kernel) v3928054 v3928055
theorem v982013 : checked 19 982013 = true := join 19 982013 (by decide +kernel) v1964026 v1964027
theorem v491006 : checked 18 491006 = true := join 18 491006 (by decide +kernel) v982012 v982013
theorem v1964028 : checked 20 1964028 = true := by decide +kernel
theorem v3928058 : checked 21 3928058 = true := by decide +kernel
theorem v7856118 : checked 22 7856118 = true := by decide +kernel
theorem v15712238 : checked 23 15712238 = true := by decide +kernel
theorem v31424478 : checked 24 31424478 = true := by decide +kernel
theorem v31424479 : checked 24 31424479 = true := by decide +kernel
theorem v15712239 : checked 23 15712239 = true := join 23 15712239 (by decide +kernel) v31424478 v31424479
theorem v7856119 : checked 22 7856119 = true := join 22 7856119 (by decide +kernel) v15712238 v15712239
theorem v3928059 : checked 21 3928059 = true := join 21 3928059 (by decide +kernel) v7856118 v7856119
theorem v1964029 : checked 20 1964029 = true := join 20 1964029 (by decide +kernel) v3928058 v3928059
theorem v982014 : checked 19 982014 = true := join 19 982014 (by decide +kernel) v1964028 v1964029
theorem v3928060 : checked 21 3928060 = true := by decide +kernel
theorem v7856122 : checked 22 7856122 = true := by decide +kernel
theorem v15712246 : checked 23 15712246 = true := by decide +kernel
theorem v15712247 : checked 23 15712247 = true := by decide +kernel
theorem v7856123 : checked 22 7856123 = true := join 22 7856123 (by decide +kernel) v15712246 v15712247
theorem v3928061 : checked 21 3928061 = true := join 21 3928061 (by decide +kernel) v7856122 v7856123
theorem v1964030 : checked 20 1964030 = true := join 20 1964030 (by decide +kernel) v3928060 v3928061
theorem v7856124 : checked 22 7856124 = true := by decide +kernel
theorem v15712250 : checked 23 15712250 = true := by decide +kernel
theorem v31424502 : checked 24 31424502 = true := by decide +kernel
theorem v62849006 : checked 25 62849006 = true := by decide +kernel
theorem v125698014 : checked 26 125698014 = true := by decide +kernel
theorem v251396030 : checked 27 251396030 = true := by decide +kernel
theorem v502792062 : checked 28 502792062 = true := by decide +kernel
theorem v502792063 : checked 28 502792063 = true := by decide +kernel
theorem v251396031 : checked 27 251396031 = true := join 27 251396031 (by decide +kernel) v502792062 v502792063
theorem v125698015 : checked 26 125698015 = true := join 26 125698015 (by decide +kernel) v251396030 v251396031
theorem v62849007 : checked 25 62849007 = true := join 25 62849007 (by decide +kernel) v125698014 v125698015
theorem v31424503 : checked 24 31424503 = true := join 24 31424503 (by decide +kernel) v62849006 v62849007
theorem v15712251 : checked 23 15712251 = true := join 23 15712251 (by decide +kernel) v31424502 v31424503
theorem v7856125 : checked 22 7856125 = true := join 22 7856125 (by decide +kernel) v15712250 v15712251
theorem v3928062 : checked 21 3928062 = true := join 21 3928062 (by decide +kernel) v7856124 v7856125
theorem v15712252 : checked 23 15712252 = true := by decide +kernel
theorem v31424506 : checked 24 31424506 = true := by decide +kernel
theorem v31424507 : checked 24 31424507 = true := by decide +kernel
theorem v15712253 : checked 23 15712253 = true := join 23 15712253 (by decide +kernel) v31424506 v31424507
theorem v7856126 : checked 22 7856126 = true := join 22 7856126 (by decide +kernel) v15712252 v15712253
theorem v31424508 : checked 24 31424508 = true := by decide +kernel
theorem v62849018 : checked 25 62849018 = true := by decide +kernel
theorem v125698038 : checked 26 125698038 = true := by decide +kernel
theorem v251396078 : checked 27 251396078 = true := by decide +kernel
theorem v251396079 : checked 27 251396079 = true := by decide +kernel
theorem v125698039 : checked 26 125698039 = true := join 26 125698039 (by decide +kernel) v251396078 v251396079
theorem v62849019 : checked 25 62849019 = true := join 25 62849019 (by decide +kernel) v125698038 v125698039
theorem v31424509 : checked 24 31424509 = true := join 24 31424509 (by decide +kernel) v62849018 v62849019
theorem v15712254 : checked 23 15712254 = true := join 23 15712254 (by decide +kernel) v31424508 v31424509
theorem v31424510 : checked 24 31424510 = true := by decide +kernel
theorem v125698044 : checked 26 125698044 = true := by decide +kernel
theorem v251396090 : checked 27 251396090 = true := by decide +kernel
theorem v251396091 : checked 27 251396091 = true := by decide +kernel
theorem v125698045 : checked 26 125698045 = true := join 26 125698045 (by decide +kernel) v251396090 v251396091
theorem v62849022 : checked 25 62849022 = true := join 25 62849022 (by decide +kernel) v125698044 v125698045
theorem v125698046 : checked 26 125698046 = true := by decide +kernel
theorem v502792188 : checked 28 502792188 = true := by decide +kernel
theorem v1005584378 : checked 29 1005584378 = true := by decide +kernel
theorem v2011168758 : checked 30 2011168758 = true := by decide +kernel
theorem v4022337518 : checked 31 4022337518 = true := by decide +kernel
theorem v8044675038 : checked 32 8044675038 = true := by decide +kernel
theorem v16089350078 : checked 33 16089350078 = true := by decide +kernel
theorem v16089350079 : checked 33 16089350079 = true := by decide +kernel
theorem v8044675039 : checked 32 8044675039 = true := join 32 8044675039 (by decide +kernel) v16089350078 v16089350079
theorem v4022337519 : checked 31 4022337519 = true := join 31 4022337519 (by decide +kernel) v8044675038 v8044675039
theorem v2011168759 : checked 30 2011168759 = true := join 30 2011168759 (by decide +kernel) v4022337518 v4022337519
theorem v1005584379 : checked 29 1005584379 = true := join 29 1005584379 (by decide +kernel) v2011168758 v2011168759
theorem v502792189 : checked 28 502792189 = true := join 28 502792189 (by decide +kernel) v1005584378 v1005584379
theorem v251396094 : checked 27 251396094 = true := join 27 251396094 (by decide +kernel) v502792188 v502792189
theorem v502792190 : checked 28 502792190 = true := by decide +kernel
theorem v1005584382 : checked 29 1005584382 = true := by decide +kernel
theorem v2011168766 : checked 30 2011168766 = true := by decide +kernel
theorem v4022337534 : checked 31 4022337534 = true := by decide +kernel
theorem v8044675070 : checked 32 8044675070 = true := by decide +kernel
theorem v16089350142 : checked 33 16089350142 = true := by decide +kernel
theorem v32178700286 : checked 34 32178700286 = true := by decide +kernel
theorem v64357400574 : checked 35 64357400574 = true := by decide +kernel
theorem v128714801150 : checked 36 128714801150 = true := by decide +kernel
theorem v257429602302 : checked 37 257429602302 = true := by decide +kernel
theorem v514859204606 : checked 38 514859204606 = true := by decide +kernel
theorem v1029718409214 : checked 39 1029718409214 = true := by decide +kernel
theorem v2059436818430 : checked 40 2059436818430 = true := by decide +kernel
theorem v4118873636862 : checked 41 4118873636862 = true := by decide +kernel
theorem v8237747273726 : checked 42 8237747273726 = true := by decide +kernel
theorem v16475494547454 : checked 43 16475494547454 = true := by decide +kernel
theorem v32950989094910 : checked 44 32950989094910 = true := by decide +kernel
theorem v65901978189822 : checked 45 65901978189822 = true := by decide +kernel
theorem v131803956379646 : checked 46 131803956379646 = true := by decide +kernel
theorem v131803956379647 : checked 46 131803956379647 = true := by decide +kernel
theorem v65901978189823 : checked 45 65901978189823 = true := join 45 65901978189823 (by decide +kernel) v131803956379646 v131803956379647
theorem v32950989094911 : checked 44 32950989094911 = true := join 44 32950989094911 (by decide +kernel) v65901978189822 v65901978189823
theorem v16475494547455 : checked 43 16475494547455 = true := join 43 16475494547455 (by decide +kernel) v32950989094910 v32950989094911
theorem v8237747273727 : checked 42 8237747273727 = true := join 42 8237747273727 (by decide +kernel) v16475494547454 v16475494547455
theorem v4118873636863 : checked 41 4118873636863 = true := join 41 4118873636863 (by decide +kernel) v8237747273726 v8237747273727
theorem v2059436818431 : checked 40 2059436818431 = true := join 40 2059436818431 (by decide +kernel) v4118873636862 v4118873636863
theorem v1029718409215 : checked 39 1029718409215 = true := join 39 1029718409215 (by decide +kernel) v2059436818430 v2059436818431
theorem v514859204607 : checked 38 514859204607 = true := join 38 514859204607 (by decide +kernel) v1029718409214 v1029718409215
theorem v257429602303 : checked 37 257429602303 = true := join 37 257429602303 (by decide +kernel) v514859204606 v514859204607
theorem v128714801151 : checked 36 128714801151 = true := join 36 128714801151 (by decide +kernel) v257429602302 v257429602303
theorem v64357400575 : checked 35 64357400575 = true := join 35 64357400575 (by decide +kernel) v128714801150 v128714801151
theorem v32178700287 : checked 34 32178700287 = true := join 34 32178700287 (by decide +kernel) v64357400574 v64357400575
theorem v16089350143 : checked 33 16089350143 = true := join 33 16089350143 (by decide +kernel) v32178700286 v32178700287
theorem v8044675071 : checked 32 8044675071 = true := join 32 8044675071 (by decide +kernel) v16089350142 v16089350143
theorem v4022337535 : checked 31 4022337535 = true := join 31 4022337535 (by decide +kernel) v8044675070 v8044675071
theorem v2011168767 : checked 30 2011168767 = true := join 30 2011168767 (by decide +kernel) v4022337534 v4022337535
theorem v1005584383 : checked 29 1005584383 = true := join 29 1005584383 (by decide +kernel) v2011168766 v2011168767
theorem v502792191 : checked 28 502792191 = true := join 28 502792191 (by decide +kernel) v1005584382 v1005584383
theorem v251396095 : checked 27 251396095 = true := join 27 251396095 (by decide +kernel) v502792190 v502792191
theorem v125698047 : checked 26 125698047 = true := join 26 125698047 (by decide +kernel) v251396094 v251396095
theorem v62849023 : checked 25 62849023 = true := join 25 62849023 (by decide +kernel) v125698046 v125698047
theorem v31424511 : checked 24 31424511 = true := join 24 31424511 (by decide +kernel) v62849022 v62849023
theorem v15712255 : checked 23 15712255 = true := join 23 15712255 (by decide +kernel) v31424510 v31424511
theorem v7856127 : checked 22 7856127 = true := join 22 7856127 (by decide +kernel) v15712254 v15712255
theorem v3928063 : checked 21 3928063 = true := join 21 3928063 (by decide +kernel) v7856126 v7856127
theorem v1964031 : checked 20 1964031 = true := join 20 1964031 (by decide +kernel) v3928062 v3928063
theorem v982015 : checked 19 982015 = true := join 19 982015 (by decide +kernel) v1964030 v1964031
theorem v491007 : checked 18 491007 = true := join 18 491007 (by decide +kernel) v982014 v982015
theorem v245503 : checked 17 245503 = true := join 17 245503 (by decide +kernel) v491006 v491007
theorem v122751 : checked 16 122751 = true := join 16 122751 (by decide +kernel) v245502 v245503
theorem v61375 : checked 15 61375 = true := join 15 61375 (by decide +kernel) v122750 v122751
theorem v30687 : checked 14 30687 = true := join 14 30687 (by decide +kernel) v61374 v61375
theorem v15343 : checked 13 15343 = true := join 13 15343 (by decide +kernel) v30686 v30687
theorem v7671 : checked 12 7671 = true := join 12 7671 (by decide +kernel) v15342 v15343
theorem v3835 : checked 11 3835 = true := join 11 3835 (by decide +kernel) v7670 v7671

end Erdos789
