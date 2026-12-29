import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v65524 : checked 15 65524 = true := by decide +kernel
theorem v131050 : checked 16 131050 = true := by decide +kernel
theorem v262102 : checked 17 262102 = true := by decide +kernel
theorem v524206 : checked 18 524206 = true := by decide +kernel
theorem v1048414 : checked 19 1048414 = true := by decide +kernel
theorem v2096830 : checked 20 2096830 = true := by decide +kernel
theorem v4193662 : checked 21 4193662 = true := by decide +kernel
theorem v8387326 : checked 22 8387326 = true := by decide +kernel
theorem v16774654 : checked 23 16774654 = true := by decide +kernel
theorem v33549310 : checked 24 33549310 = true := by decide +kernel
theorem v67098622 : checked 25 67098622 = true := by decide +kernel
theorem v134197246 : checked 26 134197246 = true := by decide +kernel
theorem v268394494 : checked 27 268394494 = true := by decide +kernel
theorem v536788990 : checked 28 536788990 = true := by decide +kernel
theorem v1073577982 : checked 29 1073577982 = true := by decide +kernel
theorem v2147155966 : checked 30 2147155966 = true := by decide +kernel
theorem v4294311934 : checked 31 4294311934 = true := by decide +kernel
theorem v8588623870 : checked 32 8588623870 = true := by decide +kernel
theorem v17177247742 : checked 33 17177247742 = true := by decide +kernel
theorem v34354495486 : checked 34 34354495486 = true := by decide +kernel
theorem v68708990974 : checked 35 68708990974 = true := by decide +kernel
theorem v137417981950 : checked 36 137417981950 = true := by decide +kernel
theorem v274835963902 : checked 37 274835963902 = true := by decide +kernel
theorem v549671927806 : checked 38 549671927806 = true := by decide +kernel
theorem v1099343855614 : checked 39 1099343855614 = true := by decide +kernel
theorem v2198687711230 : checked 40 2198687711230 = true := by decide +kernel
theorem v4397375422462 : checked 41 4397375422462 = true := by decide +kernel
theorem v4397375422463 : checked 41 4397375422463 = true := by decide +kernel
theorem v2198687711231 : checked 40 2198687711231 = true := join 40 2198687711231 (by decide +kernel) v4397375422462 v4397375422463
theorem v1099343855615 : checked 39 1099343855615 = true := join 39 1099343855615 (by decide +kernel) v2198687711230 v2198687711231
theorem v549671927807 : checked 38 549671927807 = true := join 38 549671927807 (by decide +kernel) v1099343855614 v1099343855615
theorem v274835963903 : checked 37 274835963903 = true := join 37 274835963903 (by decide +kernel) v549671927806 v549671927807
theorem v137417981951 : checked 36 137417981951 = true := join 36 137417981951 (by decide +kernel) v274835963902 v274835963903
theorem v68708990975 : checked 35 68708990975 = true := join 35 68708990975 (by decide +kernel) v137417981950 v137417981951
theorem v34354495487 : checked 34 34354495487 = true := join 34 34354495487 (by decide +kernel) v68708990974 v68708990975
theorem v17177247743 : checked 33 17177247743 = true := join 33 17177247743 (by decide +kernel) v34354495486 v34354495487
theorem v8588623871 : checked 32 8588623871 = true := join 32 8588623871 (by decide +kernel) v17177247742 v17177247743
theorem v4294311935 : checked 31 4294311935 = true := join 31 4294311935 (by decide +kernel) v8588623870 v8588623871
theorem v2147155967 : checked 30 2147155967 = true := join 30 2147155967 (by decide +kernel) v4294311934 v4294311935
theorem v1073577983 : checked 29 1073577983 = true := join 29 1073577983 (by decide +kernel) v2147155966 v2147155967
theorem v536788991 : checked 28 536788991 = true := join 28 536788991 (by decide +kernel) v1073577982 v1073577983
theorem v268394495 : checked 27 268394495 = true := join 27 268394495 (by decide +kernel) v536788990 v536788991
theorem v134197247 : checked 26 134197247 = true := join 26 134197247 (by decide +kernel) v268394494 v268394495
theorem v67098623 : checked 25 67098623 = true := join 25 67098623 (by decide +kernel) v134197246 v134197247
theorem v33549311 : checked 24 33549311 = true := join 24 33549311 (by decide +kernel) v67098622 v67098623
theorem v16774655 : checked 23 16774655 = true := join 23 16774655 (by decide +kernel) v33549310 v33549311
theorem v8387327 : checked 22 8387327 = true := join 22 8387327 (by decide +kernel) v16774654 v16774655
theorem v4193663 : checked 21 4193663 = true := join 21 4193663 (by decide +kernel) v8387326 v8387327
theorem v2096831 : checked 20 2096831 = true := join 20 2096831 (by decide +kernel) v4193662 v4193663
theorem v1048415 : checked 19 1048415 = true := join 19 1048415 (by decide +kernel) v2096830 v2096831
theorem v524207 : checked 18 524207 = true := join 18 524207 (by decide +kernel) v1048414 v1048415
theorem v262103 : checked 17 262103 = true := join 17 262103 (by decide +kernel) v524206 v524207
theorem v131051 : checked 16 131051 = true := join 16 131051 (by decide +kernel) v262102 v262103
theorem v65525 : checked 15 65525 = true := join 15 65525 (by decide +kernel) v131050 v131051
theorem v32762 : checked 14 32762 = true := join 14 32762 (by decide +kernel) v65524 v65525
theorem v131052 : checked 16 131052 = true := by decide +kernel
theorem v262106 : checked 17 262106 = true := by decide +kernel
theorem v524214 : checked 18 524214 = true := by decide +kernel
theorem v1048430 : checked 19 1048430 = true := by decide +kernel
theorem v2096862 : checked 20 2096862 = true := by decide +kernel
theorem v4193726 : checked 21 4193726 = true := by decide +kernel
theorem v8387454 : checked 22 8387454 = true := by decide +kernel
theorem v16774910 : checked 23 16774910 = true := by decide +kernel
theorem v33549822 : checked 24 33549822 = true := by decide +kernel
theorem v67099646 : checked 25 67099646 = true := by decide +kernel
theorem v134199294 : checked 26 134199294 = true := by decide +kernel
theorem v268398590 : checked 27 268398590 = true := by decide +kernel
theorem v536797182 : checked 28 536797182 = true := by decide +kernel
theorem v1073594366 : checked 29 1073594366 = true := by decide +kernel
theorem v2147188734 : checked 30 2147188734 = true := by decide +kernel
theorem v4294377470 : checked 31 4294377470 = true := by decide +kernel
theorem v8588754942 : checked 32 8588754942 = true := by decide +kernel
theorem v17177509886 : checked 33 17177509886 = true := by decide +kernel
theorem v34355019774 : checked 34 34355019774 = true := by decide +kernel
theorem v68710039550 : checked 35 68710039550 = true := by decide +kernel
theorem v137420079102 : checked 36 137420079102 = true := by decide +kernel
theorem v274840158206 : checked 37 274840158206 = true := by decide +kernel
theorem v549680316414 : checked 38 549680316414 = true := by decide +kernel
theorem v549680316415 : checked 38 549680316415 = true := by decide +kernel
theorem v274840158207 : checked 37 274840158207 = true := join 37 274840158207 (by decide +kernel) v549680316414 v549680316415
theorem v137420079103 : checked 36 137420079103 = true := join 36 137420079103 (by decide +kernel) v274840158206 v274840158207
theorem v68710039551 : checked 35 68710039551 = true := join 35 68710039551 (by decide +kernel) v137420079102 v137420079103
theorem v34355019775 : checked 34 34355019775 = true := join 34 34355019775 (by decide +kernel) v68710039550 v68710039551
theorem v17177509887 : checked 33 17177509887 = true := join 33 17177509887 (by decide +kernel) v34355019774 v34355019775
theorem v8588754943 : checked 32 8588754943 = true := join 32 8588754943 (by decide +kernel) v17177509886 v17177509887
theorem v4294377471 : checked 31 4294377471 = true := join 31 4294377471 (by decide +kernel) v8588754942 v8588754943
theorem v2147188735 : checked 30 2147188735 = true := join 30 2147188735 (by decide +kernel) v4294377470 v4294377471
theorem v1073594367 : checked 29 1073594367 = true := join 29 1073594367 (by decide +kernel) v2147188734 v2147188735
theorem v536797183 : checked 28 536797183 = true := join 28 536797183 (by decide +kernel) v1073594366 v1073594367
theorem v268398591 : checked 27 268398591 = true := join 27 268398591 (by decide +kernel) v536797182 v536797183
theorem v134199295 : checked 26 134199295 = true := join 26 134199295 (by decide +kernel) v268398590 v268398591
theorem v67099647 : checked 25 67099647 = true := join 25 67099647 (by decide +kernel) v134199294 v134199295
theorem v33549823 : checked 24 33549823 = true := join 24 33549823 (by decide +kernel) v67099646 v67099647
theorem v16774911 : checked 23 16774911 = true := join 23 16774911 (by decide +kernel) v33549822 v33549823
theorem v8387455 : checked 22 8387455 = true := join 22 8387455 (by decide +kernel) v16774910 v16774911
theorem v4193727 : checked 21 4193727 = true := join 21 4193727 (by decide +kernel) v8387454 v8387455
theorem v2096863 : checked 20 2096863 = true := join 20 2096863 (by decide +kernel) v4193726 v4193727
theorem v1048431 : checked 19 1048431 = true := join 19 1048431 (by decide +kernel) v2096862 v2096863
theorem v524215 : checked 18 524215 = true := join 18 524215 (by decide +kernel) v1048430 v1048431
theorem v262107 : checked 17 262107 = true := join 17 262107 (by decide +kernel) v524214 v524215
theorem v131053 : checked 16 131053 = true := join 16 131053 (by decide +kernel) v262106 v262107
theorem v65526 : checked 15 65526 = true := join 15 65526 (by decide +kernel) v131052 v131053
theorem v262108 : checked 17 262108 = true := by decide +kernel
theorem v524218 : checked 18 524218 = true := by decide +kernel
theorem v1048438 : checked 19 1048438 = true := by decide +kernel
theorem v2096878 : checked 20 2096878 = true := by decide +kernel
theorem v4193758 : checked 21 4193758 = true := by decide +kernel
theorem v8387518 : checked 22 8387518 = true := by decide +kernel
theorem v16775038 : checked 23 16775038 = true := by decide +kernel
theorem v33550078 : checked 24 33550078 = true := by decide +kernel
theorem v67100158 : checked 25 67100158 = true := by decide +kernel
theorem v134200318 : checked 26 134200318 = true := by decide +kernel
theorem v268400638 : checked 27 268400638 = true := by decide +kernel
theorem v536801278 : checked 28 536801278 = true := by decide +kernel
theorem v1073602558 : checked 29 1073602558 = true := by decide +kernel
theorem v2147205118 : checked 30 2147205118 = true := by decide +kernel
theorem v4294410238 : checked 31 4294410238 = true := by decide +kernel
theorem v8588820478 : checked 32 8588820478 = true := by decide +kernel
theorem v17177640958 : checked 33 17177640958 = true := by decide +kernel
theorem v34355281918 : checked 34 34355281918 = true := by decide +kernel
theorem v68710563838 : checked 35 68710563838 = true := by decide +kernel
theorem v137421127678 : checked 36 137421127678 = true := by decide +kernel
theorem v274842255358 : checked 37 274842255358 = true := by decide +kernel
theorem v549684510718 : checked 38 549684510718 = true := by decide +kernel
theorem v549684510719 : checked 38 549684510719 = true := by decide +kernel
theorem v274842255359 : checked 37 274842255359 = true := join 37 274842255359 (by decide +kernel) v549684510718 v549684510719
theorem v137421127679 : checked 36 137421127679 = true := join 36 137421127679 (by decide +kernel) v274842255358 v274842255359
theorem v68710563839 : checked 35 68710563839 = true := join 35 68710563839 (by decide +kernel) v137421127678 v137421127679
theorem v34355281919 : checked 34 34355281919 = true := join 34 34355281919 (by decide +kernel) v68710563838 v68710563839
theorem v17177640959 : checked 33 17177640959 = true := join 33 17177640959 (by decide +kernel) v34355281918 v34355281919
theorem v8588820479 : checked 32 8588820479 = true := join 32 8588820479 (by decide +kernel) v17177640958 v17177640959
theorem v4294410239 : checked 31 4294410239 = true := join 31 4294410239 (by decide +kernel) v8588820478 v8588820479
theorem v2147205119 : checked 30 2147205119 = true := join 30 2147205119 (by decide +kernel) v4294410238 v4294410239
theorem v1073602559 : checked 29 1073602559 = true := join 29 1073602559 (by decide +kernel) v2147205118 v2147205119
theorem v536801279 : checked 28 536801279 = true := join 28 536801279 (by decide +kernel) v1073602558 v1073602559
theorem v268400639 : checked 27 268400639 = true := join 27 268400639 (by decide +kernel) v536801278 v536801279
theorem v134200319 : checked 26 134200319 = true := join 26 134200319 (by decide +kernel) v268400638 v268400639
theorem v67100159 : checked 25 67100159 = true := join 25 67100159 (by decide +kernel) v134200318 v134200319
theorem v33550079 : checked 24 33550079 = true := join 24 33550079 (by decide +kernel) v67100158 v67100159
theorem v16775039 : checked 23 16775039 = true := join 23 16775039 (by decide +kernel) v33550078 v33550079
theorem v8387519 : checked 22 8387519 = true := join 22 8387519 (by decide +kernel) v16775038 v16775039
theorem v4193759 : checked 21 4193759 = true := join 21 4193759 (by decide +kernel) v8387518 v8387519
theorem v2096879 : checked 20 2096879 = true := join 20 2096879 (by decide +kernel) v4193758 v4193759
theorem v1048439 : checked 19 1048439 = true := join 19 1048439 (by decide +kernel) v2096878 v2096879
theorem v524219 : checked 18 524219 = true := join 18 524219 (by decide +kernel) v1048438 v1048439
theorem v262109 : checked 17 262109 = true := join 17 262109 (by decide +kernel) v524218 v524219
theorem v131054 : checked 16 131054 = true := join 16 131054 (by decide +kernel) v262108 v262109
theorem v524220 : checked 18 524220 = true := by decide +kernel
theorem v1048442 : checked 19 1048442 = true := by decide +kernel
theorem v2096886 : checked 20 2096886 = true := by decide +kernel
theorem v4193774 : checked 21 4193774 = true := by decide +kernel
theorem v8387550 : checked 22 8387550 = true := by decide +kernel
theorem v16775102 : checked 23 16775102 = true := by decide +kernel
theorem v33550206 : checked 24 33550206 = true := by decide +kernel
theorem v67100414 : checked 25 67100414 = true := by decide +kernel
theorem v134200830 : checked 26 134200830 = true := by decide +kernel
theorem v268401662 : checked 27 268401662 = true := by decide +kernel
theorem v536803326 : checked 28 536803326 = true := by decide +kernel
theorem v1073606654 : checked 29 1073606654 = true := by decide +kernel
theorem v2147213310 : checked 30 2147213310 = true := by decide +kernel
theorem v4294426622 : checked 31 4294426622 = true := by decide +kernel
theorem v8588853246 : checked 32 8588853246 = true := by decide +kernel
theorem v17177706494 : checked 33 17177706494 = true := by decide +kernel
theorem v34355412990 : checked 34 34355412990 = true := by decide +kernel
theorem v68710825982 : checked 35 68710825982 = true := by decide +kernel
theorem v137421651966 : checked 36 137421651966 = true := by decide +kernel
theorem v274843303934 : checked 37 274843303934 = true := by decide +kernel
theorem v549686607870 : checked 38 549686607870 = true := by decide +kernel
theorem v1099373215742 : checked 39 1099373215742 = true := by decide +kernel
theorem v2198746431486 : checked 40 2198746431486 = true := by decide +kernel
theorem v4397492862974 : checked 41 4397492862974 = true := by decide +kernel
theorem v4397492862975 : checked 41 4397492862975 = true := by decide +kernel
theorem v2198746431487 : checked 40 2198746431487 = true := join 40 2198746431487 (by decide +kernel) v4397492862974 v4397492862975
theorem v1099373215743 : checked 39 1099373215743 = true := join 39 1099373215743 (by decide +kernel) v2198746431486 v2198746431487
theorem v549686607871 : checked 38 549686607871 = true := join 38 549686607871 (by decide +kernel) v1099373215742 v1099373215743
theorem v274843303935 : checked 37 274843303935 = true := join 37 274843303935 (by decide +kernel) v549686607870 v549686607871
theorem v137421651967 : checked 36 137421651967 = true := join 36 137421651967 (by decide +kernel) v274843303934 v274843303935
theorem v68710825983 : checked 35 68710825983 = true := join 35 68710825983 (by decide +kernel) v137421651966 v137421651967
theorem v34355412991 : checked 34 34355412991 = true := join 34 34355412991 (by decide +kernel) v68710825982 v68710825983
theorem v17177706495 : checked 33 17177706495 = true := join 33 17177706495 (by decide +kernel) v34355412990 v34355412991
theorem v8588853247 : checked 32 8588853247 = true := join 32 8588853247 (by decide +kernel) v17177706494 v17177706495
theorem v4294426623 : checked 31 4294426623 = true := join 31 4294426623 (by decide +kernel) v8588853246 v8588853247
theorem v2147213311 : checked 30 2147213311 = true := join 30 2147213311 (by decide +kernel) v4294426622 v4294426623
theorem v1073606655 : checked 29 1073606655 = true := join 29 1073606655 (by decide +kernel) v2147213310 v2147213311
theorem v536803327 : checked 28 536803327 = true := join 28 536803327 (by decide +kernel) v1073606654 v1073606655
theorem v268401663 : checked 27 268401663 = true := join 27 268401663 (by decide +kernel) v536803326 v536803327
theorem v134200831 : checked 26 134200831 = true := join 26 134200831 (by decide +kernel) v268401662 v268401663
theorem v67100415 : checked 25 67100415 = true := join 25 67100415 (by decide +kernel) v134200830 v134200831
theorem v33550207 : checked 24 33550207 = true := join 24 33550207 (by decide +kernel) v67100414 v67100415
theorem v16775103 : checked 23 16775103 = true := join 23 16775103 (by decide +kernel) v33550206 v33550207
theorem v8387551 : checked 22 8387551 = true := join 22 8387551 (by decide +kernel) v16775102 v16775103
theorem v4193775 : checked 21 4193775 = true := join 21 4193775 (by decide +kernel) v8387550 v8387551
theorem v2096887 : checked 20 2096887 = true := join 20 2096887 (by decide +kernel) v4193774 v4193775
theorem v1048443 : checked 19 1048443 = true := join 19 1048443 (by decide +kernel) v2096886 v2096887
theorem v524221 : checked 18 524221 = true := join 18 524221 (by decide +kernel) v1048442 v1048443
theorem v262110 : checked 17 262110 = true := join 17 262110 (by decide +kernel) v524220 v524221
theorem v1048444 : checked 19 1048444 = true := by decide +kernel
theorem v2096890 : checked 20 2096890 = true := by decide +kernel
theorem v4193782 : checked 21 4193782 = true := by decide +kernel
theorem v8387566 : checked 22 8387566 = true := by decide +kernel
theorem v16775134 : checked 23 16775134 = true := by decide +kernel
theorem v33550270 : checked 24 33550270 = true := by decide +kernel
theorem v67100542 : checked 25 67100542 = true := by decide +kernel
theorem v134201086 : checked 26 134201086 = true := by decide +kernel
theorem v268402174 : checked 27 268402174 = true := by decide +kernel
theorem v536804350 : checked 28 536804350 = true := by decide +kernel
theorem v1073608702 : checked 29 1073608702 = true := by decide +kernel
theorem v2147217406 : checked 30 2147217406 = true := by decide +kernel
theorem v4294434814 : checked 31 4294434814 = true := by decide +kernel
theorem v8588869630 : checked 32 8588869630 = true := by decide +kernel
theorem v17177739262 : checked 33 17177739262 = true := by decide +kernel
theorem v34355478526 : checked 34 34355478526 = true := by decide +kernel
theorem v68710957054 : checked 35 68710957054 = true := by decide +kernel
theorem v137421914110 : checked 36 137421914110 = true := by decide +kernel
theorem v274843828222 : checked 37 274843828222 = true := by decide +kernel
theorem v549687656446 : checked 38 549687656446 = true := by decide +kernel
theorem v1099375312894 : checked 39 1099375312894 = true := by decide +kernel
theorem v1099375312895 : checked 39 1099375312895 = true := by decide +kernel
theorem v549687656447 : checked 38 549687656447 = true := join 38 549687656447 (by decide +kernel) v1099375312894 v1099375312895
theorem v274843828223 : checked 37 274843828223 = true := join 37 274843828223 (by decide +kernel) v549687656446 v549687656447
theorem v137421914111 : checked 36 137421914111 = true := join 36 137421914111 (by decide +kernel) v274843828222 v274843828223
theorem v68710957055 : checked 35 68710957055 = true := join 35 68710957055 (by decide +kernel) v137421914110 v137421914111
theorem v34355478527 : checked 34 34355478527 = true := join 34 34355478527 (by decide +kernel) v68710957054 v68710957055
theorem v17177739263 : checked 33 17177739263 = true := join 33 17177739263 (by decide +kernel) v34355478526 v34355478527
theorem v8588869631 : checked 32 8588869631 = true := join 32 8588869631 (by decide +kernel) v17177739262 v17177739263
theorem v4294434815 : checked 31 4294434815 = true := join 31 4294434815 (by decide +kernel) v8588869630 v8588869631
theorem v2147217407 : checked 30 2147217407 = true := join 30 2147217407 (by decide +kernel) v4294434814 v4294434815
theorem v1073608703 : checked 29 1073608703 = true := join 29 1073608703 (by decide +kernel) v2147217406 v2147217407
theorem v536804351 : checked 28 536804351 = true := join 28 536804351 (by decide +kernel) v1073608702 v1073608703
theorem v268402175 : checked 27 268402175 = true := join 27 268402175 (by decide +kernel) v536804350 v536804351
theorem v134201087 : checked 26 134201087 = true := join 26 134201087 (by decide +kernel) v268402174 v268402175
theorem v67100543 : checked 25 67100543 = true := join 25 67100543 (by decide +kernel) v134201086 v134201087
theorem v33550271 : checked 24 33550271 = true := join 24 33550271 (by decide +kernel) v67100542 v67100543
theorem v16775135 : checked 23 16775135 = true := join 23 16775135 (by decide +kernel) v33550270 v33550271
theorem v8387567 : checked 22 8387567 = true := join 22 8387567 (by decide +kernel) v16775134 v16775135
theorem v4193783 : checked 21 4193783 = true := join 21 4193783 (by decide +kernel) v8387566 v8387567
theorem v2096891 : checked 20 2096891 = true := join 20 2096891 (by decide +kernel) v4193782 v4193783
theorem v1048445 : checked 19 1048445 = true := join 19 1048445 (by decide +kernel) v2096890 v2096891
theorem v524222 : checked 18 524222 = true := join 18 524222 (by decide +kernel) v1048444 v1048445
theorem v2096892 : checked 20 2096892 = true := by decide +kernel
theorem v4193786 : checked 21 4193786 = true := by decide +kernel
theorem v8387574 : checked 22 8387574 = true := by decide +kernel
theorem v16775150 : checked 23 16775150 = true := by decide +kernel
theorem v33550302 : checked 24 33550302 = true := by decide +kernel
theorem v67100606 : checked 25 67100606 = true := by decide +kernel
theorem v134201214 : checked 26 134201214 = true := by decide +kernel
theorem v268402430 : checked 27 268402430 = true := by decide +kernel
theorem v536804862 : checked 28 536804862 = true := by decide +kernel
theorem v1073609726 : checked 29 1073609726 = true := by decide +kernel
theorem v2147219454 : checked 30 2147219454 = true := by decide +kernel
theorem v4294438910 : checked 31 4294438910 = true := by decide +kernel
theorem v8588877822 : checked 32 8588877822 = true := by decide +kernel
theorem v17177755646 : checked 33 17177755646 = true := by decide +kernel
theorem v34355511294 : checked 34 34355511294 = true := by decide +kernel
theorem v68711022590 : checked 35 68711022590 = true := by decide +kernel
theorem v137422045182 : checked 36 137422045182 = true := by decide +kernel
theorem v274844090366 : checked 37 274844090366 = true := by decide +kernel
theorem v549688180734 : checked 38 549688180734 = true := by decide +kernel
theorem v1099376361470 : checked 39 1099376361470 = true := by decide +kernel
theorem v2198752722942 : checked 40 2198752722942 = true := by decide +kernel
theorem v4397505445886 : checked 41 4397505445886 = true := by decide +kernel
theorem v4397505445887 : checked 41 4397505445887 = true := by decide +kernel
theorem v2198752722943 : checked 40 2198752722943 = true := join 40 2198752722943 (by decide +kernel) v4397505445886 v4397505445887
theorem v1099376361471 : checked 39 1099376361471 = true := join 39 1099376361471 (by decide +kernel) v2198752722942 v2198752722943
theorem v549688180735 : checked 38 549688180735 = true := join 38 549688180735 (by decide +kernel) v1099376361470 v1099376361471
theorem v274844090367 : checked 37 274844090367 = true := join 37 274844090367 (by decide +kernel) v549688180734 v549688180735
theorem v137422045183 : checked 36 137422045183 = true := join 36 137422045183 (by decide +kernel) v274844090366 v274844090367
theorem v68711022591 : checked 35 68711022591 = true := join 35 68711022591 (by decide +kernel) v137422045182 v137422045183
theorem v34355511295 : checked 34 34355511295 = true := join 34 34355511295 (by decide +kernel) v68711022590 v68711022591
theorem v17177755647 : checked 33 17177755647 = true := join 33 17177755647 (by decide +kernel) v34355511294 v34355511295
theorem v8588877823 : checked 32 8588877823 = true := join 32 8588877823 (by decide +kernel) v17177755646 v17177755647
theorem v4294438911 : checked 31 4294438911 = true := join 31 4294438911 (by decide +kernel) v8588877822 v8588877823
theorem v2147219455 : checked 30 2147219455 = true := join 30 2147219455 (by decide +kernel) v4294438910 v4294438911
theorem v1073609727 : checked 29 1073609727 = true := join 29 1073609727 (by decide +kernel) v2147219454 v2147219455
theorem v536804863 : checked 28 536804863 = true := join 28 536804863 (by decide +kernel) v1073609726 v1073609727
theorem v268402431 : checked 27 268402431 = true := join 27 268402431 (by decide +kernel) v536804862 v536804863
theorem v134201215 : checked 26 134201215 = true := join 26 134201215 (by decide +kernel) v268402430 v268402431
theorem v67100607 : checked 25 67100607 = true := join 25 67100607 (by decide +kernel) v134201214 v134201215
theorem v33550303 : checked 24 33550303 = true := join 24 33550303 (by decide +kernel) v67100606 v67100607
theorem v16775151 : checked 23 16775151 = true := join 23 16775151 (by decide +kernel) v33550302 v33550303
theorem v8387575 : checked 22 8387575 = true := join 22 8387575 (by decide +kernel) v16775150 v16775151
theorem v4193787 : checked 21 4193787 = true := join 21 4193787 (by decide +kernel) v8387574 v8387575
theorem v2096893 : checked 20 2096893 = true := join 20 2096893 (by decide +kernel) v4193786 v4193787
theorem v1048446 : checked 19 1048446 = true := join 19 1048446 (by decide +kernel) v2096892 v2096893
theorem v4193788 : checked 21 4193788 = true := by decide +kernel
theorem v8387578 : checked 22 8387578 = true := by decide +kernel
theorem v16775158 : checked 23 16775158 = true := by decide +kernel
theorem v33550318 : checked 24 33550318 = true := by decide +kernel
theorem v67100638 : checked 25 67100638 = true := by decide +kernel
theorem v134201278 : checked 26 134201278 = true := by decide +kernel
theorem v268402558 : checked 27 268402558 = true := by decide +kernel
theorem v536805118 : checked 28 536805118 = true := by decide +kernel
theorem v1073610238 : checked 29 1073610238 = true := by decide +kernel
theorem v2147220478 : checked 30 2147220478 = true := by decide +kernel
theorem v4294440958 : checked 31 4294440958 = true := by decide +kernel
theorem v8588881918 : checked 32 8588881918 = true := by decide +kernel
theorem v17177763838 : checked 33 17177763838 = true := by decide +kernel
theorem v34355527678 : checked 34 34355527678 = true := by decide +kernel
theorem v68711055358 : checked 35 68711055358 = true := by decide +kernel
theorem v137422110718 : checked 36 137422110718 = true := by decide +kernel
theorem v274844221438 : checked 37 274844221438 = true := by decide +kernel
theorem v274844221439 : checked 37 274844221439 = true := by decide +kernel
theorem v137422110719 : checked 36 137422110719 = true := join 36 137422110719 (by decide +kernel) v274844221438 v274844221439
theorem v68711055359 : checked 35 68711055359 = true := join 35 68711055359 (by decide +kernel) v137422110718 v137422110719
theorem v34355527679 : checked 34 34355527679 = true := join 34 34355527679 (by decide +kernel) v68711055358 v68711055359
theorem v17177763839 : checked 33 17177763839 = true := join 33 17177763839 (by decide +kernel) v34355527678 v34355527679
theorem v8588881919 : checked 32 8588881919 = true := join 32 8588881919 (by decide +kernel) v17177763838 v17177763839
theorem v4294440959 : checked 31 4294440959 = true := join 31 4294440959 (by decide +kernel) v8588881918 v8588881919
theorem v2147220479 : checked 30 2147220479 = true := join 30 2147220479 (by decide +kernel) v4294440958 v4294440959
theorem v1073610239 : checked 29 1073610239 = true := join 29 1073610239 (by decide +kernel) v2147220478 v2147220479
theorem v536805119 : checked 28 536805119 = true := join 28 536805119 (by decide +kernel) v1073610238 v1073610239
theorem v268402559 : checked 27 268402559 = true := join 27 268402559 (by decide +kernel) v536805118 v536805119
theorem v134201279 : checked 26 134201279 = true := join 26 134201279 (by decide +kernel) v268402558 v268402559
theorem v67100639 : checked 25 67100639 = true := join 25 67100639 (by decide +kernel) v134201278 v134201279
theorem v33550319 : checked 24 33550319 = true := join 24 33550319 (by decide +kernel) v67100638 v67100639
theorem v16775159 : checked 23 16775159 = true := join 23 16775159 (by decide +kernel) v33550318 v33550319
theorem v8387579 : checked 22 8387579 = true := join 22 8387579 (by decide +kernel) v16775158 v16775159
theorem v4193789 : checked 21 4193789 = true := join 21 4193789 (by decide +kernel) v8387578 v8387579
theorem v2096894 : checked 20 2096894 = true := join 20 2096894 (by decide +kernel) v4193788 v4193789
theorem v8387580 : checked 22 8387580 = true := by decide +kernel
theorem v16775162 : checked 23 16775162 = true := by decide +kernel
theorem v33550326 : checked 24 33550326 = true := by decide +kernel
theorem v67100654 : checked 25 67100654 = true := by decide +kernel
theorem v134201310 : checked 26 134201310 = true := by decide +kernel
theorem v268402622 : checked 27 268402622 = true := by decide +kernel
theorem v536805246 : checked 28 536805246 = true := by decide +kernel
theorem v1073610494 : checked 29 1073610494 = true := by decide +kernel
theorem v2147220990 : checked 30 2147220990 = true := by decide +kernel
theorem v4294441982 : checked 31 4294441982 = true := by decide +kernel
theorem v8588883966 : checked 32 8588883966 = true := by decide +kernel
theorem v17177767934 : checked 33 17177767934 = true := by decide +kernel
theorem v34355535870 : checked 34 34355535870 = true := by decide +kernel
theorem v68711071742 : checked 35 68711071742 = true := by decide +kernel
theorem v137422143486 : checked 36 137422143486 = true := by decide +kernel
theorem v274844286974 : checked 37 274844286974 = true := by decide +kernel
theorem v549688573950 : checked 38 549688573950 = true := by decide +kernel
theorem v1099377147902 : checked 39 1099377147902 = true := by decide +kernel
theorem v2198754295806 : checked 40 2198754295806 = true := by decide +kernel
theorem v2198754295807 : checked 40 2198754295807 = true := by decide +kernel
theorem v1099377147903 : checked 39 1099377147903 = true := join 39 1099377147903 (by decide +kernel) v2198754295806 v2198754295807
theorem v549688573951 : checked 38 549688573951 = true := join 38 549688573951 (by decide +kernel) v1099377147902 v1099377147903
theorem v274844286975 : checked 37 274844286975 = true := join 37 274844286975 (by decide +kernel) v549688573950 v549688573951
theorem v137422143487 : checked 36 137422143487 = true := join 36 137422143487 (by decide +kernel) v274844286974 v274844286975
theorem v68711071743 : checked 35 68711071743 = true := join 35 68711071743 (by decide +kernel) v137422143486 v137422143487
theorem v34355535871 : checked 34 34355535871 = true := join 34 34355535871 (by decide +kernel) v68711071742 v68711071743
theorem v17177767935 : checked 33 17177767935 = true := join 33 17177767935 (by decide +kernel) v34355535870 v34355535871
theorem v8588883967 : checked 32 8588883967 = true := join 32 8588883967 (by decide +kernel) v17177767934 v17177767935
theorem v4294441983 : checked 31 4294441983 = true := join 31 4294441983 (by decide +kernel) v8588883966 v8588883967
theorem v2147220991 : checked 30 2147220991 = true := join 30 2147220991 (by decide +kernel) v4294441982 v4294441983
theorem v1073610495 : checked 29 1073610495 = true := join 29 1073610495 (by decide +kernel) v2147220990 v2147220991
theorem v536805247 : checked 28 536805247 = true := join 28 536805247 (by decide +kernel) v1073610494 v1073610495
theorem v268402623 : checked 27 268402623 = true := join 27 268402623 (by decide +kernel) v536805246 v536805247
theorem v134201311 : checked 26 134201311 = true := join 26 134201311 (by decide +kernel) v268402622 v268402623
theorem v67100655 : checked 25 67100655 = true := join 25 67100655 (by decide +kernel) v134201310 v134201311
theorem v33550327 : checked 24 33550327 = true := join 24 33550327 (by decide +kernel) v67100654 v67100655
theorem v16775163 : checked 23 16775163 = true := join 23 16775163 (by decide +kernel) v33550326 v33550327
theorem v8387581 : checked 22 8387581 = true := join 22 8387581 (by decide +kernel) v16775162 v16775163
theorem v4193790 : checked 21 4193790 = true := join 21 4193790 (by decide +kernel) v8387580 v8387581

end Erdos789
