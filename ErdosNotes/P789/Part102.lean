import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v4072 : checked 11 4072 = true := by decide +kernel
theorem v8146 : checked 12 8146 = true := by decide +kernel
theorem v16294 : checked 13 16294 = true := by decide +kernel
theorem v32590 : checked 14 32590 = true := by decide +kernel
theorem v65182 : checked 15 65182 = true := by decide +kernel
theorem v65183 : checked 15 65183 = true := by decide +kernel
theorem v32591 : checked 14 32591 = true := join 14 32591 (by decide +kernel) v65182 v65183
theorem v16295 : checked 13 16295 = true := join 13 16295 (by decide +kernel) v32590 v32591
theorem v8147 : checked 12 8147 = true := join 12 8147 (by decide +kernel) v16294 v16295
theorem v4073 : checked 11 4073 = true := join 11 4073 (by decide +kernel) v8146 v8147
theorem v2036 : checked 10 2036 = true := join 10 2036 (by decide +kernel) v4072 v4073
theorem v8148 : checked 12 8148 = true := by decide +kernel
theorem v16298 : checked 13 16298 = true := by decide +kernel
theorem v32598 : checked 14 32598 = true := by decide +kernel
theorem v65198 : checked 15 65198 = true := by decide +kernel
theorem v130398 : checked 16 130398 = true := by decide +kernel
theorem v260798 : checked 17 260798 = true := by decide +kernel
theorem v521598 : checked 18 521598 = true := by decide +kernel
theorem v1043198 : checked 19 1043198 = true := by decide +kernel
theorem v2086398 : checked 20 2086398 = true := by decide +kernel
theorem v4172798 : checked 21 4172798 = true := by decide +kernel
theorem v4172799 : checked 21 4172799 = true := by decide +kernel
theorem v2086399 : checked 20 2086399 = true := join 20 2086399 (by decide +kernel) v4172798 v4172799
theorem v1043199 : checked 19 1043199 = true := join 19 1043199 (by decide +kernel) v2086398 v2086399
theorem v521599 : checked 18 521599 = true := join 18 521599 (by decide +kernel) v1043198 v1043199
theorem v260799 : checked 17 260799 = true := join 17 260799 (by decide +kernel) v521598 v521599
theorem v130399 : checked 16 130399 = true := join 16 130399 (by decide +kernel) v260798 v260799
theorem v65199 : checked 15 65199 = true := join 15 65199 (by decide +kernel) v130398 v130399
theorem v32599 : checked 14 32599 = true := join 14 32599 (by decide +kernel) v65198 v65199
theorem v16299 : checked 13 16299 = true := join 13 16299 (by decide +kernel) v32598 v32599
theorem v8149 : checked 12 8149 = true := join 12 8149 (by decide +kernel) v16298 v16299
theorem v4074 : checked 11 4074 = true := join 11 4074 (by decide +kernel) v8148 v8149
theorem v16300 : checked 13 16300 = true := by decide +kernel
theorem v32602 : checked 14 32602 = true := by decide +kernel
theorem v65206 : checked 15 65206 = true := by decide +kernel
theorem v130414 : checked 16 130414 = true := by decide +kernel
theorem v130415 : checked 16 130415 = true := by decide +kernel
theorem v65207 : checked 15 65207 = true := join 15 65207 (by decide +kernel) v130414 v130415
theorem v32603 : checked 14 32603 = true := join 14 32603 (by decide +kernel) v65206 v65207
theorem v16301 : checked 13 16301 = true := join 13 16301 (by decide +kernel) v32602 v32603
theorem v8150 : checked 12 8150 = true := join 12 8150 (by decide +kernel) v16300 v16301
theorem v32604 : checked 14 32604 = true := by decide +kernel
theorem v65210 : checked 15 65210 = true := by decide +kernel
theorem v130422 : checked 16 130422 = true := by decide +kernel
theorem v260846 : checked 17 260846 = true := by decide +kernel
theorem v521694 : checked 18 521694 = true := by decide +kernel
theorem v1043390 : checked 19 1043390 = true := by decide +kernel
theorem v1043391 : checked 19 1043391 = true := by decide +kernel
theorem v521695 : checked 18 521695 = true := join 18 521695 (by decide +kernel) v1043390 v1043391
theorem v260847 : checked 17 260847 = true := join 17 260847 (by decide +kernel) v521694 v521695
theorem v130423 : checked 16 130423 = true := join 16 130423 (by decide +kernel) v260846 v260847
theorem v65211 : checked 15 65211 = true := join 15 65211 (by decide +kernel) v130422 v130423
theorem v32605 : checked 14 32605 = true := join 14 32605 (by decide +kernel) v65210 v65211
theorem v16302 : checked 13 16302 = true := join 13 16302 (by decide +kernel) v32604 v32605
theorem v65212 : checked 15 65212 = true := by decide +kernel
theorem v130426 : checked 16 130426 = true := by decide +kernel
theorem v260854 : checked 17 260854 = true := by decide +kernel
theorem v521710 : checked 18 521710 = true := by decide +kernel
theorem v1043422 : checked 19 1043422 = true := by decide +kernel
theorem v2086846 : checked 20 2086846 = true := by decide +kernel
theorem v4173694 : checked 21 4173694 = true := by decide +kernel
theorem v8347390 : checked 22 8347390 = true := by decide +kernel
theorem v16694782 : checked 23 16694782 = true := by decide +kernel
theorem v33389566 : checked 24 33389566 = true := by decide +kernel
theorem v66779134 : checked 25 66779134 = true := by decide +kernel
theorem v66779135 : checked 25 66779135 = true := by decide +kernel
theorem v33389567 : checked 24 33389567 = true := join 24 33389567 (by decide +kernel) v66779134 v66779135
theorem v16694783 : checked 23 16694783 = true := join 23 16694783 (by decide +kernel) v33389566 v33389567
theorem v8347391 : checked 22 8347391 = true := join 22 8347391 (by decide +kernel) v16694782 v16694783
theorem v4173695 : checked 21 4173695 = true := join 21 4173695 (by decide +kernel) v8347390 v8347391
theorem v2086847 : checked 20 2086847 = true := join 20 2086847 (by decide +kernel) v4173694 v4173695
theorem v1043423 : checked 19 1043423 = true := join 19 1043423 (by decide +kernel) v2086846 v2086847
theorem v521711 : checked 18 521711 = true := join 18 521711 (by decide +kernel) v1043422 v1043423
theorem v260855 : checked 17 260855 = true := join 17 260855 (by decide +kernel) v521710 v521711
theorem v130427 : checked 16 130427 = true := join 16 130427 (by decide +kernel) v260854 v260855
theorem v65213 : checked 15 65213 = true := join 15 65213 (by decide +kernel) v130426 v130427
theorem v32606 : checked 14 32606 = true := join 14 32606 (by decide +kernel) v65212 v65213
theorem v130428 : checked 16 130428 = true := by decide +kernel
theorem v130429 : checked 16 130429 = true := by decide +kernel
theorem v65214 : checked 15 65214 = true := join 15 65214 (by decide +kernel) v130428 v130429
theorem v130430 : checked 16 130430 = true := by decide +kernel
theorem v521724 : checked 18 521724 = true := by decide +kernel
theorem v1043450 : checked 19 1043450 = true := by decide +kernel
theorem v2086902 : checked 20 2086902 = true := by decide +kernel
theorem v4173806 : checked 21 4173806 = true := by decide +kernel
theorem v8347614 : checked 22 8347614 = true := by decide +kernel
theorem v16695230 : checked 23 16695230 = true := by decide +kernel
theorem v33390462 : checked 24 33390462 = true := by decide +kernel
theorem v66780926 : checked 25 66780926 = true := by decide +kernel
theorem v133561854 : checked 26 133561854 = true := by decide +kernel
theorem v267123710 : checked 27 267123710 = true := by decide +kernel
theorem v267123711 : checked 27 267123711 = true := by decide +kernel
theorem v133561855 : checked 26 133561855 = true := join 26 133561855 (by decide +kernel) v267123710 v267123711
theorem v66780927 : checked 25 66780927 = true := join 25 66780927 (by decide +kernel) v133561854 v133561855
theorem v33390463 : checked 24 33390463 = true := join 24 33390463 (by decide +kernel) v66780926 v66780927
theorem v16695231 : checked 23 16695231 = true := join 23 16695231 (by decide +kernel) v33390462 v33390463
theorem v8347615 : checked 22 8347615 = true := join 22 8347615 (by decide +kernel) v16695230 v16695231
theorem v4173807 : checked 21 4173807 = true := join 21 4173807 (by decide +kernel) v8347614 v8347615
theorem v2086903 : checked 20 2086903 = true := join 20 2086903 (by decide +kernel) v4173806 v4173807
theorem v1043451 : checked 19 1043451 = true := join 19 1043451 (by decide +kernel) v2086902 v2086903
theorem v521725 : checked 18 521725 = true := join 18 521725 (by decide +kernel) v1043450 v1043451
theorem v260862 : checked 17 260862 = true := join 17 260862 (by decide +kernel) v521724 v521725
theorem v521726 : checked 18 521726 = true := by decide +kernel
theorem v1043454 : checked 19 1043454 = true := by decide +kernel
theorem v2086910 : checked 20 2086910 = true := by decide +kernel
theorem v8347644 : checked 22 8347644 = true := by decide +kernel
theorem v16695290 : checked 23 16695290 = true := by decide +kernel
theorem v33390582 : checked 24 33390582 = true := by decide +kernel
theorem v66781166 : checked 25 66781166 = true := by decide +kernel
theorem v133562334 : checked 26 133562334 = true := by decide +kernel
theorem v267124670 : checked 27 267124670 = true := by decide +kernel
theorem v267124671 : checked 27 267124671 = true := by decide +kernel
theorem v133562335 : checked 26 133562335 = true := join 26 133562335 (by decide +kernel) v267124670 v267124671
theorem v66781167 : checked 25 66781167 = true := join 25 66781167 (by decide +kernel) v133562334 v133562335
theorem v33390583 : checked 24 33390583 = true := join 24 33390583 (by decide +kernel) v66781166 v66781167
theorem v16695291 : checked 23 16695291 = true := join 23 16695291 (by decide +kernel) v33390582 v33390583
theorem v8347645 : checked 22 8347645 = true := join 22 8347645 (by decide +kernel) v16695290 v16695291
theorem v4173822 : checked 21 4173822 = true := join 21 4173822 (by decide +kernel) v8347644 v8347645
theorem v8347646 : checked 22 8347646 = true := by decide +kernel
theorem v16695294 : checked 23 16695294 = true := by decide +kernel
theorem v33390590 : checked 24 33390590 = true := by decide +kernel
theorem v66781182 : checked 25 66781182 = true := by decide +kernel
theorem v133562366 : checked 26 133562366 = true := by decide +kernel
theorem v267124734 : checked 27 267124734 = true := by decide +kernel
theorem v534249470 : checked 28 534249470 = true := by decide +kernel
theorem v1068498942 : checked 29 1068498942 = true := by decide +kernel
theorem v2136997886 : checked 30 2136997886 = true := by decide +kernel
theorem v4273995774 : checked 31 4273995774 = true := by decide +kernel
theorem v8547991550 : checked 32 8547991550 = true := by decide +kernel
theorem v17095983102 : checked 33 17095983102 = true := by decide +kernel
theorem v34191966206 : checked 34 34191966206 = true := by decide +kernel
theorem v68383932414 : checked 35 68383932414 = true := by decide +kernel
theorem v136767864830 : checked 36 136767864830 = true := by decide +kernel
theorem v273535729662 : checked 37 273535729662 = true := by decide +kernel
theorem v547071459326 : checked 38 547071459326 = true := by decide +kernel
theorem v1094142918654 : checked 39 1094142918654 = true := by decide +kernel
theorem v2188285837310 : checked 40 2188285837310 = true := by decide +kernel
theorem v4376571674622 : checked 41 4376571674622 = true := by decide +kernel
theorem v8753143349246 : checked 42 8753143349246 = true := by decide +kernel
theorem v17506286698494 : checked 43 17506286698494 = true := by decide +kernel
theorem v35012573396990 : checked 44 35012573396990 = true := by decide +kernel
theorem v70025146793982 : checked 45 70025146793982 = true := by decide +kernel
theorem v70025146793983 : checked 45 70025146793983 = true := by decide +kernel
theorem v35012573396991 : checked 44 35012573396991 = true := join 44 35012573396991 (by decide +kernel) v70025146793982 v70025146793983
theorem v17506286698495 : checked 43 17506286698495 = true := join 43 17506286698495 (by decide +kernel) v35012573396990 v35012573396991
theorem v8753143349247 : checked 42 8753143349247 = true := join 42 8753143349247 (by decide +kernel) v17506286698494 v17506286698495
theorem v4376571674623 : checked 41 4376571674623 = true := join 41 4376571674623 (by decide +kernel) v8753143349246 v8753143349247
theorem v2188285837311 : checked 40 2188285837311 = true := join 40 2188285837311 (by decide +kernel) v4376571674622 v4376571674623
theorem v1094142918655 : checked 39 1094142918655 = true := join 39 1094142918655 (by decide +kernel) v2188285837310 v2188285837311
theorem v547071459327 : checked 38 547071459327 = true := join 38 547071459327 (by decide +kernel) v1094142918654 v1094142918655
theorem v273535729663 : checked 37 273535729663 = true := join 37 273535729663 (by decide +kernel) v547071459326 v547071459327
theorem v136767864831 : checked 36 136767864831 = true := join 36 136767864831 (by decide +kernel) v273535729662 v273535729663
theorem v68383932415 : checked 35 68383932415 = true := join 35 68383932415 (by decide +kernel) v136767864830 v136767864831
theorem v34191966207 : checked 34 34191966207 = true := join 34 34191966207 (by decide +kernel) v68383932414 v68383932415
theorem v17095983103 : checked 33 17095983103 = true := join 33 17095983103 (by decide +kernel) v34191966206 v34191966207
theorem v8547991551 : checked 32 8547991551 = true := join 32 8547991551 (by decide +kernel) v17095983102 v17095983103
theorem v4273995775 : checked 31 4273995775 = true := join 31 4273995775 (by decide +kernel) v8547991550 v8547991551
theorem v2136997887 : checked 30 2136997887 = true := join 30 2136997887 (by decide +kernel) v4273995774 v4273995775
theorem v1068498943 : checked 29 1068498943 = true := join 29 1068498943 (by decide +kernel) v2136997886 v2136997887
theorem v534249471 : checked 28 534249471 = true := join 28 534249471 (by decide +kernel) v1068498942 v1068498943
theorem v267124735 : checked 27 267124735 = true := join 27 267124735 (by decide +kernel) v534249470 v534249471
theorem v133562367 : checked 26 133562367 = true := join 26 133562367 (by decide +kernel) v267124734 v267124735
theorem v66781183 : checked 25 66781183 = true := join 25 66781183 (by decide +kernel) v133562366 v133562367
theorem v33390591 : checked 24 33390591 = true := join 24 33390591 (by decide +kernel) v66781182 v66781183
theorem v16695295 : checked 23 16695295 = true := join 23 16695295 (by decide +kernel) v33390590 v33390591
theorem v8347647 : checked 22 8347647 = true := join 22 8347647 (by decide +kernel) v16695294 v16695295
theorem v4173823 : checked 21 4173823 = true := join 21 4173823 (by decide +kernel) v8347646 v8347647
theorem v2086911 : checked 20 2086911 = true := join 20 2086911 (by decide +kernel) v4173822 v4173823
theorem v1043455 : checked 19 1043455 = true := join 19 1043455 (by decide +kernel) v2086910 v2086911
theorem v521727 : checked 18 521727 = true := join 18 521727 (by decide +kernel) v1043454 v1043455
theorem v260863 : checked 17 260863 = true := join 17 260863 (by decide +kernel) v521726 v521727
theorem v130431 : checked 16 130431 = true := join 16 130431 (by decide +kernel) v260862 v260863
theorem v65215 : checked 15 65215 = true := join 15 65215 (by decide +kernel) v130430 v130431
theorem v32607 : checked 14 32607 = true := join 14 32607 (by decide +kernel) v65214 v65215
theorem v16303 : checked 13 16303 = true := join 13 16303 (by decide +kernel) v32606 v32607
theorem v8151 : checked 12 8151 = true := join 12 8151 (by decide +kernel) v16302 v16303
theorem v4075 : checked 11 4075 = true := join 11 4075 (by decide +kernel) v8150 v8151
theorem v2037 : checked 10 2037 = true := join 10 2037 (by decide +kernel) v4074 v4075
theorem v1018 : checked 9 1018 = true := join 9 1018 (by decide +kernel) v2036 v2037
theorem v8152 : checked 12 8152 = true := by decide +kernel
theorem v16306 : checked 13 16306 = true := by decide +kernel
theorem v32614 : checked 14 32614 = true := by decide +kernel
theorem v32615 : checked 14 32615 = true := by decide +kernel
theorem v16307 : checked 13 16307 = true := join 13 16307 (by decide +kernel) v32614 v32615
theorem v8153 : checked 12 8153 = true := join 12 8153 (by decide +kernel) v16306 v16307
theorem v4076 : checked 11 4076 = true := join 11 4076 (by decide +kernel) v8152 v8153
theorem v16308 : checked 13 16308 = true := by decide +kernel
theorem v16309 : checked 13 16309 = true := by decide +kernel
theorem v8154 : checked 12 8154 = true := join 12 8154 (by decide +kernel) v16308 v16309
theorem v32620 : checked 14 32620 = true := by decide +kernel
theorem v65242 : checked 15 65242 = true := by decide +kernel
theorem v65243 : checked 15 65243 = true := by decide +kernel
theorem v32621 : checked 14 32621 = true := join 14 32621 (by decide +kernel) v65242 v65243
theorem v16310 : checked 13 16310 = true := join 13 16310 (by decide +kernel) v32620 v32621
theorem v65244 : checked 15 65244 = true := by decide +kernel
theorem v130490 : checked 16 130490 = true := by decide +kernel
theorem v130491 : checked 16 130491 = true := by decide +kernel
theorem v65245 : checked 15 65245 = true := join 15 65245 (by decide +kernel) v130490 v130491
theorem v32622 : checked 14 32622 = true := join 14 32622 (by decide +kernel) v65244 v65245
theorem v65246 : checked 15 65246 = true := by decide +kernel
theorem v130494 : checked 16 130494 = true := by decide +kernel
theorem v521980 : checked 18 521980 = true := by decide +kernel
theorem v1043962 : checked 19 1043962 = true := by decide +kernel
theorem v2087926 : checked 20 2087926 = true := by decide +kernel
theorem v4175854 : checked 21 4175854 = true := by decide +kernel
theorem v8351710 : checked 22 8351710 = true := by decide +kernel
theorem v8351711 : checked 22 8351711 = true := by decide +kernel
theorem v4175855 : checked 21 4175855 = true := join 21 4175855 (by decide +kernel) v8351710 v8351711
theorem v2087927 : checked 20 2087927 = true := join 20 2087927 (by decide +kernel) v4175854 v4175855
theorem v1043963 : checked 19 1043963 = true := join 19 1043963 (by decide +kernel) v2087926 v2087927
theorem v521981 : checked 18 521981 = true := join 18 521981 (by decide +kernel) v1043962 v1043963
theorem v260990 : checked 17 260990 = true := join 17 260990 (by decide +kernel) v521980 v521981
theorem v521982 : checked 18 521982 = true := by decide +kernel
theorem v1043966 : checked 19 1043966 = true := by decide +kernel
theorem v2087934 : checked 20 2087934 = true := by decide +kernel
theorem v4175870 : checked 21 4175870 = true := by decide +kernel
theorem v8351742 : checked 22 8351742 = true := by decide +kernel
theorem v16703486 : checked 23 16703486 = true := by decide +kernel
theorem v33406974 : checked 24 33406974 = true := by decide +kernel
theorem v66813950 : checked 25 66813950 = true := by decide +kernel
theorem v133627902 : checked 26 133627902 = true := by decide +kernel
theorem v267255806 : checked 27 267255806 = true := by decide +kernel
theorem v534511614 : checked 28 534511614 = true := by decide +kernel
theorem v1069023230 : checked 29 1069023230 = true := by decide +kernel
theorem v2138046462 : checked 30 2138046462 = true := by decide +kernel
theorem v4276092926 : checked 31 4276092926 = true := by decide +kernel
theorem v8552185854 : checked 32 8552185854 = true := by decide +kernel
theorem v17104371710 : checked 33 17104371710 = true := by decide +kernel
theorem v34208743422 : checked 34 34208743422 = true := by decide +kernel
theorem v68417486846 : checked 35 68417486846 = true := by decide +kernel
theorem v136834973694 : checked 36 136834973694 = true := by decide +kernel
theorem v273669947390 : checked 37 273669947390 = true := by decide +kernel
theorem v547339894782 : checked 38 547339894782 = true := by decide +kernel
theorem v1094679789566 : checked 39 1094679789566 = true := by decide +kernel
theorem v2189359579134 : checked 40 2189359579134 = true := by decide +kernel
theorem v4378719158270 : checked 41 4378719158270 = true := by decide +kernel
theorem v8757438316542 : checked 42 8757438316542 = true := by decide +kernel
theorem v17514876633086 : checked 43 17514876633086 = true := by decide +kernel
theorem v17514876633087 : checked 43 17514876633087 = true := by decide +kernel
theorem v8757438316543 : checked 42 8757438316543 = true := join 42 8757438316543 (by decide +kernel) v17514876633086 v17514876633087
theorem v4378719158271 : checked 41 4378719158271 = true := join 41 4378719158271 (by decide +kernel) v8757438316542 v8757438316543
theorem v2189359579135 : checked 40 2189359579135 = true := join 40 2189359579135 (by decide +kernel) v4378719158270 v4378719158271
theorem v1094679789567 : checked 39 1094679789567 = true := join 39 1094679789567 (by decide +kernel) v2189359579134 v2189359579135
theorem v547339894783 : checked 38 547339894783 = true := join 38 547339894783 (by decide +kernel) v1094679789566 v1094679789567
theorem v273669947391 : checked 37 273669947391 = true := join 37 273669947391 (by decide +kernel) v547339894782 v547339894783
theorem v136834973695 : checked 36 136834973695 = true := join 36 136834973695 (by decide +kernel) v273669947390 v273669947391
theorem v68417486847 : checked 35 68417486847 = true := join 35 68417486847 (by decide +kernel) v136834973694 v136834973695
theorem v34208743423 : checked 34 34208743423 = true := join 34 34208743423 (by decide +kernel) v68417486846 v68417486847
theorem v17104371711 : checked 33 17104371711 = true := join 33 17104371711 (by decide +kernel) v34208743422 v34208743423
theorem v8552185855 : checked 32 8552185855 = true := join 32 8552185855 (by decide +kernel) v17104371710 v17104371711
theorem v4276092927 : checked 31 4276092927 = true := join 31 4276092927 (by decide +kernel) v8552185854 v8552185855
theorem v2138046463 : checked 30 2138046463 = true := join 30 2138046463 (by decide +kernel) v4276092926 v4276092927
theorem v1069023231 : checked 29 1069023231 = true := join 29 1069023231 (by decide +kernel) v2138046462 v2138046463
theorem v534511615 : checked 28 534511615 = true := join 28 534511615 (by decide +kernel) v1069023230 v1069023231
theorem v267255807 : checked 27 267255807 = true := join 27 267255807 (by decide +kernel) v534511614 v534511615
theorem v133627903 : checked 26 133627903 = true := join 26 133627903 (by decide +kernel) v267255806 v267255807
theorem v66813951 : checked 25 66813951 = true := join 25 66813951 (by decide +kernel) v133627902 v133627903
theorem v33406975 : checked 24 33406975 = true := join 24 33406975 (by decide +kernel) v66813950 v66813951
theorem v16703487 : checked 23 16703487 = true := join 23 16703487 (by decide +kernel) v33406974 v33406975
theorem v8351743 : checked 22 8351743 = true := join 22 8351743 (by decide +kernel) v16703486 v16703487
theorem v4175871 : checked 21 4175871 = true := join 21 4175871 (by decide +kernel) v8351742 v8351743
theorem v2087935 : checked 20 2087935 = true := join 20 2087935 (by decide +kernel) v4175870 v4175871
theorem v1043967 : checked 19 1043967 = true := join 19 1043967 (by decide +kernel) v2087934 v2087935
theorem v521983 : checked 18 521983 = true := join 18 521983 (by decide +kernel) v1043966 v1043967
theorem v260991 : checked 17 260991 = true := join 17 260991 (by decide +kernel) v521982 v521983
theorem v130495 : checked 16 130495 = true := join 16 130495 (by decide +kernel) v260990 v260991
theorem v65247 : checked 15 65247 = true := join 15 65247 (by decide +kernel) v130494 v130495
theorem v32623 : checked 14 32623 = true := join 14 32623 (by decide +kernel) v65246 v65247
theorem v16311 : checked 13 16311 = true := join 13 16311 (by decide +kernel) v32622 v32623
theorem v8155 : checked 12 8155 = true := join 12 8155 (by decide +kernel) v16310 v16311
theorem v4077 : checked 11 4077 = true := join 11 4077 (by decide +kernel) v8154 v8155
theorem v2038 : checked 10 2038 = true := join 10 2038 (by decide +kernel) v4076 v4077

end Erdos789
