import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v29692 : checked 14 29692 = true := by decide +kernel
theorem v59386 : checked 15 59386 = true := by decide +kernel
theorem v118774 : checked 16 118774 = true := by decide +kernel
theorem v237550 : checked 17 237550 = true := by decide +kernel
theorem v475102 : checked 18 475102 = true := by decide +kernel
theorem v950206 : checked 19 950206 = true := by decide +kernel
theorem v1900414 : checked 20 1900414 = true := by decide +kernel
theorem v3800830 : checked 21 3800830 = true := by decide +kernel
theorem v7601662 : checked 22 7601662 = true := by decide +kernel
theorem v15203326 : checked 23 15203326 = true := by decide +kernel
theorem v30406654 : checked 24 30406654 = true := by decide +kernel
theorem v60813310 : checked 25 60813310 = true := by decide +kernel
theorem v121626622 : checked 26 121626622 = true := by decide +kernel
theorem v243253246 : checked 27 243253246 = true := by decide +kernel
theorem v486506494 : checked 28 486506494 = true := by decide +kernel
theorem v973012990 : checked 29 973012990 = true := by decide +kernel
theorem v1946025982 : checked 30 1946025982 = true := by decide +kernel
theorem v3892051966 : checked 31 3892051966 = true := by decide +kernel
theorem v7784103934 : checked 32 7784103934 = true := by decide +kernel
theorem v7784103935 : checked 32 7784103935 = true := by decide +kernel
theorem v3892051967 : checked 31 3892051967 = true := join 31 3892051967 (by decide +kernel) v7784103934 v7784103935
theorem v1946025983 : checked 30 1946025983 = true := join 30 1946025983 (by decide +kernel) v3892051966 v3892051967
theorem v973012991 : checked 29 973012991 = true := join 29 973012991 (by decide +kernel) v1946025982 v1946025983
theorem v486506495 : checked 28 486506495 = true := join 28 486506495 (by decide +kernel) v973012990 v973012991
theorem v243253247 : checked 27 243253247 = true := join 27 243253247 (by decide +kernel) v486506494 v486506495
theorem v121626623 : checked 26 121626623 = true := join 26 121626623 (by decide +kernel) v243253246 v243253247
theorem v60813311 : checked 25 60813311 = true := join 25 60813311 (by decide +kernel) v121626622 v121626623
theorem v30406655 : checked 24 30406655 = true := join 24 30406655 (by decide +kernel) v60813310 v60813311
theorem v15203327 : checked 23 15203327 = true := join 23 15203327 (by decide +kernel) v30406654 v30406655
theorem v7601663 : checked 22 7601663 = true := join 22 7601663 (by decide +kernel) v15203326 v15203327
theorem v3800831 : checked 21 3800831 = true := join 21 3800831 (by decide +kernel) v7601662 v7601663
theorem v1900415 : checked 20 1900415 = true := join 20 1900415 (by decide +kernel) v3800830 v3800831
theorem v950207 : checked 19 950207 = true := join 19 950207 (by decide +kernel) v1900414 v1900415
theorem v475103 : checked 18 475103 = true := join 18 475103 (by decide +kernel) v950206 v950207
theorem v237551 : checked 17 237551 = true := join 17 237551 (by decide +kernel) v475102 v475103
theorem v118775 : checked 16 118775 = true := join 16 118775 (by decide +kernel) v237550 v237551
theorem v59387 : checked 15 59387 = true := join 15 59387 (by decide +kernel) v118774 v118775
theorem v29693 : checked 14 29693 = true := join 14 29693 (by decide +kernel) v59386 v59387
theorem v14846 : checked 13 14846 = true := join 13 14846 (by decide +kernel) v29692 v29693
theorem v59388 : checked 15 59388 = true := by decide +kernel
theorem v118778 : checked 16 118778 = true := by decide +kernel
theorem v237558 : checked 17 237558 = true := by decide +kernel
theorem v475118 : checked 18 475118 = true := by decide +kernel
theorem v950238 : checked 19 950238 = true := by decide +kernel
theorem v1900478 : checked 20 1900478 = true := by decide +kernel
theorem v3800958 : checked 21 3800958 = true := by decide +kernel
theorem v7601918 : checked 22 7601918 = true := by decide +kernel
theorem v15203838 : checked 23 15203838 = true := by decide +kernel
theorem v30407678 : checked 24 30407678 = true := by decide +kernel
theorem v60815358 : checked 25 60815358 = true := by decide +kernel
theorem v121630718 : checked 26 121630718 = true := by decide +kernel
theorem v243261438 : checked 27 243261438 = true := by decide +kernel
theorem v486522878 : checked 28 486522878 = true := by decide +kernel
theorem v973045758 : checked 29 973045758 = true := by decide +kernel
theorem v973045759 : checked 29 973045759 = true := by decide +kernel
theorem v486522879 : checked 28 486522879 = true := join 28 486522879 (by decide +kernel) v973045758 v973045759
theorem v243261439 : checked 27 243261439 = true := join 27 243261439 (by decide +kernel) v486522878 v486522879
theorem v121630719 : checked 26 121630719 = true := join 26 121630719 (by decide +kernel) v243261438 v243261439
theorem v60815359 : checked 25 60815359 = true := join 25 60815359 (by decide +kernel) v121630718 v121630719
theorem v30407679 : checked 24 30407679 = true := join 24 30407679 (by decide +kernel) v60815358 v60815359
theorem v15203839 : checked 23 15203839 = true := join 23 15203839 (by decide +kernel) v30407678 v30407679
theorem v7601919 : checked 22 7601919 = true := join 22 7601919 (by decide +kernel) v15203838 v15203839
theorem v3800959 : checked 21 3800959 = true := join 21 3800959 (by decide +kernel) v7601918 v7601919
theorem v1900479 : checked 20 1900479 = true := join 20 1900479 (by decide +kernel) v3800958 v3800959
theorem v950239 : checked 19 950239 = true := join 19 950239 (by decide +kernel) v1900478 v1900479
theorem v475119 : checked 18 475119 = true := join 18 475119 (by decide +kernel) v950238 v950239
theorem v237559 : checked 17 237559 = true := join 17 237559 (by decide +kernel) v475118 v475119
theorem v118779 : checked 16 118779 = true := join 16 118779 (by decide +kernel) v237558 v237559
theorem v59389 : checked 15 59389 = true := join 15 59389 (by decide +kernel) v118778 v118779
theorem v29694 : checked 14 29694 = true := join 14 29694 (by decide +kernel) v59388 v59389
theorem v118780 : checked 16 118780 = true := by decide +kernel
theorem v237562 : checked 17 237562 = true := by decide +kernel
theorem v475126 : checked 18 475126 = true := by decide +kernel
theorem v950254 : checked 19 950254 = true := by decide +kernel
theorem v1900510 : checked 20 1900510 = true := by decide +kernel
theorem v3801022 : checked 21 3801022 = true := by decide +kernel
theorem v7602046 : checked 22 7602046 = true := by decide +kernel
theorem v15204094 : checked 23 15204094 = true := by decide +kernel
theorem v30408190 : checked 24 30408190 = true := by decide +kernel
theorem v60816382 : checked 25 60816382 = true := by decide +kernel
theorem v121632766 : checked 26 121632766 = true := by decide +kernel
theorem v243265534 : checked 27 243265534 = true := by decide +kernel
theorem v243265535 : checked 27 243265535 = true := by decide +kernel
theorem v121632767 : checked 26 121632767 = true := join 26 121632767 (by decide +kernel) v243265534 v243265535
theorem v60816383 : checked 25 60816383 = true := join 25 60816383 (by decide +kernel) v121632766 v121632767
theorem v30408191 : checked 24 30408191 = true := join 24 30408191 (by decide +kernel) v60816382 v60816383
theorem v15204095 : checked 23 15204095 = true := join 23 15204095 (by decide +kernel) v30408190 v30408191
theorem v7602047 : checked 22 7602047 = true := join 22 7602047 (by decide +kernel) v15204094 v15204095
theorem v3801023 : checked 21 3801023 = true := join 21 3801023 (by decide +kernel) v7602046 v7602047
theorem v1900511 : checked 20 1900511 = true := join 20 1900511 (by decide +kernel) v3801022 v3801023
theorem v950255 : checked 19 950255 = true := join 19 950255 (by decide +kernel) v1900510 v1900511
theorem v475127 : checked 18 475127 = true := join 18 475127 (by decide +kernel) v950254 v950255
theorem v237563 : checked 17 237563 = true := join 17 237563 (by decide +kernel) v475126 v475127
theorem v118781 : checked 16 118781 = true := join 16 118781 (by decide +kernel) v237562 v237563
theorem v59390 : checked 15 59390 = true := join 15 59390 (by decide +kernel) v118780 v118781
theorem v237564 : checked 17 237564 = true := by decide +kernel
theorem v475130 : checked 18 475130 = true := by decide +kernel
theorem v950262 : checked 19 950262 = true := by decide +kernel
theorem v1900526 : checked 20 1900526 = true := by decide +kernel
theorem v3801054 : checked 21 3801054 = true := by decide +kernel
theorem v7602110 : checked 22 7602110 = true := by decide +kernel
theorem v15204222 : checked 23 15204222 = true := by decide +kernel
theorem v30408446 : checked 24 30408446 = true := by decide +kernel
theorem v60816894 : checked 25 60816894 = true := by decide +kernel
theorem v121633790 : checked 26 121633790 = true := by decide +kernel
theorem v243267582 : checked 27 243267582 = true := by decide +kernel
theorem v243267583 : checked 27 243267583 = true := by decide +kernel
theorem v121633791 : checked 26 121633791 = true := join 26 121633791 (by decide +kernel) v243267582 v243267583
theorem v60816895 : checked 25 60816895 = true := join 25 60816895 (by decide +kernel) v121633790 v121633791
theorem v30408447 : checked 24 30408447 = true := join 24 30408447 (by decide +kernel) v60816894 v60816895
theorem v15204223 : checked 23 15204223 = true := join 23 15204223 (by decide +kernel) v30408446 v30408447
theorem v7602111 : checked 22 7602111 = true := join 22 7602111 (by decide +kernel) v15204222 v15204223
theorem v3801055 : checked 21 3801055 = true := join 21 3801055 (by decide +kernel) v7602110 v7602111
theorem v1900527 : checked 20 1900527 = true := join 20 1900527 (by decide +kernel) v3801054 v3801055
theorem v950263 : checked 19 950263 = true := join 19 950263 (by decide +kernel) v1900526 v1900527
theorem v475131 : checked 18 475131 = true := join 18 475131 (by decide +kernel) v950262 v950263
theorem v237565 : checked 17 237565 = true := join 17 237565 (by decide +kernel) v475130 v475131
theorem v118782 : checked 16 118782 = true := join 16 118782 (by decide +kernel) v237564 v237565
theorem v475132 : checked 18 475132 = true := by decide +kernel
theorem v950266 : checked 19 950266 = true := by decide +kernel
theorem v1900534 : checked 20 1900534 = true := by decide +kernel
theorem v3801070 : checked 21 3801070 = true := by decide +kernel
theorem v7602142 : checked 22 7602142 = true := by decide +kernel
theorem v15204286 : checked 23 15204286 = true := by decide +kernel
theorem v30408574 : checked 24 30408574 = true := by decide +kernel
theorem v60817150 : checked 25 60817150 = true := by decide +kernel
theorem v121634302 : checked 26 121634302 = true := by decide +kernel
theorem v243268606 : checked 27 243268606 = true := by decide +kernel
theorem v243268607 : checked 27 243268607 = true := by decide +kernel
theorem v121634303 : checked 26 121634303 = true := join 26 121634303 (by decide +kernel) v243268606 v243268607
theorem v60817151 : checked 25 60817151 = true := join 25 60817151 (by decide +kernel) v121634302 v121634303
theorem v30408575 : checked 24 30408575 = true := join 24 30408575 (by decide +kernel) v60817150 v60817151
theorem v15204287 : checked 23 15204287 = true := join 23 15204287 (by decide +kernel) v30408574 v30408575
theorem v7602143 : checked 22 7602143 = true := join 22 7602143 (by decide +kernel) v15204286 v15204287
theorem v3801071 : checked 21 3801071 = true := join 21 3801071 (by decide +kernel) v7602142 v7602143
theorem v1900535 : checked 20 1900535 = true := join 20 1900535 (by decide +kernel) v3801070 v3801071
theorem v950267 : checked 19 950267 = true := join 19 950267 (by decide +kernel) v1900534 v1900535
theorem v475133 : checked 18 475133 = true := join 18 475133 (by decide +kernel) v950266 v950267
theorem v237566 : checked 17 237566 = true := join 17 237566 (by decide +kernel) v475132 v475133
theorem v950268 : checked 19 950268 = true := by decide +kernel
theorem v1900538 : checked 20 1900538 = true := by decide +kernel
theorem v3801078 : checked 21 3801078 = true := by decide +kernel
theorem v3801079 : checked 21 3801079 = true := by decide +kernel
theorem v1900539 : checked 20 1900539 = true := join 20 1900539 (by decide +kernel) v3801078 v3801079
theorem v950269 : checked 19 950269 = true := join 19 950269 (by decide +kernel) v1900538 v1900539
theorem v475134 : checked 18 475134 = true := join 18 475134 (by decide +kernel) v950268 v950269
theorem v1900540 : checked 20 1900540 = true := by decide +kernel
theorem v3801082 : checked 21 3801082 = true := by decide +kernel
theorem v7602166 : checked 22 7602166 = true := by decide +kernel
theorem v15204334 : checked 23 15204334 = true := by decide +kernel
theorem v30408670 : checked 24 30408670 = true := by decide +kernel
theorem v60817342 : checked 25 60817342 = true := by decide +kernel
theorem v121634686 : checked 26 121634686 = true := by decide +kernel
theorem v121634687 : checked 26 121634687 = true := by decide +kernel
theorem v60817343 : checked 25 60817343 = true := join 25 60817343 (by decide +kernel) v121634686 v121634687
theorem v30408671 : checked 24 30408671 = true := join 24 30408671 (by decide +kernel) v60817342 v60817343
theorem v15204335 : checked 23 15204335 = true := join 23 15204335 (by decide +kernel) v30408670 v30408671
theorem v7602167 : checked 22 7602167 = true := join 22 7602167 (by decide +kernel) v15204334 v15204335
theorem v3801083 : checked 21 3801083 = true := join 21 3801083 (by decide +kernel) v7602166 v7602167
theorem v1900541 : checked 20 1900541 = true := join 20 1900541 (by decide +kernel) v3801082 v3801083
theorem v950270 : checked 19 950270 = true := join 19 950270 (by decide +kernel) v1900540 v1900541
theorem v3801084 : checked 21 3801084 = true := by decide +kernel
theorem v7602170 : checked 22 7602170 = true := by decide +kernel
theorem v15204342 : checked 23 15204342 = true := by decide +kernel
theorem v15204343 : checked 23 15204343 = true := by decide +kernel
theorem v7602171 : checked 22 7602171 = true := join 22 7602171 (by decide +kernel) v15204342 v15204343
theorem v3801085 : checked 21 3801085 = true := join 21 3801085 (by decide +kernel) v7602170 v7602171
theorem v1900542 : checked 20 1900542 = true := join 20 1900542 (by decide +kernel) v3801084 v3801085
theorem v3801086 : checked 21 3801086 = true := by decide +kernel
theorem v15204348 : checked 23 15204348 = true := by decide +kernel
theorem v30408698 : checked 24 30408698 = true := by decide +kernel
theorem v60817398 : checked 25 60817398 = true := by decide +kernel
theorem v60817399 : checked 25 60817399 = true := by decide +kernel
theorem v30408699 : checked 24 30408699 = true := join 24 30408699 (by decide +kernel) v60817398 v60817399
theorem v15204349 : checked 23 15204349 = true := join 23 15204349 (by decide +kernel) v30408698 v30408699
theorem v7602174 : checked 22 7602174 = true := join 22 7602174 (by decide +kernel) v15204348 v15204349
theorem v30408700 : checked 24 30408700 = true := by decide +kernel
theorem v60817402 : checked 25 60817402 = true := by decide +kernel
theorem v121634806 : checked 26 121634806 = true := by decide +kernel
theorem v243269614 : checked 27 243269614 = true := by decide +kernel
theorem v243269615 : checked 27 243269615 = true := by decide +kernel
theorem v121634807 : checked 26 121634807 = true := join 26 121634807 (by decide +kernel) v243269614 v243269615
theorem v60817403 : checked 25 60817403 = true := join 25 60817403 (by decide +kernel) v121634806 v121634807
theorem v30408701 : checked 24 30408701 = true := join 24 30408701 (by decide +kernel) v60817402 v60817403
theorem v15204350 : checked 23 15204350 = true := join 23 15204350 (by decide +kernel) v30408700 v30408701
theorem v30408702 : checked 24 30408702 = true := by decide +kernel
theorem v60817406 : checked 25 60817406 = true := by decide +kernel
theorem v121634814 : checked 26 121634814 = true := by decide +kernel
theorem v243269630 : checked 27 243269630 = true := by decide +kernel
theorem v486539262 : checked 28 486539262 = true := by decide +kernel
theorem v973078526 : checked 29 973078526 = true := by decide +kernel
theorem v1946157054 : checked 30 1946157054 = true := by decide +kernel
theorem v3892314110 : checked 31 3892314110 = true := by decide +kernel
theorem v7784628222 : checked 32 7784628222 = true := by decide +kernel
theorem v15569256446 : checked 33 15569256446 = true := by decide +kernel
theorem v31138512894 : checked 34 31138512894 = true := by decide +kernel
theorem v62277025790 : checked 35 62277025790 = true := by decide +kernel
theorem v124554051582 : checked 36 124554051582 = true := by decide +kernel
theorem v249108103166 : checked 37 249108103166 = true := by decide +kernel
theorem v498216206334 : checked 38 498216206334 = true := by decide +kernel
theorem v996432412670 : checked 39 996432412670 = true := by decide +kernel
theorem v1992864825342 : checked 40 1992864825342 = true := by decide +kernel
theorem v3985729650686 : checked 41 3985729650686 = true := by decide +kernel
theorem v7971459301374 : checked 42 7971459301374 = true := by decide +kernel
theorem v15942918602750 : checked 43 15942918602750 = true := by decide +kernel
theorem v31885837205502 : checked 44 31885837205502 = true := by decide +kernel
theorem v63771674411006 : checked 45 63771674411006 = true := by decide +kernel
theorem v127543348822014 : checked 46 127543348822014 = true := by decide +kernel
theorem v255086697644030 : checked 47 255086697644030 = true := by decide +kernel
theorem v510173395288062 : checked 48 510173395288062 = true := by decide +kernel
theorem v510173395288063 : checked 48 510173395288063 = true := by decide +kernel
theorem v255086697644031 : checked 47 255086697644031 = true := join 47 255086697644031 (by decide +kernel) v510173395288062 v510173395288063
theorem v127543348822015 : checked 46 127543348822015 = true := join 46 127543348822015 (by decide +kernel) v255086697644030 v255086697644031
theorem v63771674411007 : checked 45 63771674411007 = true := join 45 63771674411007 (by decide +kernel) v127543348822014 v127543348822015
theorem v31885837205503 : checked 44 31885837205503 = true := join 44 31885837205503 (by decide +kernel) v63771674411006 v63771674411007
theorem v15942918602751 : checked 43 15942918602751 = true := join 43 15942918602751 (by decide +kernel) v31885837205502 v31885837205503
theorem v7971459301375 : checked 42 7971459301375 = true := join 42 7971459301375 (by decide +kernel) v15942918602750 v15942918602751
theorem v3985729650687 : checked 41 3985729650687 = true := join 41 3985729650687 (by decide +kernel) v7971459301374 v7971459301375
theorem v1992864825343 : checked 40 1992864825343 = true := join 40 1992864825343 (by decide +kernel) v3985729650686 v3985729650687
theorem v996432412671 : checked 39 996432412671 = true := join 39 996432412671 (by decide +kernel) v1992864825342 v1992864825343
theorem v498216206335 : checked 38 498216206335 = true := join 38 498216206335 (by decide +kernel) v996432412670 v996432412671
theorem v249108103167 : checked 37 249108103167 = true := join 37 249108103167 (by decide +kernel) v498216206334 v498216206335
theorem v124554051583 : checked 36 124554051583 = true := join 36 124554051583 (by decide +kernel) v249108103166 v249108103167
theorem v62277025791 : checked 35 62277025791 = true := join 35 62277025791 (by decide +kernel) v124554051582 v124554051583
theorem v31138512895 : checked 34 31138512895 = true := join 34 31138512895 (by decide +kernel) v62277025790 v62277025791
theorem v15569256447 : checked 33 15569256447 = true := join 33 15569256447 (by decide +kernel) v31138512894 v31138512895
theorem v7784628223 : checked 32 7784628223 = true := join 32 7784628223 (by decide +kernel) v15569256446 v15569256447
theorem v3892314111 : checked 31 3892314111 = true := join 31 3892314111 (by decide +kernel) v7784628222 v7784628223
theorem v1946157055 : checked 30 1946157055 = true := join 30 1946157055 (by decide +kernel) v3892314110 v3892314111
theorem v973078527 : checked 29 973078527 = true := join 29 973078527 (by decide +kernel) v1946157054 v1946157055
theorem v486539263 : checked 28 486539263 = true := join 28 486539263 (by decide +kernel) v973078526 v973078527
theorem v243269631 : checked 27 243269631 = true := join 27 243269631 (by decide +kernel) v486539262 v486539263
theorem v121634815 : checked 26 121634815 = true := join 26 121634815 (by decide +kernel) v243269630 v243269631
theorem v60817407 : checked 25 60817407 = true := join 25 60817407 (by decide +kernel) v121634814 v121634815
theorem v30408703 : checked 24 30408703 = true := join 24 30408703 (by decide +kernel) v60817406 v60817407
theorem v15204351 : checked 23 15204351 = true := join 23 15204351 (by decide +kernel) v30408702 v30408703
theorem v7602175 : checked 22 7602175 = true := join 22 7602175 (by decide +kernel) v15204350 v15204351
theorem v3801087 : checked 21 3801087 = true := join 21 3801087 (by decide +kernel) v7602174 v7602175
theorem v1900543 : checked 20 1900543 = true := join 20 1900543 (by decide +kernel) v3801086 v3801087
theorem v950271 : checked 19 950271 = true := join 19 950271 (by decide +kernel) v1900542 v1900543
theorem v475135 : checked 18 475135 = true := join 18 475135 (by decide +kernel) v950270 v950271
theorem v237567 : checked 17 237567 = true := join 17 237567 (by decide +kernel) v475134 v475135
theorem v118783 : checked 16 118783 = true := join 16 118783 (by decide +kernel) v237566 v237567
theorem v59391 : checked 15 59391 = true := join 15 59391 (by decide +kernel) v118782 v118783
theorem v29695 : checked 14 29695 = true := join 14 29695 (by decide +kernel) v59390 v59391
theorem v14847 : checked 13 14847 = true := join 13 14847 (by decide +kernel) v29694 v29695
theorem v7423 : checked 12 7423 = true := join 12 7423 (by decide +kernel) v14846 v14847
theorem v232 : checked 7 232 = true := by decide +kernel
theorem v466 : checked 8 466 = true := by decide +kernel
theorem v934 : checked 9 934 = true := by decide +kernel
theorem v1870 : checked 10 1870 = true := by decide +kernel
theorem v3742 : checked 11 3742 = true := by decide +kernel
theorem v7486 : checked 12 7486 = true := by decide +kernel
theorem v14974 : checked 13 14974 = true := by decide +kernel
theorem v29950 : checked 14 29950 = true := by decide +kernel
theorem v59902 : checked 15 59902 = true := by decide +kernel
theorem v119806 : checked 16 119806 = true := by decide +kernel
theorem v239614 : checked 17 239614 = true := by decide +kernel
theorem v479230 : checked 18 479230 = true := by decide +kernel
theorem v958462 : checked 19 958462 = true := by decide +kernel
theorem v1916926 : checked 20 1916926 = true := by decide +kernel
theorem v3833854 : checked 21 3833854 = true := by decide +kernel
theorem v7667710 : checked 22 7667710 = true := by decide +kernel
theorem v15335422 : checked 23 15335422 = true := by decide +kernel
theorem v30670846 : checked 24 30670846 = true := by decide +kernel
theorem v30670847 : checked 24 30670847 = true := by decide +kernel
theorem v15335423 : checked 23 15335423 = true := join 23 15335423 (by decide +kernel) v30670846 v30670847
theorem v7667711 : checked 22 7667711 = true := join 22 7667711 (by decide +kernel) v15335422 v15335423
theorem v3833855 : checked 21 3833855 = true := join 21 3833855 (by decide +kernel) v7667710 v7667711
theorem v1916927 : checked 20 1916927 = true := join 20 1916927 (by decide +kernel) v3833854 v3833855
theorem v958463 : checked 19 958463 = true := join 19 958463 (by decide +kernel) v1916926 v1916927
theorem v479231 : checked 18 479231 = true := join 18 479231 (by decide +kernel) v958462 v958463
theorem v239615 : checked 17 239615 = true := join 17 239615 (by decide +kernel) v479230 v479231
theorem v119807 : checked 16 119807 = true := join 16 119807 (by decide +kernel) v239614 v239615
theorem v59903 : checked 15 59903 = true := join 15 59903 (by decide +kernel) v119806 v119807
theorem v29951 : checked 14 29951 = true := join 14 29951 (by decide +kernel) v59902 v59903
theorem v14975 : checked 13 14975 = true := join 13 14975 (by decide +kernel) v29950 v29951
theorem v7487 : checked 12 7487 = true := join 12 7487 (by decide +kernel) v14974 v14975
theorem v3743 : checked 11 3743 = true := join 11 3743 (by decide +kernel) v7486 v7487
theorem v1871 : checked 10 1871 = true := join 10 1871 (by decide +kernel) v3742 v3743
theorem v935 : checked 9 935 = true := join 9 935 (by decide +kernel) v1870 v1871
theorem v467 : checked 8 467 = true := join 8 467 (by decide +kernel) v934 v935
theorem v233 : checked 7 233 = true := join 7 233 (by decide +kernel) v466 v467
theorem v116 : checked 6 116 = true := join 6 116 (by decide +kernel) v232 v233
theorem v468 : checked 8 468 = true := by decide +kernel
theorem v938 : checked 9 938 = true := by decide +kernel
theorem v1878 : checked 10 1878 = true := by decide +kernel
theorem v3758 : checked 11 3758 = true := by decide +kernel
theorem v7518 : checked 12 7518 = true := by decide +kernel
theorem v15038 : checked 13 15038 = true := by decide +kernel
theorem v30078 : checked 14 30078 = true := by decide +kernel
theorem v60158 : checked 15 60158 = true := by decide +kernel
theorem v120318 : checked 16 120318 = true := by decide +kernel
theorem v240638 : checked 17 240638 = true := by decide +kernel
theorem v481278 : checked 18 481278 = true := by decide +kernel
theorem v962558 : checked 19 962558 = true := by decide +kernel
theorem v1925118 : checked 20 1925118 = true := by decide +kernel
theorem v3850238 : checked 21 3850238 = true := by decide +kernel
theorem v7700478 : checked 22 7700478 = true := by decide +kernel
theorem v15400958 : checked 23 15400958 = true := by decide +kernel
theorem v30801918 : checked 24 30801918 = true := by decide +kernel
theorem v61603838 : checked 25 61603838 = true := by decide +kernel
theorem v123207678 : checked 26 123207678 = true := by decide +kernel
theorem v123207679 : checked 26 123207679 = true := by decide +kernel
theorem v61603839 : checked 25 61603839 = true := join 25 61603839 (by decide +kernel) v123207678 v123207679
theorem v30801919 : checked 24 30801919 = true := join 24 30801919 (by decide +kernel) v61603838 v61603839
theorem v15400959 : checked 23 15400959 = true := join 23 15400959 (by decide +kernel) v30801918 v30801919
theorem v7700479 : checked 22 7700479 = true := join 22 7700479 (by decide +kernel) v15400958 v15400959
theorem v3850239 : checked 21 3850239 = true := join 21 3850239 (by decide +kernel) v7700478 v7700479
theorem v1925119 : checked 20 1925119 = true := join 20 1925119 (by decide +kernel) v3850238 v3850239
theorem v962559 : checked 19 962559 = true := join 19 962559 (by decide +kernel) v1925118 v1925119
theorem v481279 : checked 18 481279 = true := join 18 481279 (by decide +kernel) v962558 v962559
theorem v240639 : checked 17 240639 = true := join 17 240639 (by decide +kernel) v481278 v481279
theorem v120319 : checked 16 120319 = true := join 16 120319 (by decide +kernel) v240638 v240639
theorem v60159 : checked 15 60159 = true := join 15 60159 (by decide +kernel) v120318 v120319
theorem v30079 : checked 14 30079 = true := join 14 30079 (by decide +kernel) v60158 v60159
theorem v15039 : checked 13 15039 = true := join 13 15039 (by decide +kernel) v30078 v30079
theorem v7519 : checked 12 7519 = true := join 12 7519 (by decide +kernel) v15038 v15039
theorem v3759 : checked 11 3759 = true := join 11 3759 (by decide +kernel) v7518 v7519
theorem v1879 : checked 10 1879 = true := join 10 1879 (by decide +kernel) v3758 v3759
theorem v939 : checked 9 939 = true := join 9 939 (by decide +kernel) v1878 v1879
theorem v469 : checked 8 469 = true := join 8 469 (by decide +kernel) v938 v939
theorem v234 : checked 7 234 = true := join 7 234 (by decide +kernel) v468 v469

end Erdos789
