import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v114680 : checked 16 114680 = true := by decide +kernel
theorem v229362 : checked 17 229362 = true := by decide +kernel
theorem v458726 : checked 18 458726 = true := by decide +kernel
theorem v917454 : checked 19 917454 = true := by decide +kernel
theorem v1834910 : checked 20 1834910 = true := by decide +kernel
theorem v3669822 : checked 21 3669822 = true := by decide +kernel
theorem v7339646 : checked 22 7339646 = true := by decide +kernel
theorem v7339647 : checked 22 7339647 = true := by decide +kernel
theorem v3669823 : checked 21 3669823 = true := join 21 3669823 (by decide +kernel) v7339646 v7339647
theorem v1834911 : checked 20 1834911 = true := join 20 1834911 (by decide +kernel) v3669822 v3669823
theorem v917455 : checked 19 917455 = true := join 19 917455 (by decide +kernel) v1834910 v1834911
theorem v458727 : checked 18 458727 = true := join 18 458727 (by decide +kernel) v917454 v917455
theorem v229363 : checked 17 229363 = true := join 17 229363 (by decide +kernel) v458726 v458727
theorem v114681 : checked 16 114681 = true := join 16 114681 (by decide +kernel) v229362 v229363
theorem v57340 : checked 15 57340 = true := join 15 57340 (by decide +kernel) v114680 v114681
theorem v229364 : checked 17 229364 = true := by decide +kernel
theorem v458730 : checked 18 458730 = true := by decide +kernel
theorem v917462 : checked 19 917462 = true := by decide +kernel
theorem v1834926 : checked 20 1834926 = true := by decide +kernel
theorem v3669854 : checked 21 3669854 = true := by decide +kernel
theorem v7339710 : checked 22 7339710 = true := by decide +kernel
theorem v7339711 : checked 22 7339711 = true := by decide +kernel
theorem v3669855 : checked 21 3669855 = true := join 21 3669855 (by decide +kernel) v7339710 v7339711
theorem v1834927 : checked 20 1834927 = true := join 20 1834927 (by decide +kernel) v3669854 v3669855
theorem v917463 : checked 19 917463 = true := join 19 917463 (by decide +kernel) v1834926 v1834927
theorem v458731 : checked 18 458731 = true := join 18 458731 (by decide +kernel) v917462 v917463
theorem v229365 : checked 17 229365 = true := join 17 229365 (by decide +kernel) v458730 v458731
theorem v114682 : checked 16 114682 = true := join 16 114682 (by decide +kernel) v229364 v229365
theorem v458732 : checked 18 458732 = true := by decide +kernel
theorem v917466 : checked 19 917466 = true := by decide +kernel
theorem v1834934 : checked 20 1834934 = true := by decide +kernel
theorem v3669870 : checked 21 3669870 = true := by decide +kernel
theorem v7339742 : checked 22 7339742 = true := by decide +kernel
theorem v14679486 : checked 23 14679486 = true := by decide +kernel
theorem v14679487 : checked 23 14679487 = true := by decide +kernel
theorem v7339743 : checked 22 7339743 = true := join 22 7339743 (by decide +kernel) v14679486 v14679487
theorem v3669871 : checked 21 3669871 = true := join 21 3669871 (by decide +kernel) v7339742 v7339743
theorem v1834935 : checked 20 1834935 = true := join 20 1834935 (by decide +kernel) v3669870 v3669871
theorem v917467 : checked 19 917467 = true := join 19 917467 (by decide +kernel) v1834934 v1834935
theorem v458733 : checked 18 458733 = true := join 18 458733 (by decide +kernel) v917466 v917467
theorem v229366 : checked 17 229366 = true := join 17 229366 (by decide +kernel) v458732 v458733
theorem v458734 : checked 18 458734 = true := by decide +kernel
theorem v1834940 : checked 20 1834940 = true := by decide +kernel
theorem v3669882 : checked 21 3669882 = true := by decide +kernel
theorem v7339766 : checked 22 7339766 = true := by decide +kernel
theorem v14679534 : checked 23 14679534 = true := by decide +kernel
theorem v29359070 : checked 24 29359070 = true := by decide +kernel
theorem v29359071 : checked 24 29359071 = true := by decide +kernel
theorem v14679535 : checked 23 14679535 = true := join 23 14679535 (by decide +kernel) v29359070 v29359071
theorem v7339767 : checked 22 7339767 = true := join 22 7339767 (by decide +kernel) v14679534 v14679535
theorem v3669883 : checked 21 3669883 = true := join 21 3669883 (by decide +kernel) v7339766 v7339767
theorem v1834941 : checked 20 1834941 = true := join 20 1834941 (by decide +kernel) v3669882 v3669883
theorem v917470 : checked 19 917470 = true := join 19 917470 (by decide +kernel) v1834940 v1834941
theorem v3669884 : checked 21 3669884 = true := by decide +kernel
theorem v7339770 : checked 22 7339770 = true := by decide +kernel
theorem v14679542 : checked 23 14679542 = true := by decide +kernel
theorem v14679543 : checked 23 14679543 = true := by decide +kernel
theorem v7339771 : checked 22 7339771 = true := join 22 7339771 (by decide +kernel) v14679542 v14679543
theorem v3669885 : checked 21 3669885 = true := join 21 3669885 (by decide +kernel) v7339770 v7339771
theorem v1834942 : checked 20 1834942 = true := join 20 1834942 (by decide +kernel) v3669884 v3669885
theorem v7339772 : checked 22 7339772 = true := by decide +kernel
theorem v7339773 : checked 22 7339773 = true := by decide +kernel
theorem v3669886 : checked 21 3669886 = true := join 21 3669886 (by decide +kernel) v7339772 v7339773
theorem v7339774 : checked 22 7339774 = true := by decide +kernel
theorem v29359100 : checked 24 29359100 = true := by decide +kernel
theorem v29359101 : checked 24 29359101 = true := by decide +kernel
theorem v14679550 : checked 23 14679550 = true := join 23 14679550 (by decide +kernel) v29359100 v29359101
theorem v29359102 : checked 24 29359102 = true := by decide +kernel
theorem v117436412 : checked 26 117436412 = true := by decide +kernel
theorem v234872826 : checked 27 234872826 = true := by decide +kernel
theorem v469745654 : checked 28 469745654 = true := by decide +kernel
theorem v939491310 : checked 29 939491310 = true := by decide +kernel
theorem v1878982622 : checked 30 1878982622 = true := by decide +kernel
theorem v1878982623 : checked 30 1878982623 = true := by decide +kernel
theorem v939491311 : checked 29 939491311 = true := join 29 939491311 (by decide +kernel) v1878982622 v1878982623
theorem v469745655 : checked 28 469745655 = true := join 28 469745655 (by decide +kernel) v939491310 v939491311
theorem v234872827 : checked 27 234872827 = true := join 27 234872827 (by decide +kernel) v469745654 v469745655
theorem v117436413 : checked 26 117436413 = true := join 26 117436413 (by decide +kernel) v234872826 v234872827
theorem v58718206 : checked 25 58718206 = true := join 25 58718206 (by decide +kernel) v117436412 v117436413
theorem v117436414 : checked 26 117436414 = true := by decide +kernel
theorem v234872830 : checked 27 234872830 = true := by decide +kernel
theorem v469745662 : checked 28 469745662 = true := by decide +kernel
theorem v939491326 : checked 29 939491326 = true := by decide +kernel
theorem v1878982654 : checked 30 1878982654 = true := by decide +kernel
theorem v3757965310 : checked 31 3757965310 = true := by decide +kernel
theorem v7515930622 : checked 32 7515930622 = true := by decide +kernel
theorem v15031861246 : checked 33 15031861246 = true := by decide +kernel
theorem v30063722494 : checked 34 30063722494 = true := by decide +kernel
theorem v60127444990 : checked 35 60127444990 = true := by decide +kernel
theorem v120254889982 : checked 36 120254889982 = true := by decide +kernel
theorem v240509779966 : checked 37 240509779966 = true := by decide +kernel
theorem v481019559934 : checked 38 481019559934 = true := by decide +kernel
theorem v962039119870 : checked 39 962039119870 = true := by decide +kernel
theorem v1924078239742 : checked 40 1924078239742 = true := by decide +kernel
theorem v3848156479486 : checked 41 3848156479486 = true := by decide +kernel
theorem v7696312958974 : checked 42 7696312958974 = true := by decide +kernel
theorem v15392625917950 : checked 43 15392625917950 = true := by decide +kernel
theorem v30785251835902 : checked 44 30785251835902 = true := by decide +kernel
theorem v61570503671806 : checked 45 61570503671806 = true := by decide +kernel
theorem v61570503671807 : checked 45 61570503671807 = true := by decide +kernel
theorem v30785251835903 : checked 44 30785251835903 = true := join 44 30785251835903 (by decide +kernel) v61570503671806 v61570503671807
theorem v15392625917951 : checked 43 15392625917951 = true := join 43 15392625917951 (by decide +kernel) v30785251835902 v30785251835903
theorem v7696312958975 : checked 42 7696312958975 = true := join 42 7696312958975 (by decide +kernel) v15392625917950 v15392625917951
theorem v3848156479487 : checked 41 3848156479487 = true := join 41 3848156479487 (by decide +kernel) v7696312958974 v7696312958975
theorem v1924078239743 : checked 40 1924078239743 = true := join 40 1924078239743 (by decide +kernel) v3848156479486 v3848156479487
theorem v962039119871 : checked 39 962039119871 = true := join 39 962039119871 (by decide +kernel) v1924078239742 v1924078239743
theorem v481019559935 : checked 38 481019559935 = true := join 38 481019559935 (by decide +kernel) v962039119870 v962039119871
theorem v240509779967 : checked 37 240509779967 = true := join 37 240509779967 (by decide +kernel) v481019559934 v481019559935
theorem v120254889983 : checked 36 120254889983 = true := join 36 120254889983 (by decide +kernel) v240509779966 v240509779967
theorem v60127444991 : checked 35 60127444991 = true := join 35 60127444991 (by decide +kernel) v120254889982 v120254889983
theorem v30063722495 : checked 34 30063722495 = true := join 34 30063722495 (by decide +kernel) v60127444990 v60127444991
theorem v15031861247 : checked 33 15031861247 = true := join 33 15031861247 (by decide +kernel) v30063722494 v30063722495
theorem v7515930623 : checked 32 7515930623 = true := join 32 7515930623 (by decide +kernel) v15031861246 v15031861247
theorem v3757965311 : checked 31 3757965311 = true := join 31 3757965311 (by decide +kernel) v7515930622 v7515930623
theorem v1878982655 : checked 30 1878982655 = true := join 30 1878982655 (by decide +kernel) v3757965310 v3757965311
theorem v939491327 : checked 29 939491327 = true := join 29 939491327 (by decide +kernel) v1878982654 v1878982655
theorem v469745663 : checked 28 469745663 = true := join 28 469745663 (by decide +kernel) v939491326 v939491327
theorem v234872831 : checked 27 234872831 = true := join 27 234872831 (by decide +kernel) v469745662 v469745663
theorem v117436415 : checked 26 117436415 = true := join 26 117436415 (by decide +kernel) v234872830 v234872831
theorem v58718207 : checked 25 58718207 = true := join 25 58718207 (by decide +kernel) v117436414 v117436415
theorem v29359103 : checked 24 29359103 = true := join 24 29359103 (by decide +kernel) v58718206 v58718207
theorem v14679551 : checked 23 14679551 = true := join 23 14679551 (by decide +kernel) v29359102 v29359103
theorem v7339775 : checked 22 7339775 = true := join 22 7339775 (by decide +kernel) v14679550 v14679551
theorem v3669887 : checked 21 3669887 = true := join 21 3669887 (by decide +kernel) v7339774 v7339775
theorem v1834943 : checked 20 1834943 = true := join 20 1834943 (by decide +kernel) v3669886 v3669887
theorem v917471 : checked 19 917471 = true := join 19 917471 (by decide +kernel) v1834942 v1834943
theorem v458735 : checked 18 458735 = true := join 18 458735 (by decide +kernel) v917470 v917471
theorem v229367 : checked 17 229367 = true := join 17 229367 (by decide +kernel) v458734 v458735
theorem v114683 : checked 16 114683 = true := join 16 114683 (by decide +kernel) v229366 v229367
theorem v57341 : checked 15 57341 = true := join 15 57341 (by decide +kernel) v114682 v114683
theorem v28670 : checked 14 28670 = true := join 14 28670 (by decide +kernel) v57340 v57341
theorem v229368 : checked 17 229368 = true := by decide +kernel
theorem v458738 : checked 18 458738 = true := by decide +kernel
theorem v917478 : checked 19 917478 = true := by decide +kernel
theorem v1834958 : checked 20 1834958 = true := by decide +kernel
theorem v1834959 : checked 20 1834959 = true := by decide +kernel
theorem v917479 : checked 19 917479 = true := join 19 917479 (by decide +kernel) v1834958 v1834959
theorem v458739 : checked 18 458739 = true := join 18 458739 (by decide +kernel) v917478 v917479
theorem v229369 : checked 17 229369 = true := join 17 229369 (by decide +kernel) v458738 v458739
theorem v114684 : checked 16 114684 = true := join 16 114684 (by decide +kernel) v229368 v229369
theorem v458740 : checked 18 458740 = true := by decide +kernel
theorem v917482 : checked 19 917482 = true := by decide +kernel
theorem v1834966 : checked 20 1834966 = true := by decide +kernel
theorem v3669934 : checked 21 3669934 = true := by decide +kernel
theorem v7339870 : checked 22 7339870 = true := by decide +kernel
theorem v7339871 : checked 22 7339871 = true := by decide +kernel
theorem v3669935 : checked 21 3669935 = true := join 21 3669935 (by decide +kernel) v7339870 v7339871
theorem v1834967 : checked 20 1834967 = true := join 20 1834967 (by decide +kernel) v3669934 v3669935
theorem v917483 : checked 19 917483 = true := join 19 917483 (by decide +kernel) v1834966 v1834967
theorem v458741 : checked 18 458741 = true := join 18 458741 (by decide +kernel) v917482 v917483
theorem v229370 : checked 17 229370 = true := join 17 229370 (by decide +kernel) v458740 v458741
theorem v458742 : checked 18 458742 = true := by decide +kernel
theorem v1834972 : checked 20 1834972 = true := by decide +kernel
theorem v1834973 : checked 20 1834973 = true := by decide +kernel
theorem v917486 : checked 19 917486 = true := join 19 917486 (by decide +kernel) v1834972 v1834973
theorem v3669948 : checked 21 3669948 = true := by decide +kernel
theorem v3669949 : checked 21 3669949 = true := by decide +kernel
theorem v1834974 : checked 20 1834974 = true := join 20 1834974 (by decide +kernel) v3669948 v3669949
theorem v3669950 : checked 21 3669950 = true := by decide +kernel
theorem v14679804 : checked 23 14679804 = true := by decide +kernel
theorem v14679805 : checked 23 14679805 = true := by decide +kernel
theorem v7339902 : checked 22 7339902 = true := join 22 7339902 (by decide +kernel) v14679804 v14679805
theorem v14679806 : checked 23 14679806 = true := by decide +kernel
theorem v29359614 : checked 24 29359614 = true := by decide +kernel
theorem v58719230 : checked 25 58719230 = true := by decide +kernel
theorem v117438462 : checked 26 117438462 = true := by decide +kernel
theorem v234876926 : checked 27 234876926 = true := by decide +kernel
theorem v469753854 : checked 28 469753854 = true := by decide +kernel
theorem v939507710 : checked 29 939507710 = true := by decide +kernel
theorem v1879015422 : checked 30 1879015422 = true := by decide +kernel
theorem v3758030846 : checked 31 3758030846 = true := by decide +kernel
theorem v7516061694 : checked 32 7516061694 = true := by decide +kernel
theorem v15032123390 : checked 33 15032123390 = true := by decide +kernel
theorem v30064246782 : checked 34 30064246782 = true := by decide +kernel
theorem v60128493566 : checked 35 60128493566 = true := by decide +kernel
theorem v120256987134 : checked 36 120256987134 = true := by decide +kernel
theorem v240513974270 : checked 37 240513974270 = true := by decide +kernel
theorem v481027948542 : checked 38 481027948542 = true := by decide +kernel
theorem v962055897086 : checked 39 962055897086 = true := by decide +kernel
theorem v1924111794174 : checked 40 1924111794174 = true := by decide +kernel
theorem v3848223588350 : checked 41 3848223588350 = true := by decide +kernel
theorem v7696447176702 : checked 42 7696447176702 = true := by decide +kernel
theorem v15392894353406 : checked 43 15392894353406 = true := by decide +kernel
theorem v30785788706814 : checked 44 30785788706814 = true := by decide +kernel
theorem v30785788706815 : checked 44 30785788706815 = true := by decide +kernel
theorem v15392894353407 : checked 43 15392894353407 = true := join 43 15392894353407 (by decide +kernel) v30785788706814 v30785788706815
theorem v7696447176703 : checked 42 7696447176703 = true := join 42 7696447176703 (by decide +kernel) v15392894353406 v15392894353407
theorem v3848223588351 : checked 41 3848223588351 = true := join 41 3848223588351 (by decide +kernel) v7696447176702 v7696447176703
theorem v1924111794175 : checked 40 1924111794175 = true := join 40 1924111794175 (by decide +kernel) v3848223588350 v3848223588351
theorem v962055897087 : checked 39 962055897087 = true := join 39 962055897087 (by decide +kernel) v1924111794174 v1924111794175
theorem v481027948543 : checked 38 481027948543 = true := join 38 481027948543 (by decide +kernel) v962055897086 v962055897087
theorem v240513974271 : checked 37 240513974271 = true := join 37 240513974271 (by decide +kernel) v481027948542 v481027948543
theorem v120256987135 : checked 36 120256987135 = true := join 36 120256987135 (by decide +kernel) v240513974270 v240513974271
theorem v60128493567 : checked 35 60128493567 = true := join 35 60128493567 (by decide +kernel) v120256987134 v120256987135
theorem v30064246783 : checked 34 30064246783 = true := join 34 30064246783 (by decide +kernel) v60128493566 v60128493567
theorem v15032123391 : checked 33 15032123391 = true := join 33 15032123391 (by decide +kernel) v30064246782 v30064246783
theorem v7516061695 : checked 32 7516061695 = true := join 32 7516061695 (by decide +kernel) v15032123390 v15032123391
theorem v3758030847 : checked 31 3758030847 = true := join 31 3758030847 (by decide +kernel) v7516061694 v7516061695
theorem v1879015423 : checked 30 1879015423 = true := join 30 1879015423 (by decide +kernel) v3758030846 v3758030847
theorem v939507711 : checked 29 939507711 = true := join 29 939507711 (by decide +kernel) v1879015422 v1879015423
theorem v469753855 : checked 28 469753855 = true := join 28 469753855 (by decide +kernel) v939507710 v939507711
theorem v234876927 : checked 27 234876927 = true := join 27 234876927 (by decide +kernel) v469753854 v469753855
theorem v117438463 : checked 26 117438463 = true := join 26 117438463 (by decide +kernel) v234876926 v234876927
theorem v58719231 : checked 25 58719231 = true := join 25 58719231 (by decide +kernel) v117438462 v117438463
theorem v29359615 : checked 24 29359615 = true := join 24 29359615 (by decide +kernel) v58719230 v58719231
theorem v14679807 : checked 23 14679807 = true := join 23 14679807 (by decide +kernel) v29359614 v29359615
theorem v7339903 : checked 22 7339903 = true := join 22 7339903 (by decide +kernel) v14679806 v14679807
theorem v3669951 : checked 21 3669951 = true := join 21 3669951 (by decide +kernel) v7339902 v7339903
theorem v1834975 : checked 20 1834975 = true := join 20 1834975 (by decide +kernel) v3669950 v3669951
theorem v917487 : checked 19 917487 = true := join 19 917487 (by decide +kernel) v1834974 v1834975
theorem v458743 : checked 18 458743 = true := join 18 458743 (by decide +kernel) v917486 v917487
theorem v229371 : checked 17 229371 = true := join 17 229371 (by decide +kernel) v458742 v458743
theorem v114685 : checked 16 114685 = true := join 16 114685 (by decide +kernel) v229370 v229371
theorem v57342 : checked 15 57342 = true := join 15 57342 (by decide +kernel) v114684 v114685

end Erdos789
