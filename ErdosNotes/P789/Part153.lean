import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1073741788 : checked 29 1073741788 = true := by decide +kernel
theorem v2147483578 : checked 30 2147483578 = true := by decide +kernel
theorem v4294967158 : checked 31 4294967158 = true := by decide +kernel
theorem v8589934318 : checked 32 8589934318 = true := by decide +kernel
theorem v17179868638 : checked 33 17179868638 = true := by decide +kernel
theorem v34359737278 : checked 34 34359737278 = true := by decide +kernel
theorem v68719474558 : checked 35 68719474558 = true := by decide +kernel
theorem v137438949118 : checked 36 137438949118 = true := by decide +kernel
theorem v274877898238 : checked 37 274877898238 = true := by decide +kernel
theorem v549755796478 : checked 38 549755796478 = true := by decide +kernel
theorem v1099511592958 : checked 39 1099511592958 = true := by decide +kernel
theorem v2199023185918 : checked 40 2199023185918 = true := by decide +kernel
theorem v2199023185919 : checked 40 2199023185919 = true := by decide +kernel
theorem v1099511592959 : checked 39 1099511592959 = true := join 39 1099511592959 (by decide +kernel) v2199023185918 v2199023185919
theorem v549755796479 : checked 38 549755796479 = true := join 38 549755796479 (by decide +kernel) v1099511592958 v1099511592959
theorem v274877898239 : checked 37 274877898239 = true := join 37 274877898239 (by decide +kernel) v549755796478 v549755796479
theorem v137438949119 : checked 36 137438949119 = true := join 36 137438949119 (by decide +kernel) v274877898238 v274877898239
theorem v68719474559 : checked 35 68719474559 = true := join 35 68719474559 (by decide +kernel) v137438949118 v137438949119
theorem v34359737279 : checked 34 34359737279 = true := join 34 34359737279 (by decide +kernel) v68719474558 v68719474559
theorem v17179868639 : checked 33 17179868639 = true := join 33 17179868639 (by decide +kernel) v34359737278 v34359737279
theorem v8589934319 : checked 32 8589934319 = true := join 32 8589934319 (by decide +kernel) v17179868638 v17179868639
theorem v4294967159 : checked 31 4294967159 = true := join 31 4294967159 (by decide +kernel) v8589934318 v8589934319
theorem v2147483579 : checked 30 2147483579 = true := join 30 2147483579 (by decide +kernel) v4294967158 v4294967159
theorem v1073741789 : checked 29 1073741789 = true := join 29 1073741789 (by decide +kernel) v2147483578 v2147483579
theorem v536870894 : checked 28 536870894 = true := join 28 536870894 (by decide +kernel) v1073741788 v1073741789
theorem v2147483580 : checked 30 2147483580 = true := by decide +kernel
theorem v4294967162 : checked 31 4294967162 = true := by decide +kernel
theorem v8589934326 : checked 32 8589934326 = true := by decide +kernel
theorem v17179868654 : checked 33 17179868654 = true := by decide +kernel
theorem v34359737310 : checked 34 34359737310 = true := by decide +kernel
theorem v68719474622 : checked 35 68719474622 = true := by decide +kernel
theorem v137438949246 : checked 36 137438949246 = true := by decide +kernel
theorem v274877898494 : checked 37 274877898494 = true := by decide +kernel
theorem v549755796990 : checked 38 549755796990 = true := by decide +kernel
theorem v1099511593982 : checked 39 1099511593982 = true := by decide +kernel
theorem v2199023187966 : checked 40 2199023187966 = true := by decide +kernel
theorem v2199023187967 : checked 40 2199023187967 = true := by decide +kernel
theorem v1099511593983 : checked 39 1099511593983 = true := join 39 1099511593983 (by decide +kernel) v2199023187966 v2199023187967
theorem v549755796991 : checked 38 549755796991 = true := join 38 549755796991 (by decide +kernel) v1099511593982 v1099511593983
theorem v274877898495 : checked 37 274877898495 = true := join 37 274877898495 (by decide +kernel) v549755796990 v549755796991
theorem v137438949247 : checked 36 137438949247 = true := join 36 137438949247 (by decide +kernel) v274877898494 v274877898495
theorem v68719474623 : checked 35 68719474623 = true := join 35 68719474623 (by decide +kernel) v137438949246 v137438949247
theorem v34359737311 : checked 34 34359737311 = true := join 34 34359737311 (by decide +kernel) v68719474622 v68719474623
theorem v17179868655 : checked 33 17179868655 = true := join 33 17179868655 (by decide +kernel) v34359737310 v34359737311
theorem v8589934327 : checked 32 8589934327 = true := join 32 8589934327 (by decide +kernel) v17179868654 v17179868655
theorem v4294967163 : checked 31 4294967163 = true := join 31 4294967163 (by decide +kernel) v8589934326 v8589934327
theorem v2147483581 : checked 30 2147483581 = true := join 30 2147483581 (by decide +kernel) v4294967162 v4294967163
theorem v1073741790 : checked 29 1073741790 = true := join 29 1073741790 (by decide +kernel) v2147483580 v2147483581
theorem v4294967164 : checked 31 4294967164 = true := by decide +kernel
theorem v8589934330 : checked 32 8589934330 = true := by decide +kernel
theorem v17179868662 : checked 33 17179868662 = true := by decide +kernel
theorem v34359737326 : checked 34 34359737326 = true := by decide +kernel
theorem v68719474654 : checked 35 68719474654 = true := by decide +kernel
theorem v137438949310 : checked 36 137438949310 = true := by decide +kernel
theorem v274877898622 : checked 37 274877898622 = true := by decide +kernel
theorem v549755797246 : checked 38 549755797246 = true := by decide +kernel
theorem v1099511594494 : checked 39 1099511594494 = true := by decide +kernel
theorem v1099511594495 : checked 39 1099511594495 = true := by decide +kernel
theorem v549755797247 : checked 38 549755797247 = true := join 38 549755797247 (by decide +kernel) v1099511594494 v1099511594495
theorem v274877898623 : checked 37 274877898623 = true := join 37 274877898623 (by decide +kernel) v549755797246 v549755797247
theorem v137438949311 : checked 36 137438949311 = true := join 36 137438949311 (by decide +kernel) v274877898622 v274877898623
theorem v68719474655 : checked 35 68719474655 = true := join 35 68719474655 (by decide +kernel) v137438949310 v137438949311
theorem v34359737327 : checked 34 34359737327 = true := join 34 34359737327 (by decide +kernel) v68719474654 v68719474655
theorem v17179868663 : checked 33 17179868663 = true := join 33 17179868663 (by decide +kernel) v34359737326 v34359737327
theorem v8589934331 : checked 32 8589934331 = true := join 32 8589934331 (by decide +kernel) v17179868662 v17179868663
theorem v4294967165 : checked 31 4294967165 = true := join 31 4294967165 (by decide +kernel) v8589934330 v8589934331
theorem v2147483582 : checked 30 2147483582 = true := join 30 2147483582 (by decide +kernel) v4294967164 v4294967165
theorem v8589934332 : checked 32 8589934332 = true := by decide +kernel
theorem v17179868666 : checked 33 17179868666 = true := by decide +kernel
theorem v34359737334 : checked 34 34359737334 = true := by decide +kernel
theorem v68719474670 : checked 35 68719474670 = true := by decide +kernel
theorem v137438949342 : checked 36 137438949342 = true := by decide +kernel
theorem v274877898686 : checked 37 274877898686 = true := by decide +kernel
theorem v549755797374 : checked 38 549755797374 = true := by decide +kernel
theorem v1099511594750 : checked 39 1099511594750 = true := by decide +kernel
theorem v2199023189502 : checked 40 2199023189502 = true := by decide +kernel
theorem v2199023189503 : checked 40 2199023189503 = true := by decide +kernel
theorem v1099511594751 : checked 39 1099511594751 = true := join 39 1099511594751 (by decide +kernel) v2199023189502 v2199023189503
theorem v549755797375 : checked 38 549755797375 = true := join 38 549755797375 (by decide +kernel) v1099511594750 v1099511594751
theorem v274877898687 : checked 37 274877898687 = true := join 37 274877898687 (by decide +kernel) v549755797374 v549755797375
theorem v137438949343 : checked 36 137438949343 = true := join 36 137438949343 (by decide +kernel) v274877898686 v274877898687
theorem v68719474671 : checked 35 68719474671 = true := join 35 68719474671 (by decide +kernel) v137438949342 v137438949343
theorem v34359737335 : checked 34 34359737335 = true := join 34 34359737335 (by decide +kernel) v68719474670 v68719474671
theorem v17179868667 : checked 33 17179868667 = true := join 33 17179868667 (by decide +kernel) v34359737334 v34359737335
theorem v8589934333 : checked 32 8589934333 = true := join 32 8589934333 (by decide +kernel) v17179868666 v17179868667
theorem v4294967166 : checked 31 4294967166 = true := join 31 4294967166 (by decide +kernel) v8589934332 v8589934333
theorem v17179868668 : checked 33 17179868668 = true := by decide +kernel
theorem v34359737338 : checked 34 34359737338 = true := by decide +kernel
theorem v68719474678 : checked 35 68719474678 = true := by decide +kernel
theorem v137438949358 : checked 36 137438949358 = true := by decide +kernel
theorem v274877898718 : checked 37 274877898718 = true := by decide +kernel
theorem v549755797438 : checked 38 549755797438 = true := by decide +kernel
theorem v1099511594878 : checked 39 1099511594878 = true := by decide +kernel
theorem v2199023189758 : checked 40 2199023189758 = true := by decide +kernel
theorem v2199023189759 : checked 40 2199023189759 = true := by decide +kernel
theorem v1099511594879 : checked 39 1099511594879 = true := join 39 1099511594879 (by decide +kernel) v2199023189758 v2199023189759
theorem v549755797439 : checked 38 549755797439 = true := join 38 549755797439 (by decide +kernel) v1099511594878 v1099511594879
theorem v274877898719 : checked 37 274877898719 = true := join 37 274877898719 (by decide +kernel) v549755797438 v549755797439
theorem v137438949359 : checked 36 137438949359 = true := join 36 137438949359 (by decide +kernel) v274877898718 v274877898719
theorem v68719474679 : checked 35 68719474679 = true := join 35 68719474679 (by decide +kernel) v137438949358 v137438949359
theorem v34359737339 : checked 34 34359737339 = true := join 34 34359737339 (by decide +kernel) v68719474678 v68719474679
theorem v17179868669 : checked 33 17179868669 = true := join 33 17179868669 (by decide +kernel) v34359737338 v34359737339
theorem v8589934334 : checked 32 8589934334 = true := join 32 8589934334 (by decide +kernel) v17179868668 v17179868669
theorem v34359737340 : checked 34 34359737340 = true := by decide +kernel
theorem v68719474682 : checked 35 68719474682 = true := by decide +kernel
theorem v137438949366 : checked 36 137438949366 = true := by decide +kernel
theorem v274877898734 : checked 37 274877898734 = true := by decide +kernel
theorem v549755797470 : checked 38 549755797470 = true := by decide +kernel
theorem v1099511594942 : checked 39 1099511594942 = true := by decide +kernel
theorem v2199023189886 : checked 40 2199023189886 = true := by decide +kernel
theorem v4398046379774 : checked 41 4398046379774 = true := by decide +kernel
theorem v4398046379775 : checked 41 4398046379775 = true := by decide +kernel
theorem v2199023189887 : checked 40 2199023189887 = true := join 40 2199023189887 (by decide +kernel) v4398046379774 v4398046379775
theorem v1099511594943 : checked 39 1099511594943 = true := join 39 1099511594943 (by decide +kernel) v2199023189886 v2199023189887
theorem v549755797471 : checked 38 549755797471 = true := join 38 549755797471 (by decide +kernel) v1099511594942 v1099511594943
theorem v274877898735 : checked 37 274877898735 = true := join 37 274877898735 (by decide +kernel) v549755797470 v549755797471
theorem v137438949367 : checked 36 137438949367 = true := join 36 137438949367 (by decide +kernel) v274877898734 v274877898735
theorem v68719474683 : checked 35 68719474683 = true := join 35 68719474683 (by decide +kernel) v137438949366 v137438949367
theorem v34359737341 : checked 34 34359737341 = true := join 34 34359737341 (by decide +kernel) v68719474682 v68719474683
theorem v17179868670 : checked 33 17179868670 = true := join 33 17179868670 (by decide +kernel) v34359737340 v34359737341
theorem v68719474684 : checked 35 68719474684 = true := by decide +kernel
theorem v137438949370 : checked 36 137438949370 = true := by decide +kernel
theorem v274877898742 : checked 37 274877898742 = true := by decide +kernel
theorem v549755797486 : checked 38 549755797486 = true := by decide +kernel
theorem v1099511594974 : checked 39 1099511594974 = true := by decide +kernel
theorem v2199023189950 : checked 40 2199023189950 = true := by decide +kernel
theorem v2199023189951 : checked 40 2199023189951 = true := by decide +kernel
theorem v1099511594975 : checked 39 1099511594975 = true := join 39 1099511594975 (by decide +kernel) v2199023189950 v2199023189951
theorem v549755797487 : checked 38 549755797487 = true := join 38 549755797487 (by decide +kernel) v1099511594974 v1099511594975
theorem v274877898743 : checked 37 274877898743 = true := join 37 274877898743 (by decide +kernel) v549755797486 v549755797487
theorem v137438949371 : checked 36 137438949371 = true := join 36 137438949371 (by decide +kernel) v274877898742 v274877898743
theorem v68719474685 : checked 35 68719474685 = true := join 35 68719474685 (by decide +kernel) v137438949370 v137438949371
theorem v34359737342 : checked 34 34359737342 = true := join 34 34359737342 (by decide +kernel) v68719474684 v68719474685
theorem v137438949372 : checked 36 137438949372 = true := by decide +kernel
theorem v274877898746 : checked 37 274877898746 = true := by decide +kernel
theorem v549755797494 : checked 38 549755797494 = true := by decide +kernel
theorem v1099511594990 : checked 39 1099511594990 = true := by decide +kernel
theorem v2199023189982 : checked 40 2199023189982 = true := by decide +kernel
theorem v2199023189983 : checked 40 2199023189983 = true := by decide +kernel
theorem v1099511594991 : checked 39 1099511594991 = true := join 39 1099511594991 (by decide +kernel) v2199023189982 v2199023189983
theorem v549755797495 : checked 38 549755797495 = true := join 38 549755797495 (by decide +kernel) v1099511594990 v1099511594991
theorem v274877898747 : checked 37 274877898747 = true := join 37 274877898747 (by decide +kernel) v549755797494 v549755797495
theorem v137438949373 : checked 36 137438949373 = true := join 36 137438949373 (by decide +kernel) v274877898746 v274877898747
theorem v68719474686 : checked 35 68719474686 = true := join 35 68719474686 (by decide +kernel) v137438949372 v137438949373
theorem v274877898748 : checked 37 274877898748 = true := by decide +kernel
theorem v549755797498 : checked 38 549755797498 = true := by decide +kernel
theorem v1099511594998 : checked 39 1099511594998 = true := by decide +kernel
theorem v2199023189998 : checked 40 2199023189998 = true := by decide +kernel
theorem v4398046379998 : checked 41 4398046379998 = true := by decide +kernel
theorem v4398046379999 : checked 41 4398046379999 = true := by decide +kernel
theorem v2199023189999 : checked 40 2199023189999 = true := join 40 2199023189999 (by decide +kernel) v4398046379998 v4398046379999
theorem v1099511594999 : checked 39 1099511594999 = true := join 39 1099511594999 (by decide +kernel) v2199023189998 v2199023189999
theorem v549755797499 : checked 38 549755797499 = true := join 38 549755797499 (by decide +kernel) v1099511594998 v1099511594999
theorem v274877898749 : checked 37 274877898749 = true := join 37 274877898749 (by decide +kernel) v549755797498 v549755797499
theorem v137438949374 : checked 36 137438949374 = true := join 36 137438949374 (by decide +kernel) v274877898748 v274877898749
theorem v549755797500 : checked 38 549755797500 = true := by decide +kernel
theorem v1099511595002 : checked 39 1099511595002 = true := by decide +kernel
theorem v2199023190006 : checked 40 2199023190006 = true := by decide +kernel
theorem v4398046380014 : checked 41 4398046380014 = true := by decide +kernel
theorem v4398046380015 : checked 41 4398046380015 = true := by decide +kernel
theorem v2199023190007 : checked 40 2199023190007 = true := join 40 2199023190007 (by decide +kernel) v4398046380014 v4398046380015
theorem v1099511595003 : checked 39 1099511595003 = true := join 39 1099511595003 (by decide +kernel) v2199023190006 v2199023190007
theorem v549755797501 : checked 38 549755797501 = true := join 38 549755797501 (by decide +kernel) v1099511595002 v1099511595003
theorem v274877898750 : checked 37 274877898750 = true := join 37 274877898750 (by decide +kernel) v549755797500 v549755797501
theorem v1099511595004 : checked 39 1099511595004 = true := by decide +kernel
theorem v2199023190010 : checked 40 2199023190010 = true := by decide +kernel
theorem v2199023190011 : checked 40 2199023190011 = true := by decide +kernel
theorem v1099511595005 : checked 39 1099511595005 = true := join 39 1099511595005 (by decide +kernel) v2199023190010 v2199023190011
theorem v549755797502 : checked 38 549755797502 = true := join 38 549755797502 (by decide +kernel) v1099511595004 v1099511595005
theorem v2199023190012 : checked 40 2199023190012 = true := by decide +kernel
theorem v4398046380026 : checked 41 4398046380026 = true := by decide +kernel
theorem v4398046380027 : checked 41 4398046380027 = true := by decide +kernel
theorem v2199023190013 : checked 40 2199023190013 = true := join 40 2199023190013 (by decide +kernel) v4398046380026 v4398046380027
theorem v1099511595006 : checked 39 1099511595006 = true := join 39 1099511595006 (by decide +kernel) v2199023190012 v2199023190013
theorem v4398046380028 : checked 41 4398046380028 = true := by decide +kernel
theorem v8796092760058 : checked 42 8796092760058 = true := by decide +kernel
theorem v17592185520118 : checked 43 17592185520118 = true := by decide +kernel
theorem v17592185520119 : checked 43 17592185520119 = true := by decide +kernel
theorem v8796092760059 : checked 42 8796092760059 = true := join 42 8796092760059 (by decide +kernel) v17592185520118 v17592185520119
theorem v4398046380029 : checked 41 4398046380029 = true := join 41 4398046380029 (by decide +kernel) v8796092760058 v8796092760059
theorem v2199023190014 : checked 40 2199023190014 = true := join 40 2199023190014 (by decide +kernel) v4398046380028 v4398046380029
theorem v4398046380030 : checked 41 4398046380030 = true := by decide +kernel
theorem v8796092760062 : checked 42 8796092760062 = true := by decide +kernel
theorem v17592185520126 : checked 43 17592185520126 = true := by decide +kernel
theorem v35184371040254 : checked 44 35184371040254 = true := by decide +kernel
theorem v70368742080510 : checked 45 70368742080510 = true := by decide +kernel
theorem v140737484161022 : checked 46 140737484161022 = true := by decide +kernel
theorem v281474968322046 : checked 47 281474968322046 = true := by decide +kernel
theorem v562949936644094 : checked 48 562949936644094 = true := by decide +kernel
theorem v1125899873288190 : checked 49 1125899873288190 = true := by decide +kernel
theorem v2251799746576382 : checked 50 2251799746576382 = true := by decide +kernel
theorem v4503599493152766 : checked 51 4503599493152766 = true := by decide +kernel
theorem v9007198986305534 : checked 52 9007198986305534 = true := by decide +kernel
theorem v18014397972611070 : checked 53 18014397972611070 = true := by decide +kernel
theorem v18014397972611071 : checked 53 18014397972611071 = true := by decide +kernel
theorem v9007198986305535 : checked 52 9007198986305535 = true := join 52 9007198986305535 (by decide +kernel) v18014397972611070 v18014397972611071
theorem v4503599493152767 : checked 51 4503599493152767 = true := join 51 4503599493152767 (by decide +kernel) v9007198986305534 v9007198986305535
theorem v2251799746576383 : checked 50 2251799746576383 = true := join 50 2251799746576383 (by decide +kernel) v4503599493152766 v4503599493152767
theorem v1125899873288191 : checked 49 1125899873288191 = true := join 49 1125899873288191 (by decide +kernel) v2251799746576382 v2251799746576383
theorem v562949936644095 : checked 48 562949936644095 = true := join 48 562949936644095 (by decide +kernel) v1125899873288190 v1125899873288191
theorem v281474968322047 : checked 47 281474968322047 = true := join 47 281474968322047 (by decide +kernel) v562949936644094 v562949936644095
theorem v140737484161023 : checked 46 140737484161023 = true := join 46 140737484161023 (by decide +kernel) v281474968322046 v281474968322047
theorem v70368742080511 : checked 45 70368742080511 = true := join 45 70368742080511 (by decide +kernel) v140737484161022 v140737484161023
theorem v35184371040255 : checked 44 35184371040255 = true := join 44 35184371040255 (by decide +kernel) v70368742080510 v70368742080511
theorem v17592185520127 : checked 43 17592185520127 = true := join 43 17592185520127 (by decide +kernel) v35184371040254 v35184371040255
theorem v8796092760063 : checked 42 8796092760063 = true := join 42 8796092760063 (by decide +kernel) v17592185520126 v17592185520127
theorem v4398046380031 : checked 41 4398046380031 = true := join 41 4398046380031 (by decide +kernel) v8796092760062 v8796092760063
theorem v2199023190015 : checked 40 2199023190015 = true := join 40 2199023190015 (by decide +kernel) v4398046380030 v4398046380031
theorem v1099511595007 : checked 39 1099511595007 = true := join 39 1099511595007 (by decide +kernel) v2199023190014 v2199023190015
theorem v549755797503 : checked 38 549755797503 = true := join 38 549755797503 (by decide +kernel) v1099511595006 v1099511595007
theorem v274877898751 : checked 37 274877898751 = true := join 37 274877898751 (by decide +kernel) v549755797502 v549755797503
theorem v137438949375 : checked 36 137438949375 = true := join 36 137438949375 (by decide +kernel) v274877898750 v274877898751
theorem v68719474687 : checked 35 68719474687 = true := join 35 68719474687 (by decide +kernel) v137438949374 v137438949375
theorem v34359737343 : checked 34 34359737343 = true := join 34 34359737343 (by decide +kernel) v68719474686 v68719474687
theorem v17179868671 : checked 33 17179868671 = true := join 33 17179868671 (by decide +kernel) v34359737342 v34359737343
theorem v8589934335 : checked 32 8589934335 = true := join 32 8589934335 (by decide +kernel) v17179868670 v17179868671
theorem v4294967167 : checked 31 4294967167 = true := join 31 4294967167 (by decide +kernel) v8589934334 v8589934335
theorem v2147483583 : checked 30 2147483583 = true := join 30 2147483583 (by decide +kernel) v4294967166 v4294967167
theorem v1073741791 : checked 29 1073741791 = true := join 29 1073741791 (by decide +kernel) v2147483582 v2147483583
theorem v536870895 : checked 28 536870895 = true := join 28 536870895 (by decide +kernel) v1073741790 v1073741791
theorem v268435447 : checked 27 268435447 = true := join 27 268435447 (by decide +kernel) v536870894 v536870895
theorem v268435448 : checked 27 268435448 = true := by decide +kernel
theorem v536870898 : checked 28 536870898 = true := by decide +kernel
theorem v1073741798 : checked 29 1073741798 = true := by decide +kernel
theorem v2147483598 : checked 30 2147483598 = true := by decide +kernel
theorem v4294967198 : checked 31 4294967198 = true := by decide +kernel
theorem v8589934398 : checked 32 8589934398 = true := by decide +kernel
theorem v17179868798 : checked 33 17179868798 = true := by decide +kernel
theorem v34359737598 : checked 34 34359737598 = true := by decide +kernel
theorem v68719475198 : checked 35 68719475198 = true := by decide +kernel
theorem v137438950398 : checked 36 137438950398 = true := by decide +kernel
theorem v274877900798 : checked 37 274877900798 = true := by decide +kernel
theorem v549755801598 : checked 38 549755801598 = true := by decide +kernel
theorem v1099511603198 : checked 39 1099511603198 = true := by decide +kernel
theorem v2199023206398 : checked 40 2199023206398 = true := by decide +kernel
theorem v2199023206399 : checked 40 2199023206399 = true := by decide +kernel
theorem v1099511603199 : checked 39 1099511603199 = true := join 39 1099511603199 (by decide +kernel) v2199023206398 v2199023206399
theorem v549755801599 : checked 38 549755801599 = true := join 38 549755801599 (by decide +kernel) v1099511603198 v1099511603199
theorem v274877900799 : checked 37 274877900799 = true := join 37 274877900799 (by decide +kernel) v549755801598 v549755801599
theorem v137438950399 : checked 36 137438950399 = true := join 36 137438950399 (by decide +kernel) v274877900798 v274877900799
theorem v68719475199 : checked 35 68719475199 = true := join 35 68719475199 (by decide +kernel) v137438950398 v137438950399
theorem v34359737599 : checked 34 34359737599 = true := join 34 34359737599 (by decide +kernel) v68719475198 v68719475199
theorem v17179868799 : checked 33 17179868799 = true := join 33 17179868799 (by decide +kernel) v34359737598 v34359737599
theorem v8589934399 : checked 32 8589934399 = true := join 32 8589934399 (by decide +kernel) v17179868798 v17179868799
theorem v4294967199 : checked 31 4294967199 = true := join 31 4294967199 (by decide +kernel) v8589934398 v8589934399
theorem v2147483599 : checked 30 2147483599 = true := join 30 2147483599 (by decide +kernel) v4294967198 v4294967199
theorem v1073741799 : checked 29 1073741799 = true := join 29 1073741799 (by decide +kernel) v2147483598 v2147483599
theorem v536870899 : checked 28 536870899 = true := join 28 536870899 (by decide +kernel) v1073741798 v1073741799
theorem v268435449 : checked 27 268435449 = true := join 27 268435449 (by decide +kernel) v536870898 v536870899
theorem v134217724 : checked 26 134217724 = true := join 26 134217724 (by decide +kernel) v268435448 v268435449
theorem v536870900 : checked 28 536870900 = true := by decide +kernel
theorem v1073741802 : checked 29 1073741802 = true := by decide +kernel
theorem v2147483606 : checked 30 2147483606 = true := by decide +kernel
theorem v4294967214 : checked 31 4294967214 = true := by decide +kernel
theorem v8589934430 : checked 32 8589934430 = true := by decide +kernel
theorem v17179868862 : checked 33 17179868862 = true := by decide +kernel
theorem v34359737726 : checked 34 34359737726 = true := by decide +kernel
theorem v68719475454 : checked 35 68719475454 = true := by decide +kernel
theorem v137438950910 : checked 36 137438950910 = true := by decide +kernel
theorem v274877901822 : checked 37 274877901822 = true := by decide +kernel
theorem v549755803646 : checked 38 549755803646 = true := by decide +kernel
theorem v1099511607294 : checked 39 1099511607294 = true := by decide +kernel
theorem v2199023214590 : checked 40 2199023214590 = true := by decide +kernel
theorem v4398046429182 : checked 41 4398046429182 = true := by decide +kernel
theorem v8796092858366 : checked 42 8796092858366 = true := by decide +kernel
theorem v17592185716734 : checked 43 17592185716734 = true := by decide +kernel
theorem v17592185716735 : checked 43 17592185716735 = true := by decide +kernel
theorem v8796092858367 : checked 42 8796092858367 = true := join 42 8796092858367 (by decide +kernel) v17592185716734 v17592185716735
theorem v4398046429183 : checked 41 4398046429183 = true := join 41 4398046429183 (by decide +kernel) v8796092858366 v8796092858367
theorem v2199023214591 : checked 40 2199023214591 = true := join 40 2199023214591 (by decide +kernel) v4398046429182 v4398046429183
theorem v1099511607295 : checked 39 1099511607295 = true := join 39 1099511607295 (by decide +kernel) v2199023214590 v2199023214591
theorem v549755803647 : checked 38 549755803647 = true := join 38 549755803647 (by decide +kernel) v1099511607294 v1099511607295
theorem v274877901823 : checked 37 274877901823 = true := join 37 274877901823 (by decide +kernel) v549755803646 v549755803647
theorem v137438950911 : checked 36 137438950911 = true := join 36 137438950911 (by decide +kernel) v274877901822 v274877901823
theorem v68719475455 : checked 35 68719475455 = true := join 35 68719475455 (by decide +kernel) v137438950910 v137438950911
theorem v34359737727 : checked 34 34359737727 = true := join 34 34359737727 (by decide +kernel) v68719475454 v68719475455
theorem v17179868863 : checked 33 17179868863 = true := join 33 17179868863 (by decide +kernel) v34359737726 v34359737727
theorem v8589934431 : checked 32 8589934431 = true := join 32 8589934431 (by decide +kernel) v17179868862 v17179868863
theorem v4294967215 : checked 31 4294967215 = true := join 31 4294967215 (by decide +kernel) v8589934430 v8589934431
theorem v2147483607 : checked 30 2147483607 = true := join 30 2147483607 (by decide +kernel) v4294967214 v4294967215
theorem v1073741803 : checked 29 1073741803 = true := join 29 1073741803 (by decide +kernel) v2147483606 v2147483607
theorem v536870901 : checked 28 536870901 = true := join 28 536870901 (by decide +kernel) v1073741802 v1073741803
theorem v268435450 : checked 27 268435450 = true := join 27 268435450 (by decide +kernel) v536870900 v536870901
theorem v1073741804 : checked 29 1073741804 = true := by decide +kernel
theorem v2147483610 : checked 30 2147483610 = true := by decide +kernel
theorem v4294967222 : checked 31 4294967222 = true := by decide +kernel
theorem v8589934446 : checked 32 8589934446 = true := by decide +kernel
theorem v17179868894 : checked 33 17179868894 = true := by decide +kernel
theorem v34359737790 : checked 34 34359737790 = true := by decide +kernel
theorem v68719475582 : checked 35 68719475582 = true := by decide +kernel
theorem v137438951166 : checked 36 137438951166 = true := by decide +kernel
theorem v274877902334 : checked 37 274877902334 = true := by decide +kernel
theorem v549755804670 : checked 38 549755804670 = true := by decide +kernel
theorem v1099511609342 : checked 39 1099511609342 = true := by decide +kernel
theorem v2199023218686 : checked 40 2199023218686 = true := by decide +kernel
theorem v2199023218687 : checked 40 2199023218687 = true := by decide +kernel
theorem v1099511609343 : checked 39 1099511609343 = true := join 39 1099511609343 (by decide +kernel) v2199023218686 v2199023218687
theorem v549755804671 : checked 38 549755804671 = true := join 38 549755804671 (by decide +kernel) v1099511609342 v1099511609343
theorem v274877902335 : checked 37 274877902335 = true := join 37 274877902335 (by decide +kernel) v549755804670 v549755804671
theorem v137438951167 : checked 36 137438951167 = true := join 36 137438951167 (by decide +kernel) v274877902334 v274877902335
theorem v68719475583 : checked 35 68719475583 = true := join 35 68719475583 (by decide +kernel) v137438951166 v137438951167
theorem v34359737791 : checked 34 34359737791 = true := join 34 34359737791 (by decide +kernel) v68719475582 v68719475583
theorem v17179868895 : checked 33 17179868895 = true := join 33 17179868895 (by decide +kernel) v34359737790 v34359737791
theorem v8589934447 : checked 32 8589934447 = true := join 32 8589934447 (by decide +kernel) v17179868894 v17179868895
theorem v4294967223 : checked 31 4294967223 = true := join 31 4294967223 (by decide +kernel) v8589934446 v8589934447
theorem v2147483611 : checked 30 2147483611 = true := join 30 2147483611 (by decide +kernel) v4294967222 v4294967223
theorem v1073741805 : checked 29 1073741805 = true := join 29 1073741805 (by decide +kernel) v2147483610 v2147483611
theorem v536870902 : checked 28 536870902 = true := join 28 536870902 (by decide +kernel) v1073741804 v1073741805

end Erdos789
