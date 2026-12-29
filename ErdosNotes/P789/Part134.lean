import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v33553404 : checked 24 33553404 = true := by decide +kernel
theorem v67106810 : checked 25 67106810 = true := by decide +kernel
theorem v134213622 : checked 26 134213622 = true := by decide +kernel
theorem v268427246 : checked 27 268427246 = true := by decide +kernel
theorem v536854494 : checked 28 536854494 = true := by decide +kernel
theorem v1073708990 : checked 29 1073708990 = true := by decide +kernel
theorem v2147417982 : checked 30 2147417982 = true := by decide +kernel
theorem v4294835966 : checked 31 4294835966 = true := by decide +kernel
theorem v8589671934 : checked 32 8589671934 = true := by decide +kernel
theorem v17179343870 : checked 33 17179343870 = true := by decide +kernel
theorem v34358687742 : checked 34 34358687742 = true := by decide +kernel
theorem v68717375486 : checked 35 68717375486 = true := by decide +kernel
theorem v137434750974 : checked 36 137434750974 = true := by decide +kernel
theorem v274869501950 : checked 37 274869501950 = true := by decide +kernel
theorem v549739003902 : checked 38 549739003902 = true := by decide +kernel
theorem v1099478007806 : checked 39 1099478007806 = true := by decide +kernel
theorem v2198956015614 : checked 40 2198956015614 = true := by decide +kernel
theorem v4397912031230 : checked 41 4397912031230 = true := by decide +kernel
theorem v8795824062462 : checked 42 8795824062462 = true := by decide +kernel
theorem v17591648124926 : checked 43 17591648124926 = true := by decide +kernel
theorem v17591648124927 : checked 43 17591648124927 = true := by decide +kernel
theorem v8795824062463 : checked 42 8795824062463 = true := join 42 8795824062463 (by decide +kernel) v17591648124926 v17591648124927
theorem v4397912031231 : checked 41 4397912031231 = true := join 41 4397912031231 (by decide +kernel) v8795824062462 v8795824062463
theorem v2198956015615 : checked 40 2198956015615 = true := join 40 2198956015615 (by decide +kernel) v4397912031230 v4397912031231
theorem v1099478007807 : checked 39 1099478007807 = true := join 39 1099478007807 (by decide +kernel) v2198956015614 v2198956015615
theorem v549739003903 : checked 38 549739003903 = true := join 38 549739003903 (by decide +kernel) v1099478007806 v1099478007807
theorem v274869501951 : checked 37 274869501951 = true := join 37 274869501951 (by decide +kernel) v549739003902 v549739003903
theorem v137434750975 : checked 36 137434750975 = true := join 36 137434750975 (by decide +kernel) v274869501950 v274869501951
theorem v68717375487 : checked 35 68717375487 = true := join 35 68717375487 (by decide +kernel) v137434750974 v137434750975
theorem v34358687743 : checked 34 34358687743 = true := join 34 34358687743 (by decide +kernel) v68717375486 v68717375487
theorem v17179343871 : checked 33 17179343871 = true := join 33 17179343871 (by decide +kernel) v34358687742 v34358687743
theorem v8589671935 : checked 32 8589671935 = true := join 32 8589671935 (by decide +kernel) v17179343870 v17179343871
theorem v4294835967 : checked 31 4294835967 = true := join 31 4294835967 (by decide +kernel) v8589671934 v8589671935
theorem v2147417983 : checked 30 2147417983 = true := join 30 2147417983 (by decide +kernel) v4294835966 v4294835967
theorem v1073708991 : checked 29 1073708991 = true := join 29 1073708991 (by decide +kernel) v2147417982 v2147417983
theorem v536854495 : checked 28 536854495 = true := join 28 536854495 (by decide +kernel) v1073708990 v1073708991
theorem v268427247 : checked 27 268427247 = true := join 27 268427247 (by decide +kernel) v536854494 v536854495
theorem v134213623 : checked 26 134213623 = true := join 26 134213623 (by decide +kernel) v268427246 v268427247
theorem v67106811 : checked 25 67106811 = true := join 25 67106811 (by decide +kernel) v134213622 v134213623
theorem v33553405 : checked 24 33553405 = true := join 24 33553405 (by decide +kernel) v67106810 v67106811
theorem v16776702 : checked 23 16776702 = true := join 23 16776702 (by decide +kernel) v33553404 v33553405
theorem v67106812 : checked 25 67106812 = true := by decide +kernel
theorem v134213626 : checked 26 134213626 = true := by decide +kernel
theorem v268427254 : checked 27 268427254 = true := by decide +kernel
theorem v536854510 : checked 28 536854510 = true := by decide +kernel
theorem v1073709022 : checked 29 1073709022 = true := by decide +kernel
theorem v2147418046 : checked 30 2147418046 = true := by decide +kernel
theorem v4294836094 : checked 31 4294836094 = true := by decide +kernel
theorem v8589672190 : checked 32 8589672190 = true := by decide +kernel
theorem v17179344382 : checked 33 17179344382 = true := by decide +kernel
theorem v34358688766 : checked 34 34358688766 = true := by decide +kernel
theorem v68717377534 : checked 35 68717377534 = true := by decide +kernel
theorem v137434755070 : checked 36 137434755070 = true := by decide +kernel
theorem v274869510142 : checked 37 274869510142 = true := by decide +kernel
theorem v549739020286 : checked 38 549739020286 = true := by decide +kernel
theorem v1099478040574 : checked 39 1099478040574 = true := by decide +kernel
theorem v2198956081150 : checked 40 2198956081150 = true := by decide +kernel
theorem v2198956081151 : checked 40 2198956081151 = true := by decide +kernel
theorem v1099478040575 : checked 39 1099478040575 = true := join 39 1099478040575 (by decide +kernel) v2198956081150 v2198956081151
theorem v549739020287 : checked 38 549739020287 = true := join 38 549739020287 (by decide +kernel) v1099478040574 v1099478040575
theorem v274869510143 : checked 37 274869510143 = true := join 37 274869510143 (by decide +kernel) v549739020286 v549739020287
theorem v137434755071 : checked 36 137434755071 = true := join 36 137434755071 (by decide +kernel) v274869510142 v274869510143
theorem v68717377535 : checked 35 68717377535 = true := join 35 68717377535 (by decide +kernel) v137434755070 v137434755071
theorem v34358688767 : checked 34 34358688767 = true := join 34 34358688767 (by decide +kernel) v68717377534 v68717377535
theorem v17179344383 : checked 33 17179344383 = true := join 33 17179344383 (by decide +kernel) v34358688766 v34358688767
theorem v8589672191 : checked 32 8589672191 = true := join 32 8589672191 (by decide +kernel) v17179344382 v17179344383
theorem v4294836095 : checked 31 4294836095 = true := join 31 4294836095 (by decide +kernel) v8589672190 v8589672191
theorem v2147418047 : checked 30 2147418047 = true := join 30 2147418047 (by decide +kernel) v4294836094 v4294836095
theorem v1073709023 : checked 29 1073709023 = true := join 29 1073709023 (by decide +kernel) v2147418046 v2147418047
theorem v536854511 : checked 28 536854511 = true := join 28 536854511 (by decide +kernel) v1073709022 v1073709023
theorem v268427255 : checked 27 268427255 = true := join 27 268427255 (by decide +kernel) v536854510 v536854511
theorem v134213627 : checked 26 134213627 = true := join 26 134213627 (by decide +kernel) v268427254 v268427255
theorem v67106813 : checked 25 67106813 = true := join 25 67106813 (by decide +kernel) v134213626 v134213627
theorem v33553406 : checked 24 33553406 = true := join 24 33553406 (by decide +kernel) v67106812 v67106813
theorem v134213628 : checked 26 134213628 = true := by decide +kernel
theorem v268427258 : checked 27 268427258 = true := by decide +kernel
theorem v536854518 : checked 28 536854518 = true := by decide +kernel
theorem v1073709038 : checked 29 1073709038 = true := by decide +kernel
theorem v2147418078 : checked 30 2147418078 = true := by decide +kernel
theorem v4294836158 : checked 31 4294836158 = true := by decide +kernel
theorem v8589672318 : checked 32 8589672318 = true := by decide +kernel
theorem v17179344638 : checked 33 17179344638 = true := by decide +kernel
theorem v34358689278 : checked 34 34358689278 = true := by decide +kernel
theorem v68717378558 : checked 35 68717378558 = true := by decide +kernel
theorem v137434757118 : checked 36 137434757118 = true := by decide +kernel
theorem v274869514238 : checked 37 274869514238 = true := by decide +kernel
theorem v549739028478 : checked 38 549739028478 = true := by decide +kernel
theorem v1099478056958 : checked 39 1099478056958 = true := by decide +kernel
theorem v2198956113918 : checked 40 2198956113918 = true := by decide +kernel
theorem v4397912227838 : checked 41 4397912227838 = true := by decide +kernel
theorem v8795824455678 : checked 42 8795824455678 = true := by decide +kernel
theorem v17591648911358 : checked 43 17591648911358 = true := by decide +kernel
theorem v35183297822718 : checked 44 35183297822718 = true := by decide +kernel
theorem v35183297822719 : checked 44 35183297822719 = true := by decide +kernel
theorem v17591648911359 : checked 43 17591648911359 = true := join 43 17591648911359 (by decide +kernel) v35183297822718 v35183297822719
theorem v8795824455679 : checked 42 8795824455679 = true := join 42 8795824455679 (by decide +kernel) v17591648911358 v17591648911359
theorem v4397912227839 : checked 41 4397912227839 = true := join 41 4397912227839 (by decide +kernel) v8795824455678 v8795824455679
theorem v2198956113919 : checked 40 2198956113919 = true := join 40 2198956113919 (by decide +kernel) v4397912227838 v4397912227839
theorem v1099478056959 : checked 39 1099478056959 = true := join 39 1099478056959 (by decide +kernel) v2198956113918 v2198956113919
theorem v549739028479 : checked 38 549739028479 = true := join 38 549739028479 (by decide +kernel) v1099478056958 v1099478056959
theorem v274869514239 : checked 37 274869514239 = true := join 37 274869514239 (by decide +kernel) v549739028478 v549739028479
theorem v137434757119 : checked 36 137434757119 = true := join 36 137434757119 (by decide +kernel) v274869514238 v274869514239
theorem v68717378559 : checked 35 68717378559 = true := join 35 68717378559 (by decide +kernel) v137434757118 v137434757119
theorem v34358689279 : checked 34 34358689279 = true := join 34 34358689279 (by decide +kernel) v68717378558 v68717378559
theorem v17179344639 : checked 33 17179344639 = true := join 33 17179344639 (by decide +kernel) v34358689278 v34358689279
theorem v8589672319 : checked 32 8589672319 = true := join 32 8589672319 (by decide +kernel) v17179344638 v17179344639
theorem v4294836159 : checked 31 4294836159 = true := join 31 4294836159 (by decide +kernel) v8589672318 v8589672319
theorem v2147418079 : checked 30 2147418079 = true := join 30 2147418079 (by decide +kernel) v4294836158 v4294836159
theorem v1073709039 : checked 29 1073709039 = true := join 29 1073709039 (by decide +kernel) v2147418078 v2147418079
theorem v536854519 : checked 28 536854519 = true := join 28 536854519 (by decide +kernel) v1073709038 v1073709039
theorem v268427259 : checked 27 268427259 = true := join 27 268427259 (by decide +kernel) v536854518 v536854519
theorem v134213629 : checked 26 134213629 = true := join 26 134213629 (by decide +kernel) v268427258 v268427259
theorem v67106814 : checked 25 67106814 = true := join 25 67106814 (by decide +kernel) v134213628 v134213629
theorem v268427260 : checked 27 268427260 = true := by decide +kernel
theorem v536854522 : checked 28 536854522 = true := by decide +kernel
theorem v1073709046 : checked 29 1073709046 = true := by decide +kernel
theorem v2147418094 : checked 30 2147418094 = true := by decide +kernel
theorem v4294836190 : checked 31 4294836190 = true := by decide +kernel
theorem v8589672382 : checked 32 8589672382 = true := by decide +kernel
theorem v17179344766 : checked 33 17179344766 = true := by decide +kernel
theorem v34358689534 : checked 34 34358689534 = true := by decide +kernel
theorem v68717379070 : checked 35 68717379070 = true := by decide +kernel
theorem v137434758142 : checked 36 137434758142 = true := by decide +kernel
theorem v274869516286 : checked 37 274869516286 = true := by decide +kernel
theorem v549739032574 : checked 38 549739032574 = true := by decide +kernel
theorem v1099478065150 : checked 39 1099478065150 = true := by decide +kernel
theorem v2198956130302 : checked 40 2198956130302 = true := by decide +kernel
theorem v4397912260606 : checked 41 4397912260606 = true := by decide +kernel
theorem v4397912260607 : checked 41 4397912260607 = true := by decide +kernel
theorem v2198956130303 : checked 40 2198956130303 = true := join 40 2198956130303 (by decide +kernel) v4397912260606 v4397912260607
theorem v1099478065151 : checked 39 1099478065151 = true := join 39 1099478065151 (by decide +kernel) v2198956130302 v2198956130303
theorem v549739032575 : checked 38 549739032575 = true := join 38 549739032575 (by decide +kernel) v1099478065150 v1099478065151
theorem v274869516287 : checked 37 274869516287 = true := join 37 274869516287 (by decide +kernel) v549739032574 v549739032575
theorem v137434758143 : checked 36 137434758143 = true := join 36 137434758143 (by decide +kernel) v274869516286 v274869516287
theorem v68717379071 : checked 35 68717379071 = true := join 35 68717379071 (by decide +kernel) v137434758142 v137434758143
theorem v34358689535 : checked 34 34358689535 = true := join 34 34358689535 (by decide +kernel) v68717379070 v68717379071
theorem v17179344767 : checked 33 17179344767 = true := join 33 17179344767 (by decide +kernel) v34358689534 v34358689535
theorem v8589672383 : checked 32 8589672383 = true := join 32 8589672383 (by decide +kernel) v17179344766 v17179344767
theorem v4294836191 : checked 31 4294836191 = true := join 31 4294836191 (by decide +kernel) v8589672382 v8589672383
theorem v2147418095 : checked 30 2147418095 = true := join 30 2147418095 (by decide +kernel) v4294836190 v4294836191
theorem v1073709047 : checked 29 1073709047 = true := join 29 1073709047 (by decide +kernel) v2147418094 v2147418095
theorem v536854523 : checked 28 536854523 = true := join 28 536854523 (by decide +kernel) v1073709046 v1073709047
theorem v268427261 : checked 27 268427261 = true := join 27 268427261 (by decide +kernel) v536854522 v536854523
theorem v134213630 : checked 26 134213630 = true := join 26 134213630 (by decide +kernel) v268427260 v268427261
theorem v536854524 : checked 28 536854524 = true := by decide +kernel
theorem v1073709050 : checked 29 1073709050 = true := by decide +kernel
theorem v2147418102 : checked 30 2147418102 = true := by decide +kernel
theorem v4294836206 : checked 31 4294836206 = true := by decide +kernel
theorem v8589672414 : checked 32 8589672414 = true := by decide +kernel
theorem v17179344830 : checked 33 17179344830 = true := by decide +kernel
theorem v34358689662 : checked 34 34358689662 = true := by decide +kernel
theorem v68717379326 : checked 35 68717379326 = true := by decide +kernel
theorem v137434758654 : checked 36 137434758654 = true := by decide +kernel
theorem v274869517310 : checked 37 274869517310 = true := by decide +kernel
theorem v549739034622 : checked 38 549739034622 = true := by decide +kernel
theorem v1099478069246 : checked 39 1099478069246 = true := by decide +kernel
theorem v2198956138494 : checked 40 2198956138494 = true := by decide +kernel
theorem v4397912276990 : checked 41 4397912276990 = true := by decide +kernel
theorem v8795824553982 : checked 42 8795824553982 = true := by decide +kernel
theorem v8795824553983 : checked 42 8795824553983 = true := by decide +kernel
theorem v4397912276991 : checked 41 4397912276991 = true := join 41 4397912276991 (by decide +kernel) v8795824553982 v8795824553983
theorem v2198956138495 : checked 40 2198956138495 = true := join 40 2198956138495 (by decide +kernel) v4397912276990 v4397912276991
theorem v1099478069247 : checked 39 1099478069247 = true := join 39 1099478069247 (by decide +kernel) v2198956138494 v2198956138495
theorem v549739034623 : checked 38 549739034623 = true := join 38 549739034623 (by decide +kernel) v1099478069246 v1099478069247
theorem v274869517311 : checked 37 274869517311 = true := join 37 274869517311 (by decide +kernel) v549739034622 v549739034623
theorem v137434758655 : checked 36 137434758655 = true := join 36 137434758655 (by decide +kernel) v274869517310 v274869517311
theorem v68717379327 : checked 35 68717379327 = true := join 35 68717379327 (by decide +kernel) v137434758654 v137434758655
theorem v34358689663 : checked 34 34358689663 = true := join 34 34358689663 (by decide +kernel) v68717379326 v68717379327
theorem v17179344831 : checked 33 17179344831 = true := join 33 17179344831 (by decide +kernel) v34358689662 v34358689663
theorem v8589672415 : checked 32 8589672415 = true := join 32 8589672415 (by decide +kernel) v17179344830 v17179344831
theorem v4294836207 : checked 31 4294836207 = true := join 31 4294836207 (by decide +kernel) v8589672414 v8589672415
theorem v2147418103 : checked 30 2147418103 = true := join 30 2147418103 (by decide +kernel) v4294836206 v4294836207
theorem v1073709051 : checked 29 1073709051 = true := join 29 1073709051 (by decide +kernel) v2147418102 v2147418103
theorem v536854525 : checked 28 536854525 = true := join 28 536854525 (by decide +kernel) v1073709050 v1073709051
theorem v268427262 : checked 27 268427262 = true := join 27 268427262 (by decide +kernel) v536854524 v536854525
theorem v1073709052 : checked 29 1073709052 = true := by decide +kernel
theorem v2147418106 : checked 30 2147418106 = true := by decide +kernel
theorem v4294836214 : checked 31 4294836214 = true := by decide +kernel
theorem v8589672430 : checked 32 8589672430 = true := by decide +kernel
theorem v17179344862 : checked 33 17179344862 = true := by decide +kernel
theorem v34358689726 : checked 34 34358689726 = true := by decide +kernel
theorem v68717379454 : checked 35 68717379454 = true := by decide +kernel
theorem v137434758910 : checked 36 137434758910 = true := by decide +kernel
theorem v274869517822 : checked 37 274869517822 = true := by decide +kernel
theorem v549739035646 : checked 38 549739035646 = true := by decide +kernel
theorem v1099478071294 : checked 39 1099478071294 = true := by decide +kernel
theorem v2198956142590 : checked 40 2198956142590 = true := by decide +kernel
theorem v4397912285182 : checked 41 4397912285182 = true := by decide +kernel
theorem v8795824570366 : checked 42 8795824570366 = true := by decide +kernel
theorem v17591649140734 : checked 43 17591649140734 = true := by decide +kernel
theorem v17591649140735 : checked 43 17591649140735 = true := by decide +kernel
theorem v8795824570367 : checked 42 8795824570367 = true := join 42 8795824570367 (by decide +kernel) v17591649140734 v17591649140735
theorem v4397912285183 : checked 41 4397912285183 = true := join 41 4397912285183 (by decide +kernel) v8795824570366 v8795824570367
theorem v2198956142591 : checked 40 2198956142591 = true := join 40 2198956142591 (by decide +kernel) v4397912285182 v4397912285183
theorem v1099478071295 : checked 39 1099478071295 = true := join 39 1099478071295 (by decide +kernel) v2198956142590 v2198956142591
theorem v549739035647 : checked 38 549739035647 = true := join 38 549739035647 (by decide +kernel) v1099478071294 v1099478071295
theorem v274869517823 : checked 37 274869517823 = true := join 37 274869517823 (by decide +kernel) v549739035646 v549739035647
theorem v137434758911 : checked 36 137434758911 = true := join 36 137434758911 (by decide +kernel) v274869517822 v274869517823
theorem v68717379455 : checked 35 68717379455 = true := join 35 68717379455 (by decide +kernel) v137434758910 v137434758911
theorem v34358689727 : checked 34 34358689727 = true := join 34 34358689727 (by decide +kernel) v68717379454 v68717379455
theorem v17179344863 : checked 33 17179344863 = true := join 33 17179344863 (by decide +kernel) v34358689726 v34358689727
theorem v8589672431 : checked 32 8589672431 = true := join 32 8589672431 (by decide +kernel) v17179344862 v17179344863
theorem v4294836215 : checked 31 4294836215 = true := join 31 4294836215 (by decide +kernel) v8589672430 v8589672431
theorem v2147418107 : checked 30 2147418107 = true := join 30 2147418107 (by decide +kernel) v4294836214 v4294836215
theorem v1073709053 : checked 29 1073709053 = true := join 29 1073709053 (by decide +kernel) v2147418106 v2147418107
theorem v536854526 : checked 28 536854526 = true := join 28 536854526 (by decide +kernel) v1073709052 v1073709053

end Erdos789
