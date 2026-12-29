import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v32248 : checked 14 32248 = true := by decide +kernel
theorem v64498 : checked 15 64498 = true := by decide +kernel
theorem v128998 : checked 16 128998 = true := by decide +kernel
theorem v128999 : checked 16 128999 = true := by decide +kernel
theorem v64499 : checked 15 64499 = true := join 15 64499 (by decide +kernel) v128998 v128999
theorem v32249 : checked 14 32249 = true := join 14 32249 (by decide +kernel) v64498 v64499
theorem v16124 : checked 13 16124 = true := join 13 16124 (by decide +kernel) v32248 v32249
theorem v64500 : checked 15 64500 = true := by decide +kernel
theorem v129002 : checked 16 129002 = true := by decide +kernel
theorem v129003 : checked 16 129003 = true := by decide +kernel
theorem v64501 : checked 15 64501 = true := join 15 64501 (by decide +kernel) v129002 v129003
theorem v32250 : checked 14 32250 = true := join 14 32250 (by decide +kernel) v64500 v64501
theorem v64502 : checked 15 64502 = true := by decide +kernel
theorem v258012 : checked 17 258012 = true := by decide +kernel
theorem v516026 : checked 18 516026 = true := by decide +kernel
theorem v1032054 : checked 19 1032054 = true := by decide +kernel
theorem v1032055 : checked 19 1032055 = true := by decide +kernel
theorem v516027 : checked 18 516027 = true := join 18 516027 (by decide +kernel) v1032054 v1032055
theorem v258013 : checked 17 258013 = true := join 17 258013 (by decide +kernel) v516026 v516027
theorem v129006 : checked 16 129006 = true := join 16 129006 (by decide +kernel) v258012 v258013
theorem v258014 : checked 17 258014 = true := by decide +kernel
theorem v516030 : checked 18 516030 = true := by decide +kernel
theorem v2064124 : checked 20 2064124 = true := by decide +kernel
theorem v4128250 : checked 21 4128250 = true := by decide +kernel
theorem v8256502 : checked 22 8256502 = true := by decide +kernel
theorem v16513006 : checked 23 16513006 = true := by decide +kernel
theorem v33026014 : checked 24 33026014 = true := by decide +kernel
theorem v33026015 : checked 24 33026015 = true := by decide +kernel
theorem v16513007 : checked 23 16513007 = true := join 23 16513007 (by decide +kernel) v33026014 v33026015
theorem v8256503 : checked 22 8256503 = true := join 22 8256503 (by decide +kernel) v16513006 v16513007
theorem v4128251 : checked 21 4128251 = true := join 21 4128251 (by decide +kernel) v8256502 v8256503
theorem v2064125 : checked 20 2064125 = true := join 20 2064125 (by decide +kernel) v4128250 v4128251
theorem v1032062 : checked 19 1032062 = true := join 19 1032062 (by decide +kernel) v2064124 v2064125
theorem v2064126 : checked 20 2064126 = true := by decide +kernel
theorem v4128254 : checked 21 4128254 = true := by decide +kernel
theorem v8256510 : checked 22 8256510 = true := by decide +kernel
theorem v16513022 : checked 23 16513022 = true := by decide +kernel
theorem v33026046 : checked 24 33026046 = true := by decide +kernel
theorem v66052094 : checked 25 66052094 = true := by decide +kernel
theorem v132104190 : checked 26 132104190 = true := by decide +kernel
theorem v264208382 : checked 27 264208382 = true := by decide +kernel
theorem v528416766 : checked 28 528416766 = true := by decide +kernel
theorem v1056833534 : checked 29 1056833534 = true := by decide +kernel
theorem v2113667070 : checked 30 2113667070 = true := by decide +kernel
theorem v4227334142 : checked 31 4227334142 = true := by decide +kernel
theorem v8454668286 : checked 32 8454668286 = true := by decide +kernel
theorem v16909336574 : checked 33 16909336574 = true := by decide +kernel
theorem v33818673150 : checked 34 33818673150 = true := by decide +kernel
theorem v67637346302 : checked 35 67637346302 = true := by decide +kernel
theorem v135274692606 : checked 36 135274692606 = true := by decide +kernel
theorem v270549385214 : checked 37 270549385214 = true := by decide +kernel
theorem v541098770430 : checked 38 541098770430 = true := by decide +kernel
theorem v1082197540862 : checked 39 1082197540862 = true := by decide +kernel
theorem v2164395081726 : checked 40 2164395081726 = true := by decide +kernel
theorem v4328790163454 : checked 41 4328790163454 = true := by decide +kernel
theorem v8657580326910 : checked 42 8657580326910 = true := by decide +kernel
theorem v17315160653822 : checked 43 17315160653822 = true := by decide +kernel
theorem v34630321307646 : checked 44 34630321307646 = true := by decide +kernel
theorem v34630321307647 : checked 44 34630321307647 = true := by decide +kernel
theorem v17315160653823 : checked 43 17315160653823 = true := join 43 17315160653823 (by decide +kernel) v34630321307646 v34630321307647
theorem v8657580326911 : checked 42 8657580326911 = true := join 42 8657580326911 (by decide +kernel) v17315160653822 v17315160653823
theorem v4328790163455 : checked 41 4328790163455 = true := join 41 4328790163455 (by decide +kernel) v8657580326910 v8657580326911
theorem v2164395081727 : checked 40 2164395081727 = true := join 40 2164395081727 (by decide +kernel) v4328790163454 v4328790163455
theorem v1082197540863 : checked 39 1082197540863 = true := join 39 1082197540863 (by decide +kernel) v2164395081726 v2164395081727
theorem v541098770431 : checked 38 541098770431 = true := join 38 541098770431 (by decide +kernel) v1082197540862 v1082197540863
theorem v270549385215 : checked 37 270549385215 = true := join 37 270549385215 (by decide +kernel) v541098770430 v541098770431
theorem v135274692607 : checked 36 135274692607 = true := join 36 135274692607 (by decide +kernel) v270549385214 v270549385215
theorem v67637346303 : checked 35 67637346303 = true := join 35 67637346303 (by decide +kernel) v135274692606 v135274692607
theorem v33818673151 : checked 34 33818673151 = true := join 34 33818673151 (by decide +kernel) v67637346302 v67637346303
theorem v16909336575 : checked 33 16909336575 = true := join 33 16909336575 (by decide +kernel) v33818673150 v33818673151
theorem v8454668287 : checked 32 8454668287 = true := join 32 8454668287 (by decide +kernel) v16909336574 v16909336575
theorem v4227334143 : checked 31 4227334143 = true := join 31 4227334143 (by decide +kernel) v8454668286 v8454668287
theorem v2113667071 : checked 30 2113667071 = true := join 30 2113667071 (by decide +kernel) v4227334142 v4227334143
theorem v1056833535 : checked 29 1056833535 = true := join 29 1056833535 (by decide +kernel) v2113667070 v2113667071
theorem v528416767 : checked 28 528416767 = true := join 28 528416767 (by decide +kernel) v1056833534 v1056833535
theorem v264208383 : checked 27 264208383 = true := join 27 264208383 (by decide +kernel) v528416766 v528416767
theorem v132104191 : checked 26 132104191 = true := join 26 132104191 (by decide +kernel) v264208382 v264208383
theorem v66052095 : checked 25 66052095 = true := join 25 66052095 (by decide +kernel) v132104190 v132104191
theorem v33026047 : checked 24 33026047 = true := join 24 33026047 (by decide +kernel) v66052094 v66052095
theorem v16513023 : checked 23 16513023 = true := join 23 16513023 (by decide +kernel) v33026046 v33026047
theorem v8256511 : checked 22 8256511 = true := join 22 8256511 (by decide +kernel) v16513022 v16513023
theorem v4128255 : checked 21 4128255 = true := join 21 4128255 (by decide +kernel) v8256510 v8256511
theorem v2064127 : checked 20 2064127 = true := join 20 2064127 (by decide +kernel) v4128254 v4128255
theorem v1032063 : checked 19 1032063 = true := join 19 1032063 (by decide +kernel) v2064126 v2064127
theorem v516031 : checked 18 516031 = true := join 18 516031 (by decide +kernel) v1032062 v1032063
theorem v258015 : checked 17 258015 = true := join 17 258015 (by decide +kernel) v516030 v516031
theorem v129007 : checked 16 129007 = true := join 16 129007 (by decide +kernel) v258014 v258015
theorem v64503 : checked 15 64503 = true := join 15 64503 (by decide +kernel) v129006 v129007
theorem v32251 : checked 14 32251 = true := join 14 32251 (by decide +kernel) v64502 v64503
theorem v16125 : checked 13 16125 = true := join 13 16125 (by decide +kernel) v32250 v32251
theorem v8062 : checked 12 8062 = true := join 12 8062 (by decide +kernel) v16124 v16125
theorem v64504 : checked 15 64504 = true := by decide +kernel
theorem v129010 : checked 16 129010 = true := by decide +kernel
theorem v258022 : checked 17 258022 = true := by decide +kernel
theorem v516046 : checked 18 516046 = true := by decide +kernel
theorem v1032094 : checked 19 1032094 = true := by decide +kernel
theorem v2064190 : checked 20 2064190 = true := by decide +kernel
theorem v4128382 : checked 21 4128382 = true := by decide +kernel
theorem v4128383 : checked 21 4128383 = true := by decide +kernel
theorem v2064191 : checked 20 2064191 = true := join 20 2064191 (by decide +kernel) v4128382 v4128383
theorem v1032095 : checked 19 1032095 = true := join 19 1032095 (by decide +kernel) v2064190 v2064191
theorem v516047 : checked 18 516047 = true := join 18 516047 (by decide +kernel) v1032094 v1032095
theorem v258023 : checked 17 258023 = true := join 17 258023 (by decide +kernel) v516046 v516047
theorem v129011 : checked 16 129011 = true := join 16 129011 (by decide +kernel) v258022 v258023
theorem v64505 : checked 15 64505 = true := join 15 64505 (by decide +kernel) v129010 v129011
theorem v32252 : checked 14 32252 = true := join 14 32252 (by decide +kernel) v64504 v64505
theorem v64506 : checked 15 64506 = true := by decide +kernel
theorem v258028 : checked 17 258028 = true := by decide +kernel
theorem v516058 : checked 18 516058 = true := by decide +kernel
theorem v1032118 : checked 19 1032118 = true := by decide +kernel
theorem v2064238 : checked 20 2064238 = true := by decide +kernel
theorem v4128478 : checked 21 4128478 = true := by decide +kernel
theorem v4128479 : checked 21 4128479 = true := by decide +kernel
theorem v2064239 : checked 20 2064239 = true := join 20 2064239 (by decide +kernel) v4128478 v4128479
theorem v1032119 : checked 19 1032119 = true := join 19 1032119 (by decide +kernel) v2064238 v2064239
theorem v516059 : checked 18 516059 = true := join 18 516059 (by decide +kernel) v1032118 v1032119
theorem v258029 : checked 17 258029 = true := join 17 258029 (by decide +kernel) v516058 v516059
theorem v129014 : checked 16 129014 = true := join 16 129014 (by decide +kernel) v258028 v258029
theorem v258030 : checked 17 258030 = true := by decide +kernel
theorem v516062 : checked 18 516062 = true := by decide +kernel
theorem v1032126 : checked 19 1032126 = true := by decide +kernel
theorem v2064254 : checked 20 2064254 = true := by decide +kernel
theorem v4128510 : checked 21 4128510 = true := by decide +kernel
theorem v8257022 : checked 22 8257022 = true := by decide +kernel
theorem v16514046 : checked 23 16514046 = true := by decide +kernel
theorem v33028094 : checked 24 33028094 = true := by decide +kernel
theorem v66056190 : checked 25 66056190 = true := by decide +kernel
theorem v132112382 : checked 26 132112382 = true := by decide +kernel
theorem v264224766 : checked 27 264224766 = true := by decide +kernel
theorem v528449534 : checked 28 528449534 = true := by decide +kernel
theorem v1056899070 : checked 29 1056899070 = true := by decide +kernel
theorem v2113798142 : checked 30 2113798142 = true := by decide +kernel
theorem v4227596286 : checked 31 4227596286 = true := by decide +kernel
theorem v8455192574 : checked 32 8455192574 = true := by decide +kernel
theorem v16910385150 : checked 33 16910385150 = true := by decide +kernel
theorem v33820770302 : checked 34 33820770302 = true := by decide +kernel
theorem v67641540606 : checked 35 67641540606 = true := by decide +kernel
theorem v135283081214 : checked 36 135283081214 = true := by decide +kernel
theorem v270566162430 : checked 37 270566162430 = true := by decide +kernel
theorem v541132324862 : checked 38 541132324862 = true := by decide +kernel
theorem v1082264649726 : checked 39 1082264649726 = true := by decide +kernel
theorem v2164529299454 : checked 40 2164529299454 = true := by decide +kernel
theorem v4329058598910 : checked 41 4329058598910 = true := by decide +kernel
theorem v8658117197822 : checked 42 8658117197822 = true := by decide +kernel
theorem v17316234395646 : checked 43 17316234395646 = true := by decide +kernel
theorem v34632468791294 : checked 44 34632468791294 = true := by decide +kernel
theorem v69264937582590 : checked 45 69264937582590 = true := by decide +kernel
theorem v69264937582591 : checked 45 69264937582591 = true := by decide +kernel
theorem v34632468791295 : checked 44 34632468791295 = true := join 44 34632468791295 (by decide +kernel) v69264937582590 v69264937582591
theorem v17316234395647 : checked 43 17316234395647 = true := join 43 17316234395647 (by decide +kernel) v34632468791294 v34632468791295
theorem v8658117197823 : checked 42 8658117197823 = true := join 42 8658117197823 (by decide +kernel) v17316234395646 v17316234395647
theorem v4329058598911 : checked 41 4329058598911 = true := join 41 4329058598911 (by decide +kernel) v8658117197822 v8658117197823
theorem v2164529299455 : checked 40 2164529299455 = true := join 40 2164529299455 (by decide +kernel) v4329058598910 v4329058598911
theorem v1082264649727 : checked 39 1082264649727 = true := join 39 1082264649727 (by decide +kernel) v2164529299454 v2164529299455
theorem v541132324863 : checked 38 541132324863 = true := join 38 541132324863 (by decide +kernel) v1082264649726 v1082264649727
theorem v270566162431 : checked 37 270566162431 = true := join 37 270566162431 (by decide +kernel) v541132324862 v541132324863
theorem v135283081215 : checked 36 135283081215 = true := join 36 135283081215 (by decide +kernel) v270566162430 v270566162431
theorem v67641540607 : checked 35 67641540607 = true := join 35 67641540607 (by decide +kernel) v135283081214 v135283081215
theorem v33820770303 : checked 34 33820770303 = true := join 34 33820770303 (by decide +kernel) v67641540606 v67641540607
theorem v16910385151 : checked 33 16910385151 = true := join 33 16910385151 (by decide +kernel) v33820770302 v33820770303
theorem v8455192575 : checked 32 8455192575 = true := join 32 8455192575 (by decide +kernel) v16910385150 v16910385151
theorem v4227596287 : checked 31 4227596287 = true := join 31 4227596287 (by decide +kernel) v8455192574 v8455192575
theorem v2113798143 : checked 30 2113798143 = true := join 30 2113798143 (by decide +kernel) v4227596286 v4227596287
theorem v1056899071 : checked 29 1056899071 = true := join 29 1056899071 (by decide +kernel) v2113798142 v2113798143
theorem v528449535 : checked 28 528449535 = true := join 28 528449535 (by decide +kernel) v1056899070 v1056899071
theorem v264224767 : checked 27 264224767 = true := join 27 264224767 (by decide +kernel) v528449534 v528449535
theorem v132112383 : checked 26 132112383 = true := join 26 132112383 (by decide +kernel) v264224766 v264224767
theorem v66056191 : checked 25 66056191 = true := join 25 66056191 (by decide +kernel) v132112382 v132112383
theorem v33028095 : checked 24 33028095 = true := join 24 33028095 (by decide +kernel) v66056190 v66056191
theorem v16514047 : checked 23 16514047 = true := join 23 16514047 (by decide +kernel) v33028094 v33028095
theorem v8257023 : checked 22 8257023 = true := join 22 8257023 (by decide +kernel) v16514046 v16514047
theorem v4128511 : checked 21 4128511 = true := join 21 4128511 (by decide +kernel) v8257022 v8257023
theorem v2064255 : checked 20 2064255 = true := join 20 2064255 (by decide +kernel) v4128510 v4128511
theorem v1032127 : checked 19 1032127 = true := join 19 1032127 (by decide +kernel) v2064254 v2064255
theorem v516063 : checked 18 516063 = true := join 18 516063 (by decide +kernel) v1032126 v1032127
theorem v258031 : checked 17 258031 = true := join 17 258031 (by decide +kernel) v516062 v516063
theorem v129015 : checked 16 129015 = true := join 16 129015 (by decide +kernel) v258030 v258031
theorem v64507 : checked 15 64507 = true := join 15 64507 (by decide +kernel) v129014 v129015
theorem v32253 : checked 14 32253 = true := join 14 32253 (by decide +kernel) v64506 v64507
theorem v16126 : checked 13 16126 = true := join 13 16126 (by decide +kernel) v32252 v32253

end Erdos789
