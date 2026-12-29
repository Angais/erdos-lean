import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v491512 : checked 18 491512 = true := by decide +kernel
theorem v983026 : checked 19 983026 = true := by decide +kernel
theorem v1966054 : checked 20 1966054 = true := by decide +kernel
theorem v3932110 : checked 21 3932110 = true := by decide +kernel
theorem v7864222 : checked 22 7864222 = true := by decide +kernel
theorem v7864223 : checked 22 7864223 = true := by decide +kernel
theorem v3932111 : checked 21 3932111 = true := join 21 3932111 (by decide +kernel) v7864222 v7864223
theorem v1966055 : checked 20 1966055 = true := join 20 1966055 (by decide +kernel) v3932110 v3932111
theorem v983027 : checked 19 983027 = true := join 19 983027 (by decide +kernel) v1966054 v1966055
theorem v491513 : checked 18 491513 = true := join 18 491513 (by decide +kernel) v983026 v983027
theorem v245756 : checked 17 245756 = true := join 17 245756 (by decide +kernel) v491512 v491513
theorem v983028 : checked 19 983028 = true := by decide +kernel
theorem v1966058 : checked 20 1966058 = true := by decide +kernel
theorem v1966059 : checked 20 1966059 = true := by decide +kernel
theorem v983029 : checked 19 983029 = true := join 19 983029 (by decide +kernel) v1966058 v1966059
theorem v491514 : checked 18 491514 = true := join 18 491514 (by decide +kernel) v983028 v983029
theorem v983030 : checked 19 983030 = true := by decide +kernel
theorem v1966062 : checked 20 1966062 = true := by decide +kernel
theorem v3932126 : checked 21 3932126 = true := by decide +kernel
theorem v7864254 : checked 22 7864254 = true := by decide +kernel
theorem v15728510 : checked 23 15728510 = true := by decide +kernel
theorem v31457022 : checked 24 31457022 = true := by decide +kernel
theorem v62914046 : checked 25 62914046 = true := by decide +kernel
theorem v125828094 : checked 26 125828094 = true := by decide +kernel
theorem v251656190 : checked 27 251656190 = true := by decide +kernel
theorem v503312382 : checked 28 503312382 = true := by decide +kernel
theorem v1006624766 : checked 29 1006624766 = true := by decide +kernel
theorem v2013249534 : checked 30 2013249534 = true := by decide +kernel
theorem v4026499070 : checked 31 4026499070 = true := by decide +kernel
theorem v8052998142 : checked 32 8052998142 = true := by decide +kernel
theorem v16105996286 : checked 33 16105996286 = true := by decide +kernel
theorem v32211992574 : checked 34 32211992574 = true := by decide +kernel
theorem v64423985150 : checked 35 64423985150 = true := by decide +kernel
theorem v128847970302 : checked 36 128847970302 = true := by decide +kernel
theorem v257695940606 : checked 37 257695940606 = true := by decide +kernel
theorem v515391881214 : checked 38 515391881214 = true := by decide +kernel
theorem v1030783762430 : checked 39 1030783762430 = true := by decide +kernel
theorem v2061567524862 : checked 40 2061567524862 = true := by decide +kernel
theorem v4123135049726 : checked 41 4123135049726 = true := by decide +kernel
theorem v8246270099454 : checked 42 8246270099454 = true := by decide +kernel
theorem v16492540198910 : checked 43 16492540198910 = true := by decide +kernel
theorem v32985080397822 : checked 44 32985080397822 = true := by decide +kernel
theorem v65970160795646 : checked 45 65970160795646 = true := by decide +kernel
theorem v65970160795647 : checked 45 65970160795647 = true := by decide +kernel
theorem v32985080397823 : checked 44 32985080397823 = true := join 44 32985080397823 (by decide +kernel) v65970160795646 v65970160795647
theorem v16492540198911 : checked 43 16492540198911 = true := join 43 16492540198911 (by decide +kernel) v32985080397822 v32985080397823
theorem v8246270099455 : checked 42 8246270099455 = true := join 42 8246270099455 (by decide +kernel) v16492540198910 v16492540198911
theorem v4123135049727 : checked 41 4123135049727 = true := join 41 4123135049727 (by decide +kernel) v8246270099454 v8246270099455
theorem v2061567524863 : checked 40 2061567524863 = true := join 40 2061567524863 (by decide +kernel) v4123135049726 v4123135049727
theorem v1030783762431 : checked 39 1030783762431 = true := join 39 1030783762431 (by decide +kernel) v2061567524862 v2061567524863
theorem v515391881215 : checked 38 515391881215 = true := join 38 515391881215 (by decide +kernel) v1030783762430 v1030783762431
theorem v257695940607 : checked 37 257695940607 = true := join 37 257695940607 (by decide +kernel) v515391881214 v515391881215
theorem v128847970303 : checked 36 128847970303 = true := join 36 128847970303 (by decide +kernel) v257695940606 v257695940607
theorem v64423985151 : checked 35 64423985151 = true := join 35 64423985151 (by decide +kernel) v128847970302 v128847970303
theorem v32211992575 : checked 34 32211992575 = true := join 34 32211992575 (by decide +kernel) v64423985150 v64423985151
theorem v16105996287 : checked 33 16105996287 = true := join 33 16105996287 (by decide +kernel) v32211992574 v32211992575
theorem v8052998143 : checked 32 8052998143 = true := join 32 8052998143 (by decide +kernel) v16105996286 v16105996287
theorem v4026499071 : checked 31 4026499071 = true := join 31 4026499071 (by decide +kernel) v8052998142 v8052998143
theorem v2013249535 : checked 30 2013249535 = true := join 30 2013249535 (by decide +kernel) v4026499070 v4026499071
theorem v1006624767 : checked 29 1006624767 = true := join 29 1006624767 (by decide +kernel) v2013249534 v2013249535
theorem v503312383 : checked 28 503312383 = true := join 28 503312383 (by decide +kernel) v1006624766 v1006624767
theorem v251656191 : checked 27 251656191 = true := join 27 251656191 (by decide +kernel) v503312382 v503312383
theorem v125828095 : checked 26 125828095 = true := join 26 125828095 (by decide +kernel) v251656190 v251656191
theorem v62914047 : checked 25 62914047 = true := join 25 62914047 (by decide +kernel) v125828094 v125828095
theorem v31457023 : checked 24 31457023 = true := join 24 31457023 (by decide +kernel) v62914046 v62914047
theorem v15728511 : checked 23 15728511 = true := join 23 15728511 (by decide +kernel) v31457022 v31457023
theorem v7864255 : checked 22 7864255 = true := join 22 7864255 (by decide +kernel) v15728510 v15728511
theorem v3932127 : checked 21 3932127 = true := join 21 3932127 (by decide +kernel) v7864254 v7864255
theorem v1966063 : checked 20 1966063 = true := join 20 1966063 (by decide +kernel) v3932126 v3932127
theorem v983031 : checked 19 983031 = true := join 19 983031 (by decide +kernel) v1966062 v1966063
theorem v491515 : checked 18 491515 = true := join 18 491515 (by decide +kernel) v983030 v983031
theorem v245757 : checked 17 245757 = true := join 17 245757 (by decide +kernel) v491514 v491515
theorem v122878 : checked 16 122878 = true := join 16 122878 (by decide +kernel) v245756 v245757
theorem v983032 : checked 19 983032 = true := by decide +kernel
theorem v1966066 : checked 20 1966066 = true := by decide +kernel
theorem v3932134 : checked 21 3932134 = true := by decide +kernel
theorem v3932135 : checked 21 3932135 = true := by decide +kernel
theorem v1966067 : checked 20 1966067 = true := join 20 1966067 (by decide +kernel) v3932134 v3932135
theorem v983033 : checked 19 983033 = true := join 19 983033 (by decide +kernel) v1966066 v1966067
theorem v491516 : checked 18 491516 = true := join 18 491516 (by decide +kernel) v983032 v983033
theorem v1966068 : checked 20 1966068 = true := by decide +kernel
theorem v3932138 : checked 21 3932138 = true := by decide +kernel
theorem v7864278 : checked 22 7864278 = true := by decide +kernel
theorem v15728558 : checked 23 15728558 = true := by decide +kernel
theorem v15728559 : checked 23 15728559 = true := by decide +kernel
theorem v7864279 : checked 22 7864279 = true := join 22 7864279 (by decide +kernel) v15728558 v15728559
theorem v3932139 : checked 21 3932139 = true := join 21 3932139 (by decide +kernel) v7864278 v7864279
theorem v1966069 : checked 20 1966069 = true := join 20 1966069 (by decide +kernel) v3932138 v3932139
theorem v983034 : checked 19 983034 = true := join 19 983034 (by decide +kernel) v1966068 v1966069
theorem v3932140 : checked 21 3932140 = true := by decide +kernel
theorem v7864282 : checked 22 7864282 = true := by decide +kernel
theorem v15728566 : checked 23 15728566 = true := by decide +kernel
theorem v31457134 : checked 24 31457134 = true := by decide +kernel
theorem v62914270 : checked 25 62914270 = true := by decide +kernel
theorem v125828542 : checked 26 125828542 = true := by decide +kernel
theorem v251657086 : checked 27 251657086 = true := by decide +kernel
theorem v251657087 : checked 27 251657087 = true := by decide +kernel
theorem v125828543 : checked 26 125828543 = true := join 26 125828543 (by decide +kernel) v251657086 v251657087
theorem v62914271 : checked 25 62914271 = true := join 25 62914271 (by decide +kernel) v125828542 v125828543
theorem v31457135 : checked 24 31457135 = true := join 24 31457135 (by decide +kernel) v62914270 v62914271
theorem v15728567 : checked 23 15728567 = true := join 23 15728567 (by decide +kernel) v31457134 v31457135
theorem v7864283 : checked 22 7864283 = true := join 22 7864283 (by decide +kernel) v15728566 v15728567
theorem v3932141 : checked 21 3932141 = true := join 21 3932141 (by decide +kernel) v7864282 v7864283
theorem v1966070 : checked 20 1966070 = true := join 20 1966070 (by decide +kernel) v3932140 v3932141
theorem v7864284 : checked 22 7864284 = true := by decide +kernel
theorem v15728570 : checked 23 15728570 = true := by decide +kernel
theorem v31457142 : checked 24 31457142 = true := by decide +kernel
theorem v31457143 : checked 24 31457143 = true := by decide +kernel
theorem v15728571 : checked 23 15728571 = true := join 23 15728571 (by decide +kernel) v31457142 v31457143
theorem v7864285 : checked 22 7864285 = true := join 22 7864285 (by decide +kernel) v15728570 v15728571
theorem v3932142 : checked 21 3932142 = true := join 21 3932142 (by decide +kernel) v7864284 v7864285
theorem v15728572 : checked 23 15728572 = true := by decide +kernel
theorem v15728573 : checked 23 15728573 = true := by decide +kernel
theorem v7864286 : checked 22 7864286 = true := join 22 7864286 (by decide +kernel) v15728572 v15728573
theorem v31457148 : checked 24 31457148 = true := by decide +kernel
theorem v62914298 : checked 25 62914298 = true := by decide +kernel
theorem v125828598 : checked 26 125828598 = true := by decide +kernel
theorem v251657198 : checked 27 251657198 = true := by decide +kernel
theorem v503314398 : checked 28 503314398 = true := by decide +kernel
theorem v1006628798 : checked 29 1006628798 = true := by decide +kernel
theorem v2013257598 : checked 30 2013257598 = true := by decide +kernel
theorem v4026515198 : checked 31 4026515198 = true := by decide +kernel
theorem v4026515199 : checked 31 4026515199 = true := by decide +kernel
theorem v2013257599 : checked 30 2013257599 = true := join 30 2013257599 (by decide +kernel) v4026515198 v4026515199
theorem v1006628799 : checked 29 1006628799 = true := join 29 1006628799 (by decide +kernel) v2013257598 v2013257599
theorem v503314399 : checked 28 503314399 = true := join 28 503314399 (by decide +kernel) v1006628798 v1006628799
theorem v251657199 : checked 27 251657199 = true := join 27 251657199 (by decide +kernel) v503314398 v503314399
theorem v125828599 : checked 26 125828599 = true := join 26 125828599 (by decide +kernel) v251657198 v251657199
theorem v62914299 : checked 25 62914299 = true := join 25 62914299 (by decide +kernel) v125828598 v125828599
theorem v31457149 : checked 24 31457149 = true := join 24 31457149 (by decide +kernel) v62914298 v62914299
theorem v15728574 : checked 23 15728574 = true := join 23 15728574 (by decide +kernel) v31457148 v31457149
theorem v31457150 : checked 24 31457150 = true := by decide +kernel
theorem v62914302 : checked 25 62914302 = true := by decide +kernel
theorem v125828606 : checked 26 125828606 = true := by decide +kernel
theorem v251657214 : checked 27 251657214 = true := by decide +kernel
theorem v503314430 : checked 28 503314430 = true := by decide +kernel
theorem v1006628862 : checked 29 1006628862 = true := by decide +kernel
theorem v2013257726 : checked 30 2013257726 = true := by decide +kernel
theorem v4026515454 : checked 31 4026515454 = true := by decide +kernel
theorem v8053030910 : checked 32 8053030910 = true := by decide +kernel
theorem v16106061822 : checked 33 16106061822 = true := by decide +kernel
theorem v32212123646 : checked 34 32212123646 = true := by decide +kernel
theorem v64424247294 : checked 35 64424247294 = true := by decide +kernel
theorem v128848494590 : checked 36 128848494590 = true := by decide +kernel
theorem v257696989182 : checked 37 257696989182 = true := by decide +kernel
theorem v515393978366 : checked 38 515393978366 = true := by decide +kernel
theorem v1030787956734 : checked 39 1030787956734 = true := by decide +kernel
theorem v2061575913470 : checked 40 2061575913470 = true := by decide +kernel
theorem v4123151826942 : checked 41 4123151826942 = true := by decide +kernel
theorem v8246303653886 : checked 42 8246303653886 = true := by decide +kernel
theorem v16492607307774 : checked 43 16492607307774 = true := by decide +kernel
theorem v32985214615550 : checked 44 32985214615550 = true := by decide +kernel
theorem v65970429231102 : checked 45 65970429231102 = true := by decide +kernel
theorem v131940858462206 : checked 46 131940858462206 = true := by decide +kernel
theorem v263881716924414 : checked 47 263881716924414 = true := by decide +kernel
theorem v263881716924415 : checked 47 263881716924415 = true := by decide +kernel
theorem v131940858462207 : checked 46 131940858462207 = true := join 46 131940858462207 (by decide +kernel) v263881716924414 v263881716924415
theorem v65970429231103 : checked 45 65970429231103 = true := join 45 65970429231103 (by decide +kernel) v131940858462206 v131940858462207
theorem v32985214615551 : checked 44 32985214615551 = true := join 44 32985214615551 (by decide +kernel) v65970429231102 v65970429231103
theorem v16492607307775 : checked 43 16492607307775 = true := join 43 16492607307775 (by decide +kernel) v32985214615550 v32985214615551
theorem v8246303653887 : checked 42 8246303653887 = true := join 42 8246303653887 (by decide +kernel) v16492607307774 v16492607307775
theorem v4123151826943 : checked 41 4123151826943 = true := join 41 4123151826943 (by decide +kernel) v8246303653886 v8246303653887
theorem v2061575913471 : checked 40 2061575913471 = true := join 40 2061575913471 (by decide +kernel) v4123151826942 v4123151826943
theorem v1030787956735 : checked 39 1030787956735 = true := join 39 1030787956735 (by decide +kernel) v2061575913470 v2061575913471
theorem v515393978367 : checked 38 515393978367 = true := join 38 515393978367 (by decide +kernel) v1030787956734 v1030787956735
theorem v257696989183 : checked 37 257696989183 = true := join 37 257696989183 (by decide +kernel) v515393978366 v515393978367
theorem v128848494591 : checked 36 128848494591 = true := join 36 128848494591 (by decide +kernel) v257696989182 v257696989183
theorem v64424247295 : checked 35 64424247295 = true := join 35 64424247295 (by decide +kernel) v128848494590 v128848494591
theorem v32212123647 : checked 34 32212123647 = true := join 34 32212123647 (by decide +kernel) v64424247294 v64424247295
theorem v16106061823 : checked 33 16106061823 = true := join 33 16106061823 (by decide +kernel) v32212123646 v32212123647
theorem v8053030911 : checked 32 8053030911 = true := join 32 8053030911 (by decide +kernel) v16106061822 v16106061823
theorem v4026515455 : checked 31 4026515455 = true := join 31 4026515455 (by decide +kernel) v8053030910 v8053030911
theorem v2013257727 : checked 30 2013257727 = true := join 30 2013257727 (by decide +kernel) v4026515454 v4026515455
theorem v1006628863 : checked 29 1006628863 = true := join 29 1006628863 (by decide +kernel) v2013257726 v2013257727
theorem v503314431 : checked 28 503314431 = true := join 28 503314431 (by decide +kernel) v1006628862 v1006628863
theorem v251657215 : checked 27 251657215 = true := join 27 251657215 (by decide +kernel) v503314430 v503314431
theorem v125828607 : checked 26 125828607 = true := join 26 125828607 (by decide +kernel) v251657214 v251657215
theorem v62914303 : checked 25 62914303 = true := join 25 62914303 (by decide +kernel) v125828606 v125828607
theorem v31457151 : checked 24 31457151 = true := join 24 31457151 (by decide +kernel) v62914302 v62914303
theorem v15728575 : checked 23 15728575 = true := join 23 15728575 (by decide +kernel) v31457150 v31457151
theorem v7864287 : checked 22 7864287 = true := join 22 7864287 (by decide +kernel) v15728574 v15728575
theorem v3932143 : checked 21 3932143 = true := join 21 3932143 (by decide +kernel) v7864286 v7864287
theorem v1966071 : checked 20 1966071 = true := join 20 1966071 (by decide +kernel) v3932142 v3932143
theorem v983035 : checked 19 983035 = true := join 19 983035 (by decide +kernel) v1966070 v1966071
theorem v491517 : checked 18 491517 = true := join 18 491517 (by decide +kernel) v983034 v983035
theorem v245758 : checked 17 245758 = true := join 17 245758 (by decide +kernel) v491516 v491517

end Erdos789
