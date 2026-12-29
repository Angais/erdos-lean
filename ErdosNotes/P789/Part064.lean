import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v983036 : checked 19 983036 = true := by decide +kernel
theorem v1966074 : checked 20 1966074 = true := by decide +kernel
theorem v7864300 : checked 22 7864300 = true := by decide +kernel
theorem v15728602 : checked 23 15728602 = true := by decide +kernel
theorem v15728603 : checked 23 15728603 = true := by decide +kernel
theorem v7864301 : checked 22 7864301 = true := join 22 7864301 (by decide +kernel) v15728602 v15728603
theorem v3932150 : checked 21 3932150 = true := join 21 3932150 (by decide +kernel) v7864300 v7864301
theorem v7864302 : checked 22 7864302 = true := by decide +kernel
theorem v15728606 : checked 23 15728606 = true := by decide +kernel
theorem v31457214 : checked 24 31457214 = true := by decide +kernel
theorem v62914430 : checked 25 62914430 = true := by decide +kernel
theorem v125828862 : checked 26 125828862 = true := by decide +kernel
theorem v251657726 : checked 27 251657726 = true := by decide +kernel
theorem v503315454 : checked 28 503315454 = true := by decide +kernel
theorem v1006630910 : checked 29 1006630910 = true := by decide +kernel
theorem v2013261822 : checked 30 2013261822 = true := by decide +kernel
theorem v4026523646 : checked 31 4026523646 = true := by decide +kernel
theorem v8053047294 : checked 32 8053047294 = true := by decide +kernel
theorem v16106094590 : checked 33 16106094590 = true := by decide +kernel
theorem v32212189182 : checked 34 32212189182 = true := by decide +kernel
theorem v64424378366 : checked 35 64424378366 = true := by decide +kernel
theorem v128848756734 : checked 36 128848756734 = true := by decide +kernel
theorem v257697513470 : checked 37 257697513470 = true := by decide +kernel
theorem v515395026942 : checked 38 515395026942 = true := by decide +kernel
theorem v1030790053886 : checked 39 1030790053886 = true := by decide +kernel
theorem v2061580107774 : checked 40 2061580107774 = true := by decide +kernel
theorem v4123160215550 : checked 41 4123160215550 = true := by decide +kernel
theorem v8246320431102 : checked 42 8246320431102 = true := by decide +kernel
theorem v16492640862206 : checked 43 16492640862206 = true := by decide +kernel
theorem v32985281724414 : checked 44 32985281724414 = true := by decide +kernel
theorem v32985281724415 : checked 44 32985281724415 = true := by decide +kernel
theorem v16492640862207 : checked 43 16492640862207 = true := join 43 16492640862207 (by decide +kernel) v32985281724414 v32985281724415
theorem v8246320431103 : checked 42 8246320431103 = true := join 42 8246320431103 (by decide +kernel) v16492640862206 v16492640862207
theorem v4123160215551 : checked 41 4123160215551 = true := join 41 4123160215551 (by decide +kernel) v8246320431102 v8246320431103
theorem v2061580107775 : checked 40 2061580107775 = true := join 40 2061580107775 (by decide +kernel) v4123160215550 v4123160215551
theorem v1030790053887 : checked 39 1030790053887 = true := join 39 1030790053887 (by decide +kernel) v2061580107774 v2061580107775
theorem v515395026943 : checked 38 515395026943 = true := join 38 515395026943 (by decide +kernel) v1030790053886 v1030790053887
theorem v257697513471 : checked 37 257697513471 = true := join 37 257697513471 (by decide +kernel) v515395026942 v515395026943
theorem v128848756735 : checked 36 128848756735 = true := join 36 128848756735 (by decide +kernel) v257697513470 v257697513471
theorem v64424378367 : checked 35 64424378367 = true := join 35 64424378367 (by decide +kernel) v128848756734 v128848756735
theorem v32212189183 : checked 34 32212189183 = true := join 34 32212189183 (by decide +kernel) v64424378366 v64424378367
theorem v16106094591 : checked 33 16106094591 = true := join 33 16106094591 (by decide +kernel) v32212189182 v32212189183
theorem v8053047295 : checked 32 8053047295 = true := join 32 8053047295 (by decide +kernel) v16106094590 v16106094591
theorem v4026523647 : checked 31 4026523647 = true := join 31 4026523647 (by decide +kernel) v8053047294 v8053047295
theorem v2013261823 : checked 30 2013261823 = true := join 30 2013261823 (by decide +kernel) v4026523646 v4026523647
theorem v1006630911 : checked 29 1006630911 = true := join 29 1006630911 (by decide +kernel) v2013261822 v2013261823
theorem v503315455 : checked 28 503315455 = true := join 28 503315455 (by decide +kernel) v1006630910 v1006630911
theorem v251657727 : checked 27 251657727 = true := join 27 251657727 (by decide +kernel) v503315454 v503315455
theorem v125828863 : checked 26 125828863 = true := join 26 125828863 (by decide +kernel) v251657726 v251657727
theorem v62914431 : checked 25 62914431 = true := join 25 62914431 (by decide +kernel) v125828862 v125828863
theorem v31457215 : checked 24 31457215 = true := join 24 31457215 (by decide +kernel) v62914430 v62914431
theorem v15728607 : checked 23 15728607 = true := join 23 15728607 (by decide +kernel) v31457214 v31457215
theorem v7864303 : checked 22 7864303 = true := join 22 7864303 (by decide +kernel) v15728606 v15728607
theorem v3932151 : checked 21 3932151 = true := join 21 3932151 (by decide +kernel) v7864302 v7864303
theorem v1966075 : checked 20 1966075 = true := join 20 1966075 (by decide +kernel) v3932150 v3932151
theorem v983037 : checked 19 983037 = true := join 19 983037 (by decide +kernel) v1966074 v1966075
theorem v491518 : checked 18 491518 = true := join 18 491518 (by decide +kernel) v983036 v983037
theorem v1966076 : checked 20 1966076 = true := by decide +kernel
theorem v7864308 : checked 22 7864308 = true := by decide +kernel
theorem v7864309 : checked 22 7864309 = true := by decide +kernel
theorem v3932154 : checked 21 3932154 = true := join 21 3932154 (by decide +kernel) v7864308 v7864309
theorem v7864310 : checked 22 7864310 = true := by decide +kernel
theorem v15728622 : checked 23 15728622 = true := by decide +kernel
theorem v31457246 : checked 24 31457246 = true := by decide +kernel
theorem v62914494 : checked 25 62914494 = true := by decide +kernel
theorem v125828990 : checked 26 125828990 = true := by decide +kernel
theorem v251657982 : checked 27 251657982 = true := by decide +kernel
theorem v503315966 : checked 28 503315966 = true := by decide +kernel
theorem v1006631934 : checked 29 1006631934 = true := by decide +kernel
theorem v2013263870 : checked 30 2013263870 = true := by decide +kernel
theorem v4026527742 : checked 31 4026527742 = true := by decide +kernel
theorem v8053055486 : checked 32 8053055486 = true := by decide +kernel
theorem v16106110974 : checked 33 16106110974 = true := by decide +kernel
theorem v32212221950 : checked 34 32212221950 = true := by decide +kernel
theorem v64424443902 : checked 35 64424443902 = true := by decide +kernel
theorem v128848887806 : checked 36 128848887806 = true := by decide +kernel
theorem v257697775614 : checked 37 257697775614 = true := by decide +kernel
theorem v515395551230 : checked 38 515395551230 = true := by decide +kernel
theorem v1030791102462 : checked 39 1030791102462 = true := by decide +kernel
theorem v2061582204926 : checked 40 2061582204926 = true := by decide +kernel
theorem v4123164409854 : checked 41 4123164409854 = true := by decide +kernel
theorem v8246328819710 : checked 42 8246328819710 = true := by decide +kernel
theorem v16492657639422 : checked 43 16492657639422 = true := by decide +kernel
theorem v32985315278846 : checked 44 32985315278846 = true := by decide +kernel
theorem v32985315278847 : checked 44 32985315278847 = true := by decide +kernel
theorem v16492657639423 : checked 43 16492657639423 = true := join 43 16492657639423 (by decide +kernel) v32985315278846 v32985315278847
theorem v8246328819711 : checked 42 8246328819711 = true := join 42 8246328819711 (by decide +kernel) v16492657639422 v16492657639423
theorem v4123164409855 : checked 41 4123164409855 = true := join 41 4123164409855 (by decide +kernel) v8246328819710 v8246328819711
theorem v2061582204927 : checked 40 2061582204927 = true := join 40 2061582204927 (by decide +kernel) v4123164409854 v4123164409855
theorem v1030791102463 : checked 39 1030791102463 = true := join 39 1030791102463 (by decide +kernel) v2061582204926 v2061582204927
theorem v515395551231 : checked 38 515395551231 = true := join 38 515395551231 (by decide +kernel) v1030791102462 v1030791102463
theorem v257697775615 : checked 37 257697775615 = true := join 37 257697775615 (by decide +kernel) v515395551230 v515395551231
theorem v128848887807 : checked 36 128848887807 = true := join 36 128848887807 (by decide +kernel) v257697775614 v257697775615
theorem v64424443903 : checked 35 64424443903 = true := join 35 64424443903 (by decide +kernel) v128848887806 v128848887807
theorem v32212221951 : checked 34 32212221951 = true := join 34 32212221951 (by decide +kernel) v64424443902 v64424443903
theorem v16106110975 : checked 33 16106110975 = true := join 33 16106110975 (by decide +kernel) v32212221950 v32212221951
theorem v8053055487 : checked 32 8053055487 = true := join 32 8053055487 (by decide +kernel) v16106110974 v16106110975
theorem v4026527743 : checked 31 4026527743 = true := join 31 4026527743 (by decide +kernel) v8053055486 v8053055487
theorem v2013263871 : checked 30 2013263871 = true := join 30 2013263871 (by decide +kernel) v4026527742 v4026527743
theorem v1006631935 : checked 29 1006631935 = true := join 29 1006631935 (by decide +kernel) v2013263870 v2013263871
theorem v503315967 : checked 28 503315967 = true := join 28 503315967 (by decide +kernel) v1006631934 v1006631935
theorem v251657983 : checked 27 251657983 = true := join 27 251657983 (by decide +kernel) v503315966 v503315967
theorem v125828991 : checked 26 125828991 = true := join 26 125828991 (by decide +kernel) v251657982 v251657983
theorem v62914495 : checked 25 62914495 = true := join 25 62914495 (by decide +kernel) v125828990 v125828991
theorem v31457247 : checked 24 31457247 = true := join 24 31457247 (by decide +kernel) v62914494 v62914495
theorem v15728623 : checked 23 15728623 = true := join 23 15728623 (by decide +kernel) v31457246 v31457247
theorem v7864311 : checked 22 7864311 = true := join 22 7864311 (by decide +kernel) v15728622 v15728623
theorem v3932155 : checked 21 3932155 = true := join 21 3932155 (by decide +kernel) v7864310 v7864311
theorem v1966077 : checked 20 1966077 = true := join 20 1966077 (by decide +kernel) v3932154 v3932155
theorem v983038 : checked 19 983038 = true := join 19 983038 (by decide +kernel) v1966076 v1966077
theorem v3932156 : checked 21 3932156 = true := by decide +kernel
theorem v7864314 : checked 22 7864314 = true := by decide +kernel
theorem v15728630 : checked 23 15728630 = true := by decide +kernel
theorem v31457262 : checked 24 31457262 = true := by decide +kernel
theorem v62914526 : checked 25 62914526 = true := by decide +kernel
theorem v125829054 : checked 26 125829054 = true := by decide +kernel
theorem v251658110 : checked 27 251658110 = true := by decide +kernel
theorem v503316222 : checked 28 503316222 = true := by decide +kernel
theorem v1006632446 : checked 29 1006632446 = true := by decide +kernel
theorem v2013264894 : checked 30 2013264894 = true := by decide +kernel
theorem v4026529790 : checked 31 4026529790 = true := by decide +kernel
theorem v8053059582 : checked 32 8053059582 = true := by decide +kernel
theorem v16106119166 : checked 33 16106119166 = true := by decide +kernel
theorem v32212238334 : checked 34 32212238334 = true := by decide +kernel
theorem v64424476670 : checked 35 64424476670 = true := by decide +kernel
theorem v128848953342 : checked 36 128848953342 = true := by decide +kernel
theorem v257697906686 : checked 37 257697906686 = true := by decide +kernel
theorem v515395813374 : checked 38 515395813374 = true := by decide +kernel
theorem v1030791626750 : checked 39 1030791626750 = true := by decide +kernel
theorem v2061583253502 : checked 40 2061583253502 = true := by decide +kernel
theorem v4123166507006 : checked 41 4123166507006 = true := by decide +kernel
theorem v8246333014014 : checked 42 8246333014014 = true := by decide +kernel
theorem v16492666028030 : checked 43 16492666028030 = true := by decide +kernel
theorem v32985332056062 : checked 44 32985332056062 = true := by decide +kernel
theorem v32985332056063 : checked 44 32985332056063 = true := by decide +kernel
theorem v16492666028031 : checked 43 16492666028031 = true := join 43 16492666028031 (by decide +kernel) v32985332056062 v32985332056063
theorem v8246333014015 : checked 42 8246333014015 = true := join 42 8246333014015 (by decide +kernel) v16492666028030 v16492666028031
theorem v4123166507007 : checked 41 4123166507007 = true := join 41 4123166507007 (by decide +kernel) v8246333014014 v8246333014015
theorem v2061583253503 : checked 40 2061583253503 = true := join 40 2061583253503 (by decide +kernel) v4123166507006 v4123166507007
theorem v1030791626751 : checked 39 1030791626751 = true := join 39 1030791626751 (by decide +kernel) v2061583253502 v2061583253503
theorem v515395813375 : checked 38 515395813375 = true := join 38 515395813375 (by decide +kernel) v1030791626750 v1030791626751
theorem v257697906687 : checked 37 257697906687 = true := join 37 257697906687 (by decide +kernel) v515395813374 v515395813375
theorem v128848953343 : checked 36 128848953343 = true := join 36 128848953343 (by decide +kernel) v257697906686 v257697906687
theorem v64424476671 : checked 35 64424476671 = true := join 35 64424476671 (by decide +kernel) v128848953342 v128848953343
theorem v32212238335 : checked 34 32212238335 = true := join 34 32212238335 (by decide +kernel) v64424476670 v64424476671
theorem v16106119167 : checked 33 16106119167 = true := join 33 16106119167 (by decide +kernel) v32212238334 v32212238335
theorem v8053059583 : checked 32 8053059583 = true := join 32 8053059583 (by decide +kernel) v16106119166 v16106119167
theorem v4026529791 : checked 31 4026529791 = true := join 31 4026529791 (by decide +kernel) v8053059582 v8053059583
theorem v2013264895 : checked 30 2013264895 = true := join 30 2013264895 (by decide +kernel) v4026529790 v4026529791
theorem v1006632447 : checked 29 1006632447 = true := join 29 1006632447 (by decide +kernel) v2013264894 v2013264895
theorem v503316223 : checked 28 503316223 = true := join 28 503316223 (by decide +kernel) v1006632446 v1006632447
theorem v251658111 : checked 27 251658111 = true := join 27 251658111 (by decide +kernel) v503316222 v503316223
theorem v125829055 : checked 26 125829055 = true := join 26 125829055 (by decide +kernel) v251658110 v251658111
theorem v62914527 : checked 25 62914527 = true := join 25 62914527 (by decide +kernel) v125829054 v125829055
theorem v31457263 : checked 24 31457263 = true := join 24 31457263 (by decide +kernel) v62914526 v62914527
theorem v15728631 : checked 23 15728631 = true := join 23 15728631 (by decide +kernel) v31457262 v31457263
theorem v7864315 : checked 22 7864315 = true := join 22 7864315 (by decide +kernel) v15728630 v15728631
theorem v3932157 : checked 21 3932157 = true := join 21 3932157 (by decide +kernel) v7864314 v7864315
theorem v1966078 : checked 20 1966078 = true := join 20 1966078 (by decide +kernel) v3932156 v3932157

end Erdos789
