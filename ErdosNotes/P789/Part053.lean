import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v30204 : checked 14 30204 = true := by decide +kernel
theorem v60410 : checked 15 60410 = true := by decide +kernel
theorem v120822 : checked 16 120822 = true := by decide +kernel
theorem v241646 : checked 17 241646 = true := by decide +kernel
theorem v483294 : checked 18 483294 = true := by decide +kernel
theorem v966590 : checked 19 966590 = true := by decide +kernel
theorem v1933182 : checked 20 1933182 = true := by decide +kernel
theorem v3866366 : checked 21 3866366 = true := by decide +kernel
theorem v7732734 : checked 22 7732734 = true := by decide +kernel
theorem v15465470 : checked 23 15465470 = true := by decide +kernel
theorem v30930942 : checked 24 30930942 = true := by decide +kernel
theorem v61861886 : checked 25 61861886 = true := by decide +kernel
theorem v123723774 : checked 26 123723774 = true := by decide +kernel
theorem v247447550 : checked 27 247447550 = true := by decide +kernel
theorem v494895102 : checked 28 494895102 = true := by decide +kernel
theorem v989790206 : checked 29 989790206 = true := by decide +kernel
theorem v1979580414 : checked 30 1979580414 = true := by decide +kernel
theorem v3959160830 : checked 31 3959160830 = true := by decide +kernel
theorem v3959160831 : checked 31 3959160831 = true := by decide +kernel
theorem v1979580415 : checked 30 1979580415 = true := join 30 1979580415 (by decide +kernel) v3959160830 v3959160831
theorem v989790207 : checked 29 989790207 = true := join 29 989790207 (by decide +kernel) v1979580414 v1979580415
theorem v494895103 : checked 28 494895103 = true := join 28 494895103 (by decide +kernel) v989790206 v989790207
theorem v247447551 : checked 27 247447551 = true := join 27 247447551 (by decide +kernel) v494895102 v494895103
theorem v123723775 : checked 26 123723775 = true := join 26 123723775 (by decide +kernel) v247447550 v247447551
theorem v61861887 : checked 25 61861887 = true := join 25 61861887 (by decide +kernel) v123723774 v123723775
theorem v30930943 : checked 24 30930943 = true := join 24 30930943 (by decide +kernel) v61861886 v61861887
theorem v15465471 : checked 23 15465471 = true := join 23 15465471 (by decide +kernel) v30930942 v30930943
theorem v7732735 : checked 22 7732735 = true := join 22 7732735 (by decide +kernel) v15465470 v15465471
theorem v3866367 : checked 21 3866367 = true := join 21 3866367 (by decide +kernel) v7732734 v7732735
theorem v1933183 : checked 20 1933183 = true := join 20 1933183 (by decide +kernel) v3866366 v3866367
theorem v966591 : checked 19 966591 = true := join 19 966591 (by decide +kernel) v1933182 v1933183
theorem v483295 : checked 18 483295 = true := join 18 483295 (by decide +kernel) v966590 v966591
theorem v241647 : checked 17 241647 = true := join 17 241647 (by decide +kernel) v483294 v483295
theorem v120823 : checked 16 120823 = true := join 16 120823 (by decide +kernel) v241646 v241647
theorem v60411 : checked 15 60411 = true := join 15 60411 (by decide +kernel) v120822 v120823
theorem v30205 : checked 14 30205 = true := join 14 30205 (by decide +kernel) v60410 v60411
theorem v15102 : checked 13 15102 = true := join 13 15102 (by decide +kernel) v30204 v30205
theorem v60412 : checked 15 60412 = true := by decide +kernel
theorem v120826 : checked 16 120826 = true := by decide +kernel
theorem v241654 : checked 17 241654 = true := by decide +kernel
theorem v483310 : checked 18 483310 = true := by decide +kernel
theorem v966622 : checked 19 966622 = true := by decide +kernel
theorem v1933246 : checked 20 1933246 = true := by decide +kernel
theorem v3866494 : checked 21 3866494 = true := by decide +kernel
theorem v7732990 : checked 22 7732990 = true := by decide +kernel
theorem v15465982 : checked 23 15465982 = true := by decide +kernel
theorem v30931966 : checked 24 30931966 = true := by decide +kernel
theorem v61863934 : checked 25 61863934 = true := by decide +kernel
theorem v123727870 : checked 26 123727870 = true := by decide +kernel
theorem v247455742 : checked 27 247455742 = true := by decide +kernel
theorem v247455743 : checked 27 247455743 = true := by decide +kernel
theorem v123727871 : checked 26 123727871 = true := join 26 123727871 (by decide +kernel) v247455742 v247455743
theorem v61863935 : checked 25 61863935 = true := join 25 61863935 (by decide +kernel) v123727870 v123727871
theorem v30931967 : checked 24 30931967 = true := join 24 30931967 (by decide +kernel) v61863934 v61863935
theorem v15465983 : checked 23 15465983 = true := join 23 15465983 (by decide +kernel) v30931966 v30931967
theorem v7732991 : checked 22 7732991 = true := join 22 7732991 (by decide +kernel) v15465982 v15465983
theorem v3866495 : checked 21 3866495 = true := join 21 3866495 (by decide +kernel) v7732990 v7732991
theorem v1933247 : checked 20 1933247 = true := join 20 1933247 (by decide +kernel) v3866494 v3866495
theorem v966623 : checked 19 966623 = true := join 19 966623 (by decide +kernel) v1933246 v1933247
theorem v483311 : checked 18 483311 = true := join 18 483311 (by decide +kernel) v966622 v966623
theorem v241655 : checked 17 241655 = true := join 17 241655 (by decide +kernel) v483310 v483311
theorem v120827 : checked 16 120827 = true := join 16 120827 (by decide +kernel) v241654 v241655
theorem v60413 : checked 15 60413 = true := join 15 60413 (by decide +kernel) v120826 v120827
theorem v30206 : checked 14 30206 = true := join 14 30206 (by decide +kernel) v60412 v60413
theorem v120828 : checked 16 120828 = true := by decide +kernel
theorem v241658 : checked 17 241658 = true := by decide +kernel
theorem v483318 : checked 18 483318 = true := by decide +kernel
theorem v966638 : checked 19 966638 = true := by decide +kernel
theorem v1933278 : checked 20 1933278 = true := by decide +kernel
theorem v3866558 : checked 21 3866558 = true := by decide +kernel
theorem v7733118 : checked 22 7733118 = true := by decide +kernel
theorem v15466238 : checked 23 15466238 = true := by decide +kernel
theorem v15466239 : checked 23 15466239 = true := by decide +kernel
theorem v7733119 : checked 22 7733119 = true := join 22 7733119 (by decide +kernel) v15466238 v15466239
theorem v3866559 : checked 21 3866559 = true := join 21 3866559 (by decide +kernel) v7733118 v7733119
theorem v1933279 : checked 20 1933279 = true := join 20 1933279 (by decide +kernel) v3866558 v3866559
theorem v966639 : checked 19 966639 = true := join 19 966639 (by decide +kernel) v1933278 v1933279
theorem v483319 : checked 18 483319 = true := join 18 483319 (by decide +kernel) v966638 v966639
theorem v241659 : checked 17 241659 = true := join 17 241659 (by decide +kernel) v483318 v483319
theorem v120829 : checked 16 120829 = true := join 16 120829 (by decide +kernel) v241658 v241659
theorem v60414 : checked 15 60414 = true := join 15 60414 (by decide +kernel) v120828 v120829
theorem v241660 : checked 17 241660 = true := by decide +kernel
theorem v483322 : checked 18 483322 = true := by decide +kernel
theorem v966646 : checked 19 966646 = true := by decide +kernel
theorem v1933294 : checked 20 1933294 = true := by decide +kernel
theorem v3866590 : checked 21 3866590 = true := by decide +kernel
theorem v7733182 : checked 22 7733182 = true := by decide +kernel
theorem v15466366 : checked 23 15466366 = true := by decide +kernel
theorem v30932734 : checked 24 30932734 = true := by decide +kernel
theorem v61865470 : checked 25 61865470 = true := by decide +kernel
theorem v123730942 : checked 26 123730942 = true := by decide +kernel
theorem v247461886 : checked 27 247461886 = true := by decide +kernel
theorem v494923774 : checked 28 494923774 = true := by decide +kernel
theorem v989847550 : checked 29 989847550 = true := by decide +kernel
theorem v989847551 : checked 29 989847551 = true := by decide +kernel
theorem v494923775 : checked 28 494923775 = true := join 28 494923775 (by decide +kernel) v989847550 v989847551
theorem v247461887 : checked 27 247461887 = true := join 27 247461887 (by decide +kernel) v494923774 v494923775
theorem v123730943 : checked 26 123730943 = true := join 26 123730943 (by decide +kernel) v247461886 v247461887
theorem v61865471 : checked 25 61865471 = true := join 25 61865471 (by decide +kernel) v123730942 v123730943
theorem v30932735 : checked 24 30932735 = true := join 24 30932735 (by decide +kernel) v61865470 v61865471
theorem v15466367 : checked 23 15466367 = true := join 23 15466367 (by decide +kernel) v30932734 v30932735
theorem v7733183 : checked 22 7733183 = true := join 22 7733183 (by decide +kernel) v15466366 v15466367
theorem v3866591 : checked 21 3866591 = true := join 21 3866591 (by decide +kernel) v7733182 v7733183
theorem v1933295 : checked 20 1933295 = true := join 20 1933295 (by decide +kernel) v3866590 v3866591
theorem v966647 : checked 19 966647 = true := join 19 966647 (by decide +kernel) v1933294 v1933295
theorem v483323 : checked 18 483323 = true := join 18 483323 (by decide +kernel) v966646 v966647
theorem v241661 : checked 17 241661 = true := join 17 241661 (by decide +kernel) v483322 v483323
theorem v120830 : checked 16 120830 = true := join 16 120830 (by decide +kernel) v241660 v241661
theorem v483324 : checked 18 483324 = true := by decide +kernel
theorem v966650 : checked 19 966650 = true := by decide +kernel
theorem v1933302 : checked 20 1933302 = true := by decide +kernel
theorem v3866606 : checked 21 3866606 = true := by decide +kernel
theorem v7733214 : checked 22 7733214 = true := by decide +kernel
theorem v15466430 : checked 23 15466430 = true := by decide +kernel
theorem v30932862 : checked 24 30932862 = true := by decide +kernel
theorem v61865726 : checked 25 61865726 = true := by decide +kernel
theorem v123731454 : checked 26 123731454 = true := by decide +kernel
theorem v247462910 : checked 27 247462910 = true := by decide +kernel
theorem v494925822 : checked 28 494925822 = true := by decide +kernel
theorem v494925823 : checked 28 494925823 = true := by decide +kernel
theorem v247462911 : checked 27 247462911 = true := join 27 247462911 (by decide +kernel) v494925822 v494925823
theorem v123731455 : checked 26 123731455 = true := join 26 123731455 (by decide +kernel) v247462910 v247462911
theorem v61865727 : checked 25 61865727 = true := join 25 61865727 (by decide +kernel) v123731454 v123731455
theorem v30932863 : checked 24 30932863 = true := join 24 30932863 (by decide +kernel) v61865726 v61865727
theorem v15466431 : checked 23 15466431 = true := join 23 15466431 (by decide +kernel) v30932862 v30932863
theorem v7733215 : checked 22 7733215 = true := join 22 7733215 (by decide +kernel) v15466430 v15466431
theorem v3866607 : checked 21 3866607 = true := join 21 3866607 (by decide +kernel) v7733214 v7733215
theorem v1933303 : checked 20 1933303 = true := join 20 1933303 (by decide +kernel) v3866606 v3866607
theorem v966651 : checked 19 966651 = true := join 19 966651 (by decide +kernel) v1933302 v1933303
theorem v483325 : checked 18 483325 = true := join 18 483325 (by decide +kernel) v966650 v966651
theorem v241662 : checked 17 241662 = true := join 17 241662 (by decide +kernel) v483324 v483325
theorem v966652 : checked 19 966652 = true := by decide +kernel
theorem v1933306 : checked 20 1933306 = true := by decide +kernel
theorem v3866614 : checked 21 3866614 = true := by decide +kernel
theorem v7733230 : checked 22 7733230 = true := by decide +kernel
theorem v15466462 : checked 23 15466462 = true := by decide +kernel
theorem v15466463 : checked 23 15466463 = true := by decide +kernel
theorem v7733231 : checked 22 7733231 = true := join 22 7733231 (by decide +kernel) v15466462 v15466463
theorem v3866615 : checked 21 3866615 = true := join 21 3866615 (by decide +kernel) v7733230 v7733231
theorem v1933307 : checked 20 1933307 = true := join 20 1933307 (by decide +kernel) v3866614 v3866615
theorem v966653 : checked 19 966653 = true := join 19 966653 (by decide +kernel) v1933306 v1933307
theorem v483326 : checked 18 483326 = true := join 18 483326 (by decide +kernel) v966652 v966653
theorem v1933308 : checked 20 1933308 = true := by decide +kernel
theorem v3866618 : checked 21 3866618 = true := by decide +kernel
theorem v7733238 : checked 22 7733238 = true := by decide +kernel
theorem v15466478 : checked 23 15466478 = true := by decide +kernel
theorem v30932958 : checked 24 30932958 = true := by decide +kernel
theorem v61865918 : checked 25 61865918 = true := by decide +kernel
theorem v123731838 : checked 26 123731838 = true := by decide +kernel
theorem v247463678 : checked 27 247463678 = true := by decide +kernel
theorem v494927358 : checked 28 494927358 = true := by decide +kernel
theorem v494927359 : checked 28 494927359 = true := by decide +kernel
theorem v247463679 : checked 27 247463679 = true := join 27 247463679 (by decide +kernel) v494927358 v494927359
theorem v123731839 : checked 26 123731839 = true := join 26 123731839 (by decide +kernel) v247463678 v247463679
theorem v61865919 : checked 25 61865919 = true := join 25 61865919 (by decide +kernel) v123731838 v123731839
theorem v30932959 : checked 24 30932959 = true := join 24 30932959 (by decide +kernel) v61865918 v61865919
theorem v15466479 : checked 23 15466479 = true := join 23 15466479 (by decide +kernel) v30932958 v30932959
theorem v7733239 : checked 22 7733239 = true := join 22 7733239 (by decide +kernel) v15466478 v15466479
theorem v3866619 : checked 21 3866619 = true := join 21 3866619 (by decide +kernel) v7733238 v7733239
theorem v1933309 : checked 20 1933309 = true := join 20 1933309 (by decide +kernel) v3866618 v3866619
theorem v966654 : checked 19 966654 = true := join 19 966654 (by decide +kernel) v1933308 v1933309
theorem v3866620 : checked 21 3866620 = true := by decide +kernel
theorem v7733242 : checked 22 7733242 = true := by decide +kernel
theorem v15466486 : checked 23 15466486 = true := by decide +kernel
theorem v15466487 : checked 23 15466487 = true := by decide +kernel
theorem v7733243 : checked 22 7733243 = true := join 22 7733243 (by decide +kernel) v15466486 v15466487
theorem v3866621 : checked 21 3866621 = true := join 21 3866621 (by decide +kernel) v7733242 v7733243
theorem v1933310 : checked 20 1933310 = true := join 20 1933310 (by decide +kernel) v3866620 v3866621
theorem v7733244 : checked 22 7733244 = true := by decide +kernel
theorem v15466490 : checked 23 15466490 = true := by decide +kernel
theorem v30932982 : checked 24 30932982 = true := by decide +kernel
theorem v30932983 : checked 24 30932983 = true := by decide +kernel
theorem v15466491 : checked 23 15466491 = true := join 23 15466491 (by decide +kernel) v30932982 v30932983
theorem v7733245 : checked 22 7733245 = true := join 22 7733245 (by decide +kernel) v15466490 v15466491
theorem v3866622 : checked 21 3866622 = true := join 21 3866622 (by decide +kernel) v7733244 v7733245
theorem v15466492 : checked 23 15466492 = true := by decide +kernel
theorem v30932986 : checked 24 30932986 = true := by decide +kernel
theorem v61865974 : checked 25 61865974 = true := by decide +kernel
theorem v61865975 : checked 25 61865975 = true := by decide +kernel
theorem v30932987 : checked 24 30932987 = true := join 24 30932987 (by decide +kernel) v61865974 v61865975
theorem v15466493 : checked 23 15466493 = true := join 23 15466493 (by decide +kernel) v30932986 v30932987
theorem v7733246 : checked 22 7733246 = true := join 22 7733246 (by decide +kernel) v15466492 v15466493
theorem v30932988 : checked 24 30932988 = true := by decide +kernel
theorem v61865978 : checked 25 61865978 = true := by decide +kernel
theorem v123731958 : checked 26 123731958 = true := by decide +kernel
theorem v247463918 : checked 27 247463918 = true := by decide +kernel
theorem v494927838 : checked 28 494927838 = true := by decide +kernel
theorem v494927839 : checked 28 494927839 = true := by decide +kernel
theorem v247463919 : checked 27 247463919 = true := join 27 247463919 (by decide +kernel) v494927838 v494927839
theorem v123731959 : checked 26 123731959 = true := join 26 123731959 (by decide +kernel) v247463918 v247463919
theorem v61865979 : checked 25 61865979 = true := join 25 61865979 (by decide +kernel) v123731958 v123731959
theorem v30932989 : checked 24 30932989 = true := join 24 30932989 (by decide +kernel) v61865978 v61865979
theorem v15466494 : checked 23 15466494 = true := join 23 15466494 (by decide +kernel) v30932988 v30932989
theorem v30932990 : checked 24 30932990 = true := by decide +kernel
theorem v61865982 : checked 25 61865982 = true := by decide +kernel
theorem v247463932 : checked 27 247463932 = true := by decide +kernel
theorem v494927866 : checked 28 494927866 = true := by decide +kernel
theorem v494927867 : checked 28 494927867 = true := by decide +kernel
theorem v247463933 : checked 27 247463933 = true := join 27 247463933 (by decide +kernel) v494927866 v494927867
theorem v123731966 : checked 26 123731966 = true := join 26 123731966 (by decide +kernel) v247463932 v247463933
theorem v247463934 : checked 27 247463934 = true := by decide +kernel
theorem v494927870 : checked 28 494927870 = true := by decide +kernel
theorem v989855742 : checked 29 989855742 = true := by decide +kernel
theorem v1979711486 : checked 30 1979711486 = true := by decide +kernel
theorem v3959422974 : checked 31 3959422974 = true := by decide +kernel
theorem v7918845950 : checked 32 7918845950 = true := by decide +kernel
theorem v15837691902 : checked 33 15837691902 = true := by decide +kernel
theorem v31675383806 : checked 34 31675383806 = true := by decide +kernel
theorem v63350767614 : checked 35 63350767614 = true := by decide +kernel
theorem v126701535230 : checked 36 126701535230 = true := by decide +kernel
theorem v253403070462 : checked 37 253403070462 = true := by decide +kernel
theorem v506806140926 : checked 38 506806140926 = true := by decide +kernel
theorem v1013612281854 : checked 39 1013612281854 = true := by decide +kernel
theorem v2027224563710 : checked 40 2027224563710 = true := by decide +kernel
theorem v4054449127422 : checked 41 4054449127422 = true := by decide +kernel
theorem v8108898254846 : checked 42 8108898254846 = true := by decide +kernel
theorem v16217796509694 : checked 43 16217796509694 = true := by decide +kernel
theorem v32435593019390 : checked 44 32435593019390 = true := by decide +kernel
theorem v64871186038782 : checked 45 64871186038782 = true := by decide +kernel
theorem v129742372077566 : checked 46 129742372077566 = true := by decide +kernel
theorem v259484744155134 : checked 47 259484744155134 = true := by decide +kernel
theorem v259484744155135 : checked 47 259484744155135 = true := by decide +kernel
theorem v129742372077567 : checked 46 129742372077567 = true := join 46 129742372077567 (by decide +kernel) v259484744155134 v259484744155135
theorem v64871186038783 : checked 45 64871186038783 = true := join 45 64871186038783 (by decide +kernel) v129742372077566 v129742372077567
theorem v32435593019391 : checked 44 32435593019391 = true := join 44 32435593019391 (by decide +kernel) v64871186038782 v64871186038783
theorem v16217796509695 : checked 43 16217796509695 = true := join 43 16217796509695 (by decide +kernel) v32435593019390 v32435593019391
theorem v8108898254847 : checked 42 8108898254847 = true := join 42 8108898254847 (by decide +kernel) v16217796509694 v16217796509695
theorem v4054449127423 : checked 41 4054449127423 = true := join 41 4054449127423 (by decide +kernel) v8108898254846 v8108898254847
theorem v2027224563711 : checked 40 2027224563711 = true := join 40 2027224563711 (by decide +kernel) v4054449127422 v4054449127423
theorem v1013612281855 : checked 39 1013612281855 = true := join 39 1013612281855 (by decide +kernel) v2027224563710 v2027224563711
theorem v506806140927 : checked 38 506806140927 = true := join 38 506806140927 (by decide +kernel) v1013612281854 v1013612281855
theorem v253403070463 : checked 37 253403070463 = true := join 37 253403070463 (by decide +kernel) v506806140926 v506806140927
theorem v126701535231 : checked 36 126701535231 = true := join 36 126701535231 (by decide +kernel) v253403070462 v253403070463
theorem v63350767615 : checked 35 63350767615 = true := join 35 63350767615 (by decide +kernel) v126701535230 v126701535231
theorem v31675383807 : checked 34 31675383807 = true := join 34 31675383807 (by decide +kernel) v63350767614 v63350767615
theorem v15837691903 : checked 33 15837691903 = true := join 33 15837691903 (by decide +kernel) v31675383806 v31675383807
theorem v7918845951 : checked 32 7918845951 = true := join 32 7918845951 (by decide +kernel) v15837691902 v15837691903
theorem v3959422975 : checked 31 3959422975 = true := join 31 3959422975 (by decide +kernel) v7918845950 v7918845951
theorem v1979711487 : checked 30 1979711487 = true := join 30 1979711487 (by decide +kernel) v3959422974 v3959422975
theorem v989855743 : checked 29 989855743 = true := join 29 989855743 (by decide +kernel) v1979711486 v1979711487
theorem v494927871 : checked 28 494927871 = true := join 28 494927871 (by decide +kernel) v989855742 v989855743
theorem v247463935 : checked 27 247463935 = true := join 27 247463935 (by decide +kernel) v494927870 v494927871
theorem v123731967 : checked 26 123731967 = true := join 26 123731967 (by decide +kernel) v247463934 v247463935
theorem v61865983 : checked 25 61865983 = true := join 25 61865983 (by decide +kernel) v123731966 v123731967
theorem v30932991 : checked 24 30932991 = true := join 24 30932991 (by decide +kernel) v61865982 v61865983
theorem v15466495 : checked 23 15466495 = true := join 23 15466495 (by decide +kernel) v30932990 v30932991
theorem v7733247 : checked 22 7733247 = true := join 22 7733247 (by decide +kernel) v15466494 v15466495
theorem v3866623 : checked 21 3866623 = true := join 21 3866623 (by decide +kernel) v7733246 v7733247
theorem v1933311 : checked 20 1933311 = true := join 20 1933311 (by decide +kernel) v3866622 v3866623
theorem v966655 : checked 19 966655 = true := join 19 966655 (by decide +kernel) v1933310 v1933311
theorem v483327 : checked 18 483327 = true := join 18 483327 (by decide +kernel) v966654 v966655
theorem v241663 : checked 17 241663 = true := join 17 241663 (by decide +kernel) v483326 v483327
theorem v120831 : checked 16 120831 = true := join 16 120831 (by decide +kernel) v241662 v241663
theorem v60415 : checked 15 60415 = true := join 15 60415 (by decide +kernel) v120830 v120831
theorem v30207 : checked 14 30207 = true := join 14 30207 (by decide +kernel) v60414 v60415
theorem v15103 : checked 13 15103 = true := join 13 15103 (by decide +kernel) v30206 v30207
theorem v7551 : checked 12 7551 = true := join 12 7551 (by decide +kernel) v15102 v15103
theorem v472 : checked 8 472 = true := by decide +kernel
theorem v946 : checked 9 946 = true := by decide +kernel
theorem v1894 : checked 10 1894 = true := by decide +kernel
theorem v3790 : checked 11 3790 = true := by decide +kernel
theorem v7582 : checked 12 7582 = true := by decide +kernel
theorem v15166 : checked 13 15166 = true := by decide +kernel
theorem v30334 : checked 14 30334 = true := by decide +kernel
theorem v60670 : checked 15 60670 = true := by decide +kernel
theorem v121342 : checked 16 121342 = true := by decide +kernel
theorem v242686 : checked 17 242686 = true := by decide +kernel
theorem v485374 : checked 18 485374 = true := by decide +kernel
theorem v970750 : checked 19 970750 = true := by decide +kernel
theorem v1941502 : checked 20 1941502 = true := by decide +kernel
theorem v3883006 : checked 21 3883006 = true := by decide +kernel
theorem v7766014 : checked 22 7766014 = true := by decide +kernel
theorem v15532030 : checked 23 15532030 = true := by decide +kernel
theorem v15532031 : checked 23 15532031 = true := by decide +kernel
theorem v7766015 : checked 22 7766015 = true := join 22 7766015 (by decide +kernel) v15532030 v15532031
theorem v3883007 : checked 21 3883007 = true := join 21 3883007 (by decide +kernel) v7766014 v7766015
theorem v1941503 : checked 20 1941503 = true := join 20 1941503 (by decide +kernel) v3883006 v3883007
theorem v970751 : checked 19 970751 = true := join 19 970751 (by decide +kernel) v1941502 v1941503
theorem v485375 : checked 18 485375 = true := join 18 485375 (by decide +kernel) v970750 v970751
theorem v242687 : checked 17 242687 = true := join 17 242687 (by decide +kernel) v485374 v485375
theorem v121343 : checked 16 121343 = true := join 16 121343 (by decide +kernel) v242686 v242687
theorem v60671 : checked 15 60671 = true := join 15 60671 (by decide +kernel) v121342 v121343
theorem v30335 : checked 14 30335 = true := join 14 30335 (by decide +kernel) v60670 v60671
theorem v15167 : checked 13 15167 = true := join 13 15167 (by decide +kernel) v30334 v30335
theorem v7583 : checked 12 7583 = true := join 12 7583 (by decide +kernel) v15166 v15167
theorem v3791 : checked 11 3791 = true := join 11 3791 (by decide +kernel) v7582 v7583
theorem v1895 : checked 10 1895 = true := join 10 1895 (by decide +kernel) v3790 v3791
theorem v947 : checked 9 947 = true := join 9 947 (by decide +kernel) v1894 v1895
theorem v473 : checked 8 473 = true := join 8 473 (by decide +kernel) v946 v947
theorem v236 : checked 7 236 = true := join 7 236 (by decide +kernel) v472 v473
theorem v948 : checked 9 948 = true := by decide +kernel
theorem v1898 : checked 10 1898 = true := by decide +kernel
theorem v3798 : checked 11 3798 = true := by decide +kernel
theorem v7598 : checked 12 7598 = true := by decide +kernel
theorem v15198 : checked 13 15198 = true := by decide +kernel
theorem v30398 : checked 14 30398 = true := by decide +kernel
theorem v60798 : checked 15 60798 = true := by decide +kernel
theorem v121598 : checked 16 121598 = true := by decide +kernel
theorem v243198 : checked 17 243198 = true := by decide +kernel
theorem v486398 : checked 18 486398 = true := by decide +kernel
theorem v972798 : checked 19 972798 = true := by decide +kernel
theorem v1945598 : checked 20 1945598 = true := by decide +kernel
theorem v3891198 : checked 21 3891198 = true := by decide +kernel
theorem v3891199 : checked 21 3891199 = true := by decide +kernel
theorem v1945599 : checked 20 1945599 = true := join 20 1945599 (by decide +kernel) v3891198 v3891199
theorem v972799 : checked 19 972799 = true := join 19 972799 (by decide +kernel) v1945598 v1945599
theorem v486399 : checked 18 486399 = true := join 18 486399 (by decide +kernel) v972798 v972799
theorem v243199 : checked 17 243199 = true := join 17 243199 (by decide +kernel) v486398 v486399
theorem v121599 : checked 16 121599 = true := join 16 121599 (by decide +kernel) v243198 v243199
theorem v60799 : checked 15 60799 = true := join 15 60799 (by decide +kernel) v121598 v121599
theorem v30399 : checked 14 30399 = true := join 14 30399 (by decide +kernel) v60798 v60799
theorem v15199 : checked 13 15199 = true := join 13 15199 (by decide +kernel) v30398 v30399
theorem v7599 : checked 12 7599 = true := join 12 7599 (by decide +kernel) v15198 v15199
theorem v3799 : checked 11 3799 = true := join 11 3799 (by decide +kernel) v7598 v7599
theorem v1899 : checked 10 1899 = true := join 10 1899 (by decide +kernel) v3798 v3799
theorem v949 : checked 9 949 = true := join 9 949 (by decide +kernel) v1898 v1899
theorem v474 : checked 8 474 = true := join 8 474 (by decide +kernel) v948 v949
theorem v1900 : checked 10 1900 = true := by decide +kernel
theorem v3802 : checked 11 3802 = true := by decide +kernel
theorem v7606 : checked 12 7606 = true := by decide +kernel
theorem v15214 : checked 13 15214 = true := by decide +kernel
theorem v30430 : checked 14 30430 = true := by decide +kernel
theorem v60862 : checked 15 60862 = true := by decide +kernel
theorem v121726 : checked 16 121726 = true := by decide +kernel
theorem v243454 : checked 17 243454 = true := by decide +kernel
theorem v486910 : checked 18 486910 = true := by decide +kernel
theorem v973822 : checked 19 973822 = true := by decide +kernel
theorem v1947646 : checked 20 1947646 = true := by decide +kernel
theorem v3895294 : checked 21 3895294 = true := by decide +kernel
theorem v7790590 : checked 22 7790590 = true := by decide +kernel
theorem v7790591 : checked 22 7790591 = true := by decide +kernel
theorem v3895295 : checked 21 3895295 = true := join 21 3895295 (by decide +kernel) v7790590 v7790591
theorem v1947647 : checked 20 1947647 = true := join 20 1947647 (by decide +kernel) v3895294 v3895295
theorem v973823 : checked 19 973823 = true := join 19 973823 (by decide +kernel) v1947646 v1947647
theorem v486911 : checked 18 486911 = true := join 18 486911 (by decide +kernel) v973822 v973823
theorem v243455 : checked 17 243455 = true := join 17 243455 (by decide +kernel) v486910 v486911
theorem v121727 : checked 16 121727 = true := join 16 121727 (by decide +kernel) v243454 v243455
theorem v60863 : checked 15 60863 = true := join 15 60863 (by decide +kernel) v121726 v121727
theorem v30431 : checked 14 30431 = true := join 14 30431 (by decide +kernel) v60862 v60863
theorem v15215 : checked 13 15215 = true := join 13 15215 (by decide +kernel) v30430 v30431
theorem v7607 : checked 12 7607 = true := join 12 7607 (by decide +kernel) v15214 v15215
theorem v3803 : checked 11 3803 = true := join 11 3803 (by decide +kernel) v7606 v7607
theorem v1901 : checked 10 1901 = true := join 10 1901 (by decide +kernel) v3802 v3803
theorem v950 : checked 9 950 = true := join 9 950 (by decide +kernel) v1900 v1901

end Erdos789
