import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v7900 : checked 12 7900 = true := by decide +kernel
theorem v15802 : checked 13 15802 = true := by decide +kernel
theorem v31606 : checked 14 31606 = true := by decide +kernel
theorem v63214 : checked 15 63214 = true := by decide +kernel
theorem v126430 : checked 16 126430 = true := by decide +kernel
theorem v252862 : checked 17 252862 = true := by decide +kernel
theorem v505726 : checked 18 505726 = true := by decide +kernel
theorem v1011454 : checked 19 1011454 = true := by decide +kernel
theorem v2022910 : checked 20 2022910 = true := by decide +kernel
theorem v4045822 : checked 21 4045822 = true := by decide +kernel
theorem v8091646 : checked 22 8091646 = true := by decide +kernel
theorem v16183294 : checked 23 16183294 = true := by decide +kernel
theorem v32366590 : checked 24 32366590 = true := by decide +kernel
theorem v64733182 : checked 25 64733182 = true := by decide +kernel
theorem v129466366 : checked 26 129466366 = true := by decide +kernel
theorem v258932734 : checked 27 258932734 = true := by decide +kernel
theorem v517865470 : checked 28 517865470 = true := by decide +kernel
theorem v1035730942 : checked 29 1035730942 = true := by decide +kernel
theorem v2071461886 : checked 30 2071461886 = true := by decide +kernel
theorem v4142923774 : checked 31 4142923774 = true := by decide +kernel
theorem v8285847550 : checked 32 8285847550 = true := by decide +kernel
theorem v8285847551 : checked 32 8285847551 = true := by decide +kernel
theorem v4142923775 : checked 31 4142923775 = true := join 31 4142923775 (by decide +kernel) v8285847550 v8285847551
theorem v2071461887 : checked 30 2071461887 = true := join 30 2071461887 (by decide +kernel) v4142923774 v4142923775
theorem v1035730943 : checked 29 1035730943 = true := join 29 1035730943 (by decide +kernel) v2071461886 v2071461887
theorem v517865471 : checked 28 517865471 = true := join 28 517865471 (by decide +kernel) v1035730942 v1035730943
theorem v258932735 : checked 27 258932735 = true := join 27 258932735 (by decide +kernel) v517865470 v517865471
theorem v129466367 : checked 26 129466367 = true := join 26 129466367 (by decide +kernel) v258932734 v258932735
theorem v64733183 : checked 25 64733183 = true := join 25 64733183 (by decide +kernel) v129466366 v129466367
theorem v32366591 : checked 24 32366591 = true := join 24 32366591 (by decide +kernel) v64733182 v64733183
theorem v16183295 : checked 23 16183295 = true := join 23 16183295 (by decide +kernel) v32366590 v32366591
theorem v8091647 : checked 22 8091647 = true := join 22 8091647 (by decide +kernel) v16183294 v16183295
theorem v4045823 : checked 21 4045823 = true := join 21 4045823 (by decide +kernel) v8091646 v8091647
theorem v2022911 : checked 20 2022911 = true := join 20 2022911 (by decide +kernel) v4045822 v4045823
theorem v1011455 : checked 19 1011455 = true := join 19 1011455 (by decide +kernel) v2022910 v2022911
theorem v505727 : checked 18 505727 = true := join 18 505727 (by decide +kernel) v1011454 v1011455
theorem v252863 : checked 17 252863 = true := join 17 252863 (by decide +kernel) v505726 v505727
theorem v126431 : checked 16 126431 = true := join 16 126431 (by decide +kernel) v252862 v252863
theorem v63215 : checked 15 63215 = true := join 15 63215 (by decide +kernel) v126430 v126431
theorem v31607 : checked 14 31607 = true := join 14 31607 (by decide +kernel) v63214 v63215
theorem v15803 : checked 13 15803 = true := join 13 15803 (by decide +kernel) v31606 v31607
theorem v7901 : checked 12 7901 = true := join 12 7901 (by decide +kernel) v15802 v15803
theorem v3950 : checked 11 3950 = true := join 11 3950 (by decide +kernel) v7900 v7901
theorem v15804 : checked 13 15804 = true := by decide +kernel
theorem v31610 : checked 14 31610 = true := by decide +kernel
theorem v63222 : checked 15 63222 = true := by decide +kernel
theorem v126446 : checked 16 126446 = true := by decide +kernel
theorem v252894 : checked 17 252894 = true := by decide +kernel
theorem v505790 : checked 18 505790 = true := by decide +kernel
theorem v1011582 : checked 19 1011582 = true := by decide +kernel
theorem v2023166 : checked 20 2023166 = true := by decide +kernel
theorem v2023167 : checked 20 2023167 = true := by decide +kernel
theorem v1011583 : checked 19 1011583 = true := join 19 1011583 (by decide +kernel) v2023166 v2023167
theorem v505791 : checked 18 505791 = true := join 18 505791 (by decide +kernel) v1011582 v1011583
theorem v252895 : checked 17 252895 = true := join 17 252895 (by decide +kernel) v505790 v505791
theorem v126447 : checked 16 126447 = true := join 16 126447 (by decide +kernel) v252894 v252895
theorem v63223 : checked 15 63223 = true := join 15 63223 (by decide +kernel) v126446 v126447
theorem v31611 : checked 14 31611 = true := join 14 31611 (by decide +kernel) v63222 v63223
theorem v15805 : checked 13 15805 = true := join 13 15805 (by decide +kernel) v31610 v31611
theorem v7902 : checked 12 7902 = true := join 12 7902 (by decide +kernel) v15804 v15805
theorem v31612 : checked 14 31612 = true := by decide +kernel
theorem v63226 : checked 15 63226 = true := by decide +kernel
theorem v126454 : checked 16 126454 = true := by decide +kernel
theorem v252910 : checked 17 252910 = true := by decide +kernel
theorem v505822 : checked 18 505822 = true := by decide +kernel
theorem v1011646 : checked 19 1011646 = true := by decide +kernel
theorem v2023294 : checked 20 2023294 = true := by decide +kernel
theorem v4046590 : checked 21 4046590 = true := by decide +kernel
theorem v8093182 : checked 22 8093182 = true := by decide +kernel
theorem v16186366 : checked 23 16186366 = true := by decide +kernel
theorem v32372734 : checked 24 32372734 = true := by decide +kernel
theorem v32372735 : checked 24 32372735 = true := by decide +kernel
theorem v16186367 : checked 23 16186367 = true := join 23 16186367 (by decide +kernel) v32372734 v32372735
theorem v8093183 : checked 22 8093183 = true := join 22 8093183 (by decide +kernel) v16186366 v16186367
theorem v4046591 : checked 21 4046591 = true := join 21 4046591 (by decide +kernel) v8093182 v8093183
theorem v2023295 : checked 20 2023295 = true := join 20 2023295 (by decide +kernel) v4046590 v4046591
theorem v1011647 : checked 19 1011647 = true := join 19 1011647 (by decide +kernel) v2023294 v2023295
theorem v505823 : checked 18 505823 = true := join 18 505823 (by decide +kernel) v1011646 v1011647
theorem v252911 : checked 17 252911 = true := join 17 252911 (by decide +kernel) v505822 v505823
theorem v126455 : checked 16 126455 = true := join 16 126455 (by decide +kernel) v252910 v252911
theorem v63227 : checked 15 63227 = true := join 15 63227 (by decide +kernel) v126454 v126455
theorem v31613 : checked 14 31613 = true := join 14 31613 (by decide +kernel) v63226 v63227
theorem v15806 : checked 13 15806 = true := join 13 15806 (by decide +kernel) v31612 v31613
theorem v63228 : checked 15 63228 = true := by decide +kernel
theorem v126458 : checked 16 126458 = true := by decide +kernel
theorem v252918 : checked 17 252918 = true := by decide +kernel
theorem v505838 : checked 18 505838 = true := by decide +kernel
theorem v1011678 : checked 19 1011678 = true := by decide +kernel
theorem v2023358 : checked 20 2023358 = true := by decide +kernel
theorem v4046718 : checked 21 4046718 = true := by decide +kernel
theorem v8093438 : checked 22 8093438 = true := by decide +kernel
theorem v16186878 : checked 23 16186878 = true := by decide +kernel
theorem v32373758 : checked 24 32373758 = true := by decide +kernel
theorem v64747518 : checked 25 64747518 = true := by decide +kernel
theorem v129495038 : checked 26 129495038 = true := by decide +kernel
theorem v129495039 : checked 26 129495039 = true := by decide +kernel
theorem v64747519 : checked 25 64747519 = true := join 25 64747519 (by decide +kernel) v129495038 v129495039
theorem v32373759 : checked 24 32373759 = true := join 24 32373759 (by decide +kernel) v64747518 v64747519
theorem v16186879 : checked 23 16186879 = true := join 23 16186879 (by decide +kernel) v32373758 v32373759
theorem v8093439 : checked 22 8093439 = true := join 22 8093439 (by decide +kernel) v16186878 v16186879
theorem v4046719 : checked 21 4046719 = true := join 21 4046719 (by decide +kernel) v8093438 v8093439
theorem v2023359 : checked 20 2023359 = true := join 20 2023359 (by decide +kernel) v4046718 v4046719
theorem v1011679 : checked 19 1011679 = true := join 19 1011679 (by decide +kernel) v2023358 v2023359
theorem v505839 : checked 18 505839 = true := join 18 505839 (by decide +kernel) v1011678 v1011679
theorem v252919 : checked 17 252919 = true := join 17 252919 (by decide +kernel) v505838 v505839
theorem v126459 : checked 16 126459 = true := join 16 126459 (by decide +kernel) v252918 v252919
theorem v63229 : checked 15 63229 = true := join 15 63229 (by decide +kernel) v126458 v126459
theorem v31614 : checked 14 31614 = true := join 14 31614 (by decide +kernel) v63228 v63229
theorem v126460 : checked 16 126460 = true := by decide +kernel
theorem v252922 : checked 17 252922 = true := by decide +kernel
theorem v505846 : checked 18 505846 = true := by decide +kernel
theorem v1011694 : checked 19 1011694 = true := by decide +kernel
theorem v2023390 : checked 20 2023390 = true := by decide +kernel
theorem v4046782 : checked 21 4046782 = true := by decide +kernel
theorem v8093566 : checked 22 8093566 = true := by decide +kernel
theorem v16187134 : checked 23 16187134 = true := by decide +kernel
theorem v32374270 : checked 24 32374270 = true := by decide +kernel
theorem v64748542 : checked 25 64748542 = true := by decide +kernel
theorem v129497086 : checked 26 129497086 = true := by decide +kernel
theorem v258994174 : checked 27 258994174 = true := by decide +kernel
theorem v517988350 : checked 28 517988350 = true := by decide +kernel
theorem v1035976702 : checked 29 1035976702 = true := by decide +kernel
theorem v1035976703 : checked 29 1035976703 = true := by decide +kernel
theorem v517988351 : checked 28 517988351 = true := join 28 517988351 (by decide +kernel) v1035976702 v1035976703
theorem v258994175 : checked 27 258994175 = true := join 27 258994175 (by decide +kernel) v517988350 v517988351
theorem v129497087 : checked 26 129497087 = true := join 26 129497087 (by decide +kernel) v258994174 v258994175
theorem v64748543 : checked 25 64748543 = true := join 25 64748543 (by decide +kernel) v129497086 v129497087
theorem v32374271 : checked 24 32374271 = true := join 24 32374271 (by decide +kernel) v64748542 v64748543
theorem v16187135 : checked 23 16187135 = true := join 23 16187135 (by decide +kernel) v32374270 v32374271
theorem v8093567 : checked 22 8093567 = true := join 22 8093567 (by decide +kernel) v16187134 v16187135
theorem v4046783 : checked 21 4046783 = true := join 21 4046783 (by decide +kernel) v8093566 v8093567
theorem v2023391 : checked 20 2023391 = true := join 20 2023391 (by decide +kernel) v4046782 v4046783
theorem v1011695 : checked 19 1011695 = true := join 19 1011695 (by decide +kernel) v2023390 v2023391
theorem v505847 : checked 18 505847 = true := join 18 505847 (by decide +kernel) v1011694 v1011695
theorem v252923 : checked 17 252923 = true := join 17 252923 (by decide +kernel) v505846 v505847
theorem v126461 : checked 16 126461 = true := join 16 126461 (by decide +kernel) v252922 v252923
theorem v63230 : checked 15 63230 = true := join 15 63230 (by decide +kernel) v126460 v126461
theorem v252924 : checked 17 252924 = true := by decide +kernel
theorem v505850 : checked 18 505850 = true := by decide +kernel
theorem v1011702 : checked 19 1011702 = true := by decide +kernel
theorem v2023406 : checked 20 2023406 = true := by decide +kernel
theorem v4046814 : checked 21 4046814 = true := by decide +kernel
theorem v8093630 : checked 22 8093630 = true := by decide +kernel
theorem v8093631 : checked 22 8093631 = true := by decide +kernel
theorem v4046815 : checked 21 4046815 = true := join 21 4046815 (by decide +kernel) v8093630 v8093631
theorem v2023407 : checked 20 2023407 = true := join 20 2023407 (by decide +kernel) v4046814 v4046815
theorem v1011703 : checked 19 1011703 = true := join 19 1011703 (by decide +kernel) v2023406 v2023407
theorem v505851 : checked 18 505851 = true := join 18 505851 (by decide +kernel) v1011702 v1011703
theorem v252925 : checked 17 252925 = true := join 17 252925 (by decide +kernel) v505850 v505851
theorem v126462 : checked 16 126462 = true := join 16 126462 (by decide +kernel) v252924 v252925
theorem v505852 : checked 18 505852 = true := by decide +kernel
theorem v1011706 : checked 19 1011706 = true := by decide +kernel
theorem v2023414 : checked 20 2023414 = true := by decide +kernel
theorem v4046830 : checked 21 4046830 = true := by decide +kernel
theorem v8093662 : checked 22 8093662 = true := by decide +kernel
theorem v16187326 : checked 23 16187326 = true := by decide +kernel
theorem v32374654 : checked 24 32374654 = true := by decide +kernel
theorem v64749310 : checked 25 64749310 = true := by decide +kernel
theorem v129498622 : checked 26 129498622 = true := by decide +kernel
theorem v258997246 : checked 27 258997246 = true := by decide +kernel
theorem v517994494 : checked 28 517994494 = true := by decide +kernel
theorem v1035988990 : checked 29 1035988990 = true := by decide +kernel
theorem v2071977982 : checked 30 2071977982 = true := by decide +kernel
theorem v4143955966 : checked 31 4143955966 = true := by decide +kernel
theorem v8287911934 : checked 32 8287911934 = true := by decide +kernel
theorem v8287911935 : checked 32 8287911935 = true := by decide +kernel
theorem v4143955967 : checked 31 4143955967 = true := join 31 4143955967 (by decide +kernel) v8287911934 v8287911935
theorem v2071977983 : checked 30 2071977983 = true := join 30 2071977983 (by decide +kernel) v4143955966 v4143955967
theorem v1035988991 : checked 29 1035988991 = true := join 29 1035988991 (by decide +kernel) v2071977982 v2071977983
theorem v517994495 : checked 28 517994495 = true := join 28 517994495 (by decide +kernel) v1035988990 v1035988991
theorem v258997247 : checked 27 258997247 = true := join 27 258997247 (by decide +kernel) v517994494 v517994495
theorem v129498623 : checked 26 129498623 = true := join 26 129498623 (by decide +kernel) v258997246 v258997247
theorem v64749311 : checked 25 64749311 = true := join 25 64749311 (by decide +kernel) v129498622 v129498623
theorem v32374655 : checked 24 32374655 = true := join 24 32374655 (by decide +kernel) v64749310 v64749311
theorem v16187327 : checked 23 16187327 = true := join 23 16187327 (by decide +kernel) v32374654 v32374655
theorem v8093663 : checked 22 8093663 = true := join 22 8093663 (by decide +kernel) v16187326 v16187327
theorem v4046831 : checked 21 4046831 = true := join 21 4046831 (by decide +kernel) v8093662 v8093663
theorem v2023415 : checked 20 2023415 = true := join 20 2023415 (by decide +kernel) v4046830 v4046831
theorem v1011707 : checked 19 1011707 = true := join 19 1011707 (by decide +kernel) v2023414 v2023415
theorem v505853 : checked 18 505853 = true := join 18 505853 (by decide +kernel) v1011706 v1011707
theorem v252926 : checked 17 252926 = true := join 17 252926 (by decide +kernel) v505852 v505853
theorem v1011708 : checked 19 1011708 = true := by decide +kernel
theorem v2023418 : checked 20 2023418 = true := by decide +kernel
theorem v4046838 : checked 21 4046838 = true := by decide +kernel
theorem v8093678 : checked 22 8093678 = true := by decide +kernel
theorem v8093679 : checked 22 8093679 = true := by decide +kernel
theorem v4046839 : checked 21 4046839 = true := join 21 4046839 (by decide +kernel) v8093678 v8093679
theorem v2023419 : checked 20 2023419 = true := join 20 2023419 (by decide +kernel) v4046838 v4046839
theorem v1011709 : checked 19 1011709 = true := join 19 1011709 (by decide +kernel) v2023418 v2023419
theorem v505854 : checked 18 505854 = true := join 18 505854 (by decide +kernel) v1011708 v1011709
theorem v2023420 : checked 20 2023420 = true := by decide +kernel
theorem v4046842 : checked 21 4046842 = true := by decide +kernel
theorem v8093686 : checked 22 8093686 = true := by decide +kernel
theorem v16187374 : checked 23 16187374 = true := by decide +kernel
theorem v32374750 : checked 24 32374750 = true := by decide +kernel
theorem v64749502 : checked 25 64749502 = true := by decide +kernel
theorem v129499006 : checked 26 129499006 = true := by decide +kernel
theorem v258998014 : checked 27 258998014 = true := by decide +kernel
theorem v258998015 : checked 27 258998015 = true := by decide +kernel
theorem v129499007 : checked 26 129499007 = true := join 26 129499007 (by decide +kernel) v258998014 v258998015
theorem v64749503 : checked 25 64749503 = true := join 25 64749503 (by decide +kernel) v129499006 v129499007
theorem v32374751 : checked 24 32374751 = true := join 24 32374751 (by decide +kernel) v64749502 v64749503
theorem v16187375 : checked 23 16187375 = true := join 23 16187375 (by decide +kernel) v32374750 v32374751
theorem v8093687 : checked 22 8093687 = true := join 22 8093687 (by decide +kernel) v16187374 v16187375
theorem v4046843 : checked 21 4046843 = true := join 21 4046843 (by decide +kernel) v8093686 v8093687
theorem v2023421 : checked 20 2023421 = true := join 20 2023421 (by decide +kernel) v4046842 v4046843
theorem v1011710 : checked 19 1011710 = true := join 19 1011710 (by decide +kernel) v2023420 v2023421
theorem v4046844 : checked 21 4046844 = true := by decide +kernel
theorem v4046845 : checked 21 4046845 = true := by decide +kernel
theorem v2023422 : checked 20 2023422 = true := join 20 2023422 (by decide +kernel) v4046844 v4046845
theorem v8093692 : checked 22 8093692 = true := by decide +kernel
theorem v16187386 : checked 23 16187386 = true := by decide +kernel
theorem v32374774 : checked 24 32374774 = true := by decide +kernel
theorem v64749550 : checked 25 64749550 = true := by decide +kernel
theorem v64749551 : checked 25 64749551 = true := by decide +kernel
theorem v32374775 : checked 24 32374775 = true := join 24 32374775 (by decide +kernel) v64749550 v64749551
theorem v16187387 : checked 23 16187387 = true := join 23 16187387 (by decide +kernel) v32374774 v32374775
theorem v8093693 : checked 22 8093693 = true := join 22 8093693 (by decide +kernel) v16187386 v16187387
theorem v4046846 : checked 21 4046846 = true := join 21 4046846 (by decide +kernel) v8093692 v8093693
theorem v16187388 : checked 23 16187388 = true := by decide +kernel
theorem v16187389 : checked 23 16187389 = true := by decide +kernel
theorem v8093694 : checked 22 8093694 = true := join 22 8093694 (by decide +kernel) v16187388 v16187389
theorem v16187390 : checked 23 16187390 = true := by decide +kernel
theorem v32374782 : checked 24 32374782 = true := by decide +kernel
theorem v64749566 : checked 25 64749566 = true := by decide +kernel
theorem v129499134 : checked 26 129499134 = true := by decide +kernel
theorem v258998270 : checked 27 258998270 = true := by decide +kernel
theorem v517996542 : checked 28 517996542 = true := by decide +kernel
theorem v1035993086 : checked 29 1035993086 = true := by decide +kernel
theorem v2071986174 : checked 30 2071986174 = true := by decide +kernel
theorem v4143972350 : checked 31 4143972350 = true := by decide +kernel
theorem v8287944702 : checked 32 8287944702 = true := by decide +kernel
theorem v16575889406 : checked 33 16575889406 = true := by decide +kernel
theorem v33151778814 : checked 34 33151778814 = true := by decide +kernel
theorem v66303557630 : checked 35 66303557630 = true := by decide +kernel
theorem v132607115262 : checked 36 132607115262 = true := by decide +kernel
theorem v265214230526 : checked 37 265214230526 = true := by decide +kernel
theorem v530428461054 : checked 38 530428461054 = true := by decide +kernel
theorem v1060856922110 : checked 39 1060856922110 = true := by decide +kernel
theorem v2121713844222 : checked 40 2121713844222 = true := by decide +kernel
theorem v4243427688446 : checked 41 4243427688446 = true := by decide +kernel
theorem v8486855376894 : checked 42 8486855376894 = true := by decide +kernel
theorem v16973710753790 : checked 43 16973710753790 = true := by decide +kernel
theorem v33947421507582 : checked 44 33947421507582 = true := by decide +kernel
theorem v67894843015166 : checked 45 67894843015166 = true := by decide +kernel
theorem v135789686030334 : checked 46 135789686030334 = true := by decide +kernel
theorem v271579372060670 : checked 47 271579372060670 = true := by decide +kernel
theorem v543158744121342 : checked 48 543158744121342 = true := by decide +kernel
theorem v543158744121343 : checked 48 543158744121343 = true := by decide +kernel
theorem v271579372060671 : checked 47 271579372060671 = true := join 47 271579372060671 (by decide +kernel) v543158744121342 v543158744121343
theorem v135789686030335 : checked 46 135789686030335 = true := join 46 135789686030335 (by decide +kernel) v271579372060670 v271579372060671
theorem v67894843015167 : checked 45 67894843015167 = true := join 45 67894843015167 (by decide +kernel) v135789686030334 v135789686030335
theorem v33947421507583 : checked 44 33947421507583 = true := join 44 33947421507583 (by decide +kernel) v67894843015166 v67894843015167
theorem v16973710753791 : checked 43 16973710753791 = true := join 43 16973710753791 (by decide +kernel) v33947421507582 v33947421507583
theorem v8486855376895 : checked 42 8486855376895 = true := join 42 8486855376895 (by decide +kernel) v16973710753790 v16973710753791
theorem v4243427688447 : checked 41 4243427688447 = true := join 41 4243427688447 (by decide +kernel) v8486855376894 v8486855376895
theorem v2121713844223 : checked 40 2121713844223 = true := join 40 2121713844223 (by decide +kernel) v4243427688446 v4243427688447
theorem v1060856922111 : checked 39 1060856922111 = true := join 39 1060856922111 (by decide +kernel) v2121713844222 v2121713844223
theorem v530428461055 : checked 38 530428461055 = true := join 38 530428461055 (by decide +kernel) v1060856922110 v1060856922111
theorem v265214230527 : checked 37 265214230527 = true := join 37 265214230527 (by decide +kernel) v530428461054 v530428461055
theorem v132607115263 : checked 36 132607115263 = true := join 36 132607115263 (by decide +kernel) v265214230526 v265214230527
theorem v66303557631 : checked 35 66303557631 = true := join 35 66303557631 (by decide +kernel) v132607115262 v132607115263
theorem v33151778815 : checked 34 33151778815 = true := join 34 33151778815 (by decide +kernel) v66303557630 v66303557631
theorem v16575889407 : checked 33 16575889407 = true := join 33 16575889407 (by decide +kernel) v33151778814 v33151778815
theorem v8287944703 : checked 32 8287944703 = true := join 32 8287944703 (by decide +kernel) v16575889406 v16575889407
theorem v4143972351 : checked 31 4143972351 = true := join 31 4143972351 (by decide +kernel) v8287944702 v8287944703
theorem v2071986175 : checked 30 2071986175 = true := join 30 2071986175 (by decide +kernel) v4143972350 v4143972351
theorem v1035993087 : checked 29 1035993087 = true := join 29 1035993087 (by decide +kernel) v2071986174 v2071986175
theorem v517996543 : checked 28 517996543 = true := join 28 517996543 (by decide +kernel) v1035993086 v1035993087
theorem v258998271 : checked 27 258998271 = true := join 27 258998271 (by decide +kernel) v517996542 v517996543
theorem v129499135 : checked 26 129499135 = true := join 26 129499135 (by decide +kernel) v258998270 v258998271
theorem v64749567 : checked 25 64749567 = true := join 25 64749567 (by decide +kernel) v129499134 v129499135
theorem v32374783 : checked 24 32374783 = true := join 24 32374783 (by decide +kernel) v64749566 v64749567
theorem v16187391 : checked 23 16187391 = true := join 23 16187391 (by decide +kernel) v32374782 v32374783
theorem v8093695 : checked 22 8093695 = true := join 22 8093695 (by decide +kernel) v16187390 v16187391
theorem v4046847 : checked 21 4046847 = true := join 21 4046847 (by decide +kernel) v8093694 v8093695
theorem v2023423 : checked 20 2023423 = true := join 20 2023423 (by decide +kernel) v4046846 v4046847
theorem v1011711 : checked 19 1011711 = true := join 19 1011711 (by decide +kernel) v2023422 v2023423
theorem v505855 : checked 18 505855 = true := join 18 505855 (by decide +kernel) v1011710 v1011711
theorem v252927 : checked 17 252927 = true := join 17 252927 (by decide +kernel) v505854 v505855
theorem v126463 : checked 16 126463 = true := join 16 126463 (by decide +kernel) v252926 v252927
theorem v63231 : checked 15 63231 = true := join 15 63231 (by decide +kernel) v126462 v126463
theorem v31615 : checked 14 31615 = true := join 14 31615 (by decide +kernel) v63230 v63231
theorem v15807 : checked 13 15807 = true := join 13 15807 (by decide +kernel) v31614 v31615
theorem v7903 : checked 12 7903 = true := join 12 7903 (by decide +kernel) v15806 v15807
theorem v3951 : checked 11 3951 = true := join 11 3951 (by decide +kernel) v7902 v7903
theorem v1976 : checked 10 1976 = true := by decide +kernel
theorem v3954 : checked 11 3954 = true := by decide +kernel
theorem v7910 : checked 12 7910 = true := by decide +kernel
theorem v15822 : checked 13 15822 = true := by decide +kernel
theorem v31646 : checked 14 31646 = true := by decide +kernel
theorem v63294 : checked 15 63294 = true := by decide +kernel
theorem v126590 : checked 16 126590 = true := by decide +kernel
theorem v253182 : checked 17 253182 = true := by decide +kernel
theorem v253183 : checked 17 253183 = true := by decide +kernel
theorem v126591 : checked 16 126591 = true := join 16 126591 (by decide +kernel) v253182 v253183
theorem v63295 : checked 15 63295 = true := join 15 63295 (by decide +kernel) v126590 v126591
theorem v31647 : checked 14 31647 = true := join 14 31647 (by decide +kernel) v63294 v63295
theorem v15823 : checked 13 15823 = true := join 13 15823 (by decide +kernel) v31646 v31647
theorem v7911 : checked 12 7911 = true := join 12 7911 (by decide +kernel) v15822 v15823
theorem v3955 : checked 11 3955 = true := join 11 3955 (by decide +kernel) v7910 v7911
theorem v1977 : checked 10 1977 = true := join 10 1977 (by decide +kernel) v3954 v3955
theorem v988 : checked 9 988 = true := join 9 988 (by decide +kernel) v1976 v1977

end Erdos789
