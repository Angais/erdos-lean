import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v32756 : checked 14 32756 = true := by decide +kernel
theorem v65514 : checked 15 65514 = true := by decide +kernel
theorem v131030 : checked 16 131030 = true := by decide +kernel
theorem v262062 : checked 17 262062 = true := by decide +kernel
theorem v524126 : checked 18 524126 = true := by decide +kernel
theorem v1048254 : checked 19 1048254 = true := by decide +kernel
theorem v2096510 : checked 20 2096510 = true := by decide +kernel
theorem v4193022 : checked 21 4193022 = true := by decide +kernel
theorem v8386046 : checked 22 8386046 = true := by decide +kernel
theorem v16772094 : checked 23 16772094 = true := by decide +kernel
theorem v33544190 : checked 24 33544190 = true := by decide +kernel
theorem v67088382 : checked 25 67088382 = true := by decide +kernel
theorem v134176766 : checked 26 134176766 = true := by decide +kernel
theorem v268353534 : checked 27 268353534 = true := by decide +kernel
theorem v536707070 : checked 28 536707070 = true := by decide +kernel
theorem v1073414142 : checked 29 1073414142 = true := by decide +kernel
theorem v2146828286 : checked 30 2146828286 = true := by decide +kernel
theorem v4293656574 : checked 31 4293656574 = true := by decide +kernel
theorem v8587313150 : checked 32 8587313150 = true := by decide +kernel
theorem v17174626302 : checked 33 17174626302 = true := by decide +kernel
theorem v34349252606 : checked 34 34349252606 = true := by decide +kernel
theorem v68698505214 : checked 35 68698505214 = true := by decide +kernel
theorem v137397010430 : checked 36 137397010430 = true := by decide +kernel
theorem v274794020862 : checked 37 274794020862 = true := by decide +kernel
theorem v549588041726 : checked 38 549588041726 = true := by decide +kernel
theorem v1099176083454 : checked 39 1099176083454 = true := by decide +kernel
theorem v2198352166910 : checked 40 2198352166910 = true := by decide +kernel
theorem v4396704333822 : checked 41 4396704333822 = true := by decide +kernel
theorem v8793408667646 : checked 42 8793408667646 = true := by decide +kernel
theorem v17586817335294 : checked 43 17586817335294 = true := by decide +kernel
theorem v35173634670590 : checked 44 35173634670590 = true := by decide +kernel
theorem v35173634670591 : checked 44 35173634670591 = true := by decide +kernel
theorem v17586817335295 : checked 43 17586817335295 = true := join 43 17586817335295 (by decide +kernel) v35173634670590 v35173634670591
theorem v8793408667647 : checked 42 8793408667647 = true := join 42 8793408667647 (by decide +kernel) v17586817335294 v17586817335295
theorem v4396704333823 : checked 41 4396704333823 = true := join 41 4396704333823 (by decide +kernel) v8793408667646 v8793408667647
theorem v2198352166911 : checked 40 2198352166911 = true := join 40 2198352166911 (by decide +kernel) v4396704333822 v4396704333823
theorem v1099176083455 : checked 39 1099176083455 = true := join 39 1099176083455 (by decide +kernel) v2198352166910 v2198352166911
theorem v549588041727 : checked 38 549588041727 = true := join 38 549588041727 (by decide +kernel) v1099176083454 v1099176083455
theorem v274794020863 : checked 37 274794020863 = true := join 37 274794020863 (by decide +kernel) v549588041726 v549588041727
theorem v137397010431 : checked 36 137397010431 = true := join 36 137397010431 (by decide +kernel) v274794020862 v274794020863
theorem v68698505215 : checked 35 68698505215 = true := join 35 68698505215 (by decide +kernel) v137397010430 v137397010431
theorem v34349252607 : checked 34 34349252607 = true := join 34 34349252607 (by decide +kernel) v68698505214 v68698505215
theorem v17174626303 : checked 33 17174626303 = true := join 33 17174626303 (by decide +kernel) v34349252606 v34349252607
theorem v8587313151 : checked 32 8587313151 = true := join 32 8587313151 (by decide +kernel) v17174626302 v17174626303
theorem v4293656575 : checked 31 4293656575 = true := join 31 4293656575 (by decide +kernel) v8587313150 v8587313151
theorem v2146828287 : checked 30 2146828287 = true := join 30 2146828287 (by decide +kernel) v4293656574 v4293656575
theorem v1073414143 : checked 29 1073414143 = true := join 29 1073414143 (by decide +kernel) v2146828286 v2146828287
theorem v536707071 : checked 28 536707071 = true := join 28 536707071 (by decide +kernel) v1073414142 v1073414143
theorem v268353535 : checked 27 268353535 = true := join 27 268353535 (by decide +kernel) v536707070 v536707071
theorem v134176767 : checked 26 134176767 = true := join 26 134176767 (by decide +kernel) v268353534 v268353535
theorem v67088383 : checked 25 67088383 = true := join 25 67088383 (by decide +kernel) v134176766 v134176767
theorem v33544191 : checked 24 33544191 = true := join 24 33544191 (by decide +kernel) v67088382 v67088383
theorem v16772095 : checked 23 16772095 = true := join 23 16772095 (by decide +kernel) v33544190 v33544191
theorem v8386047 : checked 22 8386047 = true := join 22 8386047 (by decide +kernel) v16772094 v16772095
theorem v4193023 : checked 21 4193023 = true := join 21 4193023 (by decide +kernel) v8386046 v8386047
theorem v2096511 : checked 20 2096511 = true := join 20 2096511 (by decide +kernel) v4193022 v4193023
theorem v1048255 : checked 19 1048255 = true := join 19 1048255 (by decide +kernel) v2096510 v2096511
theorem v524127 : checked 18 524127 = true := join 18 524127 (by decide +kernel) v1048254 v1048255
theorem v262063 : checked 17 262063 = true := join 17 262063 (by decide +kernel) v524126 v524127
theorem v131031 : checked 16 131031 = true := join 16 131031 (by decide +kernel) v262062 v262063
theorem v65515 : checked 15 65515 = true := join 15 65515 (by decide +kernel) v131030 v131031
theorem v32757 : checked 14 32757 = true := join 14 32757 (by decide +kernel) v65514 v65515
theorem v16378 : checked 13 16378 = true := join 13 16378 (by decide +kernel) v32756 v32757
theorem v65516 : checked 15 65516 = true := by decide +kernel
theorem v131034 : checked 16 131034 = true := by decide +kernel
theorem v262070 : checked 17 262070 = true := by decide +kernel
theorem v524142 : checked 18 524142 = true := by decide +kernel
theorem v1048286 : checked 19 1048286 = true := by decide +kernel
theorem v2096574 : checked 20 2096574 = true := by decide +kernel
theorem v4193150 : checked 21 4193150 = true := by decide +kernel
theorem v8386302 : checked 22 8386302 = true := by decide +kernel
theorem v16772606 : checked 23 16772606 = true := by decide +kernel
theorem v33545214 : checked 24 33545214 = true := by decide +kernel
theorem v67090430 : checked 25 67090430 = true := by decide +kernel
theorem v134180862 : checked 26 134180862 = true := by decide +kernel
theorem v268361726 : checked 27 268361726 = true := by decide +kernel
theorem v536723454 : checked 28 536723454 = true := by decide +kernel
theorem v1073446910 : checked 29 1073446910 = true := by decide +kernel
theorem v2146893822 : checked 30 2146893822 = true := by decide +kernel
theorem v4293787646 : checked 31 4293787646 = true := by decide +kernel
theorem v8587575294 : checked 32 8587575294 = true := by decide +kernel
theorem v17175150590 : checked 33 17175150590 = true := by decide +kernel
theorem v34350301182 : checked 34 34350301182 = true := by decide +kernel
theorem v68700602366 : checked 35 68700602366 = true := by decide +kernel
theorem v137401204734 : checked 36 137401204734 = true := by decide +kernel
theorem v274802409470 : checked 37 274802409470 = true := by decide +kernel
theorem v549604818942 : checked 38 549604818942 = true := by decide +kernel
theorem v1099209637886 : checked 39 1099209637886 = true := by decide +kernel
theorem v2198419275774 : checked 40 2198419275774 = true := by decide +kernel
theorem v4396838551550 : checked 41 4396838551550 = true := by decide +kernel
theorem v8793677103102 : checked 42 8793677103102 = true := by decide +kernel
theorem v17587354206206 : checked 43 17587354206206 = true := by decide +kernel
theorem v17587354206207 : checked 43 17587354206207 = true := by decide +kernel
theorem v8793677103103 : checked 42 8793677103103 = true := join 42 8793677103103 (by decide +kernel) v17587354206206 v17587354206207
theorem v4396838551551 : checked 41 4396838551551 = true := join 41 4396838551551 (by decide +kernel) v8793677103102 v8793677103103
theorem v2198419275775 : checked 40 2198419275775 = true := join 40 2198419275775 (by decide +kernel) v4396838551550 v4396838551551
theorem v1099209637887 : checked 39 1099209637887 = true := join 39 1099209637887 (by decide +kernel) v2198419275774 v2198419275775
theorem v549604818943 : checked 38 549604818943 = true := join 38 549604818943 (by decide +kernel) v1099209637886 v1099209637887
theorem v274802409471 : checked 37 274802409471 = true := join 37 274802409471 (by decide +kernel) v549604818942 v549604818943
theorem v137401204735 : checked 36 137401204735 = true := join 36 137401204735 (by decide +kernel) v274802409470 v274802409471
theorem v68700602367 : checked 35 68700602367 = true := join 35 68700602367 (by decide +kernel) v137401204734 v137401204735
theorem v34350301183 : checked 34 34350301183 = true := join 34 34350301183 (by decide +kernel) v68700602366 v68700602367
theorem v17175150591 : checked 33 17175150591 = true := join 33 17175150591 (by decide +kernel) v34350301182 v34350301183
theorem v8587575295 : checked 32 8587575295 = true := join 32 8587575295 (by decide +kernel) v17175150590 v17175150591
theorem v4293787647 : checked 31 4293787647 = true := join 31 4293787647 (by decide +kernel) v8587575294 v8587575295
theorem v2146893823 : checked 30 2146893823 = true := join 30 2146893823 (by decide +kernel) v4293787646 v4293787647
theorem v1073446911 : checked 29 1073446911 = true := join 29 1073446911 (by decide +kernel) v2146893822 v2146893823
theorem v536723455 : checked 28 536723455 = true := join 28 536723455 (by decide +kernel) v1073446910 v1073446911
theorem v268361727 : checked 27 268361727 = true := join 27 268361727 (by decide +kernel) v536723454 v536723455
theorem v134180863 : checked 26 134180863 = true := join 26 134180863 (by decide +kernel) v268361726 v268361727
theorem v67090431 : checked 25 67090431 = true := join 25 67090431 (by decide +kernel) v134180862 v134180863
theorem v33545215 : checked 24 33545215 = true := join 24 33545215 (by decide +kernel) v67090430 v67090431
theorem v16772607 : checked 23 16772607 = true := join 23 16772607 (by decide +kernel) v33545214 v33545215
theorem v8386303 : checked 22 8386303 = true := join 22 8386303 (by decide +kernel) v16772606 v16772607
theorem v4193151 : checked 21 4193151 = true := join 21 4193151 (by decide +kernel) v8386302 v8386303
theorem v2096575 : checked 20 2096575 = true := join 20 2096575 (by decide +kernel) v4193150 v4193151
theorem v1048287 : checked 19 1048287 = true := join 19 1048287 (by decide +kernel) v2096574 v2096575
theorem v524143 : checked 18 524143 = true := join 18 524143 (by decide +kernel) v1048286 v1048287
theorem v262071 : checked 17 262071 = true := join 17 262071 (by decide +kernel) v524142 v524143
theorem v131035 : checked 16 131035 = true := join 16 131035 (by decide +kernel) v262070 v262071
theorem v65517 : checked 15 65517 = true := join 15 65517 (by decide +kernel) v131034 v131035
theorem v32758 : checked 14 32758 = true := join 14 32758 (by decide +kernel) v65516 v65517
theorem v131036 : checked 16 131036 = true := by decide +kernel
theorem v262074 : checked 17 262074 = true := by decide +kernel
theorem v524150 : checked 18 524150 = true := by decide +kernel
theorem v1048302 : checked 19 1048302 = true := by decide +kernel
theorem v2096606 : checked 20 2096606 = true := by decide +kernel
theorem v4193214 : checked 21 4193214 = true := by decide +kernel
theorem v8386430 : checked 22 8386430 = true := by decide +kernel
theorem v16772862 : checked 23 16772862 = true := by decide +kernel
theorem v33545726 : checked 24 33545726 = true := by decide +kernel
theorem v67091454 : checked 25 67091454 = true := by decide +kernel
theorem v134182910 : checked 26 134182910 = true := by decide +kernel
theorem v268365822 : checked 27 268365822 = true := by decide +kernel
theorem v536731646 : checked 28 536731646 = true := by decide +kernel
theorem v1073463294 : checked 29 1073463294 = true := by decide +kernel
theorem v2146926590 : checked 30 2146926590 = true := by decide +kernel
theorem v4293853182 : checked 31 4293853182 = true := by decide +kernel
theorem v8587706366 : checked 32 8587706366 = true := by decide +kernel
theorem v17175412734 : checked 33 17175412734 = true := by decide +kernel
theorem v34350825470 : checked 34 34350825470 = true := by decide +kernel
theorem v68701650942 : checked 35 68701650942 = true := by decide +kernel
theorem v137403301886 : checked 36 137403301886 = true := by decide +kernel
theorem v274806603774 : checked 37 274806603774 = true := by decide +kernel
theorem v549613207550 : checked 38 549613207550 = true := by decide +kernel
theorem v1099226415102 : checked 39 1099226415102 = true := by decide +kernel
theorem v2198452830206 : checked 40 2198452830206 = true := by decide +kernel
theorem v4396905660414 : checked 41 4396905660414 = true := by decide +kernel
theorem v4396905660415 : checked 41 4396905660415 = true := by decide +kernel
theorem v2198452830207 : checked 40 2198452830207 = true := join 40 2198452830207 (by decide +kernel) v4396905660414 v4396905660415
theorem v1099226415103 : checked 39 1099226415103 = true := join 39 1099226415103 (by decide +kernel) v2198452830206 v2198452830207
theorem v549613207551 : checked 38 549613207551 = true := join 38 549613207551 (by decide +kernel) v1099226415102 v1099226415103
theorem v274806603775 : checked 37 274806603775 = true := join 37 274806603775 (by decide +kernel) v549613207550 v549613207551
theorem v137403301887 : checked 36 137403301887 = true := join 36 137403301887 (by decide +kernel) v274806603774 v274806603775
theorem v68701650943 : checked 35 68701650943 = true := join 35 68701650943 (by decide +kernel) v137403301886 v137403301887
theorem v34350825471 : checked 34 34350825471 = true := join 34 34350825471 (by decide +kernel) v68701650942 v68701650943
theorem v17175412735 : checked 33 17175412735 = true := join 33 17175412735 (by decide +kernel) v34350825470 v34350825471
theorem v8587706367 : checked 32 8587706367 = true := join 32 8587706367 (by decide +kernel) v17175412734 v17175412735
theorem v4293853183 : checked 31 4293853183 = true := join 31 4293853183 (by decide +kernel) v8587706366 v8587706367
theorem v2146926591 : checked 30 2146926591 = true := join 30 2146926591 (by decide +kernel) v4293853182 v4293853183
theorem v1073463295 : checked 29 1073463295 = true := join 29 1073463295 (by decide +kernel) v2146926590 v2146926591
theorem v536731647 : checked 28 536731647 = true := join 28 536731647 (by decide +kernel) v1073463294 v1073463295
theorem v268365823 : checked 27 268365823 = true := join 27 268365823 (by decide +kernel) v536731646 v536731647
theorem v134182911 : checked 26 134182911 = true := join 26 134182911 (by decide +kernel) v268365822 v268365823
theorem v67091455 : checked 25 67091455 = true := join 25 67091455 (by decide +kernel) v134182910 v134182911
theorem v33545727 : checked 24 33545727 = true := join 24 33545727 (by decide +kernel) v67091454 v67091455
theorem v16772863 : checked 23 16772863 = true := join 23 16772863 (by decide +kernel) v33545726 v33545727
theorem v8386431 : checked 22 8386431 = true := join 22 8386431 (by decide +kernel) v16772862 v16772863
theorem v4193215 : checked 21 4193215 = true := join 21 4193215 (by decide +kernel) v8386430 v8386431
theorem v2096607 : checked 20 2096607 = true := join 20 2096607 (by decide +kernel) v4193214 v4193215
theorem v1048303 : checked 19 1048303 = true := join 19 1048303 (by decide +kernel) v2096606 v2096607
theorem v524151 : checked 18 524151 = true := join 18 524151 (by decide +kernel) v1048302 v1048303
theorem v262075 : checked 17 262075 = true := join 17 262075 (by decide +kernel) v524150 v524151
theorem v131037 : checked 16 131037 = true := join 16 131037 (by decide +kernel) v262074 v262075
theorem v65518 : checked 15 65518 = true := join 15 65518 (by decide +kernel) v131036 v131037
theorem v262076 : checked 17 262076 = true := by decide +kernel
theorem v524154 : checked 18 524154 = true := by decide +kernel
theorem v1048310 : checked 19 1048310 = true := by decide +kernel
theorem v2096622 : checked 20 2096622 = true := by decide +kernel
theorem v4193246 : checked 21 4193246 = true := by decide +kernel
theorem v8386494 : checked 22 8386494 = true := by decide +kernel
theorem v16772990 : checked 23 16772990 = true := by decide +kernel
theorem v33545982 : checked 24 33545982 = true := by decide +kernel
theorem v67091966 : checked 25 67091966 = true := by decide +kernel
theorem v134183934 : checked 26 134183934 = true := by decide +kernel
theorem v268367870 : checked 27 268367870 = true := by decide +kernel
theorem v536735742 : checked 28 536735742 = true := by decide +kernel
theorem v1073471486 : checked 29 1073471486 = true := by decide +kernel
theorem v2146942974 : checked 30 2146942974 = true := by decide +kernel
theorem v4293885950 : checked 31 4293885950 = true := by decide +kernel
theorem v8587771902 : checked 32 8587771902 = true := by decide +kernel
theorem v17175543806 : checked 33 17175543806 = true := by decide +kernel
theorem v34351087614 : checked 34 34351087614 = true := by decide +kernel
theorem v68702175230 : checked 35 68702175230 = true := by decide +kernel
theorem v137404350462 : checked 36 137404350462 = true := by decide +kernel
theorem v274808700926 : checked 37 274808700926 = true := by decide +kernel
theorem v549617401854 : checked 38 549617401854 = true := by decide +kernel
theorem v1099234803710 : checked 39 1099234803710 = true := by decide +kernel
theorem v2198469607422 : checked 40 2198469607422 = true := by decide +kernel
theorem v4396939214846 : checked 41 4396939214846 = true := by decide +kernel
theorem v4396939214847 : checked 41 4396939214847 = true := by decide +kernel
theorem v2198469607423 : checked 40 2198469607423 = true := join 40 2198469607423 (by decide +kernel) v4396939214846 v4396939214847
theorem v1099234803711 : checked 39 1099234803711 = true := join 39 1099234803711 (by decide +kernel) v2198469607422 v2198469607423
theorem v549617401855 : checked 38 549617401855 = true := join 38 549617401855 (by decide +kernel) v1099234803710 v1099234803711
theorem v274808700927 : checked 37 274808700927 = true := join 37 274808700927 (by decide +kernel) v549617401854 v549617401855
theorem v137404350463 : checked 36 137404350463 = true := join 36 137404350463 (by decide +kernel) v274808700926 v274808700927
theorem v68702175231 : checked 35 68702175231 = true := join 35 68702175231 (by decide +kernel) v137404350462 v137404350463
theorem v34351087615 : checked 34 34351087615 = true := join 34 34351087615 (by decide +kernel) v68702175230 v68702175231
theorem v17175543807 : checked 33 17175543807 = true := join 33 17175543807 (by decide +kernel) v34351087614 v34351087615
theorem v8587771903 : checked 32 8587771903 = true := join 32 8587771903 (by decide +kernel) v17175543806 v17175543807
theorem v4293885951 : checked 31 4293885951 = true := join 31 4293885951 (by decide +kernel) v8587771902 v8587771903
theorem v2146942975 : checked 30 2146942975 = true := join 30 2146942975 (by decide +kernel) v4293885950 v4293885951
theorem v1073471487 : checked 29 1073471487 = true := join 29 1073471487 (by decide +kernel) v2146942974 v2146942975
theorem v536735743 : checked 28 536735743 = true := join 28 536735743 (by decide +kernel) v1073471486 v1073471487
theorem v268367871 : checked 27 268367871 = true := join 27 268367871 (by decide +kernel) v536735742 v536735743
theorem v134183935 : checked 26 134183935 = true := join 26 134183935 (by decide +kernel) v268367870 v268367871
theorem v67091967 : checked 25 67091967 = true := join 25 67091967 (by decide +kernel) v134183934 v134183935
theorem v33545983 : checked 24 33545983 = true := join 24 33545983 (by decide +kernel) v67091966 v67091967
theorem v16772991 : checked 23 16772991 = true := join 23 16772991 (by decide +kernel) v33545982 v33545983
theorem v8386495 : checked 22 8386495 = true := join 22 8386495 (by decide +kernel) v16772990 v16772991
theorem v4193247 : checked 21 4193247 = true := join 21 4193247 (by decide +kernel) v8386494 v8386495
theorem v2096623 : checked 20 2096623 = true := join 20 2096623 (by decide +kernel) v4193246 v4193247
theorem v1048311 : checked 19 1048311 = true := join 19 1048311 (by decide +kernel) v2096622 v2096623
theorem v524155 : checked 18 524155 = true := join 18 524155 (by decide +kernel) v1048310 v1048311
theorem v262077 : checked 17 262077 = true := join 17 262077 (by decide +kernel) v524154 v524155
theorem v131038 : checked 16 131038 = true := join 16 131038 (by decide +kernel) v262076 v262077

end Erdos789
