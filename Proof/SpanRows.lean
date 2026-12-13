module

public import Proof.SpanGrid

@[expose] public section

/-! Kernel-checked interval bounds for the compact range. -/
namespace Zolotarev.Span.Grid

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem strip0 : check 3700000000 4232800000 10844160000 24 = true := by decide +kernel
theorem strip1 : check 4232800000 4817000000 10972000000 24 = true := by decide +kernel
theorem strip2 : check 4817000000 5384600000 11099120000 24 = true := by decide +kernel
theorem strip3 : check 5384600000 6096500000 11262780000 48 = true := by decide +kernel
theorem strip4 : check 6096500000 6723100000 11410880000 48 = true := by decide +kernel
theorem strip5 : check 6723100000 7246200000 11537540000 48 = true := by decide +kernel
theorem strip6 : check 7246200000 7801900000 11675200000 72 = true := by decide +kernel
theorem strip7 : check 7801900000 8266400000 11792820000 72 = true := by decide +kernel
theorem strip8 : check 8266400000 8736900000 11914390000 96 = true := by decide +kernel
theorem strip9 : check 8736900000 9138200000 12020090000 96 = true := by decide +kernel
theorem strip10 : check 9138200000 9541800000 12128290000 120 = true := by decide +kernel
theorem strip11 : check 9541800000 9893900000 12224300000 120 = true := by decide +kernel
theorem strip12 : check 9893900000 10248400000 12322500000 144 = true := by decide +kernel
theorem strip13 : check 10248400000 10563800000 12411210000 144 = true := by decide +kernel
theorem strip14 : check 10563800000 10881900000 12501990000 168 = true := by decide +kernel
theorem strip15 : check 10881900000 11169100000 12585090000 168 = true := by decide +kernel
theorem strip16 : check 11169100000 11459000000 12670100000 192 = true := by decide +kernel
theorem strip17 : check 11459000000 11723600000 12748710000 192 = true := by decide +kernel
theorem strip18 : check 11723600000 11990600000 12829020000 216 = true := by decide +kernel
theorem strip19 : check 11990600000 12236200000 12903790000 216 = true := by decide +kernel
theorem strip20 : check 12236200000 12483600000 12980000000 240 = true := by decide +kernel
theorem strip21 : check 12483600000 12712200000 13051220000 240 = true := by decide +kernel
theorem strip22 : check 12712200000 12942000000 13123600000 264 = true := by decide +kernel
theorem strip23 : check 12942000000 13154800000 13191350000 264 = true := by decide +kernel
theorem strip24 : check 13154800000 13368100000 13259970000 288 = true := by decide +kernel
theorem strip25 : check 13368100000 13579900000 13328810000 312 = true := by decide +kernel
theorem strip26 : check 13579900000 13776400000 13393320000 312 = true := by decide +kernel
theorem strip27 : check 13776400000 13971000000 13457830000 336 = true := by decide +kernel
theorem strip28 : check 13971000000 14151200000 13518120000 336 = true := by decide +kernel
theorem strip29 : check 14151200000 14329200000 13578210000 360 = true := by decide +kernel
theorem strip30 : check 14329200000 14503900000 13637700000 384 = true := by decide +kernel
theorem strip31 : check 14503900000 14674300000 13696240000 408 = true := by decide +kernel
theorem strip32 : check 14674300000 14831400000 13750650000 408 = true := by decide +kernel
theorem strip33 : check 14831400000 14984300000 13804020000 432 = true := by decide +kernel
theorem strip34 : check 14984300000 15132400000 13856120000 456 = true := by decide +kernel
theorem strip35 : check 15132400000 15275200000 13906730000 480 = true := by decide +kernel
theorem strip36 : check 15275200000 15412300000 13955660000 504 = true := by decide +kernel
theorem strip37 : check 15412300000 15557300000 14000000000 576 = true := by decide +kernel
theorem strip38 : check 15557300000 15709600000 14000000000 552 = true := by decide +kernel
theorem strip39 : check 15709600000 15869300000 14000000000 528 = true := by decide +kernel
theorem strip40 : check 15869300000 16043700000 14000000000 528 = true := by decide +kernel
theorem strip41 : check 16043700000 16226700000 14000000000 504 = true := by decide +kernel
theorem strip42 : check 16226700000 16418300000 14000000000 480 = true := by decide +kernel
theorem strip43 : check 16418300000 16627700000 14000000000 480 = true := by decide +kernel
theorem strip44 : check 16627700000 16847000000 14000000000 456 = true := by decide +kernel
theorem strip45 : check 16847000000 17075700000 14000000000 432 = true := by decide +kernel
theorem strip46 : check 17075700000 17325800000 14000000000 432 = true := by decide +kernel
theorem strip47 : check 17325800000 17586400000 14000000000 408 = true := by decide +kernel
theorem strip48 : check 17586400000 17871400000 14000000000 408 = true := by decide +kernel
theorem strip49 : check 17871400000 18167800000 14000000000 384 = true := by decide +kernel
theorem strip50 : check 18167800000 18491900000 14000000000 384 = true := by decide +kernel
theorem strip51 : check 18491900000 18827800000 14000000000 360 = true := by decide +kernel
theorem strip52 : check 18827800000 19194800000 14000000000 360 = true := by decide +kernel
theorem strip53 : check 19194800000 19573100000 14000000000 336 = true := by decide +kernel
theorem strip54 : check 19573100000 19985800000 14000000000 336 = true := by decide +kernel
theorem strip55 : check 19985800000 20436000000 14000000000 336 = true := by decide +kernel
theorem strip56 : check 20436000000 20897500000 14000000000 312 = true := by decide +kernel
theorem strip57 : check 20897500000 21399400000 14000000000 312 = true := by decide +kernel
theorem strip58 : check 21399400000 21944800000 14000000000 312 = true := by decide +kernel
theorem strip59 : check 21944800000 22536900000 14000000000 312 = true := by decide +kernel
theorem strip60 : check 22536900000 23137500000 14000000000 288 = true := by decide +kernel
theorem strip61 : check 23137500000 23785400000 14000000000 288 = true := by decide +kernel
theorem strip62 : check 23785400000 24482800000 14000000000 288 = true := by decide +kernel
theorem strip63 : check 24482800000 25231600000 14000000000 288 = true := by decide +kernel
theorem strip64 : check 25231600000 26033400000 14000000000 288 = true := by decide +kernel
theorem strip65 : check 26033400000 26889200000 14000000000 288 = true := by decide +kernel
theorem strip66 : check 26889200000 27799600000 14000000000 288 = true := by decide +kernel
theorem strip67 : check 27799600000 28764400000 14000000000 288 = true := by decide +kernel
theorem strip68 : check 28764400000 29783100000 14000000000 288 = true := by decide +kernel
theorem strip69 : check 29783100000 30854600000 14000000000 288 = true := by decide +kernel
theorem strip70 : check 30854600000 31977100000 14000000000 288 = true := by decide +kernel
theorem strip71 : check 31977100000 33148600000 14000000000 288 = true := by decide +kernel
theorem strip72 : check 33148600000 34366400000 14000000000 288 = true := by decide +kernel
theorem strip73 : check 34366400000 35719100000 14000000000 312 = true := by decide +kernel
theorem strip74 : check 35719100000 37121400000 14000000000 312 = true := by decide +kernel
theorem strip75 : check 37121400000 38569600000 14000000000 312 = true := by decide +kernel
theorem strip76 : check 38569600000 40059600000 14000000000 312 = true := by decide +kernel
theorem strip77 : check 40059600000 41692200000 14000000000 336 = true := by decide +kernel
theorem strip78 : check 41692200000 43367500000 14000000000 336 = true := by decide +kernel
theorem strip79 : check 43367500000 45186700000 14000000000 360 = true := by decide +kernel
theorem strip80 : check 45186700000 47048100000 14000000000 360 = true := by decide +kernel
theorem strip81 : check 47048100000 48945500000 14000000000 360 = true := by decide +kernel
theorem strip82 : check 48945500000 50990500000 14000000000 384 = true := by decide +kernel
theorem strip83 : check 50990500000 53069100000 14000000000 384 = true := by decide +kernel
theorem strip84 : check 53069100000 55296000000 14000000000 408 = true := by decide +kernel
theorem strip85 : check 55296000000 57552700000 14000000000 408 = true := by decide +kernel
theorem strip86 : check 57552700000 59958200000 14000000000 432 = true := by decide +kernel
theorem strip87 : check 59958200000 62511700000 14000000000 456 = true := by decide +kernel
theorem strip88 : check 62511700000 65092100000 14000000000 456 = true := by decide +kernel
theorem strip89 : check 65092100000 67820700000 14000000000 480 = true := by decide +kernel
theorem strip90 : check 67820700000 70696900000 14000000000 504 = true := by decide +kernel
theorem strip91 : check 70696900000 73720300000 14000000000 528 = true := by decide +kernel
theorem strip92 : check 73720300000 76765600000 14000000000 528 = true := by decide +kernel
theorem strip93 : check 76765600000 79957700000 14000000000 552 = true := by decide +kernel
theorem strip94 : check 79957700000 83296200000 14000000000 576 = true := by decide +kernel
theorem strip95 : check 83296200000 86780800000 14000000000 600 = true := by decide +kernel
theorem strip96 : check 86780800000 90411200000 14000000000 624 = true := by decide +kernel
theorem strip97 : check 90411200000 94187100000 14000000000 648 = true := by decide +kernel
theorem strip98 : check 94187100000 98108400000 14000000000 672 = true := by decide +kernel
theorem strip99 : check 98108400000 102174600000 14000000000 696 = true := by decide +kernel
theorem strip100 : check 102174600000 106385300000 14000000000 720 = true := by decide +kernel
theorem strip101 : check 106385300000 110872000000 14000000000 768 = true := by decide +kernel
theorem strip102 : check 110872000000 115504600000 14000000000 792 = true := by decide +kernel
theorem strip103 : check 115504600000 120282100000 14000000000 816 = true := by decide +kernel
theorem strip104 : check 120282100000 125336100000 14000000000 864 = true := by decide +kernel
theorem strip105 : check 125336100000 130536000000 14000000000 888 = true := by decide +kernel
theorem strip106 : check 130536000000 135880000000 14000000000 912 = true := by decide +kernel
theorem strip107 : check 135880000000 141502700000 14000000000 960 = true := by decide +kernel
theorem strip108 : check 141502700000 147403400000 14000000000 1008 = true := by decide +kernel
theorem strip109 : check 147403400000 153449500000 14000000000 1032 = true := by decide +kernel
theorem strip110 : check 153449500000 159774700000 14000000000 1080 = true := by decide +kernel
theorem strip111 : check 159774700000 160000000000 14000000000 552 = true := by decide +kernel

end Zolotarev.Span.Grid
