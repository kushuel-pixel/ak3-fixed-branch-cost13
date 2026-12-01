import AK3FactorBridgeCycleReceipt002
import AK3FactorBridgeCycleReceipt004
import AK3FactorBridgeCycleReceipt006
import AK3FactorBridgeCycleReceipt007
import AK3FactorBridgeCycleReceipt010
import AK3FactorBridgeCycleReceipt012
import AK3FactorBridgeCycleReceipt014
import AK3FactorBridgeCycleReceipt016
import AK3FactorBridgeCycleReceipt018
import AK3FactorBridgeCycleReceipt020
import AK3FactorBridgeCycleReceipt022
import AK3FactorBridgeCycleReceipt024
import AK3FactorBridgeCycleReceipt026
import AK3FactorBridgeCycleReceipt027
import AK3FactorBridgeCycleReceipt030
import AK3FactorBridgeCycleReceipt032
import AK3FactorBridgeCycleReceipt034
import AK3FactorBridgeCycleReceipt036
import AK3FactorBridgeCycleReceipt038
import AK3FactorBridgeCycleReceipt040
import AK3FactorBridgeCycleReceipt042
import AK3FactorBridgeCycleReceipt044
import AK3FactorBridgeCycleReceipt046
import AK3FactorBridgeCycleReceipt048
import AK3FactorBridgeCycleReceipt050
import AK3FactorBridgeCycleReceipt052
import AK3FactorBridgeCycleReceipt054
import AK3FactorBridgeCycleReceipt056
import AK3FactorBridgeCycleReceipt058
import AK3FactorBridgeCycleReceipt060
import AK3FactorBridgeCycleReceipt062
import AK3FactorBridgeCycleReceipt063
import AK3FactorBridgeCycleReceipt066
import AK3FactorBridgeCycleReceipt068
import AK3FactorBridgeCycleReceipt070
import AK3FactorBridgeCycleReceipt072
import AK3FactorBridgeCycleReceipt074
import AK3FactorBridgeCycleReceipt076
import AK3FactorBridgeCycleReceipt078
import AK3FactorBridgeCycleReceipt080
import AK3FactorBridgeCycleReceipt082
import AK3FactorBridgeCycleReceipt084
import AK3FactorBridgeCycleReceipt086
import AK3FactorBridgeCycleReceipt088
import AK3FactorBridgeCycleReceipt090
import AK3FactorBridgeCycleReceipt092
import AK3FactorBridgeCycleReceipt094
import AK3FactorBridgeCycleReceipt096
import AK3FactorBridgeCycleReceipt098
import AK3FactorBridgeCycleReceipt099
import AK3FactorBridgeCycleReceipt102
import AK3FactorBridgeCycleReceipt104
import AK3FactorBridgeCycleReceipt106
import AK3FactorBridgeCycleReceipt108
import AK3FactorBridgeCycleReceipt110
import AK3FactorBridgeCycleReceipt112
import AK3FactorBridgeCycleReceipt114
import AK3FactorBridgeCycleReceipt116
import AK3FactorBridgeCycleReceipt118
import AK3FactorBridgeCycleReceipt120
import AK3FactorBridgeCycleReceipt122
import AK3FactorBridgeCycleReceipt124
import AK3FactorBridgeCycleReceipt126
import AK3FactorBridgeCycleReceipt128
import AK3FactorBridgeCycleReceipt130
import AK3FactorBridgeCycleReceipt132
import AK3FactorBridgeCycleReceipt134
import AK3FactorBridgeCycleReceipt135
import AK3FactorBridgeCycleReceipt138
import AK3FactorBridgeCycleReceipt140
import AK3FactorBridgeCycleReceipt142
import AK3FactorBridgeCycleReceipt144
import AK3FactorBridgeCycleReceipt146
import AK3FactorBridgeCycleReceipt148
import AK3FactorBridgeCycleReceipt150
import AK3FactorBridgeCycleReceipt152
import AK3FactorBridgeCycleReceipt154
import AK3FactorBridgeCycleReceipt156
import AK3FactorBridgeCycleReceipt158
import AK3FactorBridgeCycleReceipt160
import AK3FactorBridgeCycleReceipt162
import AK3FactorBridgeCycleReceipt164
import AK3FactorBridgeCycleReceipt166
import AK3FactorBridgeCycleReceipt168
import AK3FactorBridgeCycleReceipt170
import AK3FactorBridgeCycleReceipt171

namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem all_checked_cycles (i : Nat) (hi : i < bridgeRouteCount) (hc : (route i).cross ≠ 8) :
    CheckedCycle i := by
  have hi' : i < 172 := hi
  interval_cases i
  · exact (hc (by decide +kernel)).elim
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt002 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt004 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt006 every_reverse
  · exact cycleReceipt007 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt010 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt012 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt014 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt016 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt018 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt020 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt022 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt024 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt026 every_reverse
  · exact cycleReceipt027 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt030 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt032 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt034 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt036 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt038 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt040 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt042 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt044 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt046 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt048 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt050 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt052 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt054 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt056 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt058 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt060 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt062 every_reverse
  · exact cycleReceipt063 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt066 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt068 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt070 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt072 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt074 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt076 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt078 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt080 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt082 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt084 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt086 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt088 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt090 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt092 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt094 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt096 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt098 every_reverse
  · exact cycleReceipt099 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt102 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt104 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt106 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt108 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt110 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt112 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt114 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt116 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt118 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt120 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt122 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt124 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt126 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt128 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt130 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt132 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt134 every_reverse
  · exact cycleReceipt135 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt138 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt140 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt142 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt144 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt146 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt148 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt150 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt152 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt154 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt156 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt158 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt160 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt162 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt164 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt166 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt168 every_reverse
  · exact (hc (by decide +kernel)).elim
  · exact cycleReceipt170 every_reverse
  · exact cycleReceipt171 every_reverse

#print axioms all_checked_cycles
end AK3.FactorBridge
