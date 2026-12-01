import AK3FactorBridgeLowReceipt000
import AK3FactorBridgeLowReceipt001
import AK3FactorBridgeLowReceipt003
import AK3FactorBridgeLowReceipt005
import AK3FactorBridgeLowReceipt008
import AK3FactorBridgeLowReceipt009
import AK3FactorBridgeLowReceipt011
import AK3FactorBridgeLowReceipt013
import AK3FactorBridgeLowReceipt015
import AK3FactorBridgeLowReceipt017
import AK3FactorBridgeLowReceipt019
import AK3FactorBridgeLowReceipt021
import AK3FactorBridgeLowReceipt023
import AK3FactorBridgeLowReceipt025
import AK3FactorBridgeLowReceipt028
import AK3FactorBridgeLowReceipt029
import AK3FactorBridgeLowReceipt031
import AK3FactorBridgeLowReceipt033
import AK3FactorBridgeLowReceipt035
import AK3FactorBridgeLowReceipt037
import AK3FactorBridgeLowReceipt039
import AK3FactorBridgeLowReceipt041
import AK3FactorBridgeLowReceipt043
import AK3FactorBridgeLowReceipt045
import AK3FactorBridgeLowReceipt047
import AK3FactorBridgeLowReceipt049
import AK3FactorBridgeLowReceipt051
import AK3FactorBridgeLowReceipt053
import AK3FactorBridgeLowReceipt055
import AK3FactorBridgeLowReceipt057
import AK3FactorBridgeLowReceipt059
import AK3FactorBridgeLowReceipt061
import AK3FactorBridgeLowReceipt064
import AK3FactorBridgeLowReceipt065
import AK3FactorBridgeLowReceipt067
import AK3FactorBridgeLowReceipt069
import AK3FactorBridgeLowReceipt071
import AK3FactorBridgeLowReceipt073
import AK3FactorBridgeLowReceipt075
import AK3FactorBridgeLowReceipt077
import AK3FactorBridgeLowReceipt079
import AK3FactorBridgeLowReceipt081
import AK3FactorBridgeLowReceipt083
import AK3FactorBridgeLowReceipt085
import AK3FactorBridgeLowReceipt087
import AK3FactorBridgeLowReceipt089
import AK3FactorBridgeLowReceipt091
import AK3FactorBridgeLowReceipt093
import AK3FactorBridgeLowReceipt095
import AK3FactorBridgeLowReceipt097
import AK3FactorBridgeLowReceipt100
import AK3FactorBridgeLowReceipt101
import AK3FactorBridgeLowReceipt103
import AK3FactorBridgeLowReceipt105
import AK3FactorBridgeLowReceipt107
import AK3FactorBridgeLowReceipt109
import AK3FactorBridgeLowReceipt111
import AK3FactorBridgeLowReceipt113
import AK3FactorBridgeLowReceipt115
import AK3FactorBridgeLowReceipt117
import AK3FactorBridgeLowReceipt119
import AK3FactorBridgeLowReceipt121
import AK3FactorBridgeLowReceipt123
import AK3FactorBridgeLowReceipt125
import AK3FactorBridgeLowReceipt127
import AK3FactorBridgeLowReceipt129
import AK3FactorBridgeLowReceipt131
import AK3FactorBridgeLowReceipt133
import AK3FactorBridgeLowReceipt136
import AK3FactorBridgeLowReceipt137
import AK3FactorBridgeLowReceipt139
import AK3FactorBridgeLowReceipt141
import AK3FactorBridgeLowReceipt143
import AK3FactorBridgeLowReceipt145
import AK3FactorBridgeLowReceipt147
import AK3FactorBridgeLowReceipt149
import AK3FactorBridgeLowReceipt151
import AK3FactorBridgeLowReceipt153
import AK3FactorBridgeLowReceipt155
import AK3FactorBridgeLowReceipt157
import AK3FactorBridgeLowReceipt159
import AK3FactorBridgeLowReceipt161
import AK3FactorBridgeLowReceipt163
import AK3FactorBridgeLowReceipt165
import AK3FactorBridgeLowReceipt167
import AK3FactorBridgeLowReceipt169

namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem all_checked_lows (i : Nat) (hi : i < bridgeRouteCount) (hl : (route i).cross = 8) :
    CheckedLow i := by
  have hi' : i < 172 := hi
  interval_cases i
  · exact lowReceipt000 every_reverse
  · exact lowReceipt001 every_reverse
  · exact ((by decide +kernel : (route 2).cross ≠ 8) hl).elim
  · exact lowReceipt003 every_reverse
  · exact ((by decide +kernel : (route 4).cross ≠ 8) hl).elim
  · exact lowReceipt005 every_reverse
  · exact ((by decide +kernel : (route 6).cross ≠ 8) hl).elim
  · exact ((by decide +kernel : (route 7).cross ≠ 8) hl).elim
  · exact lowReceipt008 every_reverse
  · exact lowReceipt009 every_reverse
  · exact ((by decide +kernel : (route 10).cross ≠ 8) hl).elim
  · exact lowReceipt011 every_reverse
  · exact ((by decide +kernel : (route 12).cross ≠ 8) hl).elim
  · exact lowReceipt013 every_reverse
  · exact ((by decide +kernel : (route 14).cross ≠ 8) hl).elim
  · exact lowReceipt015 every_reverse
  · exact ((by decide +kernel : (route 16).cross ≠ 8) hl).elim
  · exact lowReceipt017 every_reverse
  · exact ((by decide +kernel : (route 18).cross ≠ 8) hl).elim
  · exact lowReceipt019 every_reverse
  · exact ((by decide +kernel : (route 20).cross ≠ 8) hl).elim
  · exact lowReceipt021 every_reverse
  · exact ((by decide +kernel : (route 22).cross ≠ 8) hl).elim
  · exact lowReceipt023 every_reverse
  · exact ((by decide +kernel : (route 24).cross ≠ 8) hl).elim
  · exact lowReceipt025 every_reverse
  · exact ((by decide +kernel : (route 26).cross ≠ 8) hl).elim
  · exact ((by decide +kernel : (route 27).cross ≠ 8) hl).elim
  · exact lowReceipt028 every_reverse
  · exact lowReceipt029 every_reverse
  · exact ((by decide +kernel : (route 30).cross ≠ 8) hl).elim
  · exact lowReceipt031 every_reverse
  · exact ((by decide +kernel : (route 32).cross ≠ 8) hl).elim
  · exact lowReceipt033 every_reverse
  · exact ((by decide +kernel : (route 34).cross ≠ 8) hl).elim
  · exact lowReceipt035 every_reverse
  · exact ((by decide +kernel : (route 36).cross ≠ 8) hl).elim
  · exact lowReceipt037 every_reverse
  · exact ((by decide +kernel : (route 38).cross ≠ 8) hl).elim
  · exact lowReceipt039 every_reverse
  · exact ((by decide +kernel : (route 40).cross ≠ 8) hl).elim
  · exact lowReceipt041 every_reverse
  · exact ((by decide +kernel : (route 42).cross ≠ 8) hl).elim
  · exact lowReceipt043 every_reverse
  · exact ((by decide +kernel : (route 44).cross ≠ 8) hl).elim
  · exact lowReceipt045 every_reverse
  · exact ((by decide +kernel : (route 46).cross ≠ 8) hl).elim
  · exact lowReceipt047 every_reverse
  · exact ((by decide +kernel : (route 48).cross ≠ 8) hl).elim
  · exact lowReceipt049 every_reverse
  · exact ((by decide +kernel : (route 50).cross ≠ 8) hl).elim
  · exact lowReceipt051 every_reverse
  · exact ((by decide +kernel : (route 52).cross ≠ 8) hl).elim
  · exact lowReceipt053 every_reverse
  · exact ((by decide +kernel : (route 54).cross ≠ 8) hl).elim
  · exact lowReceipt055 every_reverse
  · exact ((by decide +kernel : (route 56).cross ≠ 8) hl).elim
  · exact lowReceipt057 every_reverse
  · exact ((by decide +kernel : (route 58).cross ≠ 8) hl).elim
  · exact lowReceipt059 every_reverse
  · exact ((by decide +kernel : (route 60).cross ≠ 8) hl).elim
  · exact lowReceipt061 every_reverse
  · exact ((by decide +kernel : (route 62).cross ≠ 8) hl).elim
  · exact ((by decide +kernel : (route 63).cross ≠ 8) hl).elim
  · exact lowReceipt064 every_reverse
  · exact lowReceipt065 every_reverse
  · exact ((by decide +kernel : (route 66).cross ≠ 8) hl).elim
  · exact lowReceipt067 every_reverse
  · exact ((by decide +kernel : (route 68).cross ≠ 8) hl).elim
  · exact lowReceipt069 every_reverse
  · exact ((by decide +kernel : (route 70).cross ≠ 8) hl).elim
  · exact lowReceipt071 every_reverse
  · exact ((by decide +kernel : (route 72).cross ≠ 8) hl).elim
  · exact lowReceipt073 every_reverse
  · exact ((by decide +kernel : (route 74).cross ≠ 8) hl).elim
  · exact lowReceipt075 every_reverse
  · exact ((by decide +kernel : (route 76).cross ≠ 8) hl).elim
  · exact lowReceipt077 every_reverse
  · exact ((by decide +kernel : (route 78).cross ≠ 8) hl).elim
  · exact lowReceipt079 every_reverse
  · exact ((by decide +kernel : (route 80).cross ≠ 8) hl).elim
  · exact lowReceipt081 every_reverse
  · exact ((by decide +kernel : (route 82).cross ≠ 8) hl).elim
  · exact lowReceipt083 every_reverse
  · exact ((by decide +kernel : (route 84).cross ≠ 8) hl).elim
  · exact lowReceipt085 every_reverse
  · exact ((by decide +kernel : (route 86).cross ≠ 8) hl).elim
  · exact lowReceipt087 every_reverse
  · exact ((by decide +kernel : (route 88).cross ≠ 8) hl).elim
  · exact lowReceipt089 every_reverse
  · exact ((by decide +kernel : (route 90).cross ≠ 8) hl).elim
  · exact lowReceipt091 every_reverse
  · exact ((by decide +kernel : (route 92).cross ≠ 8) hl).elim
  · exact lowReceipt093 every_reverse
  · exact ((by decide +kernel : (route 94).cross ≠ 8) hl).elim
  · exact lowReceipt095 every_reverse
  · exact ((by decide +kernel : (route 96).cross ≠ 8) hl).elim
  · exact lowReceipt097 every_reverse
  · exact ((by decide +kernel : (route 98).cross ≠ 8) hl).elim
  · exact ((by decide +kernel : (route 99).cross ≠ 8) hl).elim
  · exact lowReceipt100 every_reverse
  · exact lowReceipt101 every_reverse
  · exact ((by decide +kernel : (route 102).cross ≠ 8) hl).elim
  · exact lowReceipt103 every_reverse
  · exact ((by decide +kernel : (route 104).cross ≠ 8) hl).elim
  · exact lowReceipt105 every_reverse
  · exact ((by decide +kernel : (route 106).cross ≠ 8) hl).elim
  · exact lowReceipt107 every_reverse
  · exact ((by decide +kernel : (route 108).cross ≠ 8) hl).elim
  · exact lowReceipt109 every_reverse
  · exact ((by decide +kernel : (route 110).cross ≠ 8) hl).elim
  · exact lowReceipt111 every_reverse
  · exact ((by decide +kernel : (route 112).cross ≠ 8) hl).elim
  · exact lowReceipt113 every_reverse
  · exact ((by decide +kernel : (route 114).cross ≠ 8) hl).elim
  · exact lowReceipt115 every_reverse
  · exact ((by decide +kernel : (route 116).cross ≠ 8) hl).elim
  · exact lowReceipt117 every_reverse
  · exact ((by decide +kernel : (route 118).cross ≠ 8) hl).elim
  · exact lowReceipt119 every_reverse
  · exact ((by decide +kernel : (route 120).cross ≠ 8) hl).elim
  · exact lowReceipt121 every_reverse
  · exact ((by decide +kernel : (route 122).cross ≠ 8) hl).elim
  · exact lowReceipt123 every_reverse
  · exact ((by decide +kernel : (route 124).cross ≠ 8) hl).elim
  · exact lowReceipt125 every_reverse
  · exact ((by decide +kernel : (route 126).cross ≠ 8) hl).elim
  · exact lowReceipt127 every_reverse
  · exact ((by decide +kernel : (route 128).cross ≠ 8) hl).elim
  · exact lowReceipt129 every_reverse
  · exact ((by decide +kernel : (route 130).cross ≠ 8) hl).elim
  · exact lowReceipt131 every_reverse
  · exact ((by decide +kernel : (route 132).cross ≠ 8) hl).elim
  · exact lowReceipt133 every_reverse
  · exact ((by decide +kernel : (route 134).cross ≠ 8) hl).elim
  · exact ((by decide +kernel : (route 135).cross ≠ 8) hl).elim
  · exact lowReceipt136 every_reverse
  · exact lowReceipt137 every_reverse
  · exact ((by decide +kernel : (route 138).cross ≠ 8) hl).elim
  · exact lowReceipt139 every_reverse
  · exact ((by decide +kernel : (route 140).cross ≠ 8) hl).elim
  · exact lowReceipt141 every_reverse
  · exact ((by decide +kernel : (route 142).cross ≠ 8) hl).elim
  · exact lowReceipt143 every_reverse
  · exact ((by decide +kernel : (route 144).cross ≠ 8) hl).elim
  · exact lowReceipt145 every_reverse
  · exact ((by decide +kernel : (route 146).cross ≠ 8) hl).elim
  · exact lowReceipt147 every_reverse
  · exact ((by decide +kernel : (route 148).cross ≠ 8) hl).elim
  · exact lowReceipt149 every_reverse
  · exact ((by decide +kernel : (route 150).cross ≠ 8) hl).elim
  · exact lowReceipt151 every_reverse
  · exact ((by decide +kernel : (route 152).cross ≠ 8) hl).elim
  · exact lowReceipt153 every_reverse
  · exact ((by decide +kernel : (route 154).cross ≠ 8) hl).elim
  · exact lowReceipt155 every_reverse
  · exact ((by decide +kernel : (route 156).cross ≠ 8) hl).elim
  · exact lowReceipt157 every_reverse
  · exact ((by decide +kernel : (route 158).cross ≠ 8) hl).elim
  · exact lowReceipt159 every_reverse
  · exact ((by decide +kernel : (route 160).cross ≠ 8) hl).elim
  · exact lowReceipt161 every_reverse
  · exact ((by decide +kernel : (route 162).cross ≠ 8) hl).elim
  · exact lowReceipt163 every_reverse
  · exact ((by decide +kernel : (route 164).cross ≠ 8) hl).elim
  · exact lowReceipt165 every_reverse
  · exact ((by decide +kernel : (route 166).cross ≠ 8) hl).elim
  · exact lowReceipt167 every_reverse
  · exact ((by decide +kernel : (route 168).cross ≠ 8) hl).elim
  · exact lowReceipt169 every_reverse
  · exact ((by decide +kernel : (route 170).cross ≠ 8) hl).elim
  · exact ((by decide +kernel : (route 171).cross ≠ 8) hl).elim

#print axioms all_checked_lows
end AK3.FactorBridge
