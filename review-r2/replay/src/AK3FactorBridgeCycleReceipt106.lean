import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 106 [2011, 2028, 2029, 2030, 779, 780, 781, 782, 2031, 192, 193, 2032, 2033, 2034, 2035, 2036, 2037, 2045, 2046, 2047, 2048, 2038, 2039, 2049, 2050, 2051, 2054, 2052, 2053, 2055, 2056, 2057, 2058, 2059, 2060, 2061] 2057 2061 = true := by decide +kernel
theorem cycleReceipt106 (rev : ReverseAll) : CheckedCycle 106 :=
  checked_cycle rev 106 [2011, 2028, 2029, 2030, 779, 780, 781, 782, 2031, 192, 193, 2032, 2033, 2034, 2035, 2036, 2037, 2045, 2046, 2047, 2048, 2038, 2039, 2049, 2050, 2051, 2054, 2052, 2053, 2055, 2056, 2057, 2058, 2059, 2060, 2061] 2057 2061 checked
end AK3.FactorBridge
