import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 108 [2035, 2036, 2045, 2046, 2047, 2062, 2038, 2039, 2049, 2050, 2063, 2035, 2036, 2065, 2083, 2084, 2085, 2086, 2038, 2039, 2087, 2088, 2089, 2001, 2002, 2090, 2091, 2092, 2093, 2094, 2095, 2035, 2036, 2064, 2096, 2097, 2098, 2009, 2099] 2096 2099 = true := by decide +kernel
theorem cycleReceipt108 (rev : ReverseAll) : CheckedCycle 108 :=
  checked_cycle rev 108 [2035, 2036, 2045, 2046, 2047, 2062, 2038, 2039, 2049, 2050, 2063, 2035, 2036, 2065, 2083, 2084, 2085, 2086, 2038, 2039, 2087, 2088, 2089, 2001, 2002, 2090, 2091, 2092, 2093, 2094, 2095, 2035, 2036, 2064, 2096, 2097, 2098, 2009, 2099] 2096 2099 checked
end AK3.FactorBridge
