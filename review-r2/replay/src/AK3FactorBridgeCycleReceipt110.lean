import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 110 [2083, 2100, 2101, 2102, 2038, 2039, 2103, 2104, 2105, 2001, 2002, 2106, 2107, 2108, 2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116, 2134, 2135, 2136, 2137, 194, 195, 2138, 2139, 2140, 2143, 2141, 2142, 2144, 2145, 2146, 2147, 2148, 2149, 2150] 2146 2150 = true := by decide +kernel
theorem cycleReceipt110 (rev : ReverseAll) : CheckedCycle 110 :=
  checked_cycle rev 110 [2083, 2100, 2101, 2102, 2038, 2039, 2103, 2104, 2105, 2001, 2002, 2106, 2107, 2108, 2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116, 2134, 2135, 2136, 2137, 194, 195, 2138, 2139, 2140, 2143, 2141, 2142, 2144, 2145, 2146, 2147, 2148, 2149, 2150] 2146 2150 checked
end AK3.FactorBridge
