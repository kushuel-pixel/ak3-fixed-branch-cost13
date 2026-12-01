import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 114 [2161, 2178, 2179, 194, 195, 2180, 2181, 2182, 659, 660, 661, 662, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2204, 2205, 2206, 2207, 2122, 2123, 2208, 2209, 2210, 2213, 2211, 2212, 2214, 2215, 2216, 2217, 2218, 2219, 2220] 2216 2220 = true := by decide +kernel
theorem cycleReceipt114 (rev : ReverseAll) : CheckedCycle 114 :=
  checked_cycle rev 114 [2161, 2178, 2179, 194, 195, 2180, 2181, 2182, 659, 660, 661, 662, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2204, 2205, 2206, 2207, 2122, 2123, 2208, 2209, 2210, 2213, 2211, 2212, 2214, 2215, 2216, 2217, 2218, 2219, 2220] 2216 2220 checked
end AK3.FactorBridge
