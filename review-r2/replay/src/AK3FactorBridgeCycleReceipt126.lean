import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 126 [2372, 2389, 2390, 192, 193, 2391, 2392, 2393, 2038, 2039, 2049, 2050, 2394, 2395, 2396, 2397, 2398, 2399, 2400, 2401, 2413, 2414, 2415, 2416, 2001, 2002, 2106, 2107, 2417, 2420, 2418, 2419, 2421, 2422, 2423, 2424, 2425, 2426, 2427] 2423 2427 = true := by decide +kernel
theorem cycleReceipt126 (rev : ReverseAll) : CheckedCycle 126 :=
  checked_cycle rev 126 [2372, 2389, 2390, 192, 193, 2391, 2392, 2393, 2038, 2039, 2049, 2050, 2394, 2395, 2396, 2397, 2398, 2399, 2400, 2401, 2413, 2414, 2415, 2416, 2001, 2002, 2106, 2107, 2417, 2420, 2418, 2419, 2421, 2422, 2423, 2424, 2425, 2426, 2427] 2423 2427 checked
end AK3.FactorBridge
