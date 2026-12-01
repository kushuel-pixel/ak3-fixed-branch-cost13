import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 146 [2739, 2756, 2757, 2758, 2122, 2123, 2759, 2760, 2761, 2001, 2002, 2762, 2763, 2764, 2765, 2766, 2767, 2768, 2769, 2770, 2771, 2772, 2788, 2789, 2790, 2791, 264, 265, 2792, 2793, 2794, 2797, 2795, 2796, 2798, 2799, 2800, 2801, 2802, 2803, 2804] 2800 2804 = true := by decide +kernel
theorem cycleReceipt146 (rev : ReverseAll) : CheckedCycle 146 :=
  checked_cycle rev 146 [2739, 2756, 2757, 2758, 2122, 2123, 2759, 2760, 2761, 2001, 2002, 2762, 2763, 2764, 2765, 2766, 2767, 2768, 2769, 2770, 2771, 2772, 2788, 2789, 2790, 2791, 264, 265, 2792, 2793, 2794, 2797, 2795, 2796, 2798, 2799, 2800, 2801, 2802, 2803, 2804] 2800 2804 checked
end AK3.FactorBridge
