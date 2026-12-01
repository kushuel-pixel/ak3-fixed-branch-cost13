import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [779, 780, 192, 193, 1992, 1993, 1994, 779, 780, 1995, 1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010]
private theorem checked : checkLowReceipt 103 receipt 2010 = true := by decide +kernel
theorem lowReceipt103 (rev : ReverseAll) : CheckedLow 103 :=
  checked_low rev 103 receipt 2010 checked
end AK3.FactorBridge
