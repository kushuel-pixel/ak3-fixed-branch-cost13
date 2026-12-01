import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard31
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert31_1 : checkLinkSlice cand31 linkMask31 20 20 = true := by decide +kernel
#print axioms linkCert31_1
end AK3.FactorLower.Shortlist
