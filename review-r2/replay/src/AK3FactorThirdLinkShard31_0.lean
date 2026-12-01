import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard31
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert31_0 : checkLinkSlice cand31 linkMask31 0 20 = true := by decide +kernel
#print axioms linkCert31_0
end AK3.FactorLower.Shortlist
