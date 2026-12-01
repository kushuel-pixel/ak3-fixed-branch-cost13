import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard28
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert28_0 : checkLinkSlice cand28 linkMask28 0 20 = true := by decide +kernel
#print axioms linkCert28_0
end AK3.FactorLower.Shortlist
