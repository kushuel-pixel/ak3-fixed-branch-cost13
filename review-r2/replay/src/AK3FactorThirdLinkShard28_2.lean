import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard28
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert28_2 : checkLinkSlice cand28 linkMask28 40 20 = true := by decide +kernel
#print axioms linkCert28_2
end AK3.FactorLower.Shortlist
