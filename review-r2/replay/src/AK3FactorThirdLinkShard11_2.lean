import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard11
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert11_2 : checkLinkSlice cand11 linkMask11 40 20 = true := by decide +kernel
#print axioms linkCert11_2
end AK3.FactorLower.Shortlist
