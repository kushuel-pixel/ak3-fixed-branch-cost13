import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard29
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert29_0 : checkLinkSlice cand29 linkMask29 0 20 = true := by decide +kernel
#print axioms linkCert29_0
end AK3.FactorLower.Shortlist
