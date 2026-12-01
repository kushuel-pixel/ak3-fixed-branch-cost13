import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard04
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert04_2 : checkLinkSlice cand04 linkMask04 40 20 = true := by decide +kernel
#print axioms linkCert04_2
end AK3.FactorLower.Shortlist
