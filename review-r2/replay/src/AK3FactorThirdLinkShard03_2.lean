import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard03
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert03_2 : checkLinkSlice cand03 linkMask03 40 20 = true := by decide +kernel
#print axioms linkCert03_2
end AK3.FactorLower.Shortlist
