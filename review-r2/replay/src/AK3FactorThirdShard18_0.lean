import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard18
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert18_0 : checkSlice cand18 cutMask18 0 20 = true := by decide +kernel
#print axioms cutCert18_0
end AK3.FactorLower.Shortlist
