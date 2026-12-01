import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard18
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert18_1 : checkSlice cand18 cutMask18 20 20 = true := by decide +kernel
#print axioms cutCert18_1
end AK3.FactorLower.Shortlist
