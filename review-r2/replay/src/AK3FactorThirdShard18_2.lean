import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard18
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert18_2 : checkSlice cand18 cutMask18 40 20 = true := by decide +kernel
#print axioms cutCert18_2
end AK3.FactorLower.Shortlist
