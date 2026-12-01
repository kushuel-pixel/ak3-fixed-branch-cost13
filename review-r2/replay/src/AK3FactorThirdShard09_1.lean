import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard09
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert09_1 : checkSlice cand09 cutMask09 20 20 = true := by decide +kernel
#print axioms cutCert09_1
end AK3.FactorLower.Shortlist
