import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard08
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert08_2 : checkSlice cand08 cutMask08 40 20 = true := by decide +kernel
#print axioms cutCert08_2
end AK3.FactorLower.Shortlist
