import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard34
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert34_2 : checkSlice cand34 cutMask34 40 20 = true := by decide +kernel
#print axioms cutCert34_2
end AK3.FactorLower.Shortlist
