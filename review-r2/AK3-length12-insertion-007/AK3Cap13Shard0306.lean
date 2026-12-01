import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix306 : List Int := [1,1,1,6,1,1]
private def w306_0 : List Int := [-1,-6,-6,-6,-6,1,1,1,1,6,1,1]
private theorem k306_0 : ClosedSkeleton12 w306_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w306_1 : List Int := [1,-6,-1,6,-1,-6,1,1,1,6,1,1]
private theorem k306_1 : ClosedSkeleton12 w306_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w306_2 : List Int := [1,-6,1,6,-1,-6,1,1,1,6,1,1]
private theorem k306_2 : ClosedSkeleton12 w306_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w306_3 : List Int := [-6,-1,-6,-6,1,-6,1,1,1,6,1,1]
private theorem k306_3 : ClosedSkeleton12 w306_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w306_4 : List Int := [1,6,1,-6,-1,6,1,1,1,6,1,1]
private theorem k306_4 : ClosedSkeleton12 w306_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w306_5 : List Int := [6,-1,-6,-6,1,6,1,1,1,6,1,1]
private theorem k306_5 : ClosedSkeleton12 w306_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w306_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w306_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w306_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w306_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w306_5 28 (by decide +kernel))
private def w306_6 : List Int := [6,-1,6,6,1,6,1,1,1,6,1,1]
private theorem k306_6 : ClosedSkeleton12 w306_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket306 : List (List Int) := [w306_0,w306_1,w306_2,w306_3,w306_4,w306_5,w306_6]
private theorem cov306 : dfaShardWords suffix306 6 = bucket306 := by decide +kernel
theorem close306 (v : List Int) (hv : v ∈ dfaShardWords suffix306 6) : ClosedSkeleton12 v := by
  rw [cov306] at hv
  simp only [bucket306,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k306_0
  · exact hv.symm ▸ k306_1
  · exact hv.symm ▸ k306_2
  · exact hv.symm ▸ k306_3
  · exact hv.symm ▸ k306_4
  · exact hv.symm ▸ k306_5
  · exact hv.symm ▸ k306_6
#print axioms close306
end AK3.Cost13.Batch
