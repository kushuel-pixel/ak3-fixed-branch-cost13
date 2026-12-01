import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix456 : List Int := [-1,6,6,1,6,1]
private def w456_0 : List Int := [1,-6,-1,6,-1,-1,-1,6,6,1,6,1]
private theorem k456_0 : ClosedSkeleton12 w456_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_1 : List Int := [1,-6,1,6,-1,-1,-1,6,6,1,6,1]
private theorem k456_1 : ClosedSkeleton12 w456_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_2 : List Int := [-1,6,6,1,6,-1,-1,6,6,1,6,1]
private theorem k456_2 : ClosedSkeleton12 w456_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w456_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w456_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w456_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w456_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w456_2 28 (by decide +kernel))
private def w456_3 : List Int := [-1,6,-1,-1,-1,-6,-1,6,6,1,6,1]
private theorem k456_3 : ClosedSkeleton12 w456_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_4 : List Int := [-1,6,1,1,1,-6,-1,6,6,1,6,1]
private theorem k456_4 : ClosedSkeleton12 w456_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_5 : List Int := [-1,-6,-1,-1,-1,6,-1,6,6,1,6,1]
private theorem k456_5 : ClosedSkeleton12 w456_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_6 : List Int := [-1,-1,-1,-6,-1,6,-1,6,6,1,6,1]
private theorem k456_6 : ClosedSkeleton12 w456_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_7 : List Int := [1,1,1,-6,-1,6,-1,6,6,1,6,1]
private theorem k456_7 : ClosedSkeleton12 w456_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_8 : List Int := [-1,-6,1,1,1,6,-1,6,6,1,6,1]
private theorem k456_8 : ClosedSkeleton12 w456_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w456_9 : List Int := [-6,-1,6,6,6,6,-1,6,6,1,6,1]
private theorem k456_9 : ClosedSkeleton12 w456_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket456 : List (List Int) := [w456_0,w456_1,w456_2,w456_3,w456_4,w456_5,w456_6,w456_7,w456_8,w456_9]
private theorem cov456 : dfaShardWords suffix456 6 = bucket456 := by decide +kernel
theorem close456 (v : List Int) (hv : v ∈ dfaShardWords suffix456 6) : ClosedSkeleton12 v := by
  rw [cov456] at hv
  simp only [bucket456,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k456_0
  · exact hv.symm ▸ k456_1
  · exact hv.symm ▸ k456_2
  · exact hv.symm ▸ k456_3
  · exact hv.symm ▸ k456_4
  · exact hv.symm ▸ k456_5
  · exact hv.symm ▸ k456_6
  · exact hv.symm ▸ k456_7
  · exact hv.symm ▸ k456_8
  · exact hv.symm ▸ k456_9
#print axioms close456
end AK3.Cost13.Batch
