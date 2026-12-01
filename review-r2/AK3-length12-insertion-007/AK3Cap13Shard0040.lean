import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix40 : List Int := [1,-6,1,-6,-1,-1]
private def w40_0 : List Int := [-1,6,-1,-6,1,1,1,-6,1,-6,-1,-1]
private theorem k40_0 : ClosedSkeleton12 w40_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_1 : List Int := [1,6,-1,6,1,1,1,-6,1,-6,-1,-1]
private theorem k40_1 : ClosedSkeleton12 w40_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_2 : List Int := [6,6,-1,-1,-6,1,1,-6,1,-6,-1,-1]
private theorem k40_2 : ClosedSkeleton12 w40_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_3 : List Int := [-1,6,6,-1,-6,1,1,-6,1,-6,-1,-1]
private theorem k40_3 : ClosedSkeleton12 w40_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_4 : List Int := [-6,-1,-1,6,6,1,1,-6,1,-6,-1,-1]
private theorem k40_4 : ClosedSkeleton12 w40_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_5 : List Int := [-6,-6,-1,-6,-1,-6,1,-6,1,-6,-1,-1]
private theorem k40_5 : ClosedSkeleton12 w40_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_6 : List Int := [-6,-6,-1,6,-1,-6,1,-6,1,-6,-1,-1]
private theorem k40_6 : ClosedSkeleton12 w40_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_7 : List Int := [6,-1,-6,1,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_7 : ClosedSkeleton12 w40_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_8 : List Int := [6,-1,6,1,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_8 : ClosedSkeleton12 w40_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w40_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w40_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w40_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w40_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w40_8 28 (by decide +kernel))
private def w40_9 : List Int := [-1,-1,-1,6,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_9 : ClosedSkeleton12 w40_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_10 : List Int := [1,1,1,6,1,-6,1,-6,1,-6,-1,-1]
private theorem k40_10 : ClosedSkeleton12 w40_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_11 : List Int := [-1,-1,6,1,-6,-6,1,-6,1,-6,-1,-1]
private theorem k40_11 : ClosedSkeleton12 w40_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w40_12 : List Int := [6,1,-6,-6,-6,-6,1,-6,1,-6,-1,-1]
private theorem k40_12 : ClosedSkeleton12 w40_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket40 : List (List Int) := [w40_0,w40_1,w40_2,w40_3,w40_4,w40_5,w40_6,w40_7,w40_8,w40_9,w40_10,w40_11,w40_12]
private theorem cov40 : dfaShardWords suffix40 6 = bucket40 := by decide +kernel
theorem close40 (v : List Int) (hv : v ∈ dfaShardWords suffix40 6) : ClosedSkeleton12 v := by
  rw [cov40] at hv
  simp only [bucket40,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k40_0
  · exact hv.symm ▸ k40_1
  · exact hv.symm ▸ k40_2
  · exact hv.symm ▸ k40_3
  · exact hv.symm ▸ k40_4
  · exact hv.symm ▸ k40_5
  · exact hv.symm ▸ k40_6
  · exact hv.symm ▸ k40_7
  · exact hv.symm ▸ k40_8
  · exact hv.symm ▸ k40_9
  · exact hv.symm ▸ k40_10
  · exact hv.symm ▸ k40_11
  · exact hv.symm ▸ k40_12
#print axioms close40
end AK3.Cost13.Batch
