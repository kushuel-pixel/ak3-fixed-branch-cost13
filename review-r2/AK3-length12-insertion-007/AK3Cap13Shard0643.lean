import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix643 : List Int := [-6,1,6,6,1,-6]
private def w643_0 : List Int := [6,1,-6,-1,-1,-1,-6,1,6,6,1,-6]
private theorem k643_0 : ClosedSkeleton12 w643_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_1 : List Int := [6,6,1,-6,-1,-1,-6,1,6,6,1,-6]
private theorem k643_1 : ClosedSkeleton12 w643_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w643_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_1 28 (by decide +kernel))
private def w643_2 : List Int := [1,1,6,-1,-6,-1,-6,1,6,6,1,-6]
private theorem k643_2 : ClosedSkeleton12 w643_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_3 : List Int := [1,6,-1,-6,-6,-1,-6,1,6,6,1,-6]
private theorem k643_3 : ClosedSkeleton12 w643_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_4 : List Int := [-1,-1,6,-1,6,-1,-6,1,6,6,1,-6]
private theorem k643_4 : ClosedSkeleton12 w643_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_5 : List Int := [-1,6,-1,6,6,-1,-6,1,6,6,1,-6]
private theorem k643_5 : ClosedSkeleton12 w643_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_6 : List Int := [6,1,-6,1,1,1,-6,1,6,6,1,-6]
private theorem k643_6 : ClosedSkeleton12 w643_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_7 : List Int := [1,1,-6,-1,-6,1,-6,1,6,6,1,-6]
private theorem k643_7 : ClosedSkeleton12 w643_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_8 : List Int := [-1,-6,-1,6,6,1,-6,1,6,6,1,-6]
private theorem k643_8 : ClosedSkeleton12 w643_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_9 : List Int := [6,1,1,-6,-1,-6,-6,1,6,6,1,-6]
private theorem k643_9 : ClosedSkeleton12 w643_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_10 : List Int := [6,1,1,6,-1,-6,-6,1,6,6,1,-6]
private theorem k643_10 : ClosedSkeleton12 w643_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w643_11 : List Int := [6,6,6,6,1,-6,-6,1,6,6,1,-6]
private theorem k643_11 : ClosedSkeleton12 w643_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_11 28 (by decide +kernel))
private def w643_12 : List Int := [1,6,-1,-1,-6,-6,-6,1,6,6,1,-6]
private theorem k643_12 : ClosedSkeleton12 w643_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w643_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w643_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w643_12 28 (by decide +kernel))
def bucket643 : List (List Int) := [w643_0,w643_1,w643_2,w643_3,w643_4,w643_5,w643_6,w643_7,w643_8,w643_9,w643_10,w643_11,w643_12]
private theorem cov643 : dfaShardWords suffix643 6 = bucket643 := by decide +kernel
theorem close643 (v : List Int) (hv : v ∈ dfaShardWords suffix643 6) : ClosedSkeleton12 v := by
  rw [cov643] at hv
  simp only [bucket643,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k643_0
  · exact hv.symm ▸ k643_1
  · exact hv.symm ▸ k643_2
  · exact hv.symm ▸ k643_3
  · exact hv.symm ▸ k643_4
  · exact hv.symm ▸ k643_5
  · exact hv.symm ▸ k643_6
  · exact hv.symm ▸ k643_7
  · exact hv.symm ▸ k643_8
  · exact hv.symm ▸ k643_9
  · exact hv.symm ▸ k643_10
  · exact hv.symm ▸ k643_11
  · exact hv.symm ▸ k643_12
#print axioms close643
end AK3.Cost13.Batch
