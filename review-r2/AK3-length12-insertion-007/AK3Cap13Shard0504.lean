import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix504 : List Int := [-1,-1,6,-1,-1,-6]
private def w504_0 : List Int := [6,1,-6,-1,-1,-1,-1,-1,6,-1,-1,-6]
private theorem k504_0 : ClosedSkeleton12 w504_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_0 28 (by decide +kernel))
private def w504_1 : List Int := [6,6,1,-6,-1,-1,-1,-1,6,-1,-1,-6]
private theorem k504_1 : ClosedSkeleton12 w504_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_1 28 (by decide +kernel))
private def w504_2 : List Int := [1,1,6,-1,-6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_2 : ClosedSkeleton12 w504_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_3 : List Int := [1,6,-1,-6,-6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_3 : ClosedSkeleton12 w504_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_4 : List Int := [-1,-1,6,-1,6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_4 : ClosedSkeleton12 w504_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_5 : List Int := [-1,6,-1,6,6,-1,-1,-1,6,-1,-1,-6]
private theorem k504_5 : ClosedSkeleton12 w504_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_6 : List Int := [6,1,1,-6,-1,-6,-1,-1,6,-1,-1,-6]
private theorem k504_6 : ClosedSkeleton12 w504_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w504_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w504_6 28 (by decide +kernel))
private def w504_7 : List Int := [6,1,1,6,-1,-6,-1,-1,6,-1,-1,-6]
private theorem k504_7 : ClosedSkeleton12 w504_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_8 : List Int := [6,6,6,6,1,-6,-1,-1,6,-1,-1,-6]
private theorem k504_8 : ClosedSkeleton12 w504_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_9 : List Int := [1,6,-1,-1,-6,-6,-1,-1,6,-1,-1,-6]
private theorem k504_9 : ClosedSkeleton12 w504_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_10 : List Int := [1,-6,-6,-1,-1,6,-1,-1,6,-1,-1,-6]
private theorem k504_10 : ClosedSkeleton12 w504_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_11 : List Int := [-1,-1,-6,-6,1,6,-1,-1,6,-1,-1,-6]
private theorem k504_11 : ClosedSkeleton12 w504_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_12 : List Int := [6,-1,-6,-1,6,6,-1,-1,6,-1,-1,-6]
private theorem k504_12 : ClosedSkeleton12 w504_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w504_13 : List Int := [6,-1,6,-1,6,6,-1,-1,6,-1,-1,-6]
private theorem k504_13 : ClosedSkeleton12 w504_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket504 : List (List Int) := [w504_0,w504_1,w504_2,w504_3,w504_4,w504_5,w504_6,w504_7,w504_8,w504_9,w504_10,w504_11,w504_12,w504_13]
private theorem cov504 : dfaShardWords suffix504 6 = bucket504 := by decide +kernel
theorem close504 (v : List Int) (hv : v ∈ dfaShardWords suffix504 6) : ClosedSkeleton12 v := by
  rw [cov504] at hv
  simp only [bucket504,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k504_0
  · exact hv.symm ▸ k504_1
  · exact hv.symm ▸ k504_2
  · exact hv.symm ▸ k504_3
  · exact hv.symm ▸ k504_4
  · exact hv.symm ▸ k504_5
  · exact hv.symm ▸ k504_6
  · exact hv.symm ▸ k504_7
  · exact hv.symm ▸ k504_8
  · exact hv.symm ▸ k504_9
  · exact hv.symm ▸ k504_10
  · exact hv.symm ▸ k504_11
  · exact hv.symm ▸ k504_12
  · exact hv.symm ▸ k504_13
#print axioms close504
end AK3.Cost13.Batch
