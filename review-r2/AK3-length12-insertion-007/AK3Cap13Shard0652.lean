import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix652 : List Int := [1,-6,-1,-1,-6,-6]
private def w652_0 : List Int := [-6,-1,-1,6,1,1,1,-6,-1,-1,-6,-6]
private theorem k652_0 : ClosedSkeleton12 w652_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_1 : List Int := [6,1,-6,-1,-6,1,1,-6,-1,-1,-6,-6]
private theorem k652_1 : ClosedSkeleton12 w652_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_2 : List Int := [6,6,1,-6,-6,1,1,-6,-1,-1,-6,-6]
private theorem k652_2 : ClosedSkeleton12 w652_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w652_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_2 28 (by decide +kernel))
private def w652_3 : List Int := [-1,-6,1,1,6,1,1,-6,-1,-1,-6,-6]
private theorem k652_3 : ClosedSkeleton12 w652_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_4 : List Int := [1,6,1,6,-1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_4 : ClosedSkeleton12 w652_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w652_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_4 28 (by decide +kernel))
private def w652_5 : List Int := [6,1,6,6,-1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_5 : ClosedSkeleton12 w652_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_6 : List Int := [-1,6,-1,-6,1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_6 : ClosedSkeleton12 w652_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_7 : List Int := [1,6,-1,6,1,-6,1,-6,-1,-1,-6,-6]
private theorem k652_7 : ClosedSkeleton12 w652_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_8 : List Int := [6,6,-1,-1,-6,-6,1,-6,-1,-1,-6,-6]
private theorem k652_8 : ClosedSkeleton12 w652_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_9 : List Int := [-1,6,6,-1,-6,-6,1,-6,-1,-1,-6,-6]
private theorem k652_9 : ClosedSkeleton12 w652_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_10 : List Int := [-6,1,1,1,1,6,1,-6,-1,-1,-6,-6]
private theorem k652_10 : ClosedSkeleton12 w652_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w652_11 : List Int := [1,1,-6,1,1,6,1,-6,-1,-1,-6,-6]
private theorem k652_11 : ClosedSkeleton12 w652_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w652_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w652_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w652_11 28 (by decide +kernel))
def bucket652 : List (List Int) := [w652_0,w652_1,w652_2,w652_3,w652_4,w652_5,w652_6,w652_7,w652_8,w652_9,w652_10,w652_11]
private theorem cov652 : dfaShardWords suffix652 6 = bucket652 := by decide +kernel
theorem close652 (v : List Int) (hv : v ∈ dfaShardWords suffix652 6) : ClosedSkeleton12 v := by
  rw [cov652] at hv
  simp only [bucket652,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k652_0
  · exact hv.symm ▸ k652_1
  · exact hv.symm ▸ k652_2
  · exact hv.symm ▸ k652_3
  · exact hv.symm ▸ k652_4
  · exact hv.symm ▸ k652_5
  · exact hv.symm ▸ k652_6
  · exact hv.symm ▸ k652_7
  · exact hv.symm ▸ k652_8
  · exact hv.symm ▸ k652_9
  · exact hv.symm ▸ k652_10
  · exact hv.symm ▸ k652_11
#print axioms close652
end AK3.Cost13.Batch
