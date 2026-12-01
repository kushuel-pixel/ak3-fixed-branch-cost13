import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix157 : List Int := [-6,1,-6,-6,-6,-1]
private def w157_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,1,-6,-6,-6,-1]
private theorem k157_0 : ClosedSkeleton12 w157_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w157_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w157_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_0 28 (by decide +kernel))
private def w157_1 : List Int := [-1,6,-1,-1,-6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_1 : ClosedSkeleton12 w157_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_2 : List Int := [-6,-1,-6,1,-6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_2 : ClosedSkeleton12 w157_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_3 : List Int := [-1,6,-1,-1,6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_3 : ClosedSkeleton12 w157_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_4 : List Int := [-6,-1,-6,1,6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_4 : ClosedSkeleton12 w157_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_5 : List Int := [-1,-6,-6,1,1,1,-6,1,-6,-6,-6,-1]
private theorem k157_5 : ClosedSkeleton12 w157_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_6 : List Int := [1,6,1,1,-6,1,-6,1,-6,-6,-6,-1]
private theorem k157_6 : ClosedSkeleton12 w157_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_7 : List Int := [6,1,6,1,-6,1,-6,1,-6,-6,-6,-1]
private theorem k157_7 : ClosedSkeleton12 w157_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_8 : List Int := [-6,1,-6,-1,6,1,-6,1,-6,-6,-6,-1]
private theorem k157_8 : ClosedSkeleton12 w157_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w157_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 28 (by decide +kernel))
private def w157_9 : List Int := [6,1,-6,1,6,1,-6,1,-6,-6,-6,-1]
private theorem k157_9 : ClosedSkeleton12 w157_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,1,-6,-6,-6,-1]
private theorem k157_10 : ClosedSkeleton12 w157_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w157_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w157_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w157_10 28 (by decide +kernel))
private def w157_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,1,-6,-6,-6,-1]
private theorem k157_11 : ClosedSkeleton12 w157_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket157 : List (List Int) := [w157_0,w157_1,w157_2,w157_3,w157_4,w157_5,w157_6,w157_7,w157_8,w157_9,w157_10,w157_11]
private theorem cov157 : dfaShardWords suffix157 6 = bucket157 := by decide +kernel
theorem close157 (v : List Int) (hv : v ∈ dfaShardWords suffix157 6) : ClosedSkeleton12 v := by
  rw [cov157] at hv
  simp only [bucket157,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k157_0
  · exact hv.symm ▸ k157_1
  · exact hv.symm ▸ k157_2
  · exact hv.symm ▸ k157_3
  · exact hv.symm ▸ k157_4
  · exact hv.symm ▸ k157_5
  · exact hv.symm ▸ k157_6
  · exact hv.symm ▸ k157_7
  · exact hv.symm ▸ k157_8
  · exact hv.symm ▸ k157_9
  · exact hv.symm ▸ k157_10
  · exact hv.symm ▸ k157_11
#print axioms close157
end AK3.Cost13.Batch
