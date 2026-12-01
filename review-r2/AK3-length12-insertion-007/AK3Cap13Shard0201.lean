import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix201 : List Int := [1,1,-6,1,6,-1]
private def w201_0 : List Int := [1,1,1,1,1,1,1,1,-6,1,6,-1]
private theorem k201_0 : ClosedSkeleton12 w201_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_1 : List Int := [6,6,-1,-6,-6,1,1,1,-6,1,6,-1]
private theorem k201_1 : ClosedSkeleton12 w201_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_2 : List Int := [1,6,1,-6,-1,-6,1,1,-6,1,6,-1]
private theorem k201_2 : ClosedSkeleton12 w201_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_3 : List Int := [6,-1,-6,-6,1,-6,1,1,-6,1,6,-1]
private theorem k201_3 : ClosedSkeleton12 w201_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_4 : List Int := [6,-1,6,6,1,-6,1,1,-6,1,6,-1]
private theorem k201_4 : ClosedSkeleton12 w201_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w201_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w201_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w201_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_4 28 (by decide +kernel))
private def w201_5 : List Int := [-1,6,6,1,-6,-6,1,1,-6,1,6,-1]
private theorem k201_5 : ClosedSkeleton12 w201_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_6 : List Int := [-6,-6,-6,-6,-6,-6,1,1,-6,1,6,-1]
private theorem k201_6 : ClosedSkeleton12 w201_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w201_7 : List Int := [1,1,-6,-1,-1,6,1,1,-6,1,6,-1]
private theorem k201_7 : ClosedSkeleton12 w201_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w201_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w201_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w201_7 28 (by decide +kernel))
private def w201_8 : List Int := [6,6,6,6,6,6,1,1,-6,1,6,-1]
private theorem k201_8 : ClosedSkeleton12 w201_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket201 : List (List Int) := [w201_0,w201_1,w201_2,w201_3,w201_4,w201_5,w201_6,w201_7,w201_8]
private theorem cov201 : dfaShardWords suffix201 6 = bucket201 := by decide +kernel
theorem close201 (v : List Int) (hv : v ∈ dfaShardWords suffix201 6) : ClosedSkeleton12 v := by
  rw [cov201] at hv
  simp only [bucket201,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k201_0
  · exact hv.symm ▸ k201_1
  · exact hv.symm ▸ k201_2
  · exact hv.symm ▸ k201_3
  · exact hv.symm ▸ k201_4
  · exact hv.symm ▸ k201_5
  · exact hv.symm ▸ k201_6
  · exact hv.symm ▸ k201_7
  · exact hv.symm ▸ k201_8
#print axioms close201
end AK3.Cost13.Batch
