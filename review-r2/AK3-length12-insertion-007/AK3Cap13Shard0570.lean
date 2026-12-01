import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix570 : List Int := [-1,-6,1,1,1,-6]
private def w570_0 : List Int := [-6,-1,6,-1,-1,-6,-1,-6,1,1,1,-6]
private theorem k570_0 : ClosedSkeleton12 w570_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_1 : List Int := [1,-6,-6,-6,-1,-6,-1,-6,1,1,1,-6]
private theorem k570_1 : ClosedSkeleton12 w570_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_2 : List Int := [1,6,6,6,-1,-6,-1,-6,1,1,1,-6]
private theorem k570_2 : ClosedSkeleton12 w570_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_3 : List Int := [-1,-6,-6,-6,1,-6,-1,-6,1,1,1,-6]
private theorem k570_3 : ClosedSkeleton12 w570_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_4 : List Int := [6,6,-1,6,1,-6,-1,-6,1,1,1,-6]
private theorem k570_4 : ClosedSkeleton12 w570_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_5 : List Int := [-1,6,6,6,1,-6,-1,-6,1,1,1,-6]
private theorem k570_5 : ClosedSkeleton12 w570_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_5 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w570_5 28 gates3 roots3) links3 = false
    have hp : readPairs w570_5 28 gates3 roots3 = [(code 24,code 5),(code 42,code 5),(code 58,code 27),(code 51,code 54),(code 16,code 11),(code 53,code 56),(code 24,code 51),(code 18,code 51),(code 35,code 12),(code 22,code 21),(code 42,code 41),(code 47,code 45),(code 24,code 22),(code 16,code 22),(code 38,code 3),(code 5,code 17),(code 18,code 59),(code 8,code 20)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w570_6 : List Int := [6,-1,-1,-1,-6,-6,-1,-6,1,1,1,-6]
private theorem k570_6 : ClosedSkeleton12 w570_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w570_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_6 28 (by decide +kernel))
private def w570_7 : List Int := [6,1,1,1,-6,-6,-1,-6,1,1,1,-6]
private theorem k570_7 : ClosedSkeleton12 w570_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_8 : List Int := [-1,-6,1,-6,-6,-6,-1,-6,1,1,1,-6]
private theorem k570_8 : ClosedSkeleton12 w570_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_9 : List Int := [6,-1,-6,-1,-1,6,-1,-6,1,1,1,-6]
private theorem k570_9 : ClosedSkeleton12 w570_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_10 : List Int := [6,-1,6,-1,-1,6,-1,-6,1,1,1,-6]
private theorem k570_10 : ClosedSkeleton12 w570_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_11 : List Int := [-6,-6,-1,-6,1,6,-1,-6,1,1,1,-6]
private theorem k570_11 : ClosedSkeleton12 w570_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_12 : List Int := [-6,-6,-1,6,1,6,-1,-6,1,1,1,-6]
private theorem k570_12 : ClosedSkeleton12 w570_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w570_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_12 28 (by decide +kernel))
private def w570_13 : List Int := [-1,-6,1,6,6,6,-1,-6,1,1,1,-6]
private theorem k570_13 : ClosedSkeleton12 w570_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket570 : List (List Int) := [w570_0,w570_1,w570_2,w570_3,w570_4,w570_5,w570_6,w570_7,w570_8,w570_9,w570_10,w570_11,w570_12,w570_13]
private theorem cov570 : dfaShardWords suffix570 6 = bucket570 := by decide +kernel
theorem close570 (v : List Int) (hv : v ∈ dfaShardWords suffix570 6) : ClosedSkeleton12 v := by
  rw [cov570] at hv
  simp only [bucket570,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k570_0
  · exact hv.symm ▸ k570_1
  · exact hv.symm ▸ k570_2
  · exact hv.symm ▸ k570_3
  · exact hv.symm ▸ k570_4
  · exact hv.symm ▸ k570_5
  · exact hv.symm ▸ k570_6
  · exact hv.symm ▸ k570_7
  · exact hv.symm ▸ k570_8
  · exact hv.symm ▸ k570_9
  · exact hv.symm ▸ k570_10
  · exact hv.symm ▸ k570_11
  · exact hv.symm ▸ k570_12
  · exact hv.symm ▸ k570_13
#print axioms close570
end AK3.Cost13.Batch
