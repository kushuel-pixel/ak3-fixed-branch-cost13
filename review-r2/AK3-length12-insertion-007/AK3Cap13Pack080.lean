import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix323 : List Int := [6,6,6,6,1,1]
private def w323_0 : List Int := [-6,1,-6,-6,-6,-1,6,6,6,6,1,1]
private theorem k323_0 : ClosedSkeleton12 w323_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w323_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_0 28 (by decide +kernel))
private def w323_1 : List Int := [-6,1,6,6,6,-1,6,6,6,6,1,1]
private theorem k323_1 : ClosedSkeleton12 w323_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_2 : List Int := [-1,-6,1,1,1,1,6,6,6,6,1,1]
private theorem k323_2 : ClosedSkeleton12 w323_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_3 : List Int := [-6,-6,-6,-1,-6,1,6,6,6,6,1,1]
private theorem k323_3 : ClosedSkeleton12 w323_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_4 : List Int := [6,6,6,-1,-6,1,6,6,6,6,1,1]
private theorem k323_4 : ClosedSkeleton12 w323_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_5 : List Int := [-6,-1,-6,-6,-6,1,6,6,6,6,1,1]
private theorem k323_5 : ClosedSkeleton12 w323_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_6 : List Int := [-6,-1,6,6,6,1,6,6,6,6,1,1]
private theorem k323_6 : ClosedSkeleton12 w323_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_7 : List Int := [-6,-6,-1,-1,-1,6,6,6,6,6,1,1]
private theorem k323_7 : ClosedSkeleton12 w323_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w323_7 4 gates3 roots3) links3 = false
    have hp : readPairs w323_7 4 gates3 roots3 = [(code 51,code 17),(code 12,code 34),(code 27,code 27),(code 7,code 20),(code 22,code 58),(code 47,code 20),(code 22,code 54),(code 3,code 26),(code 12,code 12),(code 1,code 56),(code 5,code 35),(code 8,code 56),(code 5,code 21),(code 27,code 48),(code 3,code 3),(code 40,code 45),(code 51,code 38),(code 53,code 45)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w323_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w323_7 28 (by decide +kernel))
private def w323_8 : List Int := [-6,-6,1,1,1,6,6,6,6,6,1,1]
private theorem k323_8 : ClosedSkeleton12 w323_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_9 : List Int := [6,1,1,-6,1,6,6,6,6,6,1,1]
private theorem k323_9 : ClosedSkeleton12 w323_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_10 : List Int := [6,1,1,6,1,6,6,6,6,6,1,1]
private theorem k323_10 : ClosedSkeleton12 w323_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w323_11 : List Int := [-6,-1,6,1,6,6,6,6,6,6,1,1]
private theorem k323_11 : ClosedSkeleton12 w323_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket323 : List (List Int) := [w323_0,w323_1,w323_2,w323_3,w323_4,w323_5,w323_6,w323_7,w323_8,w323_9,w323_10,w323_11]
private theorem cov323 : dfaShardWords suffix323 6 = bucket323 := by decide +kernel
theorem close323 (v : List Int) (hv : v ∈ dfaShardWords suffix323 6) : ClosedSkeleton12 v := by
  rw [cov323] at hv
  simp only [bucket323,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k323_0
  · exact hv.symm ▸ k323_1
  · exact hv.symm ▸ k323_2
  · exact hv.symm ▸ k323_3
  · exact hv.symm ▸ k323_4
  · exact hv.symm ▸ k323_5
  · exact hv.symm ▸ k323_6
  · exact hv.symm ▸ k323_7
  · exact hv.symm ▸ k323_8
  · exact hv.symm ▸ k323_9
  · exact hv.symm ▸ k323_10
  · exact hv.symm ▸ k323_11
#print axioms close323
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix324 : List Int := [-1,-1,-1,-1,-6,1]
private def w324_0 : List Int := [1,-6,-1,-6,-1,-1,-1,-1,-1,-1,-6,1]
private theorem k324_0 : ClosedSkeleton12 w324_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w324_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w324_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_0 28 (by decide +kernel))
private def w324_1 : List Int := [1,-6,1,-6,-1,-1,-1,-1,-1,-1,-6,1]
private theorem k324_1 : ClosedSkeleton12 w324_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_2 : List Int := [-1,-6,-6,-1,6,-1,-1,-1,-1,-1,-6,1]
private theorem k324_2 : ClosedSkeleton12 w324_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_3 : List Int := [-6,1,-6,-1,-1,-6,-1,-1,-1,-1,-6,1]
private theorem k324_3 : ClosedSkeleton12 w324_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_4 : List Int := [6,6,1,-6,1,-6,-1,-1,-1,-1,-6,1]
private theorem k324_4 : ClosedSkeleton12 w324_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_5 : List Int := [1,6,1,-6,-6,-6,-1,-1,-1,-1,-6,1]
private theorem k324_5 : ClosedSkeleton12 w324_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_6 : List Int := [-6,-6,-1,-6,-1,6,-1,-1,-1,-1,-6,1]
private theorem k324_6 : ClosedSkeleton12 w324_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_7 : List Int := [-6,-6,-1,6,-1,6,-1,-1,-1,-1,-6,1]
private theorem k324_7 : ClosedSkeleton12 w324_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_8 : List Int := [6,-1,-6,1,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_8 : ClosedSkeleton12 w324_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_9 : List Int := [6,-1,6,1,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_9 : ClosedSkeleton12 w324_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_10 : List Int := [-1,-1,-1,6,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_10 : ClosedSkeleton12 w324_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_11 : List Int := [1,1,1,6,1,6,-1,-1,-1,-1,-6,1]
private theorem k324_11 : ClosedSkeleton12 w324_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w324_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_11 28 (by decide +kernel))
private def w324_12 : List Int := [1,6,1,6,6,6,-1,-1,-1,-1,-6,1]
private theorem k324_12 : ClosedSkeleton12 w324_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w324_13 : List Int := [6,1,6,6,6,6,-1,-1,-1,-1,-6,1]
private theorem k324_13 : ClosedSkeleton12 w324_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w324_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w324_13 28 (by decide +kernel))
def bucket324 : List (List Int) := [w324_0,w324_1,w324_2,w324_3,w324_4,w324_5,w324_6,w324_7,w324_8,w324_9,w324_10,w324_11,w324_12,w324_13]
private theorem cov324 : dfaShardWords suffix324 6 = bucket324 := by decide +kernel
theorem close324 (v : List Int) (hv : v ∈ dfaShardWords suffix324 6) : ClosedSkeleton12 v := by
  rw [cov324] at hv
  simp only [bucket324,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k324_0
  · exact hv.symm ▸ k324_1
  · exact hv.symm ▸ k324_2
  · exact hv.symm ▸ k324_3
  · exact hv.symm ▸ k324_4
  · exact hv.symm ▸ k324_5
  · exact hv.symm ▸ k324_6
  · exact hv.symm ▸ k324_7
  · exact hv.symm ▸ k324_8
  · exact hv.symm ▸ k324_9
  · exact hv.symm ▸ k324_10
  · exact hv.symm ▸ k324_11
  · exact hv.symm ▸ k324_12
  · exact hv.symm ▸ k324_13
#print axioms close324
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix325 : List Int := [-6,-1,-1,-1,-6,1]
private def w325_0 : List Int := [1,6,6,-1,-1,-1,-6,-1,-1,-1,-6,1]
private theorem k325_0 : ClosedSkeleton12 w325_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_1 : List Int := [-1,-1,6,6,-1,-1,-6,-1,-1,-1,-6,1]
private theorem k325_1 : ClosedSkeleton12 w325_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w325_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w325_1 28 (by decide +kernel))
private def w325_2 : List Int := [-6,-1,6,-1,-6,-1,-6,-1,-1,-1,-6,1]
private theorem k325_2 : ClosedSkeleton12 w325_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_3 : List Int := [1,-6,-6,-6,-6,-1,-6,-1,-1,-1,-6,1]
private theorem k325_3 : ClosedSkeleton12 w325_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_4 : List Int := [6,1,6,-1,6,-1,-6,-1,-1,-1,-6,1]
private theorem k325_4 : ClosedSkeleton12 w325_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_5 : List Int := [1,6,6,1,1,1,-6,-1,-1,-1,-6,1]
private theorem k325_5 : ClosedSkeleton12 w325_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w325_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w325_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_5 28 (by decide +kernel))
private def w325_6 : List Int := [-1,-1,6,6,1,1,-6,-1,-1,-1,-6,1]
private theorem k325_6 : ClosedSkeleton12 w325_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_7 : List Int := [-6,-1,6,-1,-6,1,-6,-1,-1,-1,-6,1]
private theorem k325_7 : ClosedSkeleton12 w325_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_8 : List Int := [1,-6,-6,-6,-6,1,-6,-1,-1,-1,-6,1]
private theorem k325_8 : ClosedSkeleton12 w325_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_9 : List Int := [6,1,6,-1,6,1,-6,-1,-1,-1,-6,1]
private theorem k325_9 : ClosedSkeleton12 w325_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_10 : List Int := [-6,-6,-6,-1,-1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_10 : ClosedSkeleton12 w325_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_11 : List Int := [6,6,6,-1,-1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_11 : ClosedSkeleton12 w325_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_12 : List Int := [-6,-1,-6,-6,-1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_12 : ClosedSkeleton12 w325_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w325_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w325_12 28 (by decide +kernel))
private def w325_13 : List Int := [-1,-6,1,6,1,-6,-6,-1,-1,-1,-6,1]
private theorem k325_13 : ClosedSkeleton12 w325_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w325_14 : List Int := [-1,-1,-6,-6,-6,-6,-6,-1,-1,-1,-6,1]
private theorem k325_14 : ClosedSkeleton12 w325_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket325 : List (List Int) := [w325_0,w325_1,w325_2,w325_3,w325_4,w325_5,w325_6,w325_7,w325_8,w325_9,w325_10,w325_11,w325_12,w325_13,w325_14]
private theorem cov325 : dfaShardWords suffix325 6 = bucket325 := by decide +kernel
theorem close325 (v : List Int) (hv : v ∈ dfaShardWords suffix325 6) : ClosedSkeleton12 v := by
  rw [cov325] at hv
  simp only [bucket325,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k325_0
  · exact hv.symm ▸ k325_1
  · exact hv.symm ▸ k325_2
  · exact hv.symm ▸ k325_3
  · exact hv.symm ▸ k325_4
  · exact hv.symm ▸ k325_5
  · exact hv.symm ▸ k325_6
  · exact hv.symm ▸ k325_7
  · exact hv.symm ▸ k325_8
  · exact hv.symm ▸ k325_9
  · exact hv.symm ▸ k325_10
  · exact hv.symm ▸ k325_11
  · exact hv.symm ▸ k325_12
  · exact hv.symm ▸ k325_13
  · exact hv.symm ▸ k325_14
#print axioms close325
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix326 : List Int := [6,-1,-1,-1,-6,1]
private def w326_0 : List Int := [6,6,-1,-6,-6,-1,6,-1,-1,-1,-6,1]
private theorem k326_0 : ClosedSkeleton12 w326_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w326_1 : List Int := [-6,1,1,6,1,1,6,-1,-1,-1,-6,1]
private theorem k326_1 : ClosedSkeleton12 w326_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w326_2 : List Int := [6,-1,-6,1,-6,1,6,-1,-1,-1,-6,1]
private theorem k326_2 : ClosedSkeleton12 w326_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w326_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_2 28 (by decide +kernel))
private def w326_3 : List Int := [6,-1,6,1,-6,1,6,-1,-1,-1,-6,1]
private theorem k326_3 : ClosedSkeleton12 w326_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w326_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_3 28 (by decide +kernel))
private def w326_4 : List Int := [-1,-6,-1,-1,6,1,6,-1,-1,-1,-6,1]
private theorem k326_4 : ClosedSkeleton12 w326_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w326_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w326_4 28 (by decide +kernel))
private def w326_5 : List Int := [-1,-1,-6,-1,-1,6,6,-1,-1,-1,-6,1]
private theorem k326_5 : ClosedSkeleton12 w326_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w326_6 : List Int := [-1,-1,-6,1,1,6,6,-1,-1,-1,-6,1]
private theorem k326_6 : ClosedSkeleton12 w326_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket326 : List (List Int) := [w326_0,w326_1,w326_2,w326_3,w326_4,w326_5,w326_6]
private theorem cov326 : dfaShardWords suffix326 6 = bucket326 := by decide +kernel
theorem close326 (v : List Int) (hv : v ∈ dfaShardWords suffix326 6) : ClosedSkeleton12 v := by
  rw [cov326] at hv
  simp only [bucket326,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k326_0
  · exact hv.symm ▸ k326_1
  · exact hv.symm ▸ k326_2
  · exact hv.symm ▸ k326_3
  · exact hv.symm ▸ k326_4
  · exact hv.symm ▸ k326_5
  · exact hv.symm ▸ k326_6
#print axioms close326
end AK3.Cost13.Batch
