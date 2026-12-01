import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix415 : List Int := [-6,-1,-6,-1,6,1]
private def w415_0 : List Int := [-6,-1,-6,-1,-1,-1,-6,-1,-6,-1,6,1]
private theorem k415_0 : ClosedSkeleton12 w415_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w415_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w415_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w415_0 28 (by decide +kernel))
private def w415_1 : List Int := [1,1,6,1,-6,-1,-6,-1,-6,-1,6,1]
private theorem k415_1 : ClosedSkeleton12 w415_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_2 : List Int := [-1,6,1,-6,-6,-1,-6,-1,-6,-1,6,1]
private theorem k415_2 : ClosedSkeleton12 w415_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_3 : List Int := [1,1,6,1,6,-1,-6,-1,-6,-1,6,1]
private theorem k415_3 : ClosedSkeleton12 w415_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w415_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w415_3 28 (by decide +kernel))
private def w415_4 : List Int := [-1,6,1,6,6,-1,-6,-1,-6,-1,6,1]
private theorem k415_4 : ClosedSkeleton12 w415_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_5 : List Int := [-6,-1,-6,1,1,1,-6,-1,-6,-1,6,1]
private theorem k415_5 : ClosedSkeleton12 w415_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_6 : List Int := [-1,-1,6,-1,-6,1,-6,-1,-6,-1,6,1]
private theorem k415_6 : ClosedSkeleton12 w415_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_7 : List Int := [1,6,-1,6,6,1,-6,-1,-6,-1,6,1]
private theorem k415_7 : ClosedSkeleton12 w415_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_8 : List Int := [-6,-6,-6,-6,-1,-6,-6,-1,-6,-1,6,1]
private theorem k415_8 : ClosedSkeleton12 w415_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w415_9 : List Int := [-1,-6,-6,-6,-6,-6,-6,-1,-6,-1,6,1]
private theorem k415_9 : ClosedSkeleton12 w415_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket415 : List (List Int) := [w415_0,w415_1,w415_2,w415_3,w415_4,w415_5,w415_6,w415_7,w415_8,w415_9]
private theorem cov415 : dfaShardWords suffix415 6 = bucket415 := by decide +kernel
theorem close415 (v : List Int) (hv : v ∈ dfaShardWords suffix415 6) : ClosedSkeleton12 v := by
  rw [cov415] at hv
  simp only [bucket415,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k415_0
  · exact hv.symm ▸ k415_1
  · exact hv.symm ▸ k415_2
  · exact hv.symm ▸ k415_3
  · exact hv.symm ▸ k415_4
  · exact hv.symm ▸ k415_5
  · exact hv.symm ▸ k415_6
  · exact hv.symm ▸ k415_7
  · exact hv.symm ▸ k415_8
  · exact hv.symm ▸ k415_9
#print axioms close415
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix416 : List Int := [6,-1,-6,-1,6,1]
private def w416_0 : List Int := [6,-1,-1,-1,6,-1,6,-1,-6,-1,6,1]
private theorem k416_0 : ClosedSkeleton12 w416_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_1 : List Int := [6,1,1,1,6,-1,6,-1,-6,-1,6,1]
private theorem k416_1 : ClosedSkeleton12 w416_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_2 : List Int := [-1,-1,-1,-6,1,1,6,-1,-6,-1,6,1]
private theorem k416_2 : ClosedSkeleton12 w416_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_3 : List Int := [1,1,1,-6,1,1,6,-1,-6,-1,6,1]
private theorem k416_3 : ClosedSkeleton12 w416_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_3 28 (by decide +kernel))
private def w416_4 : List Int := [-6,1,-6,-6,-6,1,6,-1,-6,-1,6,1]
private theorem k416_4 : ClosedSkeleton12 w416_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w416_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w416_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w416_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w416_4 28 (by decide +kernel))
private def w416_5 : List Int := [-6,1,6,6,6,1,6,-1,-6,-1,6,1]
private theorem k416_5 : ClosedSkeleton12 w416_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_6 : List Int := [6,6,-1,6,6,6,6,-1,-6,-1,6,1]
private theorem k416_6 : ClosedSkeleton12 w416_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w416_7 : List Int := [-1,6,6,6,6,6,6,-1,-6,-1,6,1]
private theorem k416_7 : ClosedSkeleton12 w416_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket416 : List (List Int) := [w416_0,w416_1,w416_2,w416_3,w416_4,w416_5,w416_6,w416_7]
private theorem cov416 : dfaShardWords suffix416 6 = bucket416 := by decide +kernel
theorem close416 (v : List Int) (hv : v ∈ dfaShardWords suffix416 6) : ClosedSkeleton12 v := by
  rw [cov416] at hv
  simp only [bucket416,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k416_0
  · exact hv.symm ▸ k416_1
  · exact hv.symm ▸ k416_2
  · exact hv.symm ▸ k416_3
  · exact hv.symm ▸ k416_4
  · exact hv.symm ▸ k416_5
  · exact hv.symm ▸ k416_6
  · exact hv.symm ▸ k416_7
#print axioms close416
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix417 : List Int := [1,1,-6,-1,6,1]
private def w417_0 : List Int := [6,1,6,-1,-6,1,1,1,-6,-1,6,1]
private theorem k417_0 : ClosedSkeleton12 w417_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w417_1 : List Int := [1,-6,-1,-1,6,1,1,1,-6,-1,6,1]
private theorem k417_1 : ClosedSkeleton12 w417_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_1 28 (by decide +kernel))
private def w417_2 : List Int := [1,-6,1,1,6,1,1,1,-6,-1,6,1]
private theorem k417_2 : ClosedSkeleton12 w417_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w417_3 : List Int := [-1,6,1,-6,-1,-6,1,1,-6,-1,6,1]
private theorem k417_3 : ClosedSkeleton12 w417_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_3 28 (by decide +kernel))
private def w417_4 : List Int := [-1,6,1,6,-1,-6,1,1,-6,-1,6,1]
private theorem k417_4 : ClosedSkeleton12 w417_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w417_5 : List Int := [1,6,-1,-6,1,-6,1,1,-6,-1,6,1]
private theorem k417_5 : ClosedSkeleton12 w417_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_5 28 (by decide +kernel))
private def w417_6 : List Int := [6,6,1,1,-6,-6,1,1,-6,-1,6,1]
private theorem k417_6 : ClosedSkeleton12 w417_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w417_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w417_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w417_6 28 (by decide +kernel))
private def w417_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,-6,-1,6,1]
private theorem k417_7 : ClosedSkeleton12 w417_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket417 : List (List Int) := [w417_0,w417_1,w417_2,w417_3,w417_4,w417_5,w417_6,w417_7]
private theorem cov417 : dfaShardWords suffix417 6 = bucket417 := by decide +kernel
theorem close417 (v : List Int) (hv : v ∈ dfaShardWords suffix417 6) : ClosedSkeleton12 v := by
  rw [cov417] at hv
  simp only [bucket417,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k417_0
  · exact hv.symm ▸ k417_1
  · exact hv.symm ▸ k417_2
  · exact hv.symm ▸ k417_3
  · exact hv.symm ▸ k417_4
  · exact hv.symm ▸ k417_5
  · exact hv.symm ▸ k417_6
  · exact hv.symm ▸ k417_7
#print axioms close417
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix418 : List Int := [-6,1,-6,-1,6,1]
private def w418_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,-6,-1,6,1]
private theorem k418_0 : ClosedSkeleton12 w418_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_0 28 (by decide +kernel))
private def w418_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,-6,-1,6,1]
private theorem k418_1 : ClosedSkeleton12 w418_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,-6,-1,6,1]
private theorem k418_2 : ClosedSkeleton12 w418_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,-6,-1,6,1]
private theorem k418_3 : ClosedSkeleton12 w418_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_3 28 (by decide +kernel))
private def w418_4 : List Int := [1,6,1,6,6,-1,-6,1,-6,-1,6,1]
private theorem k418_4 : ClosedSkeleton12 w418_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_5 : List Int := [6,1,6,6,6,-1,-6,1,-6,-1,6,1]
private theorem k418_5 : ClosedSkeleton12 w418_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_5 28 (by decide +kernel))
private def w418_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,-6,-1,6,1]
private theorem k418_6 : ClosedSkeleton12 w418_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_7 : List Int := [6,-1,6,6,6,1,-6,1,-6,-1,6,1]
private theorem k418_7 : ClosedSkeleton12 w418_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_7 28 (by decide +kernel))
private def w418_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,-6,-1,6,1]
private theorem k418_8 : ClosedSkeleton12 w418_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,-6,-1,6,1]
private theorem k418_9 : ClosedSkeleton12 w418_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_10 : List Int := [6,6,1,1,1,-6,-6,1,-6,-1,6,1]
private theorem k418_10 : ClosedSkeleton12 w418_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w418_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w418_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w418_10 28 (by decide +kernel))
private def w418_11 : List Int := [1,1,6,6,1,-6,-6,1,-6,-1,6,1]
private theorem k418_11 : ClosedSkeleton12 w418_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w418_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,-6,-1,6,1]
private theorem k418_12 : ClosedSkeleton12 w418_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket418 : List (List Int) := [w418_0,w418_1,w418_2,w418_3,w418_4,w418_5,w418_6,w418_7,w418_8,w418_9,w418_10,w418_11,w418_12]
private theorem cov418 : dfaShardWords suffix418 6 = bucket418 := by decide +kernel
theorem close418 (v : List Int) (hv : v ∈ dfaShardWords suffix418 6) : ClosedSkeleton12 v := by
  rw [cov418] at hv
  simp only [bucket418,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k418_0
  · exact hv.symm ▸ k418_1
  · exact hv.symm ▸ k418_2
  · exact hv.symm ▸ k418_3
  · exact hv.symm ▸ k418_4
  · exact hv.symm ▸ k418_5
  · exact hv.symm ▸ k418_6
  · exact hv.symm ▸ k418_7
  · exact hv.symm ▸ k418_8
  · exact hv.symm ▸ k418_9
  · exact hv.symm ▸ k418_10
  · exact hv.symm ▸ k418_11
  · exact hv.symm ▸ k418_12
#print axioms close418
end AK3.Cost13.Batch
