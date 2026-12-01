import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix79 : List Int := [1,6,6,6,-1,-1]
private def w79_0 : List Int := [1,1,1,1,1,1,1,6,6,6,-1,-1]
private theorem k79_0 : ClosedSkeleton12 w79_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w79_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w79_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_0 28 (by decide +kernel))
private def w79_1 : List Int := [6,6,-1,-6,-6,1,1,6,6,6,-1,-1]
private theorem k79_1 : ClosedSkeleton12 w79_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_2 : List Int := [1,6,1,-6,-1,-6,1,6,6,6,-1,-1]
private theorem k79_2 : ClosedSkeleton12 w79_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w79_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 28 (by decide +kernel))
private def w79_3 : List Int := [6,-1,-6,-6,1,-6,1,6,6,6,-1,-1]
private theorem k79_3 : ClosedSkeleton12 w79_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_4 : List Int := [6,-1,6,6,1,-6,1,6,6,6,-1,-1]
private theorem k79_4 : ClosedSkeleton12 w79_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_5 : List Int := [-1,6,6,1,-6,-6,1,6,6,6,-1,-1]
private theorem k79_5 : ClosedSkeleton12 w79_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w79_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w79_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_5 28 (by decide +kernel))
private def w79_6 : List Int := [-6,-6,-6,-6,-6,-6,1,6,6,6,-1,-1]
private theorem k79_6 : ClosedSkeleton12 w79_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_7 : List Int := [1,1,-6,-1,-1,6,1,6,6,6,-1,-1]
private theorem k79_7 : ClosedSkeleton12 w79_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_8 : List Int := [6,6,6,6,6,6,1,6,6,6,-1,-1]
private theorem k79_8 : ClosedSkeleton12 w79_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket79 : List (List Int) := [w79_0,w79_1,w79_2,w79_3,w79_4,w79_5,w79_6,w79_7,w79_8]
private theorem cov79 : dfaShardWords suffix79 6 = bucket79 := by decide +kernel
theorem close79 (v : List Int) (hv : v ∈ dfaShardWords suffix79 6) : ClosedSkeleton12 v := by
  rw [cov79] at hv
  simp only [bucket79,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k79_0
  · exact hv.symm ▸ k79_1
  · exact hv.symm ▸ k79_2
  · exact hv.symm ▸ k79_3
  · exact hv.symm ▸ k79_4
  · exact hv.symm ▸ k79_5
  · exact hv.symm ▸ k79_6
  · exact hv.symm ▸ k79_7
  · exact hv.symm ▸ k79_8
#print axioms close79
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix80 : List Int := [6,6,6,6,-1,-1]
private def w80_0 : List Int := [1,-6,-1,-1,-1,-1,6,6,6,6,-1,-1]
private theorem k80_0 : ClosedSkeleton12 w80_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_1 : List Int := [-6,-6,-6,1,-6,-1,6,6,6,6,-1,-1]
private theorem k80_1 : ClosedSkeleton12 w80_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_2 : List Int := [6,6,6,1,-6,-1,6,6,6,6,-1,-1]
private theorem k80_2 : ClosedSkeleton12 w80_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w80_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w80_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w80_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w80_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w80_2 28 (by decide +kernel))
private def w80_3 : List Int := [1,-6,1,1,1,1,6,6,6,6,-1,-1]
private theorem k80_3 : ClosedSkeleton12 w80_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_4 : List Int := [-6,-6,-6,1,-6,1,6,6,6,6,-1,-1]
private theorem k80_4 : ClosedSkeleton12 w80_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_5 : List Int := [6,6,6,1,-6,1,6,6,6,6,-1,-1]
private theorem k80_5 : ClosedSkeleton12 w80_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_6 : List Int := [6,-1,-1,6,-1,6,6,6,6,6,-1,-1]
private theorem k80_6 : ClosedSkeleton12 w80_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_7 : List Int := [-6,-1,6,-1,6,6,6,6,6,6,-1,-1]
private theorem k80_7 : ClosedSkeleton12 w80_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w80_8 : List Int := [1,6,6,6,6,6,6,6,6,6,-1,-1]
private theorem k80_8 : ClosedSkeleton12 w80_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket80 : List (List Int) := [w80_0,w80_1,w80_2,w80_3,w80_4,w80_5,w80_6,w80_7,w80_8]
private theorem cov80 : dfaShardWords suffix80 6 = bucket80 := by decide +kernel
theorem close80 (v : List Int) (hv : v ∈ dfaShardWords suffix80 6) : ClosedSkeleton12 v := by
  rw [cov80] at hv
  simp only [bucket80,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k80_0
  · exact hv.symm ▸ k80_1
  · exact hv.symm ▸ k80_2
  · exact hv.symm ▸ k80_3
  · exact hv.symm ▸ k80_4
  · exact hv.symm ▸ k80_5
  · exact hv.symm ▸ k80_6
  · exact hv.symm ▸ k80_7
  · exact hv.symm ▸ k80_8
#print axioms close80
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix81 : List Int := [-1,-1,-1,-1,-6,-1]
private def w81_0 : List Int := [6,-1,-1,-1,-1,-1,-1,-1,-1,-1,-6,-1]
private theorem k81_0 : ClosedSkeleton12 w81_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w81_1 : List Int := [-1,-6,1,-6,-1,-1,-1,-1,-1,-1,-6,-1]
private theorem k81_1 : ClosedSkeleton12 w81_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w81_2 : List Int := [-6,-6,1,1,-6,-1,-1,-1,-1,-1,-6,-1]
private theorem k81_2 : ClosedSkeleton12 w81_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w81_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w81_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w81_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w81_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w81_2 28 (by decide +kernel))
private def w81_3 : List Int := [6,1,1,-6,-6,-1,-1,-1,-1,-1,-6,-1]
private theorem k81_3 : ClosedSkeleton12 w81_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w81_3 4 gates3 roots3) links3 = false
    have hp : readPairs w81_3 4 gates3 roots3 = [(code 10,code 19),(code 8,code 49),(code 54,code 22),(code 45,code 43),(code 46,code 37),(code 41,code 3),(code 2,code 4),(code 53,code 9),(code 21,code 5),(code 20,code 30),(code 32,code 6),(code 59,code 27),(code 52,code 39),(code 47,code 29),(code 17,code 51),(code 56,code 13),(code 50,code 28),(code 11,code 12)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w81_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w81_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w81_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w81_3 28 (by decide +kernel))
private def w81_4 : List Int := [-6,-6,1,1,6,-1,-1,-1,-1,-1,-6,-1]
private theorem k81_4 : ClosedSkeleton12 w81_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w81_5 : List Int := [6,1,1,6,6,-1,-1,-1,-1,-1,-6,-1]
private theorem k81_5 : ClosedSkeleton12 w81_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w81_6 : List Int := [-6,1,-6,-1,-1,6,-1,-1,-1,-1,-6,-1]
private theorem k81_6 : ClosedSkeleton12 w81_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w81_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w81_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w81_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w81_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w81_6 28 (by decide +kernel))
private def w81_7 : List Int := [6,6,1,-6,1,6,-1,-1,-1,-1,-6,-1]
private theorem k81_7 : ClosedSkeleton12 w81_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w81_8 : List Int := [-1,-1,6,1,6,6,-1,-1,-1,-1,-6,-1]
private theorem k81_8 : ClosedSkeleton12 w81_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket81 : List (List Int) := [w81_0,w81_1,w81_2,w81_3,w81_4,w81_5,w81_6,w81_7,w81_8]
private theorem cov81 : dfaShardWords suffix81 6 = bucket81 := by decide +kernel
theorem close81 (v : List Int) (hv : v ∈ dfaShardWords suffix81 6) : ClosedSkeleton12 v := by
  rw [cov81] at hv
  simp only [bucket81,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k81_0
  · exact hv.symm ▸ k81_1
  · exact hv.symm ▸ k81_2
  · exact hv.symm ▸ k81_3
  · exact hv.symm ▸ k81_4
  · exact hv.symm ▸ k81_5
  · exact hv.symm ▸ k81_6
  · exact hv.symm ▸ k81_7
  · exact hv.symm ▸ k81_8
#print axioms close81
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix82 : List Int := [-6,-1,-1,-1,-6,-1]
private def w82_0 : List Int := [1,1,6,6,-1,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_0 : ClosedSkeleton12 w82_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w82_0 4 gates3 roots3) links3 = false
    have hp : readPairs w82_0 4 gates3 roots3 = [(code 10,code 19),(code 8,code 49),(code 54,code 22),(code 45,code 43),(code 46,code 37),(code 41,code 3),(code 2,code 4),(code 53,code 9),(code 21,code 5),(code 20,code 30),(code 32,code 6),(code 59,code 27),(code 52,code 39),(code 47,code 29),(code 17,code 51),(code 56,code 13),(code 50,code 28),(code 11,code 12)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w82_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w82_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w82_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w82_0 28 (by decide +kernel))
private def w82_1 : List Int := [-6,1,6,-1,-6,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_1 : ClosedSkeleton12 w82_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_2 : List Int := [-6,1,6,1,-6,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_2 : ClosedSkeleton12 w82_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_3 : List Int := [6,1,-6,-1,6,-1,-6,-1,-1,-1,-6,-1]
private theorem k82_3 : ClosedSkeleton12 w82_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_4 : List Int := [-1,-6,-6,-6,-6,1,-6,-1,-1,-1,-6,-1]
private theorem k82_4 : ClosedSkeleton12 w82_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_5 : List Int := [1,-6,-1,6,-1,-6,-6,-1,-1,-1,-6,-1]
private theorem k82_5 : ClosedSkeleton12 w82_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_6 : List Int := [1,-6,1,6,-1,-6,-6,-1,-1,-1,-6,-1]
private theorem k82_6 : ClosedSkeleton12 w82_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w82_7 : List Int := [-6,-1,-6,-6,1,-6,-6,-1,-1,-1,-6,-1]
private theorem k82_7 : ClosedSkeleton12 w82_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket82 : List (List Int) := [w82_0,w82_1,w82_2,w82_3,w82_4,w82_5,w82_6,w82_7]
private theorem cov82 : dfaShardWords suffix82 6 = bucket82 := by decide +kernel
theorem close82 (v : List Int) (hv : v ∈ dfaShardWords suffix82 6) : ClosedSkeleton12 v := by
  rw [cov82] at hv
  simp only [bucket82,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k82_0
  · exact hv.symm ▸ k82_1
  · exact hv.symm ▸ k82_2
  · exact hv.symm ▸ k82_3
  · exact hv.symm ▸ k82_4
  · exact hv.symm ▸ k82_5
  · exact hv.symm ▸ k82_6
  · exact hv.symm ▸ k82_7
#print axioms close82
end AK3.Cost13.Batch
